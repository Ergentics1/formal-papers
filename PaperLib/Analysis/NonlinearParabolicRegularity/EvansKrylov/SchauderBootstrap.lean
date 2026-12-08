module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain

import PaperLib.Analysis.PDE.EvansKrylov.SchauderStep
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Higher-Order Parabolic Schauder Bootstrap from `C^{2,β}` Bounds

Smooth solutions of fully nonlinear uniformly parabolic equations `∂_t u = F(x, t, u, ∇ u, D² u)`
with compact-jet, `C^{2;1}`, and interior parabolic `C^{2,β}` bounds satisfy uniform bounds on all
space-time `iteratedFDeriv` norms over `K × [t₀ + ε, T]`, uniformly in `(t₀, T, u)`.

## Main declarations

* `TauCeti.PDE.schauder_iteratedFDeriv_bound_of_holderC2Beta`: uniform all-order interior
  `iteratedFDeriv` bounds from `MemParabolicHolderC2Beta`.
-/

public section
noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology PaperLib.Analysis.PDE.EvansKrylov
open scoped ContDiff Matrix.Norms.Elementwise NNReal

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private abbrev PDEFn (n : ℕ) := Rn n → ℝ → ℝ → Rn n → Mat n → ℝ

private abbrev JetSpace (n : ℕ) := Rn n × ℝ × ℝ × Rn n × Mat n

section BootstrapMain
variable {n : ℕ}

private lemma exists_lebesgue_radius {U K : Set (Rn n)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) : ∃ r₀ > 0, ∀ x ∈ K, ball x r₀ ⊆ U := by
  by_cases hKne : K.Nonempty
  · choose r hr0 hrU using fun x (hx : x ∈ K) ↦ Metric.isOpen_iff.mp hU x (hKU hx)
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.1 (r x.1 x.2 / 2))
      (fun _ ↦ Metric.isOpen_ball) fun x hx ↦
        Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr0 x hx))⟩
    have htne : t.Nonempty := by
      rcases hKne with ⟨x₀, hx₀⟩; rcases Set.mem_iUnion₂.mp (ht hx₀) with ⟨x, hxt, -⟩
      exact ⟨x, hxt⟩
    refine ⟨t.inf' htne fun x ↦ r x.1 x.2 / 2,
      (Finset.lt_inf'_iff htne).mpr fun x _ ↦ half_pos (hr0 x.1 x.2), fun x hx y hy ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp (ht hx) with ⟨c, hct, hxc⟩
    have hle : (t.inf' htne fun p : K ↦ r p.1 p.2 / 2) ≤ r c.1 c.2 / 2 := Finset.inf'_le _ hct
    exact hrU c.1 c.2 (by rw [Metric.mem_ball] at hxc hy ⊢; linarith [dist_triangle y x c.1])
  · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne; exact ⟨1, one_pos, by simp⟩

private lemma exists_base_hasParHolder {U V : Set (Rn n)} {M₂ β C₂ ε : ℝ}
    (hU : IsOpen U) (hV_cpt : IsCompact (closure V)) (hVU : closure V ⊆ U)
    (hM₂ : 0 ≤ M₂) (hβ0 : 0 < β) (hβ1 : β < 1) (hC₂ : 0 ≤ C₂) (hε : 0 < ε) :
    ∃ C_base ≥ 0, ∀ (t₀ T : ℝ) (u : Rn n → ℝ → ℝ),
      (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z) →
      (∀ z ∈ U ×ˢ Ioc t₀ T, |u z.1 z.2| ≤ M₂ ∧ ‖gradient (fun y ↦ u y z.2) z.1‖ ≤ M₂ ∧
        ‖hessianMatrix (fun y ↦ u y z.2) z.1‖ ≤ M₂ ∧ |deriv (u z.1) z.2| ≤ M₂) →
      MemParabolicHolderC2Beta β C₂ (closure V ×ˢ Icc (t₀ + ε / 2) T) u →
      ∀ l : List (ParDir n), parWeight l ≤ 2 →
        HasParHolder β C_base (closure V ×ˢ Icc (t₀ + ε / 2) T) (parDeriv l (uncurry u)) := by
  obtain ⟨r₀, hr₀0, hr₀U⟩ := exists_lebesgue_radius hU hV_cpt hVU
  let r₁ : ℝ := min r₀ 1
  have hr₁0 : 0 < r₁ := lt_min hr₀0 one_pos
  let C_base : ℝ := max (max C₂ (2 * C₂ / r₁ ^ β)) (((n : ℝ) + 2) * M₂ + C₂)
  have hCb0 : 0 ≤ C_base := (hC₂.trans (le_max_left _ _)).trans (le_max_left _ _)
  refine ⟨C_base, hCb0, fun t₀ T u hu_sm hM_bd hC2 l hl ↦ ?_⟩
  rcases memParabolicHolderC2Beta_iff.mp hC2 with ⟨_, _, _, hbd_C2, hdt_hold, hH_hold, hgrad_t, _⟩
  let S := closure V ×ˢ Icc (t₀ + ε / 2) T
  have hS_sub : S ⊆ U ×ˢ Ioc t₀ T := prod_mono hVU fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
  have hC2_le : C₂ ≤ C_base := (le_max_left _ _).trans (le_max_left _ _)
  have hfar : ∀ {f : Rn n × ℝ → ℝ}, (∀ z ∈ S, |f z| ≤ C₂) →
      (∀ z₁ ∈ S, ∀ z₂ ∈ S, parabolicDist z₁ z₂ < r₁ →
        |f z₁ - f z₂| ≤ C_base * parabolicDist z₁ z₂ ^ β) → HasParHolder β C_base S f :=
    fun {f} hf hnear ↦ hasParHolder_iff.mpr
      ⟨fun z hz ↦ (hf z hz).trans hC2_le, fun z₁ hz₁ z₂ hz₂ ↦ by
      by_cases hlt : parabolicDist z₁ z₂ < r₁
      · exact hnear z₁ hz₁ z₂ hz₂ hlt
      · have hpow : r₁ ^ β ≤ parabolicDist z₁ z₂ ^ β :=
          Real.rpow_le_rpow hr₁0.le (not_lt.mp hlt) hβ0.le
        have hpow0 : 0 < r₁ ^ β := Real.rpow_pos_of_pos hr₁0 β
        calc |f z₁ - f z₂| ≤ (2 * C₂ / r₁ ^ β) * r₁ ^ β := by
              rw [div_mul_cancel₀ _ hpow0.ne']
              linarith [abs_sub (f z₁) (f z₂), hf z₁ hz₁, hf z₂ hz₂]
          _ ≤ C_base * parabolicDist z₁ z₂ ^ β :=
            mul_le_mul ((le_max_right _ _).trans (le_max_left _ _)) hpow hpow0.le hCb0⟩
  have hball : ∀ {z₁ z₂ : Rn n × ℝ}, parabolicDist z₁ z₂ < r₁ → z₂.1 ∈ ball z₁.1 r₀ :=
    fun {z₁ z₂} hlt ↦ by
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
      have hxle : ‖z₁.1 - z₂.1‖ ≤ parabolicDist z₁ z₂ := by
        rw [parabolicDist_def]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
      linarith [min_le_left r₀ 1]
  match l with
  | [] =>
    rw [parDeriv_nil]
    refine hfar (fun z hz ↦ (hbd_C2 z hz).1) fun z₁ hz₁ z₂ hz₂ hlt ↦ ?_
    have hsp := (convex_ball z₁.1 r₀).norm_image_sub_le_of_norm_fderiv_le (f := fun y ↦ u y z₁.2)
      (C := M₂) (fun y hy ↦ by
        have hslice : DifferentiableAt ℝ (fun y' : Rn n ↦ (y', z₁.2)) y :=
          differentiableAt_id.prodMk (differentiableAt_const z₁.2)
        exact ((hu_sm (y, z₁.2) ⟨hr₀U z₁.1 hz₁.1 hy, (hS_sub hz₁).2⟩).differentiableAt
          (by simp)).comp y hslice)
      (fun y hy ↦ by
        rw [show ‖fderiv ℝ (fun y' ↦ u y' z₁.2) y‖ = ‖gradient (fun y' ↦ u y' z₁.2) y‖ by
          rw [gradient, LinearIsometryEquiv.norm_map]]
        exact (hM_bd (y, z₁.2) ⟨hr₀U z₁.1 hz₁.1 hy, (hS_sub hz₁).2⟩).2.1)
      (hball hlt) (Metric.mem_ball_self hr₀0)
    have htm := (convex_Icc (t₀ + ε / 2) T).norm_image_sub_le_of_norm_deriv_le (f := u z₂.1)
      (C := M₂) (fun s (hs : s ∈ Icc (t₀ + ε / 2) T) ↦ ((hu_sm (z₂.1, s)
        ⟨hVU hz₂.1, by linarith [hs.1], hs.2⟩).differentiableAt (by simp)).hasFDerivAt.comp s
          ((hasFDerivAt_const z₂.1 s).prodMk (hasFDerivAt_id s)) |>.hasDerivAt.differentiableAt)
      (fun s (hs : s ∈ Icc (t₀ + ε / 2) T) ↦ by
        rw [Real.norm_eq_abs]; exact (hM_bd (z₂.1, s) ⟨hVU hz₂.1, by linarith [hs.1], hs.2⟩).2.2.2)
      hz₂.2 hz₁.2
    simp only [Real.norm_eq_abs] at hsp htm
    have hnorm := norm_sub_le_parabolicDist_rpow hβ0 hβ1.le (hlt.le.trans (min_le_right _ _))
    have h1 : ‖z₁.1 - z₂.1‖ ≤ parabolicDist z₁ z₂ ^ β := (norm_fst_le (z₁ - z₂)).trans hnorm
    have h2 : |z₁.2 - z₂.2| ≤ parabolicDist z₁ z₂ ^ β :=
      (Real.norm_eq_abs _).symm.trans_le ((norm_snd_le (z₁ - z₂)).trans hnorm)
    have h2M : 2 * M₂ ≤ C_base :=
      (show 2 * M₂ ≤ ((n : ℝ) + 2) * M₂ + C₂ by nlinarith [Nat.cast_nonneg (α := ℝ) n]).trans
        (le_max_right _ _)
    change |u z₁.1 z₁.2 - u z₂.1 z₂.2| ≤ _
    nlinarith [abs_sub_le (u z₁.1 z₁.2) (u z₂.1 z₁.2) (u z₂.1 z₂.2),
      mul_le_mul_of_nonneg_left h1 hM₂, mul_le_mul_of_nonneg_left h2 hM₂,
      Real.rpow_nonneg (parabolicDist_nonneg z₁ z₂) β]
  | [Sum.inl i] =>
    refine hfar (fun z hz ↦ by
      rw [parDeriv_inl_uncurry_of_diff ((hu_sm z (hS_sub hz)).differentiableAt (by simp)) i,
        ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ i).trans (hbd_C2 z hz).2.1) fun z₁ hz₁ z₂ hz₂ hlt ↦ ?_
    have hd1 : parabolicDist z₁ z₂ ≤ 1 := hlt.le.trans (min_le_right _ _)
    have hd0 : 0 ≤ parabolicDist z₁ z₂ := parabolicDist_nonneg z₁ z₂
    have hsp := (convex_ball z₁.1 r₀).norm_image_sub_le_of_norm_fderiv_le
      (f := fun y ↦ parDeriv [Sum.inl i] (uncurry u) (y, z₁.2)) (C := (n : ℝ) * M₂)
      (fun y hy ↦ ((parDeriv_contDiffAt (hu_sm (y, z₁.2)
        ⟨hr₀U z₁.1 hz₁.1 hy, (hS_sub hz₁).2⟩)).differentiableAt (by simp)).comp y
          (differentiableAt_id.prodMk (differentiableAt_const z₁.2)))
      (fun y hy ↦ by
        have hsm := hu_sm (y, z₁.2) ⟨hr₀U z₁.1 hz₁.1 hy, (hS_sub hz₁).2⟩
        refine (opNorm_le_sum_apply_single _).trans
          ((Finset.sum_le_sum (g := fun _ ↦ M₂) fun j _ ↦ ?_).trans (by simp))
        have hslice : HasFDerivAt (fun y' : Rn n ↦ (y', z₁.2))
            ((ContinuousLinearMap.id ℝ (Rn n)).prod (0 : Rn n →L[ℝ] ℝ)) y :=
          (hasFDerivAt_id y).prodMk (hasFDerivAt_const z₁.2 y)
        have hs : fderiv ℝ (fun y' ↦ parDeriv [Sum.inl i] (uncurry u) (y', z₁.2)) y =
            (fderiv ℝ (parDeriv [Sum.inl i] (uncurry u)) (y, z₁.2)).comp
              ((ContinuousLinearMap.id ℝ (Rn n)).prod (0 : Rn n →L[ℝ] ℝ)) :=
          ((((parDeriv_contDiffAt (l := [Sum.inl i]) hsm).differentiableAt
            (by simp)).hasFDerivAt).comp y hslice).fderiv
        rw [hs, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.id_apply, _root_.zero_apply,
          ← parDeriv_inl_cons j [Sum.inl i] (uncurry u) (y, z₁.2),
          parDeriv_inl_inl_uncurry_of_c2 (hsm.of_le (by simp))]
        simpa [Real.norm_eq_abs] using (Matrix.norm_le_iff hM₂).mp
          (hM_bd (y, z₁.2) ⟨hr₀U z₁.1 hz₁.1 hy, (hS_sub hz₁).2⟩).2.2.1 j i)
      (hball hlt) (Metric.mem_ball_self hr₀0)
    rw [Real.norm_eq_abs] at hsp
    have htm : |parDeriv [Sum.inl i] (uncurry u) (z₂.1, z₁.2) -
        parDeriv [Sum.inl i] (uncurry u) (z₂.1, z₂.2)| ≤ C₂ * |z₁.2 - z₂.2| ^ ((1 + β) / 2) := by
      have hz21 : (z₂.1, z₁.2) ∈ S := ⟨hz₂.1, hz₁.2⟩
      rw [parDeriv_inl_uncurry_of_diff ((hu_sm _ (hS_sub hz21)).differentiableAt (by simp)) i,
        parDeriv_inl_uncurry_of_diff ((hu_sm z₂ (hS_sub hz₂)).differentiableAt (by simp)) i,
        ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (gradient (fun y ↦ u y z₁.2) z₂.1 -
        gradient (fun y ↦ u y z₂.2) z₂.1) i).trans (hgrad_t z₂.1 z₁.2 z₂.2 hz21 hz₂)
    have h1 : ‖z₁.1 - z₂.1‖ ≤ parabolicDist z₁ z₂ ^ β :=
      (norm_fst_le (z₁ - z₂)).trans (norm_sub_le_parabolicDist_rpow hβ0 hβ1.le hd1)
    have h2 : |z₁.2 - z₂.2| ^ ((1 + β) / 2) ≤ parabolicDist z₁ z₂ ^ β := by
      have hsq : |z₁.2 - z₂.2| ≤ parabolicDist z₁ z₂ ^ (2 : ℕ) := by
        have hle : Real.sqrt |z₁.2 - z₂.2| ≤ parabolicDist z₁ z₂ := by
          rw [parabolicDist_def]; exact le_add_of_nonneg_left (norm_nonneg _)
        rw [← Real.sq_sqrt (abs_nonneg (z₁.2 - z₂.2))]; gcongr
      have ha : |z₁.2 - z₂.2| ^ ((1 + β) / 2) ≤ parabolicDist z₁ z₂ ^ (1 + β) := by
        calc |z₁.2 - z₂.2| ^ ((1 + β) / 2) ≤ (parabolicDist z₁ z₂ ^ (2 : ℕ)) ^ ((1 + β) / 2) := by
              gcongr
          _ = parabolicDist z₁ z₂ ^ (1 + β) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hd0]; congr 1; norm_num; ring
      rcases eq_or_lt_of_le hd0 with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith)] at ha; rw [← h0, Real.zero_rpow hβ0.ne']; exact ha
      · exact ha.trans (Real.rpow_le_rpow_of_exponent_ge hpos hd1 (by linarith))
    have hcoef : (n : ℝ) * M₂ + C₂ ≤ C_base :=
      (show (n : ℝ) * M₂ + C₂ ≤ ((n : ℝ) + 2) * M₂ + C₂ by nlinarith).trans (le_max_right _ _)
    nlinarith [abs_sub_le (parDeriv [Sum.inl i] (uncurry u) z₁)
      (parDeriv [Sum.inl i] (uncurry u) (z₂.1, z₁.2)) (parDeriv [Sum.inl i] (uncurry u) z₂),
      mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (n : ℝ) * M₂),
      mul_le_mul_of_nonneg_left h2 hC₂, Real.rpow_nonneg hd0 β]
  | [Sum.inr ()] =>
    exact (hasParHolder_iff.mpr ⟨fun z hz ↦ by
      rw [parDeriv_inr_uncurry (hu_sm z (hS_sub hz))]; exact (hbd_C2 z hz).2.2.1,
      fun z₁ hz₁ z₂ hz₂ ↦ by
        rw [parDeriv_inr_uncurry (hu_sm z₁ (hS_sub hz₁)),
          parDeriv_inr_uncurry (hu_sm z₂ (hS_sub hz₂))]
        exact hdt_hold z₁ hz₁ z₂ hz₂⟩).mono_const hC2_le
  | [Sum.inl i, Sum.inl j] =>
    exact (hasParHolder_iff.mpr ⟨fun z hz ↦ by
      rw [parDeriv_inl_inl_uncurry_of_c2 ((hu_sm z (hS_sub hz)).of_le (by simp))]
      exact (hbd_C2 z hz).2.2.2 i j,
      fun z₁ hz₁ z₂ hz₂ ↦ by
        rw [parDeriv_inl_inl_uncurry_of_c2 ((hu_sm z₁ (hS_sub hz₁)).of_le (by simp)),
          parDeriv_inl_inl_uncurry_of_c2 ((hu_sm z₂ (hS_sub hz₂)).of_le (by simp))]
        exact hH_hold z₁ hz₁ z₂ hz₂ i j⟩).mono_const hC2_le
  | Sum.inr () :: d :: ds => have := (dirWeight_bounds d).1; simp at hl; omega
  | Sum.inl _ :: Sum.inr () :: _ => simp at hl; omega
  | Sum.inl _ :: Sum.inl _ :: d :: _ => have := (dirWeight_bounds d).1; simp at hl; omega

private structure SolHyp {n : ℕ} (U V : Set (Rn n)) (K_jet : Set (JetSpace n))
    (F : PDEFn n) (M₂ β C₂ ε t₀ T : ℝ) (u : Rn n → ℝ → ℝ) : Prop where
  hT : t₀ + ε ≤ T
  hsm : ∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (uncurry u) z
  hjet : ∀ z ∈ U ×ˢ Ioc t₀ T, jetMap u z ∈ K_jet
  hpde : ∀ x ∈ U, ∀ t ∈ Ioc t₀ T, deriv (u x) t =
    F x t (u x t) (gradient (fun y ↦ u y t) x) (hessianMatrix (fun y ↦ u y t) x)
  hM : ∀ z ∈ U ×ˢ Ioc t₀ T, |u z.1 z.2| ≤ M₂ ∧ ‖gradient (fun y ↦ u y z.2) z.1‖ ≤ M₂ ∧
    ‖hessianMatrix (fun y ↦ u y z.2) z.1‖ ≤ M₂ ∧ |deriv (u z.1) z.2| ≤ M₂
  hC2 : MemParabolicHolderC2Beta β C₂ (closure V ×ˢ Icc (t₀ + ε / 2) T) u

private lemma exists_all_order_parHolder {U K V : Set (Rn n)} {Ω_jet K_jet : Set (JetSpace n)}
    {F : PDEFn n} {lam₀ Lam₀ M₂ β C₂ ε : ℝ}
    (hU : IsOpen U) (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hV_cpt : IsCompact (closure V)) (hVU : closure V ⊆ U)
    (hΩ : IsOpen Ω_jet) (hK_jet : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : JetSpace n ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_jet)
    (hlam₀ : 0 < lam₀) (hlam_le : lam₀ ≤ Lam₀)
    (hparab : ∀ q ∈ K_jet, IsUniformlyParabolicMatrix lam₀ Lam₀
      (matrixPartialDeriv (F q.1 q.2.1 q.2.2.1 q.2.2.2.1) q.2.2.2.2))
    (hM₂ : 0 ≤ M₂) (hβ0 : 0 < β) (hβ1 : β < 1) (hC₂ : 0 ≤ C₂) (hε : 0 < ε) :
    ∀ j : ℕ, ∃ (W : Set (Rn n)) (C : ℝ), IsOpen W ∧ K ⊆ W ∧ IsCompact (closure W) ∧
      closure W ⊆ U ∧ 0 ≤ C ∧ ∀ (t₀ T : ℝ) (u : Rn n → ℝ → ℝ),
        SolHyp U V K_jet F M₂ β C₂ ε t₀ T u →
        ∀ l : List (ParDir n), parWeight l ≤ j + 2 →
          HasParHolder β C (closure W ×ˢ
            Icc (t₀ + ε / 2 + min (ε / 2) 1 * (1 - 1 / (2 : ℝ) ^ j)) T)
            (parDeriv l (uncurry u)) := by
  let ρ : ℝ := min (ε / 2) 1
  have hρ0 : 0 < ρ := lt_min (half_pos hε) one_pos
  have hρ_le1 : ρ ≤ 1 := min_le_right _ _
  have hρ_le_half : ρ ≤ ε / 2 := min_le_left _ _
  intro j; induction j with
  | zero =>
    obtain ⟨C_base, hCb0, hbase⟩ := exists_base_hasParHolder hU hV_cpt hVU hM₂ hβ0 hβ1 hC₂ hε
    refine ⟨V, C_base, hV, hKV, hV_cpt, hVU, hCb0, fun t₀ T u hu l hl ↦ ?_⟩
    simpa [ρ] using hbase t₀ T u hu.hsm hu.hM hu.hC2 l hl
  | succ j ih =>
    obtain ⟨W_j, C_j, hWj_op, hKWj, hWj_cpt, hWjU, hCj0, hbd_j⟩ := ih
    obtain ⟨W', hW'_op, hKW', hW'_sub, hW'_cpt⟩ :=
      exists_open_between_and_isCompact_closure hK hWj_op hKWj
    let τ : ℝ := ρ / (2 : ℝ) ^ (j + 1)
    have hτ0 : 0 < τ := by positivity
    have hτ1 : τ ≤ 1 := (div_le_self hρ0.le (by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      linarith)).trans hρ_le1
    have hstep_one : ∀ l₀ : List (ParDir n), parWeight l₀ ≤ j + 1 →
        ∃ B ≥ 0, ∀ (t₀ T : ℝ) (u : Rn n → ℝ → ℝ), SolHyp U V K_jet F M₂ β C₂ ε t₀ T u →
          parWeight l₀ = j + 1 →
          HasParHolder β B (closure W' ×ˢ
            Icc (t₀ + ε / 2 + ρ * (1 - 1 / (2 : ℝ) ^ (j + 1))) T)
              (parDeriv (Sum.inr () :: l₀) (uncurry u)) ∧
          ∀ a b : Fin n, HasParHolder β B (closure W' ×ˢ
            Icc (t₀ + ε / 2 + ρ * (1 - 1 / (2 : ℝ) ^ (j + 1))) T)
              (parDeriv (Sum.inl a :: Sum.inl b :: l₀) (uncurry u)) := fun l₀ _ ↦ by
      by_cases heq : parWeight l₀ = j + 1
      · have hl₀_ne : l₀ ≠ [] := fun h ↦ by simp [h] at heq
        obtain ⟨B, hB0, hB⟩ := exists_schauder_step hU hWj_op hWj_cpt hWjU hW'_sub hΩ hK_jet hK_sub
          hF_sm hlam₀ hlam_le hparab hβ0 hβ1 hτ0 hτ1 (k := j + 2) (by omega) hCj0 l₀ hl₀_ne
          (by omega)
        refine ⟨B, hB0, fun t₀ T u hu _ ↦ ?_⟩
        let a_j : ℝ := t₀ + ε / 2 + ρ * (1 - 1 / (2 : ℝ) ^ j)
        have ha_eq : a_j + τ = t₀ + ε / 2 + ρ * (1 - 1 / (2 : ℝ) ^ (j + 1)) := by
          dsimp only [a_j, τ]; rw [pow_succ]; ring
        have ht₀a : t₀ < a_j := by
          have hsub : 0 ≤ 1 - 1 / (2 : ℝ) ^ j := sub_nonneg.mpr
            (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
          dsimp only [a_j]; nlinarith
        have haτT : a_j + τ < T := by
          rw [ha_eq]
          have hpos : 0 < ρ / (2 : ℝ) ^ (j + 1) := by positivity
          have hlt : ρ * (1 - 1 / (2 : ℝ) ^ (j + 1)) < ρ := by
            have hring : ρ * (1 - 1 / (2 : ℝ) ^ (j + 1)) = ρ - ρ / (2 : ℝ) ^ (j + 1) := by ring
            linarith
          linarith [hu.hT, hρ_le_half]
        simpa only [ha_eq] using hB t₀ T a_j u ht₀a haτT hu.hsm hu.hjet hu.hpde (hbd_j t₀ T u hu)
      · exact ⟨0, le_rfl, fun _ _ _ _ h ↦ absurd h heq⟩
    obtain ⟨B, hB0, hB_all⟩ := exists_uniform_bound_of_parWeight_le (n := n) (j + 1)
      (P := fun l₀ B ↦ ∀ (t₀ T : ℝ) (u : Rn n → ℝ → ℝ), SolHyp U V K_jet F M₂ β C₂ ε t₀ T u →
        parWeight l₀ = j + 1 →
        HasParHolder β B (closure W' ×ˢ
          Icc (t₀ + ε / 2 + ρ * (1 - 1 / (2 : ℝ) ^ (j + 1))) T)
            (parDeriv (Sum.inr () :: l₀) (uncurry u)) ∧
        ∀ a b : Fin n, HasParHolder β B (closure W' ×ˢ
          Icc (t₀ + ε / 2 + ρ * (1 - 1 / (2 : ℝ) ^ (j + 1))) T)
            (parDeriv (Sum.inl a :: Sum.inl b :: l₀) (uncurry u)))
      (fun l₀ {_ _} hle h t₀ T u hu heq ↦
        ⟨(h t₀ T u hu heq).1.mono_const hle, fun a b ↦ (h t₀ T u hu heq).2 a b |>.mono_const hle⟩)
      hstep_one
    refine ⟨W', max C_j B, hW'_op, hKW', hW'_cpt, hW'_sub.trans (subset_closure.trans hWjU),
      hCj0.trans (le_max_left _ _), fun t₀ T u hu l hl ↦ ?_⟩
    let S' := closure W' ×ˢ Icc (t₀ + ε / 2 + ρ * (1 - 1 / (2 : ℝ) ^ (j + 1))) T
    have hS'_sub_j : S' ⊆ closure W_j ×ˢ Icc (t₀ + ε / 2 + ρ * (1 - 1 / (2 : ℝ) ^ j)) T :=
      prod_mono (hW'_sub.trans subset_closure) fun t ht ↦ ⟨by
        have hstep_pos : 0 ≤ ρ / (2 : ℝ) ^ (j + 1) := by positivity
        have heq : t₀ + ε / 2 + ρ * (1 - 1 / (2 : ℝ) ^ (j + 1)) =
            t₀ + ε / 2 + ρ * (1 - 1 / (2 : ℝ) ^ j) + ρ / (2 : ℝ) ^ (j + 1) := by
          rw [pow_succ]; ring
        linarith [ht.1], ht.2⟩
    have hS'_U : S' ⊆ U ×ˢ Ioc t₀ T := hS'_sub_j.trans (prod_mono hWjU fun t ht ↦ ⟨by
      have hsub : 0 ≤ 1 - 1 / (2 : ℝ) ^ j := sub_nonneg.mpr
        (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
      nlinarith [ht.1], ht.2⟩)
    have hperm_holder : ∀ {l₁ l₂ : List (ParDir n)}, l₁.Perm l₂ →
        HasParHolder β (max C_j B) S' (parDeriv l₁ (uncurry u)) →
        HasParHolder β (max C_j B) S' (parDeriv l₂ (uncurry u)) := fun {l₁ l₂} hp h ↦
      hasParHolder_iff.mpr
        ⟨fun z hz ↦ by
           rw [← parDeriv_perm hp (hu.hsm z (hS'_U hz))]; exact (hasParHolder_iff.mp h).1 z hz,
         fun z₁ hz₁ z₂ hz₂ ↦ by
           rw [← parDeriv_perm hp (hu.hsm z₁ (hS'_U hz₁)),
             ← parDeriv_perm hp (hu.hsm z₂ (hS'_U hz₂))]
           exact (hasParHolder_iff.mp h).2 z₁ hz₁ z₂ hz₂⟩
    by_cases hle : parWeight l ≤ j + 2
    · exact ((hbd_j t₀ T u hu l hle).mono_set hS'_sub_j).mono_const (le_max_left C_j B)
    · have hwl : parWeight l = j + 3 := by omega
      by_cases htime : (Sum.inr () : ParDir n) ∈ l
      · let l₀ := l.erase (Sum.inr ())
        have hp : l.Perm (Sum.inr () :: l₀) := List.perm_cons_erase htime
        have hEq : parWeight (Sum.inr () :: l₀) = j + 3 := (parWeight_perm hp.symm).trans hwl
        have hwl₀ : parWeight l₀ = j + 1 := by
          simp only [parWeight_cons, dirWeight_inr] at hEq; omega
        exact hperm_holder hp.symm
          ((hB_all l₀ (by omega) t₀ T u hu hwl₀).1.mono_const (le_max_right C_j B))
      · match l with
        | [] => simp at hwl
        | [d] => have := (dirWeight_bounds d).2; simp at hwl; omega
        | d₁ :: d₂ :: l₀ =>
          have hmem : ∀ d ∈ d₁ :: d₂ :: l₀, d ≠ Sum.inr () := fun d hd heq ↦ htime (heq ▸ hd)
          rcases d₁ with a | ⟨⟩
          · rcases d₂ with b | ⟨⟩
            · have hwl₀ : parWeight l₀ = j + 1 := by
                simp only [parWeight_cons, dirWeight_inl] at hwl; omega
              exact ((hB_all l₀ (by omega) t₀ T u hu hwl₀).2 a b).mono_const (le_max_right C_j B)
            · exact absurd rfl (hmem (Sum.inr ()) (by simp))
          · exact absurd rfl (hmem (Sum.inr ()) (by simp))

/-- **Higher-order parabolic Schauder bootstrap from `C^{2,β}` bounds.** Let `K ⊆ V` and
`closure V ⊆ U` with `U, V ⊆ ℝ^n` open and `K, closure V` compact, let `F` be `C^∞` on an open
jet domain `Ω_jet` containing a compact set `K_jet` on which `matrixPartialDeriv F` is
`(lam₀, Lam₀)`-uniformly parabolic (`0 < lam₀`), and let `0 ≤ M₂`, `0 < β < 1`, `0 ≤ C₂`, `0 < ε`.
Then for every order `m : ℕ` there is `C_m ≥ 0` such that any `u` which is `C^∞` at every point of
`U × (t₀, T]` (`t₀ + ε ≤ T`), has 2-jets in `K_jet` and solves `∂_t u = F(x, t, u, ∇ u, D² u)`
with `C^{2;1}` bound `M₂` on `U × (t₀, T]`, and satisfies
`MemParabolicHolderC2Beta β C₂ (closure V ×ˢ Icc (t₀ + ε / 2) T) u` obeys
`‖iteratedFDeriv ℝ m (Function.uncurry u) z‖ ≤ C_m` for all `z ∈ K × [t₀ + ε, T]`. -/
theorem schauder_iteratedFDeriv_bound_of_holderC2Beta
    {n : ℕ} {U K V : Set (EuclideanSpace ℝ (Fin n))}
    {Ω_jet K_jet : Set (EuclideanSpace ℝ (Fin n) × ℝ × ℝ ×
      EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ)}
    {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ → ℝ}
    {lam₀ Lam₀ M₂ β C₂ ε : ℝ}
    (hU : IsOpen U) (hK : IsCompact K) (hV : IsOpen V)
    (hKV : K ⊆ V) (hV_cpt : IsCompact (closure V)) (hVU : closure V ⊆ U)
    (hΩ : IsOpen Ω_jet) (hK_jet : IsCompact K_jet) (hK_sub : K_jet ⊆ Ω_jet)
    (hF_sm : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × ℝ ×
      EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
      F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) Ω_jet)
    (hlam₀ : 0 < lam₀)
    (hparab : ∀ q ∈ K_jet, IsUniformlyParabolicMatrix lam₀ Lam₀
      (matrixPartialDeriv (F q.1 q.2.1 q.2.2.1 q.2.2.2.1) q.2.2.2.2))
    (hM₂ : 0 ≤ M₂) (hβ0 : 0 < β) (hβ1 : β < 1) (hC₂ : 0 ≤ C₂) (hε : 0 < ε) :
    ∀ m : ℕ, ∃ C_m ≥ 0,
      ∀ (t₀ T : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        t₀ + ε ≤ T →
        (∀ z ∈ U ×ˢ Ioc t₀ T, ContDiffAt ℝ ∞ (Function.uncurry u) z) →
        (∀ x ∈ U, ∀ t ∈ Ioc t₀ T,
          (x, t, u x t, gradient (fun y ↦ u y t) x,
            hessianMatrix (fun y ↦ u y t) x) ∈ K_jet) →
        (∀ x ∈ U, ∀ t ∈ Ioc t₀ T,
          deriv (u x) t = F x t (u x t) (gradient (fun y ↦ u y t) x)
            (hessianMatrix (fun y ↦ u y t) x)) →
        (∀ z ∈ U ×ˢ Ioc t₀ T,
          |u z.1 z.2| ≤ M₂ ∧
          ‖gradient (fun y ↦ u y z.2) z.1‖ ≤ M₂ ∧
          ‖hessianMatrix (fun y ↦ u y z.2) z.1‖ ≤ M₂ ∧
          |deriv (u z.1) z.2| ≤ M₂) →
        MemParabolicHolderC2Beta β C₂ (closure V ×ˢ Icc (t₀ + ε / 2) T) u →
        ∀ z ∈ K ×ˢ Icc (t₀ + ε) T, ‖iteratedFDeriv ℝ m (Function.uncurry u) z‖ ≤ C_m := by
  intro m
  by_cases hKjet_ne : K_jet.Nonempty
  · rcases hKjet_ne with ⟨q₀, hq₀⟩
    have hlam_le : lam₀ ≤ Lam₀ := (isUniformlyParabolicMatrix_iff.mp (hparab q₀ hq₀)).2.1
    obtain ⟨W, C, _, hKW, _, hWU, hC0, hbd⟩ := exists_all_order_parHolder hU hK hV hKV hV_cpt hVU
      hΩ hK_jet hK_sub hF_sm hlam₀ hlam_le hparab hM₂ hβ0 hβ1 hC₂ hε (2 * m)
    refine ⟨(n + 1 : ℝ) ^ m * C, by positivity,
      fun t₀ T u hT hu_sm hu_jet hu_pde hM_bd hC2 z hz ↦ ?_⟩
    have hz_U : z ∈ U ×ˢ Ioc t₀ T :=
      ⟨hWU (subset_closure (hKW hz.1)), by linarith [hz.2.1], hz.2.2⟩
    have hz_W : z ∈ closure W ×ˢ
        Icc (t₀ + ε / 2 + min (ε / 2) 1 * (1 - 1 / (2 : ℝ) ^ (2 * m))) T :=
      ⟨subset_closure (hKW hz.1),
        by have hpos : 0 ≤ 1 / (2 : ℝ) ^ (2 * m) := by positivity
           have hρ : min (ε / 2) 1 ≤ ε / 2 := min_le_left _ _
           have hρ0 : 0 ≤ min (ε / 2) 1 := le_min (half_pos hε).le zero_le_one
           nlinarith [hz.2.1], hz.2.2⟩
    refine norm_iteratedFDeriv_le_of_parDeriv_le (hu_sm z hz_U) hC0 fun l hl ↦ ?_
    exact (hasParHolder_iff.mp (hbd t₀ T u ⟨hT, hu_sm, fun w hw ↦ by
      rw [jetMap_def]; exact hu_jet w.1 hw.1 w.2 hw.2, hu_pde, hM_bd, hC2⟩ l (by omega))).1 z hz_W
  · refine ⟨0, le_rfl, fun t₀ T u hT _ hu_jet _ _ _ z hz ↦ ?_⟩
    exact absurd ⟨jetMap u z, by
      rw [jetMap_def]
      exact hu_jet z.1 (hVU (subset_closure (hKV hz.1))) z.2 ⟨by linarith [hz.2.1], hz.2.2⟩⟩
      hKjet_ne

end BootstrapMain

end TauCeti.PDE
end
