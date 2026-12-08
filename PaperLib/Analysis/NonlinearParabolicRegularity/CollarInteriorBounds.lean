module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HalfSpaceBootstrap
public import PaperLib.Analysis.NonlinearParabolicRegularity.CompatibilityExtension

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local Interior Regularity Estimates on Collar Neighborhoods

This module builds the shared collar helpers (initial-gradient agreement, interior-limit uniqueness,
negative-time compatibility bounds, and space-time shifts) together with per-point local parabolic
`C^{2,β}` and all-order `iteratedFDeriv` bounds around interior collar points `x₀ ∈ U_collar ∩ Q`.

## Main declarations

* `TauCeti.PDE.gradient_eq_init_on_collar`: initial spatial gradient agreement on
  `U_collar ∩ closure Q`.
* `TauCeti.PDE.shiftST`: space-time translation helper for parabolic regularity estimates.
* `TauCeti.PDE.exists_interior_point_c2beta_bound`,
  `TauCeti.PDE.exists_interior_point_iteratedFDeriv_bound`: uniform horizon-independent local
  bounds around every interior point `x₀ ∈ U_collar ∩ Q`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology
open scoped ContDiff

variable {n : ℕ}

/-! ### Collar initial-gradient, interior-limit, and negative-time polynomial helpers -/

section CollarBasicHelpers

/-- At `t = 0`, any smooth collar solution `u` with `u x 0 = u₀ x` on `U_collar ∩ closure Q` has
`gradient (fun y ↦ u y 0) x = gradient u₀ x` on all of `U_collar ∩ closure Q`. -/
theorem gradient_eq_init_on_collar {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    (hQ_open : IsOpen Q) (hU : IsOpen U_collar)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ u₀ x)
    {T : ℝ} (hT : 0 < T) {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cd : ∀ z ∈ (U_collar ∩ closure Q) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z)
    (hu_init : ∀ x ∈ U_collar ∩ closure Q, u x 0 = u₀ x) :
    ∀ x ∈ U_collar ∩ closure Q, gradient (fun y ↦ u y 0) x = gradient u₀ x := by
  have hint : ∀ x ∈ U_collar ∩ Q, gradient (fun y ↦ u y 0) x = gradient u₀ x := by
    intro x hx
    have hev : (fun y ↦ u y 0) =ᶠ[𝓝 x] u₀ := by
      filter_upwards [(hU.inter hQ_open).mem_nhds hx] with y hy
      exact hu_init y ⟨hy.1, subset_closure hy.2⟩
    simp only [gradient, hev.fderiv_eq]
  intro x hx
  have hu0_cd : ContDiffAt ℝ ∞ (fun y ↦ u y 0) x :=
    (hu_cd (x, 0) ⟨hx, ⟨le_rfl, hT.le⟩⟩).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hcont_u : ContinuousAt (gradient (fun y ↦ u y 0)) x :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.contDiffAt.comp x
      (hu0_cd.fderiv_right (m := ∞) (by simp))).continuousAt
  have hcont_u0 : ContinuousAt (gradient u₀) x :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.contDiffAt.comp x
      ((hu₀_sm x hx.1).fderiv_right (m := ∞) (by simp))).continuousAt
  have hx_cl : x ∈ closure (U_collar ∩ Q) := by
    rw [_root_.mem_closure_iff]
    intro O hO hxO
    obtain ⟨y, hyO, hyQ⟩ := _root_.mem_closure_iff.mp hx.2 (O ∩ U_collar) (hO.inter hU) ⟨hxO, hx.1⟩
    exact ⟨y, hyO.1, hyO.2, hyQ⟩
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hx_cl
  exact tendsto_nhds_unique (hcont_u.tendsto.comp hseq_tend)
    ((hcont_u0.tendsto.comp hseq_tend).congr fun k ↦ (hint (seq k) (hseq_mem k)).symm)

lemma eq_of_eq_on_open_half_Ioo (hn : 0 < n) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {r r_out T : ℝ} (hlt : r < r_out) (hT : 0 < T)
    {f g : EuclideanSpace ℝ (Fin n) × ℝ → Y}
    (hf : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
      {y | 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc 0 T, ContinuousAt f z)
    (hg : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
      {y | 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc 0 T, ContinuousAt g z)
    (heq : ∀ z ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) r_out ∩
      {y | 0 < y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Ioo 0 T, f z = g z) :
    ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
      {y | 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc 0 T, f z = g z := by
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let δ : ℝ := (r_out - r) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  intro z hz
  let sgn : ℝ := if z.2 ≤ T / 2 then 1 else -1
  let seq : ℕ → EuclideanSpace ℝ (Fin n) × ℝ := fun k ↦
    (z.1 + (δ / ((k : ℝ) + 2)) • EuclideanSpace.single i_last (1 : ℝ),
      z.2 + sgn * (T / 4) / ((k : ℝ) + 2))
  have hmem : ∀ k : ℕ, seq k ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) r_out ∩
      {y | 0 < y i_last}) ×ˢ Ioo 0 T := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk_ge : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hδk_pos : 0 < δ / ((k : ℝ) + 2) := div_pos hδ hk_pos
    have hδk_le : δ / ((k : ℝ) + 2) ≤ δ / 2 :=
      div_le_div_of_nonneg_left hδ.le (by norm_num) hk_ge
    have hTk_pos : 0 < (T / 4) / ((k : ℝ) + 2) := by positivity
    have hTk_le : (T / 4) / ((k : ℝ) + 2) ≤ (T / 4) / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hk_ge
    refine ⟨⟨mem_ball_zero_iff.mpr ?_, ?_⟩, ?_⟩
    · have hz1 : ‖z.1‖ ≤ r := mem_closedBall_zero_iff.mp hz.1.1
      calc ‖(seq k).1‖ ≤ ‖z.1‖ + ‖(δ / ((k : ℝ) + 2)) • EuclideanSpace.single i_last (1 : ℝ)‖ :=
            norm_add_le _ _
        _ = ‖z.1‖ + δ / ((k : ℝ) + 2) := by
            rw [norm_smul, Real.norm_of_nonneg hδk_pos.le, PiLp.norm_single, norm_one, mul_one]
        _ < r_out := by dsimp only [δ] at hδk_le ⊢; linarith
    · change 0 < (z.1 + (δ / ((k : ℝ) + 2)) • EuclideanSpace.single i_last (1 : ℝ)) i_last
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte,
        mul_one]
      have hz_nn : 0 ≤ z.1 i_last := hz.1.2
      linarith
    · by_cases ht : z.2 ≤ T / 2
      · have hsgn : sgn = 1 := by simp only [sgn, ht, ↓reduceIte]
        change z.2 + sgn * (T / 4) / ((k : ℝ) + 2) ∈ Ioo 0 T
        rw [hsgn, one_mul]
        exact ⟨by linarith [hz.2.1], by linarith⟩
      · push Not at ht
        have hsgn : sgn = -1 := by simp only [sgn, not_le.mpr ht, ↓reduceIte]
        change z.2 + sgn * (T / 4) / ((k : ℝ) + 2) ∈ Ioo 0 T
        rw [hsgn, neg_one_mul, neg_div]
        exact ⟨by linarith, by linarith [hz.2.2]⟩
  have hseq : Tendsto seq atTop (𝓝 z) := by
    have h0 : Tendsto (fun k : ℕ ↦ δ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := δ)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun k : ℕ ↦ sgn * (T / 4) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := sgn * (T / 4))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hx : Tendsto (fun k ↦ (seq k).1) atTop (𝓝 z.1) := by
      simpa [seq] using tendsto_const_nhds.add
        (h0.smul (tendsto_const_nhds (x := EuclideanSpace.single i_last (1 : ℝ))))
    have ht : Tendsto (fun k ↦ (seq k).2) atTop (𝓝 z.2) := by
      simpa [seq] using tendsto_const_nhds.add h1
    exact hx.prodMk_nhds ht
  exact tendsto_nhds_unique ((hf z hz).tendsto.comp hseq)
    (((hg z hz).tendsto.comp hseq).congr fun k ↦ (heq (seq k) (hmem k)).symm)

private lemma eq_of_eq_on_Ioo {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {S : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {f g : EuclideanSpace ℝ (Fin n) × ℝ → Y}
    (hf : ∀ z ∈ S ×ˢ Icc 0 T, ContinuousAt f z)
    (hg : ∀ z ∈ S ×ˢ Icc 0 T, ContinuousAt g z)
    (heq : ∀ z ∈ S ×ˢ Ioo 0 T, f z = g z) :
    ∀ z ∈ S ×ˢ Icc 0 T, f z = g z := by
  intro z hz
  let sgn : ℝ := if z.2 ≤ T / 2 then 1 else -1
  let seq : ℕ → EuclideanSpace ℝ (Fin n) × ℝ :=
    fun k ↦ (z.1, z.2 + sgn * (T / 4) / ((k : ℝ) + 2))
  have hmem : ∀ k : ℕ, seq k ∈ S ×ˢ Ioo 0 T := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hk_ge : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hTk_pos : 0 < (T / 4) / ((k : ℝ) + 2) := by positivity
    have hTk_le : (T / 4) / ((k : ℝ) + 2) ≤ (T / 4) / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hk_ge
    refine ⟨hz.1, ?_⟩
    by_cases ht : z.2 ≤ T / 2
    · have hsgn : sgn = 1 := by simp only [sgn, ht, ↓reduceIte]
      change z.2 + sgn * (T / 4) / ((k : ℝ) + 2) ∈ Ioo 0 T
      rw [hsgn, one_mul]
      exact ⟨by linarith [hz.2.1], by linarith⟩
    · push Not at ht
      have hsgn : sgn = -1 := by simp only [sgn, not_le.mpr ht, ↓reduceIte]
      change z.2 + sgn * (T / 4) / ((k : ℝ) + 2) ∈ Ioo 0 T
      rw [hsgn, neg_one_mul, neg_div]
      exact ⟨by linarith, by linarith [hz.2.2]⟩
  have hseq : Tendsto seq atTop (𝓝 z) := by
    have h1 : Tendsto (fun k : ℕ ↦ sgn * (T / 4) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := sgn * (T / 4))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht : Tendsto (fun k ↦ (seq k).2) atTop (𝓝 z.2) := by
      simpa [seq] using tendsto_const_nhds.add h1
    exact (tendsto_const_nhds (x := z.1)).prodMk_nhds ht
  exact tendsto_nhds_unique ((hf z hz).tendsto.comp hseq)
    (((hg z hz).tendsto.comp hseq).congr fun k ↦ (heq (seq k) (hmem k)).symm)

private lemma continuousAt_grad_of_contDiffAt2 {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hf : ContDiffAt ℝ 2 (uncurry f) z) :
    ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ f y w.2) w.1) z := by
  have hev : (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient (fun y ↦ f y w.2) w.1) =ᶠ[𝓝 z]
      fun w ↦ ∑ i : Fin n, parDeriv1 (some i) f w.1 w.2 • EuclideanSpace.single i (1 : ℝ) := by
    refine (hf.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun w hw ↦ ?_
    ext j
    change (gradient (fun y ↦ f y w.2) w.1).ofLp j = (EuclideanSpace.proj (𝕜 := ℝ) j)
      (∑ i : Fin n, parDeriv1 (some i) f w.1 w.2 • EuclideanSpace.single i (1 : ℝ))
    rw [map_sum, Finset.sum_eq_single j]
    · have h1 : gradient (fun y ↦ f y w.2) w.1 j =
          fderiv ℝ (fun y ↦ f y w.2) w.1 (EuclideanSpace.single j 1) := by
        have hi : inner ℝ (gradient (fun y ↦ f y w.2) w.1) (EuclideanSpace.single j 1) =
            fderiv ℝ (fun y ↦ f y w.2) w.1 (EuclideanSpace.single j 1) := by
          rw [gradient, InnerProductSpace.toDual_symm_apply]
        rw [← hi, EuclideanSpace.inner_single_right]; simp
      simp [h1, parDeriv1_some_eq_fderiv (hw.differentiableAt (by decide))]
    · intro i _ hij; simp [hij.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hcd : ContDiffAt ℝ 1
      (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        ∑ i : Fin n, parDeriv1 (some i) f w.1 w.2 • EuclideanSpace.single i (1 : ℝ)) z :=
    ContDiffAt.sum fun i _ ↦
      (contDiffAt_parDeriv1 (hf.of_le (by decide : ((1 : WithTop ℕ∞) + 1) ≤ 2)) (some i)).smul
        contDiffAt_const
  exact hcd.continuousAt.congr hev.symm

lemma continuousAt_deriv_of_contDiffAt2 {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hf : ContDiffAt ℝ 2 (uncurry f) z) :
    ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (f w.1) w.2) z := by
  have hev : (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ deriv (f w.1) w.2) =ᶠ[𝓝 z]
      uncurry (parDeriv1 none f) :=
    (hf.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun w hw ↦
      (parDeriv1_none_eq_deriv (hw.differentiableAt (by decide))).symm
  exact (contDiffAt_parDeriv1
    (hf.of_le (by decide : ((1 : WithTop ℕ∞) + 1) ≤ 2)) none).continuousAt.congr hev.symm

lemma continuousAt_hess_of_contDiffAt2 {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × ℝ} (hf : ContDiffAt ℝ 2 (uncurry f) z) (i j : Fin n) :
    ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ hessianMatrix (fun y ↦ f y w.2) w.1 i j)
      z := by
  have hev : (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        hessianMatrix (fun y ↦ f y w.2) w.1 i j) =ᶠ[𝓝 z]
      uncurry (qbPDeriv [some i, some j] f) :=
    (hf.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono fun w hw ↦
      (parDeriv_some_some_eq_hessian hw i j).symm
  exact (contDiffAt_parDeriv_nat (k := 0) [some i, some j] hf).continuousAt.congr hev.symm

lemma derivs_eq_of_eq_on_open_half_Ioo (hn : 0 < n) {K : ℕ} (hK : 2 ≤ K)
    {r r_out T : ℝ} (hlt : r < r_out) (hT : 0 < T)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf₁ : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
      {y | 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc 0 T, ContDiffAt ℝ K (uncurry f₁) z)
    (hf₂ : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
      {y | 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc 0 T, ContDiffAt ℝ K (uncurry f₂) z)
    (heq : ∀ z ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) r_out ∩
      {y | 0 < y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Ioo 0 T, f₁ z.1 z.2 = f₂ z.1 z.2) :
    ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
      {y | 0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) ×ˢ Icc 0 T,
      f₁ z.1 z.2 = f₂ z.1 z.2 ∧
      gradient (fun y ↦ f₁ y z.2) z.1 = gradient (fun y ↦ f₂ y z.2) z.1 ∧
      deriv (f₁ z.1) z.2 = deriv (f₂ z.1) z.2 ∧
      (∀ i j : Fin n, hessianMatrix (fun y ↦ f₁ y z.2) z.1 i j =
        hessianMatrix (fun y ↦ f₂ y z.2) z.1 i j) ∧
      (∀ m ≤ K, iteratedFDeriv ℝ m (uncurry f₁) z = iteratedFDeriv ℝ m (uncurry f₂) z) := by
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let O := (ball (0 : EuclideanSpace ℝ (Fin n)) r_out ∩ {y | 0 < y i_last}) ×ˢ Ioo 0 T
  have hO_open : IsOpen O :=
    (isOpen_ball.inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i_last).continuous))
      |>.prod isOpen_Ioo
  have h2K : (2 : WithTop ℕ∞) ≤ (K : WithTop ℕ∞) := by exact_mod_cast hK
  have hev_open : ∀ z ∈ O, uncurry f₁ =ᶠ[𝓝 z] uncurry f₂ := fun z hz ↦
    Filter.eventually_of_mem (hO_open.mem_nhds hz) fun w hw ↦ heq w hw
  have hval := eq_of_eq_on_open_half_Ioo hn hlt hT
    (fun z hz ↦ (hf₁ z hz).continuousAt) (fun z hz ↦ (hf₂ z hz).continuousAt) heq
  have hgrad := eq_of_eq_on_open_half_Ioo hn hlt hT
    (fun z hz ↦ continuousAt_grad_of_contDiffAt2 ((hf₁ z hz).of_le h2K))
    (fun z hz ↦ continuousAt_grad_of_contDiffAt2 ((hf₂ z hz).of_le h2K))
    fun z hz ↦ by
      have hev_x : (fun y ↦ f₁ y z.2) =ᶠ[𝓝 z.1] fun y ↦ f₂ y z.2 :=
        (hev_open z hz).comp_tendsto (continuousAt_id.prodMk continuousAt_const)
      simp only [gradient, hev_x.fderiv_eq]
  have hdt := eq_of_eq_on_open_half_Ioo hn hlt hT
    (fun z hz ↦ continuousAt_deriv_of_contDiffAt2 ((hf₁ z hz).of_le h2K))
    (fun z hz ↦ continuousAt_deriv_of_contDiffAt2 ((hf₂ z hz).of_le h2K))
    fun z hz ↦ by
      have hev_t : f₁ z.1 =ᶠ[𝓝 z.2] f₂ z.1 :=
        (hev_open z hz).comp_tendsto
          (ContinuousAt.prodMk (x := z.2) continuousAt_const continuousAt_id)
      exact hev_t.deriv_eq
  have hhess : ∀ i j : Fin n, ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
      {y | 0 ≤ y i_last}) ×ˢ Icc 0 T,
      hessianMatrix (fun y ↦ f₁ y z.2) z.1 i j = hessianMatrix (fun y ↦ f₂ y z.2) z.1 i j :=
    fun i j ↦ eq_of_eq_on_open_half_Ioo hn hlt hT
      (fun z hz ↦ continuousAt_hess_of_contDiffAt2 ((hf₁ z hz).of_le h2K) i j)
      (fun z hz ↦ continuousAt_hess_of_contDiffAt2 ((hf₂ z hz).of_le h2K) i j)
      fun z hz ↦ by
        have hev_x : (fun y ↦ f₁ y z.2) =ᶠ[𝓝 z.1] fun y ↦ f₂ y z.2 :=
          (hev_open z hz).comp_tendsto (continuousAt_id.prodMk continuousAt_const)
        simp only [hessianMatrix_apply, hev_x.fderiv.fderiv_eq]
  have hiter : ∀ m ≤ K, ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
      {y | 0 ≤ y i_last}) ×ˢ Icc 0 T,
      iteratedFDeriv ℝ m (uncurry f₁) z = iteratedFDeriv ℝ m (uncurry f₂) z := fun m hm ↦
    eq_of_eq_on_open_half_Ioo hn hlt hT
      (fun z hz ↦ ((hf₁ z hz).iteratedFDeriv_right (m := 0) (i := m)
        (by exact_mod_cast (by omega : 0 + m ≤ K))).continuousAt)
      (fun z hz ↦ ((hf₂ z hz).iteratedFDeriv_right (m := 0) (i := m)
        (by exact_mod_cast (by omega : 0 + m ≤ K))).continuousAt)
      fun z hz ↦ ((hev_open z hz).iteratedFDeriv ℝ m).eq_of_nhds
  exact fun z hz ↦ ⟨hval z hz, hgrad z hz, hdt z hz, fun i j ↦ hhess i j z hz,
    fun m hm ↦ hiter m hm z hz⟩

private lemma derivs_eq_of_eq_on_open_ball_Ioo {K : ℕ} (hK : 2 ≤ K)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r r_out T : ℝ} (hlt : r < r_out) (hT : 0 < T)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf₁ : ∀ z ∈ closedBall x₀ r ×ˢ Icc 0 T, ContDiffAt ℝ K (uncurry f₁) z)
    (hf₂ : ∀ z ∈ closedBall x₀ r ×ˢ Icc 0 T, ContDiffAt ℝ K (uncurry f₂) z)
    (heq : ∀ z ∈ ball x₀ r_out ×ˢ Ioo 0 T, f₁ z.1 z.2 = f₂ z.1 z.2) :
    ∀ z ∈ closedBall x₀ r ×ˢ Icc 0 T,
      f₁ z.1 z.2 = f₂ z.1 z.2 ∧
      gradient (fun y ↦ f₁ y z.2) z.1 = gradient (fun y ↦ f₂ y z.2) z.1 ∧
      deriv (f₁ z.1) z.2 = deriv (f₂ z.1) z.2 ∧
      (∀ i j : Fin n, hessianMatrix (fun y ↦ f₁ y z.2) z.1 i j =
        hessianMatrix (fun y ↦ f₂ y z.2) z.1 i j) ∧
      (∀ m ≤ K, iteratedFDeriv ℝ m (uncurry f₁) z = iteratedFDeriv ℝ m (uncurry f₂) z) := by
  let O := ball x₀ r_out ×ˢ Ioo 0 T
  have hO_open : IsOpen O := isOpen_ball.prod isOpen_Ioo
  have hsub : closedBall x₀ r ×ˢ Ioo 0 T ⊆ O := fun z hz ↦
    ⟨closedBall_subset_ball hlt hz.1, hz.2⟩
  have h2K : (2 : WithTop ℕ∞) ≤ (K : WithTop ℕ∞) := by exact_mod_cast hK
  have hev_open : ∀ z ∈ closedBall x₀ r ×ˢ Ioo 0 T, uncurry f₁ =ᶠ[𝓝 z] uncurry f₂ := fun z hz ↦
    Filter.eventually_of_mem (hO_open.mem_nhds (hsub hz)) fun w hw ↦ heq w hw
  have hval := eq_of_eq_on_Ioo hT
    (fun z hz ↦ (hf₁ z hz).continuousAt) (fun z hz ↦ (hf₂ z hz).continuousAt)
    fun z hz ↦ heq z (hsub hz)
  have hgrad := eq_of_eq_on_Ioo hT
    (fun z hz ↦ continuousAt_grad_of_contDiffAt2 ((hf₁ z hz).of_le h2K))
    (fun z hz ↦ continuousAt_grad_of_contDiffAt2 ((hf₂ z hz).of_le h2K))
    fun z hz ↦ by
      have hev_x : (fun y ↦ f₁ y z.2) =ᶠ[𝓝 z.1] fun y ↦ f₂ y z.2 :=
        (hev_open z hz).comp_tendsto (continuousAt_id.prodMk continuousAt_const)
      simp only [gradient, hev_x.fderiv_eq]
  have hdt := eq_of_eq_on_Ioo hT
    (fun z hz ↦ continuousAt_deriv_of_contDiffAt2 ((hf₁ z hz).of_le h2K))
    (fun z hz ↦ continuousAt_deriv_of_contDiffAt2 ((hf₂ z hz).of_le h2K))
    fun z hz ↦ by
      have hev_t : f₁ z.1 =ᶠ[𝓝 z.2] f₂ z.1 :=
        (hev_open z hz).comp_tendsto
          (ContinuousAt.prodMk (x := z.2) continuousAt_const continuousAt_id)
      exact hev_t.deriv_eq
  have hhess : ∀ i j : Fin n, ∀ z ∈ closedBall x₀ r ×ˢ Icc 0 T,
      hessianMatrix (fun y ↦ f₁ y z.2) z.1 i j = hessianMatrix (fun y ↦ f₂ y z.2) z.1 i j :=
    fun i j ↦ eq_of_eq_on_Ioo hT
      (fun z hz ↦ continuousAt_hess_of_contDiffAt2 ((hf₁ z hz).of_le h2K) i j)
      (fun z hz ↦ continuousAt_hess_of_contDiffAt2 ((hf₂ z hz).of_le h2K) i j)
      fun z hz ↦ by
        have hev_x : (fun y ↦ f₁ y z.2) =ᶠ[𝓝 z.1] fun y ↦ f₂ y z.2 :=
          (hev_open z hz).comp_tendsto (continuousAt_id.prodMk continuousAt_const)
        simp only [hessianMatrix_apply, hev_x.fderiv.fderiv_eq]
  have hiter : ∀ m ≤ K, ∀ z ∈ closedBall x₀ r ×ˢ Icc 0 T,
      iteratedFDeriv ℝ m (uncurry f₁) z = iteratedFDeriv ℝ m (uncurry f₂) z := fun m hm ↦
    eq_of_eq_on_Ioo hT
      (fun z hz ↦ ((hf₁ z hz).iteratedFDeriv_right (m := 0) (i := m)
        (by exact_mod_cast (by omega : 0 + m ≤ K))).continuousAt)
      (fun z hz ↦ ((hf₂ z hz).iteratedFDeriv_right (m := 0) (i := m)
        (by exact_mod_cast (by omega : 0 + m ≤ K))).continuousAt)
      fun z hz ↦ ((hev_open z hz).iteratedFDeriv ℝ m).eq_of_nhds
  exact fun z hz ↦ ⟨hval z hz, hgrad z hz, hdt z hz, fun i j ↦ hhess i j z hz,
    fun m hm ↦ hiter m hm z hz⟩

/-- Horizon-independent `qbPDeriv` bound on `K_y × [-δ, ∞)` for any `C^N` forcing vanishing for
`t ≥ 0`. -/
lemma exists_forcing_parDeriv_bound_of_zero_nonneg
    {K_y O_y : Set (EuclideanSpace ℝ (Fin n))} (hKy_comp : IsCompact K_y) (hOy_open : IsOpen O_y)
    (hsub : K_y ⊆ O_y) (N : ℕ) {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hF_cd : ContDiffOn ℝ N (uncurry F) (O_y ×ˢ Set.univ))
    (hF_zero : ∀ y ∈ O_y, ∀ t : ℝ, 0 ≤ t → F y t = 0) (δ : ℝ) :
    ∃ M_F ≥ 0, ∀ L : List (Option (Fin n)), L.length ≤ N →
      ∀ y ∈ K_y, ∀ t : ℝ, -δ ≤ t → |qbPDeriv L F y t| ≤ M_F := by
  have hopen : IsOpen (O_y ×ˢ (Set.univ : Set ℝ)) := hOy_open.prod isOpen_univ
  have hcd_at : ∀ z ∈ O_y ×ˢ (Set.univ : Set ℝ), ContDiffAt ℝ N (uncurry F) z := fun z hz ↦
    hF_cd.contDiffAt (hopen.mem_nhds hz)
  have hzero_nonneg : ∀ L : List (Option (Fin n)), L.length ≤ N →
      ∀ y ∈ O_y, ∀ t : ℝ, 0 ≤ t → qbPDeriv L F y t = 0 := by
    intro L hL y hy t ht
    have hzero_pos : ∀ s : ℝ, 0 < s → qbPDeriv L F y s = 0 := by
      intro s hs
      have hev : uncurry F =ᶠ[𝓝 (y, s)] uncurry (fun _ _ ↦ (0 : ℝ)) := by
        filter_upwards [(hOy_open.prod isOpen_Ioi).mem_nhds ⟨hy, hs⟩] with w hw
        exact hF_zero w.1 hw.1 w.2 hw.2.le
      change uncurry (qbPDeriv L F) (y, s) = 0
      rw [(parDeriv_congr_eventually hev L).self_of_nhds]
      have hzero : ∀ (M : List (Option (Fin n))) (y' : EuclideanSpace ℝ (Fin n)) (s' : ℝ),
          qbPDeriv M (fun _ _ ↦ (0 : ℝ)) y' s' = 0 := by
        intro M; induction M with
        | nil => intro _ _; simp [qbPDeriv_nil]
        | cons d M ih =>
          intro y' s'
          rw [parDeriv_cons, parDeriv1_def]
          have h0 : uncurry (qbPDeriv M (fun _ _ ↦ (0 : ℝ))) = fun _ ↦ (0 : ℝ) := by
            ext q; exact ih q.1 q.2
          simp [h0]
      exact hzero L y s
    rcases lt_or_eq_of_le ht with hpos | rfl
    · exact hzero_pos t hpos
    · have hcont : ContinuousAt (uncurry (qbPDeriv L F)) (y, 0) :=
        (contDiffAt_parDeriv_nat (k := 0) L
          ((hcd_at (y, 0) ⟨hy, mem_univ _⟩).of_le
            (by exact_mod_cast (by omega : 0 + L.length ≤ N)))).continuousAt
      let seq : ℕ → EuclideanSpace ℝ (Fin n) × ℝ := fun k ↦ (y, 1 / ((k : ℝ) + 1))
      have htend : Tendsto seq atTop (𝓝 (y, (0 : ℝ))) :=
        tendsto_const_nhds.prodMk_nhds ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      exact tendsto_nhds_unique (hcont.tendsto.comp htend)
        ((tendsto_const_nhds (x := (0 : ℝ))).congr fun k ↦
          (hzero_pos (1 / ((k : ℝ) + 1)) (by positivity)).symm)
  have hper : ∀ (k : ℕ), k ≤ N → ∀ (σ : Fin k → Option (Fin n)),
      ∃ B ≥ 0, ∀ z ∈ K_y ×ˢ Icc (-δ) 0, |qbPDeriv (List.ofFn σ) F z.1 z.2| ≤ B := by
    intro k hk σ
    have hcont : ContinuousOn (uncurry (qbPDeriv (List.ofFn σ) F)) (K_y ×ˢ Icc (-δ) 0) :=
      fun z hz ↦ (contDiffAt_parDeriv_nat (k := 0) (List.ofFn σ)
        ((hcd_at z ⟨hsub hz.1, mem_univ _⟩).of_le
          (by exact_mod_cast (by rw [List.length_ofFn]; omega)))).continuousAt.continuousWithinAt
    obtain ⟨B, hB⟩ := (hKy_comp.prod isCompact_Icc).exists_bound_of_continuousOn hcont
    exact ⟨max 0 B, le_max_left _ _, fun z hz ↦ by
      have h1 := hB z hz; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_right _ _)⟩
  have hper_all : ∀ (k : ℕ) (σ : Fin k → Option (Fin n)),
      ∃ B ≥ 0, k ≤ N → ∀ z ∈ K_y ×ˢ Icc (-δ) 0, |qbPDeriv (List.ofFn σ) F z.1 z.2| ≤ B :=
    fun k σ ↦ by
      by_cases hk : k ≤ N
      · obtain ⟨B, hB_nn, hB⟩ := hper k hk σ
        exact ⟨B, hB_nn, fun _ ↦ hB⟩
      · exact ⟨0, le_rfl, fun h ↦ absurd h hk⟩
  choose B hB_nn hB using hper_all
  let M_F : ℝ := ∑ k ∈ Finset.range (N + 1), ∑ σ : Fin k → Option (Fin n), B k σ
  have hMF_nn : 0 ≤ M_F := Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun σ _ ↦ hB_nn k σ
  refine ⟨M_F, hMF_nn, fun L hL y hy t ht ↦ ?_⟩
  by_cases ht0 : 0 ≤ t
  · rw [hzero_nonneg L hL y (hsub hy) t ht0, abs_zero]; exact hMF_nn
  · push Not at ht0
    let σ : Fin L.length → Option (Fin n) := fun i ↦ L[i]
    have hL_eq : L = List.ofFn σ := List.ofFn_getElem.symm
    rw [hL_eq]
    have h1 := hB L.length σ hL (y, t) ⟨hy, ⟨ht, ht0.le⟩⟩
    have h2 : B L.length σ ≤ ∑ τ : Fin L.length → Option (Fin n), B L.length τ :=
      Finset.single_le_sum (fun τ _ ↦ hB_nn L.length τ) (Finset.mem_univ σ)
    have h3 : (∑ τ : Fin L.length → Option (Fin n), B L.length τ) ≤ M_F :=
      Finset.single_le_sum (f := fun k ↦ ∑ τ : Fin k → Option (Fin n), B k τ)
        (fun k _ ↦ Finset.sum_nonneg fun τ _ ↦ hB_nn k τ)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hL))
    exact h1.trans (h2.trans h3)

/-- Negative-time uniform parabolicity `(lam₀ / 2, 2 * Lam₀)` and `C^{1;1}` bound `M_P` for the
compatibility polynomial `compatPoly a b_ql u₀ K` on `K_x × [-δ_K, 0]`. -/
lemma exists_neg_time_compatPoly_bounds
    {U_collar K_x : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U_collar) (hKx_comp : IsCompact K_x) (hKx_sub : K_x ⊆ U_collar)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {lam₀ Lam₀ : ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (ha_symm : ∀ x z p, (a x z p).IsSymm)
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2))
    (hu₀_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ u₀ x)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀)
    (hpar₀ : ∀ x ∈ K_x, IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u₀ x) (gradient u₀ x)))
    (K : ℕ) :
    ∃ δ_K > 0, ∃ M_P ≥ 0, ∀ x ∈ K_x, ∀ t ∈ Icc (-δ_K) 0,
      IsUniformlyParabolicMatrix (lam₀ / 2) (2 * Lam₀)
        (a x (compatPoly a b_ql u₀ K x t) (gradient (fun y ↦ compatPoly a b_ql u₀ K y t) x)) ∧
      |compatPoly a b_ql u₀ K x t| + ‖gradient (fun y ↦ compatPoly a b_ql u₀ K y t) x‖ +
        |deriv (compatPoly a b_ql u₀ K x) t| ≤ M_P := by
  let P := compatPoly a b_ql u₀ K
  have hP_cd : ∀ z ∈ U_collar ×ˢ (Set.univ : Set ℝ), ContDiffAt ℝ ∞ (uncurry P) z := fun z hz ↦
    contDiffAt_compatPoly ha_sm hb_sm (hu₀_sm z.1 hz.1) K z.2
  have hP0_eq : ∀ x, P x 0 = u₀ x := compatPoly_at_zero a b_ql u₀ K
  have hgradP0 : ∀ x, gradient (fun y ↦ P y 0) x = gradient u₀ x := fun x ↦ by
    have : (fun y ↦ P y 0) = u₀ := funext hP0_eq
    rw [this]
  let diffMat : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun z ↦
    ∑ i : Fin n, ∑ j : Fin n,
      |a z.1 (P z.1 z.2) (gradient (fun y ↦ P y z.2) z.1) i j -
        a z.1 (u₀ z.1) (gradient u₀ z.1) i j|
  have hdiff_cont : ContinuousOn diffMat (U_collar ×ˢ Set.univ) := by
    intro z hz
    have hPz := hP_cd z hz
    have hu0z := hu₀_sm z.1 hz.1
    have hgrad_u0 : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦ gradient u₀ w.1) z :=
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.contDiff.contDiffAt.comp z.1
        (hu0z.fderiv_right (m := ∞) (by simp))).continuousAt).comp continuousAt_fst
    have harg_u0 : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (w.1, u₀ w.1, gradient u₀ w.1)) z :=
      continuousAt_fst.prodMk ((hu0z.continuousAt.comp continuousAt_fst).prodMk hgrad_u0)
    have harg_P : ContinuousAt (fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (w.1, P w.1 w.2, gradient (fun y ↦ P y w.2) w.1)) z :=
      continuousAt_fst.prodMk (hPz.continuousAt.prodMk
        (continuousAt_grad_of_contDiffAt2 (hPz.of_le (by simp))))
    refine ContinuousAt.continuousWithinAt ?_
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
    exact (((ha_sm i j).continuous.continuousAt.comp harg_P).sub
      ((ha_sm i j).continuous.continuousAt.comp harg_u0)).abs
  let W : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    (U_collar ×ˢ Set.univ) ∩ {z | diffMat z < lam₀ / 2}
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hU_mem : U_collar ×ˢ (Set.univ : Set ℝ) ∈ 𝓝 z :=
      (hU.prod isOpen_univ).mem_nhds hz.1
    have hc : ContinuousAt diffMat z := hdiff_cont.continuousAt hU_mem
    exact Filter.inter_mem hU_mem (hc.eventually (Iio_mem_nhds hz.2))
  have hW_sub : K_x ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨x, t⟩ ⟨hx, rfl⟩
    refine ⟨⟨hKx_sub hx, mem_univ _⟩, ?_⟩
    have h0 : diffMat (x, 0) = 0 := by
      dsimp only [diffMat]
      rw [hP0_eq x, hgradP0 x]
      simp
    change diffMat (x, 0) < lam₀ / 2
    rw [h0]; linarith
  obtain ⟨Ux, Ut, _, hUt_open, hKx_Ux, h0_Ut, hprod_W⟩ :=
    generalized_tube_lemma hKx_comp isCompact_singleton hW_open hW_sub
  obtain ⟨δ_K, hδ_pos, hball_Ut⟩ := Metric.isOpen_iff.mp hUt_open 0 (h0_Ut rfl)
  let δ := δ_K / 2
  have hδ : 0 < δ := half_pos hδ_pos
  have hIcc_Ut : Icc (-δ) 0 ⊆ Ut := fun t ht ↦ hball_Ut (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos ht.2]
    dsimp only [δ] at ht; linarith [ht.1])
  have hc11_cont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
      |P z.1 z.2| + ‖gradient (fun y ↦ P y z.2) z.1‖ + |deriv (P z.1) z.2|)
      (K_x ×ˢ Icc (-δ) 0) := fun z hz ↦ by
    have hPz := hP_cd z ⟨hKx_sub hz.1, mem_univ _⟩
    exact (((hPz.continuousAt.abs).add
      (continuousAt_grad_of_contDiffAt2 (hPz.of_le (by simp))).norm).add
      (continuousAt_deriv_of_contDiffAt2 (hPz.of_le (by simp))).abs).continuousWithinAt
  obtain ⟨B_P, hBP⟩ := (hKx_comp.prod isCompact_Icc).exists_bound_of_continuousOn hc11_cont
  refine ⟨δ, hδ, max 0 B_P, le_max_left _ _, fun x hx t ht ↦ ⟨?_, ?_⟩⟩
  · have hW_mem : (x, t) ∈ W := hprod_W ⟨hKx_Ux hx, hIcc_Ut ht⟩
    have hdiff_lt : diffMat (x, t) < lam₀ / 2 := hW_mem.2
    obtain ⟨_, _, _, hquad0⟩ := isUniformlyParabolicMatrix_iff.mp (hpar₀ x hx)
    refine isUniformlyParabolicMatrix_iff.mpr ⟨by linarith, by linarith, ha_symm _ _ _, fun ξ ↦ ?_⟩
    have hdiff_quad : |∑ i : Fin n, ∑ j : Fin n,
        (a x (P x t) (gradient (fun y ↦ P y t) x) i j -
          a x (u₀ x) (gradient u₀ x) i j) * ξ i * ξ j| ≤ (lam₀ / 2) * ‖ξ‖ ^ 2 := by
      calc |∑ i : Fin n, ∑ j : Fin n,
            (a x (P x t) (gradient (fun y ↦ P y t) x) i j -
              a x (u₀ x) (gradient u₀ x) i j) * ξ i * ξ j|
          ≤ ∑ i : Fin n, ∑ j : Fin n,
            |(a x (P x t) (gradient (fun y ↦ P y t) x) i j -
              a x (u₀ x) (gradient u₀ x) i j) * ξ i * ξ j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i : Fin n, ∑ j : Fin n,
            |a x (P x t) (gradient (fun y ↦ P y t) x) i j -
              a x (u₀ x) (gradient u₀ x) i j| * ‖ξ‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul, mul_assoc, sq]
            have hi : |ξ i| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
            have hj : |ξ j| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
        _ = diffMat (x, t) * ‖ξ‖ ^ 2 := by simp_rw [← Finset.sum_mul]; rfl
        _ ≤ (lam₀ / 2) * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hdiff_lt.le (sq_nonneg _)
    have hsplit : (∑ i : Fin n, ∑ j : Fin n,
          a x (P x t) (gradient (fun y ↦ P y t) x) i j * ξ i * ξ j) -
        (∑ i : Fin n, ∑ j : Fin n, a x (u₀ x) (gradient u₀ x) i j * ξ i * ξ j) =
        ∑ i : Fin n, ∑ j : Fin n,
          (a x (P x t) (gradient (fun y ↦ P y t) x) i j -
            a x (u₀ x) (gradient u₀ x) i j) * ξ i * ξ j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have habs := abs_le.mp (hsplit ▸ hdiff_quad)
    have hq := hquad0 ξ
    exact ⟨by nlinarith, by nlinarith [sq_nonneg ‖ξ‖]⟩
  · have h1 := hBP (x, t) ⟨hx, ht⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
    exact h1.trans (le_max_right _ _)

end CollarBasicHelpers

/-! ### Space-time translation invariance helpers -/

section SpaceTimeShiftHelpers

/-- Space-time shift `shiftST x₀ t₀ u y s = u (x₀ + y) (t₀ + s)`. -/
@[expose] def shiftST (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
  fun y s ↦ u (x₀ + y) (t₀ + s)

@[simp] lemma shiftST_apply (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    shiftST x₀ t₀ u y s = u (x₀ + y) (t₀ + s) := rfl

lemma contDiffAt_shiftST {k : WithTop ℕ∞} {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {y : EuclideanSpace ℝ (Fin n)} {s : ℝ}
    (hu : ContDiffAt ℝ k (uncurry u) (x₀ + y, t₀ + s)) :
    ContDiffAt ℝ k (uncurry (shiftST x₀ t₀ u)) (y, s) :=
  hu.comp (y, s)
    ((contDiffAt_const.add contDiffAt_fst).prodMk (contDiffAt_const.add contDiffAt_snd))

lemma gradient_shiftST (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    gradient (fun y' ↦ shiftST x₀ t₀ u y' s) y = gradient (fun x ↦ u x (t₀ + s)) (x₀ + y) := by
  simp only [gradient, shiftST_apply]
  congr 1
  exact fderiv_comp_add_left (𝕜 := ℝ) (f := fun x ↦ u x (t₀ + s)) x₀

lemma hessianMatrix_shiftST (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    hessianMatrix (fun y' ↦ shiftST x₀ t₀ u y' s) y =
      hessianMatrix (fun x ↦ u x (t₀ + s)) (x₀ + y) := by
  ext i j
  simp only [hessianMatrix_apply, shiftST_apply]
  have h1 : fderiv ℝ (fun y' ↦ u (x₀ + y') (t₀ + s)) =
      fun y' ↦ fderiv ℝ (fun x ↦ u x (t₀ + s)) (x₀ + y') := by
    ext y' v
    have h := fderiv_comp_add_left (𝕜 := ℝ) (f := fun x ↦ u x (t₀ + s)) (x := y') x₀
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L v) h
  rw [h1]
  have h2 : fderiv ℝ (fun y' ↦ fderiv ℝ (fun x ↦ u x (t₀ + s)) (x₀ + y')) y =
      fderiv ℝ (fderiv ℝ (fun x ↦ u x (t₀ + s))) (x₀ + y) :=
    fderiv_comp_add_left x₀
  exact congrArg (fun L ↦ L (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) h2

lemma deriv_shiftST (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    deriv (shiftST x₀ t₀ u y) s = deriv (u (x₀ + y)) (t₀ + s) := by
  have h : shiftST x₀ t₀ u y = fun s' ↦ u (x₀ + y) (t₀ + s') := rfl
  rw [h]
  simp only [deriv, fderiv_comp_add_left]

lemma parDeriv_shiftST (L : List (Option (Fin n))) (x₀ : EuclideanSpace ℝ (Fin n))
    (t₀ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    qbPDeriv L (shiftST x₀ t₀ u) y s = qbPDeriv L u (x₀ + y) (t₀ + s) := by
  induction L generalizing y s with
  | nil => simp [qbPDeriv_nil]
  | cons d L ih =>
    rw [parDeriv_cons, parDeriv_cons]
    have hfun : uncurry (qbPDeriv L (shiftST x₀ t₀ u)) =
        fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ uncurry (qbPDeriv L u) ((x₀, t₀) + z) := by
      ext z; exact ih z.1 z.2
    simp only [parDeriv1_def, hfun, fderiv_comp_add_left]
    rfl

lemma iteratedFDeriv_shiftST (m : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (y : EuclideanSpace ℝ (Fin n)) (s : ℝ) :
    iteratedFDeriv ℝ m (uncurry (shiftST x₀ t₀ u)) (y, s) =
      iteratedFDeriv ℝ m (uncurry u) (x₀ + y, t₀ + s) := by
  have hfun : uncurry (shiftST x₀ t₀ u) =
      fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ uncurry u ((x₀, t₀) + z) := rfl
  rw [hfun, iteratedFDeriv_comp_add_left]
  rfl

lemma memParabolicHolderC2Beta_of_shiftST {β C₂ : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (h : MemParabolicHolderC2Beta β C₂ S (shiftST x₀ t₀ u)) :
    MemParabolicHolderC2Beta β C₂
      ((fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ (x₀ + z.1, t₀ + z.2)) '' S) u := by
  obtain ⟨hβ0, hβ1, hC, hpt, hdt, hhess, hgt, hreg⟩ := memParabolicHolderC2Beta_iff.mp h
  refine memParabolicHolderC2Beta_iff.mpr ⟨hβ0, hβ1, hC, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨y, s⟩, hys, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := hpt (y, s) hys
    rw [shiftST_apply] at h1
    rw [gradient_shiftST] at h2
    rw [deriv_shiftST] at h3
    refine ⟨h1, h2, h3, fun i j ↦ ?_⟩
    have hij := h4 i j
    rwa [hessianMatrix_shiftST] at hij
  · rintro _ ⟨⟨y₁, s₁⟩, h1, rfl⟩ _ ⟨⟨y₂, s₂⟩, h2, rfl⟩
    have hd := hdt (y₁, s₁) h1 (y₂, s₂) h2
    have hdist : parabolicDist (y₁, s₁) (y₂, s₂) = parabolicDist (x₀ + y₁, t₀ + s₁)
        (x₀ + y₂, t₀ + s₂) := by
      simp only [parabolicDist_def, add_sub_add_left_eq_sub]
    simpa only [deriv_shiftST, hdist] using hd
  · rintro _ ⟨⟨y₁, s₁⟩, h1, rfl⟩ _ ⟨⟨y₂, s₂⟩, h2, rfl⟩ i j
    have hh := hhess (y₁, s₁) h1 (y₂, s₂) h2 i j
    have hdist : parabolicDist (y₁, s₁) (y₂, s₂) = parabolicDist (x₀ + y₁, t₀ + s₁)
        (x₀ + y₂, t₀ + s₂) := by
      simp only [parabolicDist_def, add_sub_add_left_eq_sub]
    simpa only [hessianMatrix_shiftST, hdist] using hh
  · rintro x t₁ t₂ ⟨⟨y₁, s₁⟩, h1, hEq1⟩ ⟨⟨y₂, s₂⟩, h2, hEq2⟩
    have hx1 : x₀ + y₁ = x := congrArg Prod.fst hEq1
    have ht1 : t₀ + s₁ = t₁ := congrArg Prod.snd hEq1
    have hx2 : x₀ + y₂ = x := congrArg Prod.fst hEq2
    have ht2 : t₀ + s₂ = t₂ := congrArg Prod.snd hEq2
    have hy : y₁ = y₂ := add_left_cancel (hx1.trans hx2.symm)
    subst hy
    have hg := hgt y₁ s₁ s₂ h1 h2
    rw [gradient_shiftST, gradient_shiftST, hx1, ht1, ht2] at hg
    have htsub : s₁ - s₂ = t₁ - t₂ := by linarith
    rwa [htsub] at hg
  · rintro _ ⟨⟨y, s⟩, hys, rfl⟩
    obtain ⟨hcd1, hcd2⟩ := hreg (y, s) hys
    refine ⟨?_, ?_⟩
    · have hcd1' : ContDiffAt ℝ 1 (uncurry (shiftST x₀ t₀ u)) (x₀ + y - x₀, t₀ + s - t₀) := by
        simpa only [add_sub_cancel_left] using hcd1
      have h1 := hcd1'.comp (x₀ + y, t₀ + s)
        ((contDiffAt_fst.sub contDiffAt_const).prodMk (contDiffAt_snd.sub contDiffAt_const))
      have heq1 : (uncurry (shiftST x₀ t₀ u) ∘
          fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ (z.1 - x₀, z.2 - t₀)) = uncurry u := by
        ext ⟨x, t⟩
        simp [shiftST_apply]
      rwa [heq1] at h1
    · have hcd2' : ContDiffAt ℝ 2 (fun y' ↦ shiftST x₀ t₀ u y' s) (x₀ + y - x₀) := by
        simpa only [add_sub_cancel_left] using hcd2
      have h2 := hcd2'.comp (x₀ + y) (contDiffAt_id.sub contDiffAt_const)
      exact h2.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by simp [shiftST_apply])

lemma memParabolicHolderC2Beta_congr {β C₂ : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : MemParabolicHolderC2Beta β C₂ S u)
    (heq : ∀ z ∈ S, u z.1 z.2 = v z.1 z.2 ∧
      gradient (fun y ↦ u y z.2) z.1 = gradient (fun y ↦ v y z.2) z.1 ∧
      deriv (u z.1) z.2 = deriv (v z.1) z.2 ∧
      ∀ i j, hessianMatrix (fun y ↦ u y z.2) z.1 i j =
        hessianMatrix (fun y ↦ v y z.2) z.1 i j)
    (hreg : ∀ z ∈ S, ContDiffAt ℝ 1 (uncurry v) z ∧ ContDiffAt ℝ 2 (fun y ↦ v y z.2) z.1) :
    MemParabolicHolderC2Beta β C₂ S v := by
  obtain ⟨hβ0, hβ1, hC, hpt, hdt, hhess, hgt, _⟩ := memParabolicHolderC2Beta_iff.mp hu
  refine memParabolicHolderC2Beta_iff.mpr ⟨hβ0, hβ1, hC, fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ ↦ ?_,
    fun z₁ hz₁ z₂ hz₂ i j ↦ ?_, fun x t₁ t₂ h1 h2 ↦ ?_, hreg⟩
  · obtain ⟨e0, e1, e2, e3⟩ := heq z hz
    obtain ⟨p0, p1, p2, p3⟩ := hpt z hz
    exact ⟨e0 ▸ p0, e1 ▸ p1, e2 ▸ p2, fun i j ↦ e3 i j ▸ p3 i j⟩
  · rw [← (heq z₁ hz₁).2.2.1, ← (heq z₂ hz₂).2.2.1]; exact hdt z₁ hz₁ z₂ hz₂
  · rw [← (heq z₁ hz₁).2.2.2 i j, ← (heq z₂ hz₂).2.2.2 i j]; exact hhess z₁ hz₁ z₂ hz₂ i j
  · rw [← (heq (x, t₁) h1).2.1, ← (heq (x, t₂) h2).2.1]; exact hgt x t₁ t₂ h1 h2

end SpaceTimeShiftHelpers

/-! ### Local interior-point regularity bounds -/

section InteriorPointLocalBounds

private lemma interior_shifted_ext_props
    {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {lam₀ Lam₀ M₁ M_P r_ball r_out δ T t₀ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {K : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hcb_UQ : closedBall x₀ r_ball ⊆ U_collar ∩ Q)
    (hr_out_lt_ball : r_out < r_ball) (hr_out_sq : r_out ^ 2 ≤ δ)
    (hP_bd : ∀ x ∈ closedBall x₀ r_ball, ∀ t ∈ Icc (-δ) 0,
      IsUniformlyParabolicMatrix (lam₀ / 2) (2 * Lam₀)
        (a x (compatPoly a b_ql u₀ K x t)
          (gradient (fun y ↦ compatPoly a b_ql u₀ K y t) x)) ∧
      |compatPoly a b_ql u₀ K x t| +
        ‖gradient (fun y ↦ compatPoly a b_ql u₀ K y t) x‖ +
        |deriv (compatPoly a b_ql u₀ K x) t| ≤ M_P)
    (hext_cd : ∀ z ∈ (U_collar ∩ Q) ×ˢ Iic T,
      ContDiffAt ℝ K (uncurry (fun x t ↦ if 0 ≤ t then u x t else compatPoly a b_ql u₀ K x t)) z)
    (hext_pde : ∀ x ∈ U_collar ∩ Q, ∀ t ≤ T,
      deriv ((fun x t ↦ if 0 ≤ t then u x t else compatPoly a b_ql u₀ K x t) x) t =
        qlOp a b_ql (fun x t ↦ if 0 ≤ t then u x t else compatPoly a b_ql u₀ K x t) x t +
          compatForcing a b_ql u₀ K x t)
    (hderivs_pos : ∀ z ∈ closedBall x₀ r_out ×ˢ Icc 0 T,
      (if 0 ≤ z.2 then u z.1 z.2 else compatPoly a b_ql u₀ K z.1 z.2) = u z.1 z.2 ∧
      gradient (fun y ↦ if 0 ≤ z.2 then u y z.2 else compatPoly a b_ql u₀ K y z.2) z.1 =
        gradient (fun y ↦ u y z.2) z.1 ∧
      deriv (fun t ↦ if 0 ≤ t then u z.1 t else compatPoly a b_ql u₀ K z.1 t) z.2 =
        deriv (u z.1) z.2 ∧
      (∀ i j, hessianMatrix
          (fun y ↦ if 0 ≤ z.2 then u y z.2 else compatPoly a b_ql u₀ K y z.2) z.1 i j =
        hessianMatrix (fun y ↦ u y z.2) z.1 i j) ∧
      (∀ m ≤ K, iteratedFDeriv ℝ m
          (uncurry (fun x t ↦ if 0 ≤ t then u x t else compatPoly a b_ql u₀ K x t)) z =
        iteratedFDeriv ℝ m (uncurry u) z))
    (hu_par : ∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
      IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x)))
    (hu_c11 : ∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
      |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| ≤ M₁)
    (ht₀ : t₀ ∈ Icc 0 T) :
    let u_ext : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      fun x t ↦ if 0 ≤ t then u x t else compatPoly a b_ql u₀ K x t
    let u_sh := shiftST x₀ t₀ u_ext
    let F_sh := shiftST x₀ t₀ (compatForcing a b_ql u₀ K)
    (∀ z ∈ parCyl r_out, ContDiffAt ℝ K (uncurry u_sh) z) ∧
    (∀ z ∈ parCyl r_out,
      IsUniformlyParabolicMatrix (lam₀ / 2) (2 * Lam₀)
        (a (x₀ + z.1) (u_sh z.1 z.2) (gradient (fun y ↦ u_sh y z.2) z.1))) ∧
    (∀ z ∈ parCyl r_out,
      deriv (u_sh z.1) z.2 =
        (∑ i, ∑ j, a (x₀ + z.1) (u_sh z.1 z.2) (gradient (fun y ↦ u_sh y z.2) z.1) i j *
          hessianMatrix (fun y ↦ u_sh y z.2) z.1 i j) +
        b_ql (x₀ + z.1) (u_sh z.1 z.2) (gradient (fun y ↦ u_sh y z.2) z.1) + F_sh z.1 z.2) ∧
    (∀ z ∈ parCyl r_out,
      |u_sh z.1 z.2| ≤ max M₁ M_P ∧
        ‖gradient (fun y ↦ u_sh y z.2) z.1‖ ≤ max M₁ M_P ∧
        |deriv (u_sh z.1) z.2| ≤ max M₁ M_P) := by
  intro u_ext u_sh F_sh
  have hz_mem_ball : ∀ z : EuclideanSpace ℝ (Fin n) × ℝ,
      z ∈ parCyl r_out → x₀ + z.1 ∈ closedBall x₀ r_out := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact mem_closedBall_zero_iff.mp hz.1
  have hz_mem_rball : ∀ z : EuclideanSpace ℝ (Fin n) × ℝ,
      z ∈ parCyl r_out → x₀ + z.1 ∈ closedBall x₀ r_ball := fun z hz ↦
    closedBall_subset_closedBall hr_out_lt_ball.le (hz_mem_ball z hz)
  have hz_time : ∀ z : EuclideanSpace ℝ (Fin n) × ℝ,
      z ∈ parCyl r_out → -δ ≤ t₀ + z.2 ∧ t₀ + z.2 ≤ T := by
    intro z hz
    obtain ⟨_, hz1, hz2⟩ := mem_parCyl.mp hz
    exact ⟨by linarith [ht₀.1, hr_out_sq], by linarith [ht₀.2]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    exact contDiffAt_shiftST (hext_cd (x₀ + z.1, t₀ + z.2)
      ⟨hcb_UQ (hz_mem_rball z hz), (hz_time z hz).2⟩)
  · intro z hz
    dsimp only [u_sh]
    rw [shiftST_apply, gradient_shiftST]
    by_cases ht : 0 ≤ t₀ + z.2
    · have hpos := hderivs_pos (x₀ + z.1, t₀ + z.2) ⟨hz_mem_ball z hz, ⟨ht, (hz_time z hz).2⟩⟩
      dsimp only [u_ext]
      rw [hpos.1, hpos.2.1]
      have hxUQ := hcb_UQ (hz_mem_rball z hz)
      obtain ⟨hl, hle, hsym, hq⟩ := isUniformlyParabolicMatrix_iff.mp
        (hu_par (x₀ + z.1) ⟨hxUQ.1, subset_closure hxUQ.2⟩ (t₀ + z.2) ⟨ht, (hz_time z hz).2⟩)
      exact isUniformlyParabolicMatrix_iff.mpr ⟨by linarith, by linarith, hsym, fun ξ ↦
        ⟨by nlinarith [(hq ξ).1, sq_nonneg ‖ξ‖], by nlinarith [(hq ξ).2, sq_nonneg ‖ξ‖]⟩⟩
    · push Not at ht
      have hev : uncurry u_ext =ᶠ[𝓝 (x₀ + z.1, t₀ + z.2)] uncurry (compatPoly a b_ql u₀ K) := by
        filter_upwards [continuous_snd.continuousAt.eventually (Iio_mem_nhds ht)] with w hw
        simp only [uncurry, u_ext, not_le.mpr (mem_Iio.mp hw), ↓reduceIte]
      have hval : u_ext (x₀ + z.1) (t₀ + z.2) = compatPoly a b_ql u₀ K (x₀ + z.1) (t₀ + z.2) :=
        hev.self_of_nhds
      have hgr : gradient (fun y ↦ u_ext y (t₀ + z.2)) (x₀ + z.1) =
          gradient (fun y ↦ compatPoly a b_ql u₀ K y (t₀ + z.2)) (x₀ + z.1) := by
        have hevx : (fun y ↦ u_ext y (t₀ + z.2)) =ᶠ[𝓝 (x₀ + z.1)]
            fun y ↦ compatPoly a b_ql u₀ K y (t₀ + z.2) :=
          hev.comp_tendsto (continuousAt_id.prodMk continuousAt_const)
        simp only [gradient, hevx.fderiv_eq]
      rw [hval, hgr]
      exact (hP_bd (x₀ + z.1) (hz_mem_rball z hz) (t₀ + z.2) ⟨(hz_time z hz).1, ht.le⟩).1
  · intro z hz
    dsimp only [u_sh, F_sh]
    rw [deriv_shiftST, shiftST_apply, gradient_shiftST, hessianMatrix_shiftST, shiftST_apply]
    have hpde := hext_pde (x₀ + z.1) (hcb_UQ (hz_mem_rball z hz)) (t₀ + z.2) (hz_time z hz).2
    simpa only [qlOp_apply] using hpde
  · intro z hz
    dsimp only [u_sh]
    rw [shiftST_apply, gradient_shiftST, deriv_shiftST]
    have htot : |u_ext (x₀ + z.1) (t₀ + z.2)| +
        ‖gradient (fun y ↦ u_ext y (t₀ + z.2)) (x₀ + z.1)‖ +
        |deriv (u_ext (x₀ + z.1)) (t₀ + z.2)| ≤ max M₁ M_P := by
      by_cases ht : 0 ≤ t₀ + z.2
      · have hpos := hderivs_pos (x₀ + z.1, t₀ + z.2) ⟨hz_mem_ball z hz, ⟨ht, (hz_time z hz).2⟩⟩
        dsimp only [u_ext]
        rw [hpos.1, hpos.2.1, hpos.2.2.1]
        have hxUQ := hcb_UQ (hz_mem_rball z hz)
        exact (hu_c11 (x₀ + z.1) ⟨hxUQ.1, subset_closure hxUQ.2⟩ (t₀ + z.2)
          ⟨ht, (hz_time z hz).2⟩).trans (le_max_left _ _)
      · push Not at ht
        have hev : uncurry u_ext =ᶠ[𝓝 (x₀ + z.1, t₀ + z.2)]
            uncurry (compatPoly a b_ql u₀ K) := by
          filter_upwards [continuous_snd.continuousAt.eventually (Iio_mem_nhds ht)] with w hw
          simp only [uncurry, u_ext, not_le.mpr (mem_Iio.mp hw), ↓reduceIte]
        have hval : u_ext (x₀ + z.1) (t₀ + z.2) = compatPoly a b_ql u₀ K (x₀ + z.1) (t₀ + z.2) :=
          hev.self_of_nhds
        have hgr : gradient (fun y ↦ u_ext y (t₀ + z.2)) (x₀ + z.1) =
            gradient (fun y ↦ compatPoly a b_ql u₀ K y (t₀ + z.2)) (x₀ + z.1) := by
          have hevx : (fun y ↦ u_ext y (t₀ + z.2)) =ᶠ[𝓝 (x₀ + z.1)]
              fun y ↦ compatPoly a b_ql u₀ K y (t₀ + z.2) :=
            hev.comp_tendsto (continuousAt_id.prodMk continuousAt_const)
          simp only [gradient, hevx.fderiv_eq]
        have hdt : deriv (u_ext (x₀ + z.1)) (t₀ + z.2) =
            deriv (compatPoly a b_ql u₀ K (x₀ + z.1)) (t₀ + z.2) := by
          have hevt : u_ext (x₀ + z.1) =ᶠ[𝓝 (t₀ + z.2)] compatPoly a b_ql u₀ K (x₀ + z.1) :=
            hev.comp_tendsto
              (ContinuousAt.prodMk (x := t₀ + z.2) continuousAt_const continuousAt_id)
          exact hevt.deriv_eq
        rw [hval, hgr, hdt]
        exact (hP_bd (x₀ + z.1) (hz_mem_rball z hz) (t₀ + z.2)
          ⟨(hz_time z hz).1, ht.le⟩).2.trans (le_max_right _ _)
    exact ⟨by linarith [norm_nonneg (gradient (fun y ↦ u_ext y (t₀ + z.2)) (x₀ + z.1)),
        abs_nonneg (deriv (u_ext (x₀ + z.1)) (t₀ + z.2))],
      by linarith [abs_nonneg (u_ext (x₀ + z.1) (t₀ + z.2)),
        abs_nonneg (deriv (u_ext (x₀ + z.1)) (t₀ + z.2))],
      by linarith [abs_nonneg (u_ext (x₀ + z.1) (t₀ + z.2)),
        norm_nonneg (gradient (fun y ↦ u_ext y (t₀ + z.2)) (x₀ + z.1))]⟩

/-- Local interior-point parabolic `C^{2,β}` bound around any `x₀ ∈ U_collar ∩ Q`, uniform in
`T > 0`, `u`, and `t₀ ∈ [0, T]`. -/
theorem exists_interior_point_c2beta_bound
    {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {lam₀ Lam₀ M₁ : ℝ}
    (hn : 0 < n) (hQ_open : IsOpen Q) (hU : IsOpen U_collar)
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (ha_symm : ∀ x z p, (a x z p).IsSymm)
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2))
    (hu₀_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ u₀ x)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₁ : 0 ≤ M₁)
    (hpar₀ : ∀ x ∈ U_collar ∩ closure Q,
      IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u₀ x) (gradient u₀ x)))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U_collar ∩ Q) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (r β C₂ : ℝ),
      IsOpen W ∧ x₀ ∈ W ∧ 0 < r ∧ 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧
      ∀ T > 0, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        (∀ z ∈ (U_collar ∩ closure Q) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U_collar ∩ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t = qlOp a b_ql u x t) →
        (∀ x ∈ U_collar ∩ closure Q, u x 0 = u₀ x) →
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) →
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| ≤ M₁) →
        ∀ t₀ ∈ Icc 0 T,
          MemParabolicHolderC2Beta β C₂
            ((W ∩ closure Q) ×ˢ (Icc 0 T ∩ Icc (t₀ - r ^ 2) t₀)) u := by
  obtain ⟨ρ, hρ_pos, hball_UQ⟩ := Metric.isOpen_iff.mp (hU.inter hQ_open) x₀ hx₀
  let r_ball : ℝ := ρ / 2
  have hr_ball : 0 < r_ball := half_pos hρ_pos
  have hcb_UQ : closedBall x₀ r_ball ⊆ U_collar ∩ Q :=
    (closedBall_subset_ball (by dsimp only [r_ball]; linarith)).trans hball_UQ
  have hcb_U : closedBall x₀ r_ball ⊆ U_collar := hcb_UQ.trans inter_subset_left
  obtain ⟨δ₃, hδ₃, M_P, hMP_nn, hP_bd⟩ := exists_neg_time_compatPoly_bounds hU
    (isCompact_closedBall x₀ r_ball) hcb_U ha_sm ha_symm hb_sm hu₀_sm hlam hLam
    (fun x hx ↦ hpar₀ x ⟨(hcb_UQ hx).1, subset_closure (hcb_UQ hx).2⟩) 3
  have hF_cd : ContDiffOn ℝ (2 : ℕ) (uncurry (compatForcing a b_ql u₀ 3)) (U_collar ×ˢ Set.univ) :=
    contDiffOn_compatForcing hU ha_sm hb_sm hu₀_sm (by omega : 1 ≤ 3)
  obtain ⟨M_F0, hMF0_nn, hF_bd⟩ := exists_forcing_parDeriv_bound_of_zero_nonneg
    (isCompact_closedBall x₀ r_ball) hU hcb_U 2 hF_cd
    (fun y _ t ht ↦ compatForcing_nonneg a b_ql u₀ 3 y ht) δ₃
  let r_out : ℝ := min (r_ball / 2) (Real.sqrt δ₃)
  have hr_out : 0 < r_out := lt_min (half_pos hr_ball) (Real.sqrt_pos.mpr hδ₃)
  have hr_out_lt_ball : r_out < r_ball := (min_le_left _ _).trans_lt (by linarith)
  have hr_out_sq : r_out ^ 2 ≤ δ₃ := by
    have h2 : r_out ^ 2 ≤ (Real.sqrt δ₃) ^ 2 := pow_le_pow_left₀ hr_out.le (min_le_right _ _) 2
    rwa [Real.sq_sqrt hδ₃.le] at h2
  let r_in : ℝ := r_out / 5
  have hr_in : 0 < r_in := by dsimp only [r_in]; linarith
  have hr_lt : 4 * r_in < r_out := by dsimp only [r_in]; linarith
  have hshift_cd : ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
        (x₀ + q.1, q.2.1, q.2.2)) :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have ha_s_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a (x₀ + q.1) q.2.1 q.2.2 i j) :=
    fun i j ↦ (ha_sm i j).comp hshift_cd
  have hb_s_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql (x₀ + q.1) q.2.1 q.2.2) := hb_sm.comp hshift_cd
  let M_F : ℝ := (n + 1 : ℝ) * M_F0
  have hMu_nn : 0 ≤ max M₁ M_P := hM₁.trans (le_max_left _ _)
  have hMF_nn : 0 ≤ M_F := by dsimp only [M_F]; positivity
  obtain ⟨β, C₂, _, hβ0, hβ1, hC₂_nn, _, hc2b⟩ :=
    quasilinear_interior_c2beta (a := fun y z p ↦ a (x₀ + y) z p)
      (b := fun y z p ↦ b_ql (x₀ + y) z p) hn ha_s_sm hb_s_sm hr_in hr_lt
      (by linarith : 0 < lam₀ / 2) (by linarith : lam₀ / 2 ≤ 2 * Lam₀) hMu_nn hMF_nn
  refine ⟨ball x₀ r_in, r_in, β, C₂, isOpen_ball, mem_ball_self hr_in, hr_in, hβ0, hβ1, hC₂_nn, ?_⟩
  intro T hT u hu_cd hu_pde hu_init hu_par hu_c11 t₀ ht₀
  obtain ⟨hext_cd, hext_pde⟩ := interior_backward_extension hQ_open hU ha_sm hb_sm hu₀_sm hT
    hu_cd hu_pde hu_init (K := 3) (by omega)
  let u_ext : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ if 0 ≤ t then u x t else compatPoly a b_ql u₀ 3 x t
  have hderivs_pos := derivs_eq_of_eq_on_open_ball_Ioo (K := 3) (by omega) hr_out_lt_ball hT
    (fun z hz ↦ hext_cd z ⟨hcb_UQ (closedBall_subset_closedBall hr_out_lt_ball.le hz.1), hz.2.2⟩)
    (fun z hz ↦ (hu_cd z ⟨⟨(hcb_UQ (closedBall_subset_closedBall hr_out_lt_ball.le hz.1)).1,
      subset_closure (hcb_UQ (closedBall_subset_closedBall hr_out_lt_ball.le hz.1)).2⟩,
      hz.2⟩).of_le (by simp))
    fun z hz ↦ by simp only [hz.2.1.le, ↓reduceIte]
  obtain ⟨hsh_cd, hsh_par, hsh_pde, hsh_c11⟩ := interior_shifted_ext_props hcb_UQ hr_out_lt_ball
    hr_out_sq hP_bd hext_cd hext_pde hderivs_pos hu_par hu_c11 ht₀
  have hz_mem_rball : ∀ z : EuclideanSpace ℝ (Fin n) × ℝ,
      z ∈ parCyl r_out → x₀ + z.1 ∈ closedBall x₀ r_ball := fun z hz ↦
    closedBall_subset_closedBall hr_out_lt_ball.le (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact mem_closedBall_zero_iff.mp hz.1)
  have hz_time_lo : ∀ z : EuclideanSpace ℝ (Fin n) × ℝ,
      z ∈ parCyl r_out → -δ₃ ≤ t₀ + z.2 := fun z hz ↦ by
    obtain ⟨_, hz1, _⟩ := mem_parCyl.mp hz
    linarith [ht₀.1, hr_out_sq]
  have hsh_c2b := (hc2b (shiftST x₀ t₀ u_ext) (shiftST x₀ t₀ (compatForcing a b_ql u₀ 3))
    hsh_cd
    (fun z hz ↦ by
      have hF_at : ContDiffAt ℝ (2 : ℕ) (uncurry (compatForcing a b_ql u₀ 3))
          (x₀ + z.1, t₀ + z.2) :=
        hF_cd.contDiffAt ((hU.prod isOpen_univ).mem_nhds
          ⟨hcb_U (hz_mem_rball z hz), mem_univ (t₀ + z.2)⟩)
      exact (contDiffAt_shiftST (hF_at.of_le (by decide))).differentiableAt one_ne_zero)
    hsh_par hsh_pde hsh_c11
    (fun z hz ↦ by
      refine ⟨?_, ?_⟩
      · have h0 := hF_bd [] (by simp) (x₀ + z.1) (hz_mem_rball z hz) (t₀ + z.2) (hz_time_lo z hz)
        simpa only [shiftST_apply, qbPDeriv_nil] using h0.trans (by
          dsimp only [M_F]; nlinarith [Nat.cast_nonneg (α := ℝ) n])
      · refine norm_fderiv_uncurry_le_of_parDeriv1 hMF0_nn fun d ↦ ?_
        have h1 := hF_bd [d] (by simp) (x₀ + z.1) (hz_mem_rball z hz) (t₀ + z.2) (hz_time_lo z hz)
        have hps := parDeriv_shiftST [d] x₀ t₀ (compatForcing a b_ql u₀ 3) z.1 z.2
        rw [parDeriv_cons, qbPDeriv_nil] at hps h1
        rwa [hps])).1
  have hshifted := memParabolicHolderC2Beta_of_shiftST hsh_c2b
  have hsub_set : (ball x₀ r_in ∩ closure Q) ×ˢ (Icc 0 T ∩ Icc (t₀ - r_in ^ 2) t₀) ⊆
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ (x₀ + z.1, t₀ + z.2)) '' parCyl r_in := by
    rintro ⟨x, t⟩ ⟨⟨hx, _⟩, ⟨_, ht_in⟩⟩
    refine ⟨(x - x₀, t - t₀), ⟨?_, ?_⟩, Prod.ext (add_sub_cancel x₀ x) (add_sub_cancel t₀ t)⟩
    · rw [mem_closedBall_zero_iff]
      exact (mem_ball_iff_norm.mp hx).le
    · exact ⟨by linarith [ht_in.1], by linarith [ht_in.2]⟩
  refine memParabolicHolderC2Beta_congr (hshifted.mono hsub_set) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · have hz_out : z.1 ∈ closedBall x₀ r_out :=
      closedBall_subset_closedBall (by linarith : r_in ≤ r_out) (ball_subset_closedBall hz.1.1)
    have hpos := hderivs_pos z ⟨hz_out, hz.2.1⟩
    exact ⟨hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2.1⟩
  · have hz_ball : z.1 ∈ closedBall x₀ r_ball :=
      closedBall_subset_closedBall (by linarith : r_in ≤ r_ball) (ball_subset_closedBall hz.1.1)
    have hcd := hu_cd z ⟨⟨hcb_U hz_ball, hz.1.2⟩, hz.2.1⟩
    exact ⟨hcd.of_le (by simp),
      (hcd.comp z.1 (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)⟩

/-- Local interior-point all-order `iteratedFDeriv` bound around any `x₀ ∈ U_collar ∩ Q`, uniform
in `T > 0` and `u`. -/
theorem exists_interior_point_iteratedFDeriv_bound
    {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {lam₀ Lam₀ M₁ : ℝ}
    (hn : 0 < n) (hQ_open : IsOpen Q) (hU : IsOpen U_collar)
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (ha_symm : ∀ x z p, (a x z p).IsSymm)
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2))
    (hu₀_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ u₀ x)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₁ : 0 ≤ M₁)
    (hpar₀ : ∀ x ∈ U_collar ∩ closure Q,
      IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u₀ x) (gradient u₀ x)))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U_collar ∩ Q) (m : ℕ) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (C_m : ℝ),
      IsOpen W ∧ x₀ ∈ W ∧ 0 ≤ C_m ∧
      ∀ T > 0, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        (∀ z ∈ (U_collar ∩ closure Q) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U_collar ∩ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t = qlOp a b_ql u x t) →
        (∀ x ∈ U_collar ∩ closure Q, u x 0 = u₀ x) →
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) →
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| ≤ M₁) →
        ∀ z ∈ (W ∩ closure Q) ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m := by
  let K : ℕ := 2 * m + 3
  obtain ⟨ρ, hρ_pos, hball_UQ⟩ := Metric.isOpen_iff.mp (hU.inter hQ_open) x₀ hx₀
  let r_ball : ℝ := ρ / 2
  have hr_ball : 0 < r_ball := half_pos hρ_pos
  have hcb_UQ : closedBall x₀ r_ball ⊆ U_collar ∩ Q :=
    (closedBall_subset_ball (by dsimp only [r_ball]; linarith)).trans hball_UQ
  have hcb_U : closedBall x₀ r_ball ⊆ U_collar := hcb_UQ.trans inter_subset_left
  obtain ⟨δ_K, hδ_K, M_P, hMP_nn, hP_bd⟩ := exists_neg_time_compatPoly_bounds hU
    (isCompact_closedBall x₀ r_ball) hcb_U ha_sm ha_symm hb_sm hu₀_sm hlam hLam
    (fun x hx ↦ hpar₀ x ⟨(hcb_UQ hx).1, subset_closure (hcb_UQ hx).2⟩) K
  have hF_cd : ContDiffOn ℝ (K - 1 : ℕ) (uncurry (compatForcing a b_ql u₀ K))
      (U_collar ×ˢ Set.univ) :=
    contDiffOn_compatForcing hU ha_sm hb_sm hu₀_sm (by dsimp only [K]; omega)
  obtain ⟨M_F, hMF_nn, hF_bd⟩ := exists_forcing_parDeriv_bound_of_zero_nonneg
    (isCompact_closedBall x₀ r_ball) hU hcb_U (K - 1) hF_cd
    (fun y _ t ht ↦ compatForcing_nonneg a b_ql u₀ K y ht) δ_K
  let r_out : ℝ := min (r_ball / 2) (Real.sqrt δ_K)
  have hr_out : 0 < r_out := lt_min (half_pos hr_ball) (Real.sqrt_pos.mpr hδ_K)
  have hr_out_lt_ball : r_out < r_ball := (min_le_left _ _).trans_lt (by linarith)
  have hr_out_sq : r_out ^ 2 ≤ δ_K := by
    have h2 : r_out ^ 2 ≤ (Real.sqrt δ_K) ^ 2 := pow_le_pow_left₀ hr_out.le (min_le_right _ _) 2
    rwa [Real.sq_sqrt hδ_K.le] at h2
  let r_in : ℝ := r_out / 5
  have hr_in : 0 < r_in := by dsimp only [r_in]; linarith
  have hr_lt : 4 * r_in < r_out := by dsimp only [r_in]; linarith
  have hshift_cd : ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
        (x₀ + q.1, q.2.1, q.2.2)) :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have ha_s_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a (x₀ + q.1) q.2.1 q.2.2 i j) :=
    fun i j ↦ (ha_sm i j).comp hshift_cd
  have hb_s_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql (x₀ + q.1) q.2.1 q.2.2) := hb_sm.comp hshift_cd
  have hMu_nn : 0 ≤ max M₁ M_P := hM₁.trans (le_max_left _ _)
  obtain ⟨C_m, hCm_nn, hit⟩ := quasilinear_interior_iteratedFDeriv_bound
    (a := fun y z p ↦ a (x₀ + y) z p) (b := fun y z p ↦ b_ql (x₀ + y) z p) hn
    ha_s_sm hb_s_sm hr_in hr_lt (by linarith : 0 < lam₀ / 2) (by linarith : lam₀ / 2 ≤ 2 * Lam₀)
    hMu_nn hMF_nn m
  refine ⟨ball x₀ r_in, C_m, isOpen_ball, mem_ball_self hr_in, hCm_nn, ?_⟩
  intro T hT u hu_cd hu_pde hu_init hu_par hu_c11 z hz
  obtain ⟨hext_cd, hext_pde⟩ := interior_backward_extension hQ_open hU ha_sm hb_sm hu₀_sm hT
    hu_cd hu_pde hu_init (K := K) (by dsimp only [K]; omega)
  let u_ext : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun x t ↦ if 0 ≤ t then u x t else compatPoly a b_ql u₀ K x t
  have hderivs_pos := derivs_eq_of_eq_on_open_ball_Ioo (K := K) (by dsimp only [K]; omega)
    hr_out_lt_ball hT
    (fun w hw ↦ hext_cd w ⟨hcb_UQ (closedBall_subset_closedBall hr_out_lt_ball.le hw.1), hw.2.2⟩)
    (fun w hw ↦ (hu_cd w ⟨⟨(hcb_UQ (closedBall_subset_closedBall hr_out_lt_ball.le hw.1)).1,
      subset_closure (hcb_UQ (closedBall_subset_closedBall hr_out_lt_ball.le hw.1)).2⟩,
      hw.2⟩).of_le (by simp))
    fun w hw ↦ by simp only [hw.2.1.le, ↓reduceIte]
  let t₀ := z.2
  have ht₀ : t₀ ∈ Icc 0 T := hz.2
  obtain ⟨hsh_cd, hsh_par, hsh_pde, hsh_c11⟩ := interior_shifted_ext_props hcb_UQ hr_out_lt_ball
    hr_out_sq hP_bd hext_cd hext_pde hderivs_pos hu_par hu_c11 ht₀
  have hz_mem_rball : ∀ w : EuclideanSpace ℝ (Fin n) × ℝ,
      w ∈ parCyl r_out → x₀ + w.1 ∈ closedBall x₀ r_ball := fun w hw ↦
    closedBall_subset_closedBall hr_out_lt_ball.le (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact mem_closedBall_zero_iff.mp hw.1)
  have hz_time_lo : ∀ w : EuclideanSpace ℝ (Fin n) × ℝ,
      w ∈ parCyl r_out → -δ_K ≤ t₀ + w.2 := fun w hw ↦ by
    obtain ⟨_, hw1, _⟩ := mem_parCyl.mp hw
    linarith [ht₀.1, hr_out_sq]
  have hbd_sh := hit (shiftST x₀ t₀ u_ext) (shiftST x₀ t₀ (compatForcing a b_ql u₀ K))
    hsh_cd
    (fun w hw ↦ by
      have hF_at : ContDiffAt ℝ (K - 1 : ℕ) (uncurry (compatForcing a b_ql u₀ K))
          (x₀ + w.1, t₀ + w.2) :=
        hF_cd.contDiffAt ((hU.prod isOpen_univ).mem_nhds
          ⟨hcb_U (hz_mem_rball w hw), mem_univ (t₀ + w.2)⟩)
      exact contDiffAt_shiftST (hF_at.of_le
        (by exact_mod_cast (by dsimp only [K]; omega : 2 * m + 1 ≤ K - 1))))
    hsh_par hsh_pde hsh_c11
    (fun M hM w hw ↦ by
      rw [parDeriv_shiftST]
      exact hF_bd M (by dsimp only [K]; omega) (x₀ + w.1) (hz_mem_rball w hw)
        (t₀ + w.2) (hz_time_lo w hw))
    (z.1 - x₀, 0) ⟨mem_closedBall_zero_iff.mpr (mem_ball_iff_norm.mp hz.1.1).le,
      ⟨by nlinarith [hr_in], le_rfl⟩⟩
  rw [iteratedFDeriv_shiftST, add_sub_cancel, add_zero] at hbd_sh
  have hz_out : z.1 ∈ closedBall x₀ r_out :=
    closedBall_subset_closedBall (by linarith : r_in ≤ r_out) (ball_subset_closedBall hz.1.1)
  have hpos := hderivs_pos z ⟨hz_out, hz.2⟩
  rw [← hpos.2.2.2.2 m (by dsimp only [K]; omega)]
  exact hbd_sh

end InteriorPointLocalBounds

end TauCeti.PDE
