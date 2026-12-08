module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HigherOrderSchauder
import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearInterior
import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearBoundary
import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearBarrier
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Quasilinear Parabolic `C^{2,β}` Estimates

This module upgrades the interior and half-space quasilinear gradient Hölder estimates
(`quasilinear_interior_grad_holder` and `quasilinear_halfSpace_grad_holder`) via freezing of
coefficients and general-radii linear parabolic Schauder theory (`HigherOrderSchauder`) to
uniform `C^{2,β}` estimates and parabolic weight-`≤ 2` `HolderBoundOn` bounds on arbitrary
nested cylinders `0 < r_in`, `4 * r_in < r_out`.

## Main results
* `holderBoundOn_of_grad_dt_bound`, `holderBoundOn_of_c1_bound`: MVT conversion of pointwise
  `C¹` bounds on convex parabolic cylinders into `HolderBoundOn α` for every `α ∈ [0, 1]`.
* `quasilinear_interior_c2beta`: uniform `MemParabolicHolderC2Beta β C₂ (parCyl r_in) u` and
  weight-`≤ 2` `HolderBoundOn β` on `parCyl ((r_in + r_out / 4) / 2)`.
* `quasilinear_halfSpace_c2beta`: uniform half-space analogue on `halfParCyl hn r_in` and
  `halfParCyl hn ((r_in + r_out / 4) / 2)` for solutions vanishing on `{x_{n-1} = 0}`.
-/

open Set Metric Filter Topology Function
open scoped ContDiff NNReal

namespace TauCeti.PDE

section

variable {n : ℕ}

/-! ### Private rescaling and calculus helpers -/

private lemma norm_gradient_eq_norm_fderiv {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  simp [gradient]

private lemma norm_gradient_sub_eq_norm_fderiv_sub
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin n)} :
    ‖gradient f₁ x₁ - gradient f₂ x₂‖ = ‖fderiv ℝ f₁ x₁ - fderiv ℝ f₂ x₂‖ := by
  rw [gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]

private lemma fderiv_space_scale {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {s r : ℝ}
    (hu : DifferentiableAt ℝ (fun w ↦ u w (r ^ 2 * s)) (r • y)) :
    fderiv ℝ (fun w ↦ u (r • w) (r ^ 2 * s)) y =
      r • fderiv ℝ (fun w ↦ u w (r ^ 2 * s)) (r • y) := by
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ r • w)
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).const_smul r
  have hcomp : HasFDerivAt ((fun w ↦ u w (r ^ 2 * s)) ∘ (fun w ↦ r • w))
      ((fderiv ℝ (fun w ↦ u w (r ^ 2 * s)) (r • y)).comp
        (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) y :=
    hu.hasFDerivAt.comp y hlin
  change fderiv ℝ ((fun w ↦ u w (r ^ 2 * s)) ∘ (fun w ↦ r • w)) y = _
  rw [hcomp.fderiv]
  ext v
  simp [smul_apply]

private lemma gradient_scale {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {s r : ℝ}
    (hu : DifferentiableAt ℝ (fun w ↦ u w (r ^ 2 * s)) (r • y)) :
    gradient (fun w ↦ u (r • w) (r ^ 2 * s)) y =
      r • gradient (fun w ↦ u w (r ^ 2 * s)) (r • y) := by
  rw [gradient, gradient, fderiv_space_scale hu, map_smul]

private lemma hessian_scale {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {s r : ℝ}
    (hu : ContDiffAt ℝ 2 (fun w ↦ u w (r ^ 2 * s)) (r • y)) (i j : Fin n) :
    hessianMatrix (fun w ↦ u (r • w) (r ^ 2 * s)) y i j =
      r ^ 2 * hessianMatrix (fun w ↦ u w (r ^ 2 * s)) (r • y) i j := by
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ r • w)
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).const_smul r
  have hev : ∀ᶠ w in 𝓝 y, DifferentiableAt ℝ (fun z ↦ u z (r ^ 2 * s)) (r • w) :=
    (hlin.continuousAt.eventually
      ((hu.eventually (by decide : (2 : WithTop ℕ∞) ≠ ∞)).mono
        fun _ hz ↦ hz.differentiableAt (by decide)))
  have hfeq : fderiv ℝ (fun w ↦ u (r • w) (r ^ 2 * s)) =ᶠ[𝓝 y]
      fun w ↦ r • fderiv ℝ (fun z ↦ u z (r ^ 2 * s)) (r • w) :=
    hev.mono fun w hw ↦ fderiv_space_scale hw
  have hdf : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ u z (r ^ 2 * s))) (r • y) :=
    (hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt
      (fun w ↦ r • (fderiv ℝ (fun z ↦ u z (r ^ 2 * s)) ∘ fun z ↦ r • z) w)
      (r • ((fderiv ℝ (fderiv ℝ (fun z ↦ u z (r ^ 2 * s))) (r • y)).comp
        (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) y :=
    (hdf.hasFDerivAt.comp y hlin).const_smul r
  rw [hessianMatrix_apply, hessianMatrix_apply, hfeq.fderiv_eq]
  change fderiv ℝ (fun w ↦ r • (fderiv ℝ (fun z ↦ u z (r ^ 2 * s)) ∘ fun z ↦ r • z) w) y _ _ = _
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul]
  ring

private lemma deriv_time_scale {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {s r : ℝ}
    (hu : DifferentiableAt ℝ (u (r • y)) (r ^ 2 * s)) :
    deriv (fun τ ↦ u (r • y) (r ^ 2 * τ)) s = r ^ 2 * deriv (u (r • y)) (r ^ 2 * s) := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ r ^ 2 * τ) (r ^ 2) s := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul (r ^ 2)
  have hcomp : HasDerivAt (u (r • y) ∘ (fun τ : ℝ ↦ r ^ 2 * τ))
      (deriv (u (r • y)) (r ^ 2 * s) * r ^ 2) s :=
    hu.hasDerivAt.comp s hlin
  change deriv (u (r • y) ∘ (fun τ : ℝ ↦ r ^ 2 * τ)) s = _
  rw [hcomp.deriv, mul_comm]

private lemma contDiffAt_scale {k : WithTop ℕ∞} {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {s r : ℝ}
    (hu : ContDiffAt ℝ k (uncurry u) (r • y, r ^ 2 * s)) :
    ContDiffAt ℝ k (uncurry (fun w τ ↦ u (r • w) (r ^ 2 * τ))) (y, s) := by
  have hmap : ContDiffAt ℝ k
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ (r • z.1, r ^ 2 * z.2)) (y, s) :=
    (contDiffAt_fst.const_smul r).prodMk (contDiffAt_const.mul contDiffAt_snd)
  exact hu.comp (y, s) hmap

private lemma fderiv_space_le_uncurry {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hF : DifferentiableAt ℝ (uncurry F) (x, t)) :
    DifferentiableAt ℝ (fun y ↦ F y t) x ∧
      ‖fderiv ℝ (fun y ↦ F y t) x‖ ≤ ‖fderiv ℝ (uncurry F) (x, t)‖ := by
  have hin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
  have hcomp : HasFDerivAt (uncurry F ∘ fun y ↦ (y, t))
      ((fderiv ℝ (uncurry F) (x, t)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) x :=
    hF.hasFDerivAt.comp x hin
  have hinl_le : ‖ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simp [Prod.norm_def]
  refine ⟨hcomp.differentiableAt, ?_⟩
  change ‖fderiv ℝ (uncurry F ∘ fun y ↦ (y, t)) x‖ ≤ _
  rw [hcomp.fderiv]
  calc ‖(fderiv ℝ (uncurry F) (x, t)).comp
          (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)‖
      ≤ ‖fderiv ℝ (uncurry F) (x, t)‖ *
          ‖ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ (uncurry F) (x, t)‖ * 1 :=
        mul_le_mul_of_nonneg_left hinl_le (norm_nonneg _)
    _ = ‖fderiv ℝ (uncurry F) (x, t)‖ := mul_one _

private lemma deriv_time_le_uncurry {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hF : DifferentiableAt ℝ (uncurry F) (x, t)) :
    DifferentiableAt ℝ (F x) t ∧
      |deriv (F x) t| ≤ ‖fderiv ℝ (uncurry F) (x, t)‖ := by
  have hin : HasFDerivAt (fun s : ℝ ↦ (x, s))
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ) t :=
    (hasFDerivAt_const x t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t)
  have hcomp : HasFDerivAt (uncurry F ∘ fun s ↦ (x, s))
      ((fderiv ℝ (uncurry F) (x, t)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) t :=
    hF.hasFDerivAt.comp t hin
  refine ⟨hcomp.differentiableAt, ?_⟩
  have hval : deriv (F x) t = fderiv ℝ (uncurry F) (x, t) (0, 1) := by
    have hd : HasDerivAt (F x)
        (((fderiv ℝ (uncurry F) (x, t)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) 1) t :=
      hcomp.hasDerivAt
    simpa [ContinuousLinearMap.comp_apply] using hd.deriv
  rw [hval]
  calc |fderiv ℝ (uncurry F) (x, t) (0, 1)|
      ≤ ‖fderiv ℝ (uncurry F) (x, t)‖ * ‖((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))‖ := by
        simpa only [Real.norm_eq_abs] using
          ContinuousLinearMap.le_opNorm (fderiv ℝ (uncurry F) (x, t)) (0, 1)
    _ = ‖fderiv ℝ (uncurry F) (x, t)‖ := by simp [Prod.norm_def]

private lemma parabolicDist_scale {r : ℝ} (hr : 0 < r)
    (z₁ z₂ : EuclideanSpace ℝ (Fin n) × ℝ) :
    parabolicDist (r • z₁.1, r ^ 2 * z₁.2) (r • z₂.1, r ^ 2 * z₂.2) =
      r * parabolicDist z₁ z₂ := by
  rw [parabolicDist_def, parabolicDist_def, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le,
    ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg r), Real.sqrt_mul (sq_nonneg r),
    Real.sqrt_sq hr.le]
  ring

private lemma convex_halfBall (hn : 0 < n) (r : ℝ) :
    Convex ℝ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∩
      {x | 0 ≤ x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩}) := by
  refine (convex_closedBall _ _).inter fun x hx y hy a b ha hb _ ↦ ?_
  change 0 ≤ a * x ⟨n - 1, _⟩ + b * y ⟨n - 1, _⟩
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

private lemma exists_fderiv_bound_on_box {r M₁ : ℝ}
    {Φ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) :
    ∃ L ≥ 0, ∀ q ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
        Icc (-M₁) M₁ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r * M₁)),
      |Φ q| ≤ L ∧ ‖fderiv ℝ Φ q‖ ≤ L := by
  let K : Set (EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n)) :=
    closedBall 0 1 ×ˢ Icc (-M₁) M₁ ×ˢ closedBall 0 (r * M₁)
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hΦ.continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn
    (hΦ.continuous_fderiv (by decide)).continuousOn
  refine ⟨max (max C₀ C₁) 0, le_max_right _ _, fun q hq ↦ ⟨?_, ?_⟩⟩
  · have h := hC₀ q hq
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hC₁ q hq).trans ((le_max_right _ _).trans (le_max_left _ _))

private lemma exists_matrix_fderiv_bound_on_box {r M₁ : ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j)) :
    ∃ L ≥ 0, ∀ i j, ∀ q ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
        Icc (-M₁) M₁ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r * M₁)),
      |a q.1 q.2.1 q.2.2 i j| ≤ L ∧
        ‖fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
          EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j) q‖ ≤ L := by
  have hex : ∀ p : Fin n × Fin n,
      ∃ L ≥ 0, ∀ q ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
          Icc (-M₁) M₁ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r * M₁)),
        |a q.1 q.2.1 q.2.2 p.1 p.2| ≤ L ∧
          ‖fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
            EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 p.1 p.2) q‖ ≤ L :=
    fun p ↦ exists_fderiv_bound_on_box (ha_sm p.1 p.2)
  choose L hL_nn hL_bd using hex
  refine ⟨Finset.univ.sum L, Finset.sum_nonneg fun p _ ↦ hL_nn p, fun i j q hq ↦ ?_⟩
  have hle : L (i, j) ≤ Finset.univ.sum L :=
    Finset.single_le_sum (fun p _ ↦ hL_nn p) (Finset.mem_univ (i, j))
  exact ⟨(hL_bd (i, j) q hq).1.trans hle, (hL_bd (i, j) q hq).2.trans hle⟩

private lemma exists_matrix_holder_comp_parJet {R α B_u : ℝ} (hR : 0 < R) (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) (hBu : 0 ≤ B_u)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j)) :
    ∃ M_a ≥ 0, ∀ (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)),
      S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (-R ^ 2) 0 →
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        (∀ z ∈ S, DifferentiableAt ℝ (uncurry u) z) →
        HolderBoundOn α S B_u u →
        (∀ k : Fin n, HolderBoundOn α S B_u (parDeriv1 (some k) u)) →
        ∀ i j, HolderBoundOn α S M_a (fun x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) i j) := by
  have hex : ∀ p : Fin n × Fin n,
      ∃ C ≥ 0, ∀ (S : Set (EuclideanSpace ℝ (Fin n) × ℝ)),
        S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (-R ^ 2) 0 →
        ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
          (∀ z ∈ S, DifferentiableAt ℝ (uncurry u) z) →
          HolderBoundOn α S B_u u →
          (∀ k : Fin n, HolderBoundOn α S B_u (parDeriv1 (some k) u)) →
          HolderBoundOn α S C (fun x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) p.1 p.2) :=
    fun p ↦ holder_comp_parJet hR hα₀ hα₁ hBu (ha_sm p.1 p.2)
  choose C hC_nn hC_bd using hex
  refine ⟨Finset.univ.sum C, Finset.sum_nonneg fun p _ ↦ hC_nn p,
    fun S hS u hu_d hu_h hDu_h i j ↦ ?_⟩
  have hle : C (i, j) ≤ Finset.univ.sum C :=
    Finset.single_le_sum (fun p _ ↦ hC_nn p) (Finset.mem_univ (i, j))
  exact (hC_bd (i, j) S hS u hu_d hu_h hDu_h).mono Subset.rfl hle

private lemma contDiff_scale_jet (r : ℝ) :
    ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      (r • q.1, q.2.1, r⁻¹ • q.2.2)) :=
  (contDiff_fst.const_smul r).prodMk
    ((contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).const_smul r⁻¹))

private lemma fderiv_comp_scale_bound {F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {r M_F : ℝ} (hr : 0 < r) (_hMF : 0 ≤ M_F) {y : EuclideanSpace ℝ (Fin n)} {s : ℝ}
    (hF : DifferentiableAt ℝ (uncurry F) (r • y, r ^ 2 * s))
    (hbd : ‖fderiv ℝ (uncurry F) (r • y, r ^ 2 * s)‖ ≤ M_F) :
    DifferentiableAt ℝ (fun w ↦ r ^ 2 * F (r • w) (r ^ 2 * s)) y ∧
      ‖fderiv ℝ (fun w ↦ r ^ 2 * F (r • w) (r ^ 2 * s)) y‖ ≤ r ^ 3 * M_F := by
  have hsp := fderiv_space_le_uncurry hF
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ r • w)
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).const_smul r
  have hcomp : HasFDerivAt (fun w ↦ r ^ 2 * ((fun z ↦ F z (r ^ 2 * s)) ∘ fun z ↦ r • z) w)
      (r ^ 2 • ((fderiv ℝ (fun z ↦ F z (r ^ 2 * s)) (r • y)).comp
        (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))) y :=
    (hsp.1.hasFDerivAt.comp y hlin).const_smul (r ^ 2)
  refine ⟨hcomp.differentiableAt, ?_⟩
  change ‖fderiv ℝ (fun w ↦ r ^ 2 * ((fun z ↦ F z (r ^ 2 * s)) ∘ fun z ↦ r • z) w) y‖ ≤ _
  rw [hcomp.fderiv]
  have heq : r ^ 2 • ((fderiv ℝ (fun z ↦ F z (r ^ 2 * s)) (r • y)).comp
      (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) =
      r ^ 3 • fderiv ℝ (fun z ↦ F z (r ^ 2 * s)) (r • y) := by
    ext v; simp [smul_apply]; ring
  rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hsp.2.trans hbd) (by positivity)

private lemma memC2Beta_of_schauder_and_gradTime
    {X : Set (EuclideanSpace ℝ (Fin n))} {r β M₀ B_S K_gt : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hM₀ : 0 ≤ M₀) (hBS : 0 ≤ B_S) (_hKgt : 0 ≤ K_gt)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_bd : ∀ z ∈ X ×ˢ Icc (-r ^ 2) 0, |u z.1 z.2| ≤ M₀)
    (hDu_bd : ∀ z ∈ X ×ˢ Icc (-r ^ 2) 0, ‖fderiv ℝ (fun y ↦ u y z.2) z.1‖ ≤ B_S)
    (hD2_bd : ∀ z ∈ X ×ˢ Icc (-r ^ 2) 0,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1‖ ≤ B_S)
    (hdt_bd : ∀ z ∈ X ×ˢ Icc (-r ^ 2) 0, |deriv (u z.1) z.2| ≤ B_S)
    (hD2_h : ∀ z₁ ∈ X ×ˢ Icc (-r ^ 2) 0, ∀ z₂ ∈ X ×ˢ Icc (-r ^ 2) 0,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
        fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1‖ ≤
        B_S * parabolicDist z₁ z₂ ^ β)
    (hdt_h : ∀ z₁ ∈ X ×ˢ Icc (-r ^ 2) 0, ∀ z₂ ∈ X ×ˢ Icc (-r ^ 2) 0,
      |deriv (u z₁.1) z₁.2 - deriv (u z₂.1) z₂.2| ≤ B_S * parabolicDist z₁ z₂ ^ β)
    (hgt : ∀ x ∈ X, ∀ t₁ ∈ Icc (-r ^ 2) 0, ∀ t₂ ∈ Icc (-r ^ 2) 0,
      ‖fderiv ℝ (fun y ↦ u y t₁) x - fderiv ℝ (fun y ↦ u y t₂) x‖ ≤
        K_gt * B_S * |t₁ - t₂| ^ ((1 + β) / 2))
    (hcd : ∀ z ∈ X ×ˢ Icc (-r ^ 2) 0, ContDiffAt ℝ 3 (uncurry u) z) :
    MemParabolicHolderC2Beta β (max M₀ (max 1 K_gt * B_S)) (X ×ˢ Icc (-r ^ 2) 0) u := by
  let C₂ : ℝ := max M₀ (max 1 K_gt * B_S)
  have hM₀_le : M₀ ≤ C₂ := le_max_left _ _
  have hBS_le : B_S ≤ C₂ :=
    (le_mul_of_one_le_left hBS (le_max_left _ _)).trans (le_max_right _ _)
  have hKgt_le : K_gt * B_S ≤ C₂ :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hBS).trans (le_max_right _ _)
  have hC₂_nn : 0 ≤ C₂ := hM₀.trans hM₀_le
  rw [memParabolicHolderC2Beta_iff]
  refine ⟨hβ0, hβ1, hC₂_nn, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    refine ⟨(hu_bd z hz).trans hM₀_le, ?_, (hdt_bd z hz).trans hBS_le, fun i j ↦ ?_⟩
    · rw [norm_gradient_eq_norm_fderiv]; exact (hDu_bd z hz).trans hBS_le
    · rw [hessianMatrix_apply]
      have h1 := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1 (EuclideanSpace.single i 1))
        (EuclideanSpace.single j 1)
      have h2 := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fderiv ℝ (fun y ↦ u y z.2)) z.1) (EuclideanSpace.single i 1)
      rw [Real.norm_eq_abs, norm_euclideanSingle, mul_one] at h1
      rw [norm_euclideanSingle, mul_one] at h2
      exact ((h1.trans h2).trans (hD2_bd z hz)).trans hBS_le
  · intro z₁ h1 z₂ h2
    exact (hdt_h z₁ h1 z₂ h2).trans
      (mul_le_mul_of_nonneg_right hBS_le (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
  · intro z₁ h1 z₂ h2 i j
    rw [hessianMatrix_apply, hessianMatrix_apply]
    let D := fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1 -
      fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1
    have hsub : fderiv ℝ (fderiv ℝ (fun y ↦ u y z₁.2)) z₁.1
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
        fderiv ℝ (fderiv ℝ (fun y ↦ u y z₂.2)) z₂.1
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        D (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl
    rw [hsub]
    have h1' := ContinuousLinearMap.le_opNorm (D (EuclideanSpace.single i 1))
      (EuclideanSpace.single j 1)
    have h2' := ContinuousLinearMap.le_opNorm D (EuclideanSpace.single i 1)
    rw [Real.norm_eq_abs, norm_euclideanSingle, mul_one] at h1'
    rw [norm_euclideanSingle, mul_one] at h2'
    exact ((h1'.trans h2').trans (hD2_h z₁ h1 z₂ h2)).trans
      (mul_le_mul_of_nonneg_right hBS_le (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
  · intro x t₁ t₂ h1 h2
    rw [norm_gradient_sub_eq_norm_fderiv_sub]
    exact (hgt x h1.1 t₁ h1.2 t₂ h2.2).trans
      (mul_le_mul_of_nonneg_right hKgt_le (Real.rpow_nonneg (abs_nonneg _) _))
  · intro z hz
    exact ⟨(hcd z hz).of_le (by decide), (contDiffAt_space_of_uncurry (hcd z hz)).of_le (by decide)⟩

public section

/-! ### `C¹` to parabolic Hölder conversion -/

/-- Converts pointwise bounds on `u`, `∇_x u`, and `∂_t u` on a convex cylinder
`X × [-r^2, 0]` (`X ⊆ closedBall 0 r`) into a uniform `HolderBoundOn α` for every `α ∈ [0, 1]`. -/
lemma holderBoundOn_of_grad_dt_bound
    {X : Set (EuclideanSpace ℝ (Fin n))} {r α M : ℝ}
    (hr : 0 < r) (_hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hM : 0 ≤ M)
    (hX_sub : X ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) r) (hX_conv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf_sp : ∀ z ∈ X ×ˢ Icc (-r ^ 2) 0, DifferentiableAt ℝ (fun y ↦ f y z.2) z.1)
    (hf_tm : ∀ z ∈ X ×ˢ Icc (-r ^ 2) 0, DifferentiableAt ℝ (f z.1) z.2)
    (hf_bd : ∀ z ∈ X ×ˢ Icc (-r ^ 2) 0, |f z.1 z.2| ≤ M)
    (hDf_bd : ∀ z ∈ X ×ˢ Icc (-r ^ 2) 0, ‖fderiv ℝ (fun y ↦ f y z.2) z.1‖ ≤ M)
    (hdt_bd : ∀ z ∈ X ×ˢ Icc (-r ^ 2) 0, |deriv (f z.1) z.2| ≤ M) :
    HolderBoundOn α (X ×ˢ Icc (-r ^ 2) 0)
      (M * (1 + (3 * r) ^ (1 - α) + (3 * r) ^ (2 - α))) f := by
  let C_f : ℝ := M * (1 + (3 * r) ^ (1 - α) + (3 * r) ^ (2 - α))
  have h1_le : 1 ≤ 1 + (3 * r) ^ (1 - α) + (3 * r) ^ (2 - α) := by
    have h1 : 0 ≤ (3 * r) ^ (1 - α) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ (3 * r) ^ (2 - α) := Real.rpow_nonneg (by positivity) _
    linarith
  have hM_le : M ≤ C_f := le_mul_of_one_le_right hM h1_le
  have hCf_nn : 0 ≤ C_f := hM.trans hM_le
  refine ⟨hCf_nn, fun z hz ↦ (hf_bd z hz).trans hM_le, fun z₁ h1 z₂ h2 ↦ ?_⟩
  have hsp : |f z₁.1 z₁.2 - f z₂.1 z₁.2| ≤ M * ‖z₁.1 - z₂.1‖ := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun y ↦ f y z₁.2)
      (fun y hy ↦ hf_sp (y, z₁.2) ⟨hy, h1.2⟩)
      (fun y hy ↦ hDf_bd (y, z₁.2) ⟨hy, h1.2⟩) hX_conv h2.1 h1.1
    simpa only [Real.norm_eq_abs] using h
  have htm : |f z₂.1 z₁.2 - f z₂.1 z₂.2| ≤ M * |z₁.2 - z₂.2| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := f z₂.1)
      (fun t ht ↦ hf_tm (z₂.1, t) ⟨h2.1, ht⟩)
      (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hdt_bd (z₂.1, t) ⟨h2.1, ht⟩)
      (convex_Icc _ _) h2.2 h1.2
    simpa only [Real.norm_eq_abs] using h
  have hpd_le : parabolicDist z₁ z₂ ≤ 3 * r := by
    rw [parabolicDist_def]
    have hx1 : ‖z₁.1‖ ≤ r := mem_closedBall_zero_iff.mp (hX_sub h1.1)
    have hx2 : ‖z₂.1‖ ≤ r := mem_closedBall_zero_iff.mp (hX_sub h2.1)
    have hx : ‖z₁.1 - z₂.1‖ ≤ 2 * r := (norm_sub_le _ _).trans (by linarith)
    have ht_abs : |z₁.2 - z₂.2| ≤ r ^ 2 := abs_le.mpr
      ⟨by linarith [h1.2.1, h2.2.2], by linarith [h1.2.2, h2.2.1]⟩
    have hrt : Real.sqrt |z₁.2 - z₂.2| ≤ r :=
      (Real.sqrt_le_sqrt ht_abs).trans_eq (Real.sqrt_sq hr.le)
    linarith
  have hx_le : ‖z₁.1 - z₂.1‖ ≤ parabolicDist z₁ z₂ := by
    rw [parabolicDist_def]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have ht_le : |z₁.2 - z₂.2| ≤ parabolicDist z₁ z₂ ^ 2 := by
    have hrt : Real.sqrt |z₁.2 - z₂.2| ≤ parabolicDist z₁ z₂ := by
      rw [parabolicDist_def]; exact le_add_of_nonneg_left (norm_nonneg _)
    calc |z₁.2 - z₂.2| = (Real.sqrt |z₁.2 - z₂.2|) ^ 2 :=
          (Real.sq_sqrt (abs_nonneg _)).symm
      _ ≤ parabolicDist z₁ z₂ ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg |z₁.2 - z₂.2|]) hrt
  have htri : |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤
      M * (parabolicDist z₁ z₂ + parabolicDist z₁ z₂ ^ 2) := by
    have heq : f z₁.1 z₁.2 - f z₂.1 z₂.2 =
        (f z₁.1 z₁.2 - f z₂.1 z₁.2) + (f z₂.1 z₁.2 - f z₂.1 z₂.2) := by ring
    rw [heq]
    calc _ ≤ |f z₁.1 z₁.2 - f z₂.1 z₁.2| + |f z₂.1 z₁.2 - f z₂.1 z₂.2| := abs_add_le _ _
      _ ≤ M * ‖z₁.1 - z₂.1‖ + M * |z₁.2 - z₂.2| := add_le_add hsp htm
      _ ≤ M * parabolicDist z₁ z₂ + M * parabolicDist z₁ z₂ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hx_le hM) (mul_le_mul_of_nonneg_left ht_le hM)
      _ = M * (parabolicDist z₁ z₂ + parabolicDist z₁ z₂ ^ 2) := by ring
  by_cases hd0 : parabolicDist z₁ z₂ = 0
  · rw [hd0] at htri
    have h0 : |f z₁.1 z₁.2 - f z₂.1 z₂.2| ≤ 0 := by simpa using htri
    exact h0.trans (mul_nonneg hCf_nn (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
  · have hdp : 0 < parabolicDist z₁ z₂ :=
      lt_of_le_of_ne (parabolicDist_nonneg _ _) (Ne.symm hd0)
    have hd1 : parabolicDist z₁ z₂ ≤ (3 * r) ^ (1 - α) * parabolicDist z₁ z₂ ^ α := by
      calc parabolicDist z₁ z₂
          = parabolicDist z₁ z₂ ^ (1 - α) * parabolicDist z₁ z₂ ^ α := by
              rw [← Real.rpow_add hdp]; simp
        _ ≤ (3 * r) ^ (1 - α) * parabolicDist z₁ z₂ ^ α :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hdp.le hpd_le (by linarith)) (Real.rpow_nonneg hdp.le _)
    have hd2 : parabolicDist z₁ z₂ ^ 2 ≤ (3 * r) ^ (2 - α) * parabolicDist z₁ z₂ ^ α := by
      calc parabolicDist z₁ z₂ ^ 2
          = parabolicDist z₁ z₂ ^ (2 - α) * parabolicDist z₁ z₂ ^ α := by
              rw [← Real.rpow_add hdp, show 2 - α + α = (2 : ℝ) by ring, Real.rpow_two]
        _ ≤ (3 * r) ^ (2 - α) * parabolicDist z₁ z₂ ^ α :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow hdp.le hpd_le (by linarith)) (Real.rpow_nonneg hdp.le _)
    calc |f z₁.1 z₁.2 - f z₂.1 z₂.2|
        ≤ M * ((3 * r) ^ (1 - α) * parabolicDist z₁ z₂ ^ α +
            (3 * r) ^ (2 - α) * parabolicDist z₁ z₂ ^ α) :=
          htri.trans (mul_le_mul_of_nonneg_left (add_le_add hd1 hd2) hM)
      _ = M * ((3 * r) ^ (1 - α) + (3 * r) ^ (2 - α)) * parabolicDist z₁ z₂ ^ α := by ring
      _ ≤ C_f * parabolicDist z₁ z₂ ^ α :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hM)
            (Real.rpow_nonneg hdp.le _)

/-- Converts a space-time `C¹` bound `|f| ≤ M`, `‖fderiv (uncurry f)‖ ≤ M` on a convex cylinder
`X × [-r^2, 0]` (`X ⊆ closedBall 0 r`) into a uniform `HolderBoundOn α` for every `α ∈ [0, 1]`. -/
lemma holderBoundOn_of_c1_bound
    {X : Set (EuclideanSpace ℝ (Fin n))} {r α M : ℝ}
    (hr : 0 < r) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hM : 0 ≤ M)
    (hX_sub : X ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) r) (hX_conv : Convex ℝ X)
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hf_diff : ∀ z ∈ X ×ˢ Icc (-r ^ 2) 0, DifferentiableAt ℝ (uncurry f) z)
    (hf_bd : ∀ z ∈ X ×ˢ Icc (-r ^ 2) 0, |f z.1 z.2| ≤ M)
    (hDf_bd : ∀ z ∈ X ×ˢ Icc (-r ^ 2) 0, ‖fderiv ℝ (uncurry f) z‖ ≤ M) :
    HolderBoundOn α (X ×ˢ Icc (-r ^ 2) 0)
      (M * (1 + (3 * r) ^ (1 - α) + (3 * r) ^ (2 - α))) f :=
  holderBoundOn_of_grad_dt_bound hr hα₀ hα₁ hM hX_sub hX_conv
    (fun z hz ↦ (fderiv_space_le_uncurry (hf_diff z hz)).1)
    (fun z hz ↦ (deriv_time_le_uncurry (hf_diff z hz)).1)
    hf_bd
    (fun z hz ↦ (fderiv_space_le_uncurry (hf_diff z hz)).2.trans (hDf_bd z hz))
    (fun z hz ↦ (deriv_time_le_uncurry (hf_diff z hz)).2.trans (hDf_bd z hz))

/-! ### Rescaled quasilinear gradient Hölder estimates -/

/-- Rescaled interior quasilinear gradient Hölder estimate on `parCyl (r_out / 4)` from PDE
hypotheses on `parCyl r_out`. -/
private lemma quasilinear_interior_grad_holder_radius (hn : 0 < n)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2))
    {r_out lam Lam M₁ M_F : ℝ} (hr : 0 < r_out) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hM₁ : 0 ≤ M₁) (hMF : 0 ≤ M_F) :
    ∃ γ C_γ : ℝ, 0 < γ ∧ γ < 1 ∧ 0 ≤ C_γ ∧
      ∀ (u F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        (∀ z ∈ parCyl r_out, ContDiffAt ℝ 3 (uncurry u) z) →
        (∀ z ∈ parCyl r_out, DifferentiableAt ℝ (uncurry F) z) →
        (∀ z ∈ parCyl r_out,
          IsUniformlyParabolicMatrix lam Lam
            (a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1))) →
        (∀ z ∈ parCyl r_out,
          deriv (u z.1) z.2 =
            (∑ i, ∑ j, a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i j *
              hessianMatrix (fun y ↦ u y z.2) z.1 i j) +
            b z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) + F z.1 z.2) →
        (∀ z ∈ parCyl r_out, |u z.1 z.2| ≤ M₁ ∧ ‖gradient (fun y ↦ u y z.2) z.1‖ ≤ M₁) →
        (∀ z ∈ parCyl r_out, ‖fderiv ℝ (uncurry F) z‖ ≤ M_F) →
        ∀ z₁ ∈ parCyl (r_out / 4), ∀ z₂ ∈ parCyl (r_out / 4),
          ‖gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1‖ ≤
            C_γ * parabolicDist z₁ z₂ ^ γ := by
  let a_sc : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ := fun y z p ↦ a (r_out • y) z (r_out⁻¹ • p)
  let b_sc : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y z p ↦ r_out ^ 2 * b (r_out • y) z (r_out⁻¹ • p)
  have ha_sc_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a_sc q.1 q.2.1 q.2.2 i j) :=
    fun i j ↦ (ha_sm i j).comp (contDiff_scale_jet r_out)
  have hb_sc_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_sc q.1 q.2.1 q.2.2) :=
    contDiff_const.mul (hb_sm.comp (contDiff_scale_jet r_out))
  obtain ⟨L_a, hLa_nn, hLa_bd⟩ := exists_matrix_fderiv_bound_on_box (r := r_out) (M₁ := M₁) ha_sc_sm
  obtain ⟨L_b, hLb_nn, hLb_bd⟩ := exists_fderiv_bound_on_box (r := r_out) (M₁ := M₁) hb_sc_sm
  obtain ⟨γ, C₀, hγ0, hγ1, hC₀_nn, hint⟩ :=
    quasilinear_interior_grad_holder (n := n) hn hlam hLam
      (M₁ := r_out * M₁) (L_a := L_a) (L_b := L_b) (L_F := r_out ^ 3 * M_F)
      (mul_nonneg hr.le hM₁) hLa_nn hLb_nn (by positivity)
  refine ⟨γ, r_out⁻¹ * r_out⁻¹ ^ γ * C₀, hγ0, hγ1, by positivity,
    fun u F hu_cd hF_diff hellip hpde hu_bd hF_bd z₁ h1 z₂ h2 ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ u (r_out • y) (r_out ^ 2 * s)
  let F_sc : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ r_out ^ 2 * F (r_out • y) (r_out ^ 2 * s)
  have hmem : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0,
      (r_out • z.1, r_out ^ 2 * z.2) ∈ parCyl r_out := fun z hz ↦ by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, ⟨?_, ?_⟩⟩
    · rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz.1).le hr.le).trans_eq (mul_one _)
    · nlinarith [hz.2.1, sq_nonneg r_out]
    · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r_out) hz.2.2
  have hgrad_v : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0,
      gradient (fun y ↦ v y z.2) z.1 =
        r_out • gradient (fun y ↦ u y (r_out ^ 2 * z.2)) (r_out • z.1) := fun z hz ↦
    gradient_scale ((contDiffAt_space_of_uncurry (hu_cd _ (hmem z hz))).differentiableAt
      (by decide))
  have hjet_eq : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0,
      r_out⁻¹ • gradient (fun y ↦ v y z.2) z.1 =
        gradient (fun y ↦ u y (r_out ^ 2 * z.2)) (r_out • z.1) := fun z hz ↦ by
    rw [hgrad_v z hz, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hbox : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ t ∈ Ioo (-1 : ℝ) 0,
      (x, v x t, gradient (fun y ↦ v y t) x) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
          Icc (-M₁) M₁ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r_out * M₁) :=
      fun x hx t ht ↦ by
    have hz : (x, t) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0 :=
      ⟨hx, Ioo_subset_Icc_self ht⟩
    have hbd := hu_bd _ (hmem (x, t) hz)
    refine ⟨mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hx).le,
      abs_le.mp hbd.1, mem_closedBall_zero_iff.mpr ?_⟩
    rw [hgrad_v (x, t) hz, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left hbd.2 hr.le
  have hres := hint (a := a_sc) (b := b_sc) (F := F_sc) (u := v)
    (fun z hz ↦ contDiffAt_scale (hu_cd _ (hmem z hz)))
    (fun x hx t ht ↦ by
      have hz : (x, t) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0 :=
        ⟨hx, Ioo_subset_Icc_self ht⟩
      dsimp only [a_sc]; rw [hjet_eq (x, t) hz]
      exact hellip _ (hmem (x, t) hz))
    (fun x _ t _ i j ↦ (ha_sc_sm i j).differentiable (by decide) _)
    (fun x hx t ht i j ↦ (hLa_bd i j _ (hbox x hx t ht)).2)
    (fun x _ t _ ↦ hb_sc_sm.differentiable (by decide) _)
    (fun x hx t ht ↦ (hLb_bd _ (hbox x hx t ht)).2)
    (fun x hx t ht ↦ by
      have hz := hmem (x, t) ⟨hx, Ioo_subset_Icc_self ht⟩
      exact (fderiv_comp_scale_bound hr hMF (hF_diff _ hz) (hF_bd _ hz)).1)
    (fun x hx t ht ↦ by
      have hz := hmem (x, t) ⟨hx, Ioo_subset_Icc_self ht⟩
      exact (fderiv_comp_scale_bound hr hMF (hF_diff _ hz) (hF_bd _ hz)).2)
    (fun x hx t ht ↦ by
      have hz_in : (x, t) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0 :=
        ⟨hx, Ioo_subset_Icc_self ht⟩
      have hz := hmem (x, t) hz_in
      have hcd := hu_cd _ hz
      have hdt := deriv_time_scale (u := u) (y := x) (s := t) (r := r_out)
        ((contDiffAt_time_of_uncurry hcd).differentiableAt (by decide))
      have hhe := fun i j ↦ hessian_scale (u := u) (y := x) (s := t) (r := r_out)
        ((contDiffAt_space_of_uncurry hcd).of_le (by decide)) i j
      dsimp only [v, a_sc, b_sc, F_sc]
      rw [hdt, hjet_eq (x, t) hz_in]
      simp_rw [hhe]
      have hsum : (∑ i, ∑ j, a (r_out • x) (u (r_out • x) (r_out ^ 2 * t))
            (gradient (fun y ↦ u y (r_out ^ 2 * t)) (r_out • x)) i j *
            (r_out ^ 2 * hessianMatrix (fun z ↦ u z (r_out ^ 2 * t)) (r_out • x) i j)) =
          r_out ^ 2 * ∑ i, ∑ j, a (r_out • x) (u (r_out • x) (r_out ^ 2 * t))
            (gradient (fun y ↦ u y (r_out ^ 2 * t)) (r_out • x)) i j *
            hessianMatrix (fun z ↦ u z (r_out ^ 2 * t)) (r_out • x) i j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsum, hpde _ hz]; ring)
    (fun x hx t ht ↦ by
      have hz : (x, t) ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0 := ⟨hx, ht⟩
      rw [hgrad_v (x, t) hz, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left (hu_bd _ (hmem (x, t) hz)).2 hr.le)
  let w₁ : EuclideanSpace ℝ (Fin n) × ℝ := (r_out⁻¹ • z₁.1, z₁.2 / r_out ^ 2)
  let w₂ : EuclideanSpace ℝ (Fin n) × ℝ := (r_out⁻¹ • z₂.1, z₂.2 / r_out ^ 2)
  have hw_mem : ∀ z ∈ parCyl (r_out / 4),
      (r_out⁻¹ • z.1, z.2 / r_out ^ 2) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2) ×ˢ Icc (-1 / 4 : ℝ) 0 := fun z hz ↦ by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, ⟨?_, ?_⟩⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr]
      linarith [mem_closedBall_zero_iff.mp hz.1]
    · rw [le_div_iff₀ (sq_pos_of_pos hr)]; nlinarith [hz.2.1, sq_nonneg r_out]
    · exact div_nonpos_of_nonpos_of_nonneg hz.2.2 (sq_nonneg r_out)
  have hw_ball : ∀ z ∈ parCyl (r_out / 4),
      (r_out⁻¹ • z.1, z.2 / r_out ^ 2) ∈
        ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Icc (-1 : ℝ) 0 := fun z hz ↦ by
    have h := hw_mem z hz
    exact ⟨mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp h.1).trans_lt (by norm_num)),
      ⟨by linarith [h.2.1], h.2.2⟩⟩
  have hsc₁ : (r_out • w₁.1, r_out ^ 2 * w₁.2) = z₁ := by
    apply Prod.ext
    · dsimp only [w₁]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    · dsimp only [w₁]; field_simp [hr.ne']
  have hsc₂ : (r_out • w₂.1, r_out ^ 2 * w₂.2) = z₂ := by
    apply Prod.ext
    · dsimp only [w₂]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    · dsimp only [w₂]; field_simp [hr.ne']
  have hdist : parabolicDist w₁ w₂ = r_out⁻¹ * parabolicDist z₁ z₂ := by
    have h := parabolicDist_scale hr w₁ w₂
    rw [hsc₁, hsc₂] at h
    rw [h, inv_mul_cancel_left₀ hr.ne']
  have hgv₁ : gradient (fun y ↦ v y w₁.2) w₁.1 = r_out • gradient (fun y ↦ u y z₁.2) z₁.1 := by
    have h := hgrad_v w₁ (hw_ball z₁ h1)
    have h1x : r_out • w₁.1 = z₁.1 := congrArg Prod.fst hsc₁
    have h1t : r_out ^ 2 * w₁.2 = z₁.2 := congrArg Prod.snd hsc₁
    rwa [h1x, h1t] at h
  have hgv₂ : gradient (fun y ↦ v y w₂.2) w₂.1 = r_out • gradient (fun y ↦ u y z₂.2) z₂.1 := by
    have h := hgrad_v w₂ (hw_ball z₂ h2)
    have h2x : r_out • w₂.1 = z₂.1 := congrArg Prod.fst hsc₂
    have h2t : r_out ^ 2 * w₂.2 = z₂.2 := congrArg Prod.snd hsc₂
    rwa [h2x, h2t] at h
  have hbd := hres w₁ (hw_mem z₁ h1) w₂ (hw_mem z₂ h2)
  rw [hgv₁, hgv₂, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, hdist,
    Real.mul_rpow (inv_nonneg.mpr hr.le) (parabolicDist_nonneg _ _)] at hbd
  have hle := (le_inv_mul_iff₀ hr).mpr hbd
  linarith

/-- Rescaled half-space quasilinear gradient Hölder estimate on `halfParCyl hn (r_out / 4)` from
PDE hypotheses on `halfParCyl hn r_out`, extended continuously up to `{x_{n-1} = 0}`. -/
private lemma quasilinear_halfSpace_grad_holder_radius (hn : 0 < n)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2))
    {r_out lam Lam M₁ M_F : ℝ} (hr : 0 < r_out) (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (hM₁ : 0 ≤ M₁) (hMF : 0 ≤ M_F) :
    ∃ β C_β : ℝ, 0 < β ∧ β < 1 ∧ 0 ≤ C_β ∧
      ∀ (u F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        (∀ z ∈ halfParCyl hn r_out, ContDiffAt ℝ 3 (uncurry u) z) →
        (∀ z ∈ halfParCyl hn r_out,
          z.1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 → u z.1 z.2 = 0) →
        (∀ z ∈ halfParCyl hn r_out, DifferentiableAt ℝ (uncurry F) z) →
        (∀ z ∈ halfParCyl hn r_out,
          IsUniformlyParabolicMatrix lam Lam
            (a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1))) →
        (∀ z ∈ halfParCyl hn r_out,
          deriv (u z.1) z.2 =
            (∑ i, ∑ j, a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i j *
              hessianMatrix (fun y ↦ u y z.2) z.1 i j) +
            b z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) + F z.1 z.2) →
        (∀ z ∈ halfParCyl hn r_out, |u z.1 z.2| ≤ M₁ ∧ ‖gradient (fun y ↦ u y z.2) z.1‖ ≤ M₁) →
        (∀ z ∈ halfParCyl hn r_out, |F z.1 z.2| ≤ M_F ∧ ‖fderiv ℝ (uncurry F) z‖ ≤ M_F) →
        ∀ z₁ ∈ halfParCyl hn (r_out / 4), ∀ z₂ ∈ halfParCyl hn (r_out / 4),
          ‖gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1‖ ≤
            C_β * parabolicDist z₁ z₂ ^ β := by
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let a_sc : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →
      Matrix (Fin n) (Fin n) ℝ := fun y z p ↦ a (r_out • y) z (r_out⁻¹ • p)
  let b_sc : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y z p ↦ r_out ^ 2 * b (r_out • y) z (r_out⁻¹ • p)
  have ha_sc_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a_sc q.1 q.2.1 q.2.2 i j) :=
    fun i j ↦ (ha_sm i j).comp (contDiff_scale_jet r_out)
  have hb_sc_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_sc q.1 q.2.1 q.2.2) :=
    contDiff_const.mul (hb_sm.comp (contDiff_scale_jet r_out))
  obtain ⟨L_a, hLa_nn, hLa_bd⟩ := exists_matrix_fderiv_bound_on_box (r := r_out) (M₁ := M₁) ha_sc_sm
  obtain ⟨L_b, hLb_nn, hLb_bd⟩ := exists_fderiv_bound_on_box (r := r_out) (M₁ := M₁) hb_sc_sm
  obtain ⟨β, C₀, hβ0, hβ1, hC₀_nn, hhs⟩ :=
    quasilinear_halfSpace_grad_holder (n := n) hn hlam hLam
      (M₁ := r_out * M₁) (L_a := L_a) (L_b := L_b) (L_F := r_out ^ 3 * M_F)
      (B₀ := L_b + r_out ^ 2 * M_F)
      (mul_nonneg hr.le hM₁) hLa_nn hLb_nn (by positivity) (by positivity)
  refine ⟨β, r_out⁻¹ * r_out⁻¹ ^ β * C₀, hβ0, hβ1, by positivity,
    fun u F hu_cd hu_zero hF_diff hellip hpde hu_bd hF_bd z₁ h1 z₂ h2 ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ u (r_out • y) (r_out ^ 2 * s)
  let F_sc : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ r_out ^ 2 * F (r_out • y) (r_out ^ 2 * s)
  have hmem : ∀ z ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ {y | 0 ≤ y i_last}) ×ˢ
      Icc (-1 : ℝ) 0, (r_out • z.1, r_out ^ 2 * z.2) ∈ halfParCyl hn r_out := fun z hz ↦ by
    refine ⟨⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz.1.1).le hr.le).trans_eq (mul_one _)
    · change 0 ≤ r_out * z.1 i_last; exact mul_nonneg hr.le hz.1.2
    · nlinarith [hz.2.1, sq_nonneg r_out]
    · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r_out) hz.2.2
  have hgrad_v : ∀ z ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ {y | 0 ≤ y i_last}) ×ˢ
      Icc (-1 : ℝ) 0,
      gradient (fun y ↦ v y z.2) z.1 =
        r_out • gradient (fun y ↦ u y (r_out ^ 2 * z.2)) (r_out • z.1) := fun z hz ↦
    gradient_scale ((contDiffAt_space_of_uncurry (hu_cd _ (hmem z hz))).differentiableAt
      (by decide))
  have hjet_eq : ∀ z ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ {y | 0 ≤ y i_last}) ×ˢ
      Icc (-1 : ℝ) 0,
      r_out⁻¹ • gradient (fun y ↦ v y z.2) z.1 =
        gradient (fun y ↦ u y (r_out ^ 2 * z.2)) (r_out • z.1) := fun z hz ↦ by
    rw [hgrad_v z hz, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hbox : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ {y | 0 < y i_last},
      ∀ t ∈ Ioo (-1 : ℝ) 0, (x, v x t, gradient (fun y ↦ v y t) x) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
          Icc (-M₁) M₁ ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) (r_out * M₁) :=
      fun x hx t ht ↦ by
    have hz : (x, t) ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ {y | 0 ≤ y i_last}) ×ˢ
        Icc (-1 : ℝ) 0 := ⟨⟨hx.1, show 0 ≤ x i_last from le_of_lt hx.2⟩, Ioo_subset_Icc_self ht⟩
    have hbd := hu_bd _ (hmem (x, t) hz)
    refine ⟨mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hx.1).le,
      abs_le.mp hbd.1, mem_closedBall_zero_iff.mpr ?_⟩
    rw [hgrad_v (x, t) hz, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_mul_of_nonneg_left hbd.2 hr.le
  have hres_pos := hhs (a := a_sc) (b := b_sc) (F := F_sc) (u := v)
    (fun z hz ↦ (contDiffAt_scale (hu_cd _ (hmem z hz))).continuousAt.continuousWithinAt)
    (fun z hz ↦ contDiffAt_scale (hu_cd _
      (hmem z ⟨⟨hz.1.1, show 0 ≤ z.1 i_last from le_of_lt hz.1.2⟩, hz.2⟩)))
    (fun x hx hx0 t ht ↦ by
      have hz := hmem (x, t) ⟨⟨hx, hx0.ge⟩, ht⟩
      exact hu_zero _ hz (by change r_out * x i_last = 0; rw [hx0, mul_zero]))
    (fun x hx t ht ↦ by
      have hz : (x, t) ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ {y | 0 ≤ y i_last}) ×ˢ
          Icc (-1 : ℝ) 0 := ⟨⟨hx.1, show 0 ≤ x i_last from le_of_lt hx.2⟩, Ioo_subset_Icc_self ht⟩
      dsimp only [a_sc]; rw [hjet_eq (x, t) hz]
      exact hellip _ (hmem (x, t) hz))
    (fun x _ t _ i j ↦ (ha_sc_sm i j).differentiable (by decide) _)
    (fun x hx t ht i j ↦ (hLa_bd i j _ (hbox x hx t ht)).2)
    (fun x _ t _ ↦ hb_sc_sm.differentiable (by decide) _)
    (fun x hx t ht ↦ (hLb_bd _ (hbox x hx t ht)).2)
    (fun x hx t ht ↦ by
      have hz := hmem (x, t) ⟨⟨hx.1, show 0 ≤ x i_last from le_of_lt hx.2⟩, Ioo_subset_Icc_self ht⟩
      exact (fderiv_comp_scale_bound hr hMF (hF_diff _ hz) (hF_bd _ hz).2).1)
    (fun x hx t ht ↦ by
      have hz := hmem (x, t) ⟨⟨hx.1, show 0 ≤ x i_last from le_of_lt hx.2⟩, Ioo_subset_Icc_self ht⟩
      exact (fderiv_comp_scale_bound hr hMF (hF_diff _ hz) (hF_bd _ hz).2).2)
    (fun x hx t ht ↦ by
      have hz_in : (x, t) ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ {y | 0 ≤ y i_last}) ×ˢ
          Icc (-1 : ℝ) 0 := ⟨⟨hx.1, show 0 ≤ x i_last from le_of_lt hx.2⟩, Ioo_subset_Icc_self ht⟩
      have hz := hmem (x, t) hz_in
      have hcd := hu_cd _ hz
      have hdt := deriv_time_scale (u := u) (y := x) (s := t) (r := r_out)
        ((contDiffAt_time_of_uncurry hcd).differentiableAt (by decide))
      have hhe := fun i j ↦ hessian_scale (u := u) (y := x) (s := t) (r := r_out)
        ((contDiffAt_space_of_uncurry hcd).of_le (by decide)) i j
      dsimp only [v, a_sc, b_sc, F_sc]
      rw [hdt, hjet_eq (x, t) hz_in]
      simp_rw [hhe]
      have hsum : (∑ i, ∑ j, a (r_out • x) (u (r_out • x) (r_out ^ 2 * t))
            (gradient (fun y ↦ u y (r_out ^ 2 * t)) (r_out • x)) i j *
            (r_out ^ 2 * hessianMatrix (fun z ↦ u z (r_out ^ 2 * t)) (r_out • x) i j)) =
          r_out ^ 2 * ∑ i, ∑ j, a (r_out • x) (u (r_out • x) (r_out ^ 2 * t))
            (gradient (fun y ↦ u y (r_out ^ 2 * t)) (r_out • x)) i j *
            hessianMatrix (fun z ↦ u z (r_out ^ 2 * t)) (r_out • x) i j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsum, hpde _ hz]; ring)
    (fun x hx t ht ↦ by
      have hz := hmem (x, t) ⟨⟨hx.1, show 0 ≤ x i_last from le_of_lt hx.2⟩, Ioo_subset_Icc_self ht⟩
      have hb1 := (hLb_bd _ (hbox x hx t ht)).1
      have hF1 : |F_sc x t| ≤ r_out ^ 2 * M_F := by
        dsimp only [F_sc]; rw [abs_mul, abs_of_nonneg (sq_nonneg r_out)]
        exact mul_le_mul_of_nonneg_left (hF_bd _ hz).1 (sq_nonneg r_out)
      exact (abs_add_le _ _).trans (add_le_add hb1 hF1))
    (fun x hx t ht ↦ by
      have hz : (x, t) ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ {y | 0 ≤ y i_last}) ×ˢ
          Icc (-1 : ℝ) 0 := ⟨⟨hx.1, show 0 ≤ x i_last from le_of_lt hx.2⟩, ht⟩
      rw [hgrad_v (x, t) hz, norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_mul_of_nonneg_left (hu_bd _ (hmem (x, t) hz)).2 hr.le)
  -- Extend from `{0 < y i_last}` to `{0 ≤ y i_last}` by continuity along interior rays.
  have hres_cl : ∀ w₁ ∈ halfParCyl hn (1 / 4), ∀ w₂ ∈ halfParCyl hn (1 / 4),
      ‖gradient (fun y ↦ v y w₁.2) w₁.1 - gradient (fun y ↦ v y w₂.2) w₂.1‖ ≤
        C₀ * parabolicDist w₁ w₂ ^ β := by
    intro w₁ hw₁ w₂ hw₂
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i_last 1
    let seq : (EuclideanSpace ℝ (Fin n) × ℝ) → ℕ → (EuclideanSpace ℝ (Fin n) × ℝ) :=
      fun w k ↦ ((1 - 1 / ((k : ℝ) + 2)) • w.1 + (1 / (4 * ((k : ℝ) + 2))) • e, w.2)
    have hseq_mem : ∀ w ∈ halfParCyl hn (1 / 4), ∀ k : ℕ,
        seq w k ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 4) ∩ {y | 0 < y i_last}) ×ˢ
          Icc (-1 / 16 : ℝ) 0 := fun w hw k ↦ by
      have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have h1m : 0 ≤ 1 - 1 / ((k : ℝ) + 2) := by
        rw [sub_nonneg, div_le_one hk]; linarith
      refine ⟨⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩, ⟨?_, hw.2.2⟩⟩
      · calc ‖(1 - 1 / ((k : ℝ) + 2)) • w.1 + (1 / (4 * ((k : ℝ) + 2))) • e‖
            ≤ ‖(1 - 1 / ((k : ℝ) + 2)) • w.1‖ + ‖(1 / (4 * ((k : ℝ) + 2))) • e‖ := norm_add_le _ _
          _ = (1 - 1 / ((k : ℝ) + 2)) * ‖w.1‖ + (1 / (4 * ((k : ℝ) + 2))) * 1 := by
              rw [norm_smul, Real.norm_of_nonneg h1m, norm_smul,
                Real.norm_of_nonneg (by positivity), norm_euclideanSingle]
          _ ≤ (1 - 1 / ((k : ℝ) + 2)) * (1 / 4) + 1 / (4 * ((k : ℝ) + 2)) := by
              have hnw : ‖w.1‖ ≤ 1 / 4 := mem_closedBall_zero_iff.mp hw.1.1
              linarith [mul_le_mul_of_nonneg_left hnw h1m]
          _ = 1 / 4 := by field_simp [hk.ne']; ring
      · change 0 < (1 - 1 / ((k : ℝ) + 2)) * w.1 i_last + (1 / (4 * ((k : ℝ) + 2))) * e i_last
        have he1 : e i_last = 1 := by simp [e]
        rw [he1, mul_one]
        have hpos : 0 < 1 / (4 * ((k : ℝ) + 2)) := by positivity
        have hnn : 0 ≤ (1 - 1 / ((k : ℝ) + 2)) * w.1 i_last := mul_nonneg h1m hw.1.2
        linarith
      · linarith [hw.2.1]
    have hseq_tendsto : ∀ w : EuclideanSpace ℝ (Fin n) × ℝ,
        Tendsto (seq w) atTop (𝓝 w) := fun w ↦ by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun k : ℕ ↦ 1 - (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub h0
      have h2 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (4 * ((k : ℝ) + 2))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.const_mul_atTop (by norm_num)
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      have hx : Tendsto (fun k ↦ (seq w k).1) atTop (𝓝 w.1) := by
        simpa [seq] using (h1.smul (tendsto_const_nhds (x := w.1))).add
          (h2.smul (tendsto_const_nhds (x := EuclideanSpace.single i_last (1 : ℝ))))
      exact hx.prodMk_nhds tendsto_const_nhds
    have hgrad_cont : ∀ w ∈ halfParCyl hn (1 / 4),
        ContinuousAt (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
          gradient (fun y ↦ v y z.2) z.1) w := fun w hw ↦ by
      have hw_ball : w ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ {y | 0 ≤ y i_last}) ×ˢ
          Icc (-1 : ℝ) 0 :=
        ⟨⟨mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw.1.1).trans_lt (by norm_num)),
          hw.1.2⟩, ⟨by linarith [hw.2.1], hw.2.2⟩⟩
      have hcd : ContDiffAt ℝ 3 (uncurry v) w := contDiffAt_scale (hu_cd _ (hmem w hw_ball))
      have hev : ∀ᶠ z in 𝓝 w, DifferentiableAt ℝ (uncurry v) z :=
        (hcd.eventually (by decide : (3 : WithTop ℕ∞) ≠ ∞)).mono fun _ hz ↦
          hz.differentiableAt (by decide)
      have hfeq : (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
          gradient (fun y ↦ v y z.2) z.1) =ᶠ[𝓝 w]
          fun z ↦ ∑ j : Fin n, parDeriv1 (some j) v z.1 z.2 • EuclideanSpace.single j (1 : ℝ) :=
        hev.mono fun z hz ↦ gradient_eq_sum_parDeriv1 hz
      have hcsum : ContinuousAt
          (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦
            ∑ j : Fin n, parDeriv1 (some j) v z.1 z.2 • EuclideanSpace.single j (1 : ℝ)) w :=
        tendsto_finsetSum _ fun j _ ↦
          ((contDiffAt_parDeriv1 (k := 2) hcd (some j)).continuousAt).smul
            continuousAt_const
      exact hcsum.congr hfeq.symm
    have hpd_cont : Continuous (fun p : (EuclideanSpace ℝ (Fin n) × ℝ) ×
        (EuclideanSpace ℝ (Fin n) × ℝ) ↦ C₀ * parabolicDist p.1 p.2 ^ β) := by
      have hpd : Continuous (fun p : (EuclideanSpace ℝ (Fin n) × ℝ) ×
          (EuclideanSpace ℝ (Fin n) × ℝ) ↦ parabolicDist p.1 p.2) := by
        have heq : (fun p : (EuclideanSpace ℝ (Fin n) × ℝ) ×
            (EuclideanSpace ℝ (Fin n) × ℝ) ↦ parabolicDist p.1 p.2) =
            fun p ↦ ‖p.1.1 - p.2.1‖ + Real.sqrt |p.1.2 - p.2.2| := by
          ext p; exact parabolicDist_def p.1 p.2
        rw [heq]
        exact ((continuous_fst.comp continuous_fst).sub
            (continuous_fst.comp continuous_snd)).norm.add
          (((continuous_snd.comp continuous_fst).sub
            (continuous_snd.comp continuous_snd)).abs.sqrt)
      exact continuous_const.mul (hpd.rpow_const fun _ ↦ Or.inr hβ0.le)
    have hlhs : Tendsto (fun k ↦ ‖gradient (fun y ↦ v y (seq w₁ k).2) (seq w₁ k).1 -
        gradient (fun y ↦ v y (seq w₂ k).2) (seq w₂ k).1‖) atTop
        (𝓝 ‖gradient (fun y ↦ v y w₁.2) w₁.1 - gradient (fun y ↦ v y w₂.2) w₂.1‖) :=
      (((hgrad_cont w₁ hw₁).tendsto.comp (hseq_tendsto w₁)).sub
        ((hgrad_cont w₂ hw₂).tendsto.comp (hseq_tendsto w₂))).norm
    have hrhs : Tendsto (fun k ↦ C₀ * parabolicDist (seq w₁ k) (seq w₂ k) ^ β) atTop
        (𝓝 (C₀ * parabolicDist w₁ w₂ ^ β)) :=
      (hpd_cont.tendsto (w₁, w₂)).comp ((hseq_tendsto w₁).prodMk_nhds (hseq_tendsto w₂))
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun k ↦
      hres_pos (seq w₁ k) (hseq_mem w₁ hw₁ k) (seq w₂ k) (hseq_mem w₂ hw₂ k))
  let w₁ : EuclideanSpace ℝ (Fin n) × ℝ := (r_out⁻¹ • z₁.1, z₁.2 / r_out ^ 2)
  let w₂ : EuclideanSpace ℝ (Fin n) × ℝ := (r_out⁻¹ • z₂.1, z₂.2 / r_out ^ 2)
  have hw_mem : ∀ z ∈ halfParCyl hn (r_out / 4),
      (r_out⁻¹ • z.1, z.2 / r_out ^ 2) ∈ halfParCyl hn (1 / 4) := fun z hz ↦ by
    refine ⟨⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr]
      linarith [mem_closedBall_zero_iff.mp hz.1.1]
    · change 0 ≤ r_out⁻¹ * z.1 i_last; exact mul_nonneg (inv_nonneg.mpr hr.le) hz.1.2
    · rw [le_div_iff₀ (sq_pos_of_pos hr)]; nlinarith [hz.2.1, sq_nonneg r_out]
    · exact div_nonpos_of_nonpos_of_nonneg hz.2.2 (sq_nonneg r_out)
  have hw_ball : ∀ z ∈ halfParCyl hn (r_out / 4),
      (r_out⁻¹ • z.1, z.2 / r_out ^ 2) ∈
        (ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ {y | 0 ≤ y i_last}) ×ˢ Icc (-1 : ℝ) 0 :=
      fun z hz ↦ by
    have h := hw_mem z hz
    exact ⟨⟨mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp h.1.1).trans_lt (by norm_num)),
      h.1.2⟩, ⟨by linarith [h.2.1], h.2.2⟩⟩
  have hsc₁ : (r_out • w₁.1, r_out ^ 2 * w₁.2) = z₁ := by
    apply Prod.ext
    · dsimp only [w₁]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    · dsimp only [w₁]; field_simp [hr.ne']
  have hsc₂ : (r_out • w₂.1, r_out ^ 2 * w₂.2) = z₂ := by
    apply Prod.ext
    · dsimp only [w₂]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    · dsimp only [w₂]; field_simp [hr.ne']
  have hdist : parabolicDist w₁ w₂ = r_out⁻¹ * parabolicDist z₁ z₂ := by
    have h := parabolicDist_scale hr w₁ w₂
    rw [hsc₁, hsc₂] at h
    rw [h, inv_mul_cancel_left₀ hr.ne']
  have hgv₁ : gradient (fun y ↦ v y w₁.2) w₁.1 = r_out • gradient (fun y ↦ u y z₁.2) z₁.1 := by
    have h := hgrad_v w₁ (hw_ball z₁ h1)
    have h1x : r_out • w₁.1 = z₁.1 := congrArg Prod.fst hsc₁
    have h1t : r_out ^ 2 * w₁.2 = z₁.2 := congrArg Prod.snd hsc₁
    rwa [h1x, h1t] at h
  have hgv₂ : gradient (fun y ↦ v y w₂.2) w₂.1 = r_out • gradient (fun y ↦ u y z₂.2) z₂.1 := by
    have h := hgrad_v w₂ (hw_ball z₂ h2)
    have h2x : r_out • w₂.1 = z₂.1 := congrArg Prod.fst hsc₂
    have h2t : r_out ^ 2 * w₂.2 = z₂.2 := congrArg Prod.snd hsc₂
    rwa [h2x, h2t] at h
  have hbd := hres_cl w₁ (hw_mem z₁ h1) w₂ (hw_mem z₂ h2)
  rw [hgv₁, hgv₂, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, hdist,
    Real.mul_rpow (inv_nonneg.mpr hr.le) (parabolicDist_nonneg _ _)] at hbd
  have hle := (le_inv_mul_iff₀ hr).mpr hbd
  linarith

/-! ### Main interior and half-space quasilinear `C^{2,β}` theorems -/

/-- **Interior quasilinear parabolic `C^{2,β}` estimate**: for smooth `a, b`, `0 < r_in`,
`4 * r_in < r_out`, uniform parabolicity `(lam, Lam)`, and `C¹` bounds `(M₁, M_F)`, every smooth
solution `u` of `∂_t u = ∑ a_{ij}(x, u, ∇u) D²_{ij} u + b(x, u, ∇u) + F(x, t)` on `parCyl r_out`
satisfies uniform `MemParabolicHolderC2Beta β C₂ (parCyl r_in) u` and weight-`≤ 2`
`HolderBoundOn β` on `parCyl ((r_in + r_out / 4) / 2)`. -/
theorem quasilinear_interior_c2beta (hn : 0 < n)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2))
    {r_in r_out lam Lam M₁ M_F : ℝ}
    (hr_in : 0 < r_in) (hr_lt : 4 * r_in < r_out)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hM₁ : 0 ≤ M₁) (hMF : 0 ≤ M_F) :
    ∃ β C₂ B₂ : ℝ, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ 0 ≤ B₂ ∧
      ∀ (u F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        (∀ z ∈ parCyl r_out, ContDiffAt ℝ 3 (uncurry u) z) →
        (∀ z ∈ parCyl r_out, DifferentiableAt ℝ (uncurry F) z) →
        (∀ z ∈ parCyl r_out,
          IsUniformlyParabolicMatrix lam Lam
            (a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1))) →
        (∀ z ∈ parCyl r_out,
          deriv (u z.1) z.2 =
            (∑ i, ∑ j, a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i j *
              hessianMatrix (fun y ↦ u y z.2) z.1 i j) +
            b z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) + F z.1 z.2) →
        (∀ z ∈ parCyl r_out,
          |u z.1 z.2| ≤ M₁ ∧ ‖gradient (fun y ↦ u y z.2) z.1‖ ≤ M₁ ∧ |deriv (u z.1) z.2| ≤ M₁) →
        (∀ z ∈ parCyl r_out, |F z.1 z.2| ≤ M_F ∧ ‖fderiv ℝ (uncurry F) z‖ ≤ M_F) →
        MemParabolicHolderC2Beta β C₂ (parCyl r_in) u ∧
          ∀ L : List (Option (Fin n)), qbPWeight L ≤ 2 →
            HolderBoundOn β (parCyl ((r_in + r_out / 4) / 2)) B₂ (qbPDeriv L u) := by
  have hr_out : 0 < r_out := by linarith
  let r_q : ℝ := r_out / 4
  let r_mid : ℝ := (r_in + r_q) / 2
  have hr_q : 0 < r_q := by dsimp only [r_q]; linarith
  have hr_in_mid : r_in < r_mid := by dsimp only [r_mid, r_q]; linarith
  have hr_mid : 0 < r_mid := hr_in.trans hr_in_mid
  have hr_mid_q : r_mid < r_q := by dsimp only [r_mid, r_q]; linarith
  obtain ⟨γ, C_γ, hγ0, hγ1, hCγ_nn, hgrad⟩ :=
    quasilinear_interior_grad_holder_radius hn ha_sm hb_sm hr_out hlam hLam hM₁ hMF
  let α : ℝ≥0 := ⟨γ, hγ0.le⟩
  have hα_pos : 0 < α := by exact_mod_cast hγ0
  have hα_lt1 : α < 1 := by exact_mod_cast hγ1
  let K_mvt : ℝ := 1 + (3 * r_q) ^ (1 - γ) + (3 * r_q) ^ (2 - γ)
  have hKmvt_nn : 0 ≤ K_mvt := by
    dsimp only [K_mvt]
    have h1 : 0 ≤ (3 * r_q) ^ (1 - γ) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ (3 * r_q) ^ (2 - γ) := Real.rpow_nonneg (by positivity) _
    linarith
  let B_u : ℝ := max (M₁ * K_mvt) (max M₁ C_γ)
  have hBu_nn : 0 ≤ B_u := (mul_nonneg hM₁ hKmvt_nn).trans (le_max_left _ _)
  obtain ⟨M_a, hMa_nn, hMa⟩ :=
    exists_matrix_holder_comp_parJet hr_q hγ0.le hγ1.le hBu_nn ha_sm
  obtain ⟨M_b, hMb_nn, hMb⟩ :=
    holder_comp_parJet hr_q hγ0.le hγ1.le hBu_nn hb_sm
  obtain ⟨C_S, hCS_pos, hsch⟩ :=
    linear_schauder_interior_radii (n := n) hα_pos hα_lt1 hr_mid hr_mid_q hlam hLam hMa_nn
  let M_Fh : ℝ := M_F * K_mvt
  let B_S : ℝ := C_S * (M₁ + (M_b + M_Fh) + (M_b + M_Fh))
  have hBS_nn : 0 ≤ B_S := mul_nonneg hCS_pos.le (by positivity)
  let K_gt : ℝ := 2 + 2 / (r_mid - r_in) ^ (1 + γ)
  have hKgt_nn : 0 ≤ K_gt := by
    dsimp only [K_gt]
    have hpos : 0 < (r_mid - r_in) ^ (1 + γ) := Real.rpow_pos_of_pos (sub_pos.mpr hr_in_mid) _
    positivity
  let C₂ : ℝ := max M₁ (max 1 K_gt * B_S)
  let B_base : ℝ := max M₁ B_S
  let B₂ : ℝ := B_base * (1 + (3 * r_mid) ^ (1 - γ) + (3 * r_mid) ^ (2 - γ))
  have hC₂_nn : 0 ≤ C₂ := hM₁.trans (le_max_left _ _)
  have hBbase_nn : 0 ≤ B_base := hM₁.trans (le_max_left _ _)
  have hB₂_nn : 0 ≤ B₂ := by
    dsimp only [B₂]
    have h1 : 0 ≤ (3 * r_mid) ^ (1 - γ) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ (3 * r_mid) ^ (2 - γ) := Real.rpow_nonneg (by positivity) _
    exact mul_nonneg hBbase_nn (by linarith)
  refine ⟨γ, C₂, B₂, hγ0, hγ1, hC₂_nn, hB₂_nn,
    fun u F hu_cd hF_diff hellip hpde hu_bd hF_bd ↦ ?_⟩
  have hrq_le : r_q ≤ r_out := by dsimp only [r_q]; linarith
  have hsq_q : -r_out ^ 2 ≤ -r_q ^ 2 := by nlinarith
  have hsub_q : parCyl (n := n) r_q ⊆ parCyl (n := n) r_out := fun z hz ↦
    ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans hrq_le),
      ⟨hsq_q.trans hz.2.1, hz.2.2⟩⟩
  have hsq_mid : -r_q ^ 2 ≤ -r_mid ^ 2 := by nlinarith
  have hsub_mid_q : parCyl (n := n) r_mid ⊆ parCyl (n := n) r_q := fun z hz ↦
    ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans hr_mid_q.le),
      ⟨hsq_mid.trans hz.2.1, hz.2.2⟩⟩
  have hsq_in : -r_mid ^ 2 ≤ -r_in ^ 2 := by nlinarith
  have hsub_in_mid : parCyl (n := n) r_in ⊆ parCyl (n := n) r_mid := fun z hz ↦
    ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans hr_in_mid.le),
      ⟨hsq_in.trans hz.2.1, hz.2.2⟩⟩
  have hu_h : HolderBoundOn γ (parCyl r_q) B_u u :=
    (holderBoundOn_of_grad_dt_bound hr_q hγ0.le hγ1.le hM₁ Subset.rfl (convex_closedBall _ _)
      (fun z hz ↦ (contDiffAt_space_of_uncurry (hu_cd z (hsub_q hz))).differentiableAt (by decide))
      (fun z hz ↦ (contDiffAt_time_of_uncurry (hu_cd z (hsub_q hz))).differentiableAt (by decide))
      (fun z hz ↦ (hu_bd z (hsub_q hz)).1)
      (fun z hz ↦ by rw [← norm_gradient_eq_norm_fderiv]; exact (hu_bd z (hsub_q hz)).2.1)
      (fun z hz ↦ (hu_bd z (hsub_q hz)).2.2)).mono Subset.rfl (le_max_left _ _)
  have hgh := hgrad u F hu_cd hF_diff hellip hpde
    (fun z hz ↦ ⟨(hu_bd z hz).1, (hu_bd z hz).2.1⟩) (fun z hz ↦ (hF_bd z hz).2)
  have hDu_h : ∀ k : Fin n, HolderBoundOn γ (parCyl r_q) B_u (parDeriv1 (some k) u) := fun k ↦ by
    have hM₁_le : M₁ ≤ B_u := (le_max_left _ _).trans (le_max_right _ _)
    have hCγ_le : C_γ ≤ B_u := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨hBu_nn, fun z hz ↦ ?_, fun z₁ h1 z₂ h2 ↦ ?_⟩
    · rw [parDeriv1_some_eq_fderiv ((hu_cd z (hsub_q hz)).differentiableAt (by decide)) k]
      have h1 := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fun y ↦ u y z.2) z.1) (EuclideanSpace.single k 1)
      rw [Real.norm_eq_abs, norm_euclideanSingle, mul_one, ← norm_gradient_eq_norm_fderiv] at h1
      exact (h1.trans (hu_bd z (hsub_q hz)).2.1).trans hM₁_le
    · rw [parDeriv1_some_eq_fderiv ((hu_cd z₁ (hsub_q h1)).differentiableAt (by decide)) k,
        parDeriv1_some_eq_fderiv ((hu_cd z₂ (hsub_q h2)).differentiableAt (by decide)) k]
      let D := fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 - fderiv ℝ (fun y ↦ u y z₂.2) z₂.1
      have hsub : fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 (EuclideanSpace.single k 1) -
          fderiv ℝ (fun y ↦ u y z₂.2) z₂.1 (EuclideanSpace.single k 1) =
          D (EuclideanSpace.single k 1) := rfl
      rw [hsub]
      have h1' := ContinuousLinearMap.le_opNorm D (EuclideanSpace.single k 1)
      rw [Real.norm_eq_abs, norm_euclideanSingle, mul_one] at h1'
      have hD : ‖D‖ = ‖gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1‖ :=
        norm_gradient_sub_eq_norm_fderiv_sub.symm
      rw [hD] at h1'
      exact (h1'.trans (hgh z₁ h1 z₂ h2)).trans
        (mul_le_mul_of_nonneg_right hCγ_le (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
  have ha_h := hMa (parCyl r_q) Subset.rfl u
    (fun z hz ↦ (hu_cd z (hsub_q hz)).differentiableAt (by decide)) hu_h hDu_h
  have hb_h := hMb (parCyl r_q) Subset.rfl u
    (fun z hz ↦ (hu_cd z (hsub_q hz)).differentiableAt (by decide)) hu_h hDu_h
  have hF_h : HolderBoundOn γ (parCyl r_q) M_Fh F :=
    holderBoundOn_of_c1_bound hr_q hγ0.le hγ1.le hMF Subset.rfl (convex_closedBall _ _)
      (fun z hz ↦ hF_diff z (hsub_q hz))
      (fun z hz ↦ (hF_bd z (hsub_q hz)).1)
      (fun z hz ↦ (hF_bd z (hsub_q hz)).2)
  have hf_h : HolderBoundOn γ (parCyl r_q) (M_b + M_Fh)
      (fun x t ↦ b x (u x t) (gradient (fun y ↦ u y t) x) + F x t) := hb_h.add hF_h
  have hS := hsch
    (a := fun i j x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) i j)
    (b := fun _ _ _ ↦ 0) (c := fun _ _ ↦ 0)
    (f := fun x t ↦ b x (u x t) (gradient (fun y ↦ u y t) x) + F x t)
    (u := u) (M₀ := M₁) (M_f := M_b + M_Fh) (H_f := M_b + M_Fh)
    hM₁ (add_nonneg hMb_nn (mul_nonneg hMF hKmvt_nn)) (add_nonneg hMb_nn (mul_nonneg hMF hKmvt_nn))
    (fun z hz ↦ hu_cd z (hsub_q hz))
    (fun z hz ξ ↦ (isUniformlyParabolicMatrix_iff.mp (hellip z (hsub_q hz))).2.2.2 ξ)
    ha_h
    (fun _ ↦ (HolderBoundOn.zero γ (parCyl r_q)).mono Subset.rfl hMa_nn)
    ((HolderBoundOn.zero γ (parCyl r_q)).mono Subset.rfl hMa_nn)
    (fun z hz ↦ by
      have hp := hpde z (hsub_q hz)
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
      simp_rw [← hessianMatrix_apply]
      linarith)
    (fun z hz ↦ (hu_bd z (hsub_q hz)).1)
    hf_h.2.1 hf_h.2.2
  have hgt := grad_time_holder_on_parCyl hr_in_mid hγ0.le hBS_nn
    (fun z hz ↦ hu_cd z (hsub_q (hsub_mid_q hz))) hS.1 hS.2.2.2.2.1 hS.2.2.2.2.2
  have hc2 : MemParabolicHolderC2Beta γ C₂ (parCyl r_in) u :=
    memC2Beta_of_schauder_and_gradTime hγ0 hγ1 hM₁ hBS_nn hKgt_nn
      (fun z hz ↦ (hu_bd z (hsub_q (hsub_mid_q (hsub_in_mid hz)))).1)
      (fun z hz ↦ hS.1 z (hsub_in_mid hz))
      (fun z hz ↦ hS.2.1 z (hsub_in_mid hz))
      (fun z hz ↦ hS.2.2.1 z (hsub_in_mid hz))
      (fun z₁ h1 z₂ h2 ↦ hS.2.2.2.2.1 z₁ (hsub_in_mid h1) z₂ (hsub_in_mid h2))
      (fun z₁ h1 z₂ h2 ↦ hS.2.2.2.2.2 z₁ (hsub_in_mid h1) z₂ (hsub_in_mid h2))
      hgt
      (fun z hz ↦ hu_cd z (hsub_q (hsub_mid_q (hsub_in_mid hz))))
  have hwt := holderBoundOn_weight_le_two_of_schauder hr_mid hγ0.le hγ1.le hBbase_nn
    Subset.rfl (convex_closedBall _ _)
    (fun z hz ↦ (hu_cd z (hsub_q (hsub_mid_q hz))).of_le (by decide))
    (fun z hz ↦ (hu_bd z (hsub_q (hsub_mid_q hz))).1.trans (le_max_left _ _))
    (fun z hz ↦ (hS.1 z hz).trans (le_max_right _ _))
    (fun z hz ↦ (hS.2.1 z hz).trans (le_max_right _ _))
    (fun z hz ↦ (hS.2.2.1 z hz).trans (le_max_right _ _))
    (fun z₁ h1 z₂ h2 ↦ (hS.2.2.2.1 z₁ h1 z₂ h2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
    (fun z₁ h1 z₂ h2 ↦ (hS.2.2.2.2.1 z₁ h1 z₂ h2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
    (fun z₁ h1 z₂ h2 ↦ (hS.2.2.2.2.2 z₁ h1 z₂ h2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
  exact ⟨hc2, hwt⟩

/-- **Half-space quasilinear parabolic `C^{2,β}` estimate**: for smooth `a, b`, `0 < r_in`,
`4 * r_in < r_out`, uniform parabolicity `(lam, Lam)`, and `C¹` bounds `(M₁, M_F)`, every smooth
solution `u` of `∂_t u = ∑ a_{ij}(x, u, ∇u) D²_{ij} u + b(x, u, ∇u) + F(x, t)` on
`halfParCyl hn r_out` vanishing on `{x_{n-1} = 0}` satisfies uniform
`MemParabolicHolderC2Beta β C₂ (halfParCyl hn r_in) u` and weight-`≤ 2` `HolderBoundOn β` on
`halfParCyl hn ((r_in + r_out / 4) / 2)`. -/
theorem quasilinear_halfSpace_c2beta (hn : 0 < n)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2))
    {r_in r_out lam Lam M₁ M_F : ℝ}
    (hr_in : 0 < r_in) (hr_lt : 4 * r_in < r_out)
    (hlam : 0 < lam) (hLam : lam ≤ Lam) (hM₁ : 0 ≤ M₁) (hMF : 0 ≤ M_F) :
    ∃ β C₂ B₂ : ℝ, 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧ 0 ≤ B₂ ∧
      ∀ (u F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        (∀ z ∈ halfParCyl hn r_out, ContDiffAt ℝ 3 (uncurry u) z) →
        (∀ z ∈ halfParCyl hn r_out,
          z.1 ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 0 → u z.1 z.2 = 0) →
        (∀ z ∈ halfParCyl hn r_out, DifferentiableAt ℝ (uncurry F) z) →
        (∀ z ∈ halfParCyl hn r_out,
          IsUniformlyParabolicMatrix lam Lam
            (a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1))) →
        (∀ z ∈ halfParCyl hn r_out,
          deriv (u z.1) z.2 =
            (∑ i, ∑ j, a z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) i j *
              hessianMatrix (fun y ↦ u y z.2) z.1 i j) +
            b z.1 (u z.1 z.2) (gradient (fun y ↦ u y z.2) z.1) + F z.1 z.2) →
        (∀ z ∈ halfParCyl hn r_out,
          |u z.1 z.2| ≤ M₁ ∧ ‖gradient (fun y ↦ u y z.2) z.1‖ ≤ M₁ ∧ |deriv (u z.1) z.2| ≤ M₁) →
        (∀ z ∈ halfParCyl hn r_out, |F z.1 z.2| ≤ M_F ∧ ‖fderiv ℝ (uncurry F) z‖ ≤ M_F) →
        MemParabolicHolderC2Beta β C₂ (halfParCyl hn r_in) u ∧
          ∀ L : List (Option (Fin n)), qbPWeight L ≤ 2 →
            HolderBoundOn β (halfParCyl hn ((r_in + r_out / 4) / 2)) B₂ (qbPDeriv L u) := by
  have hr_out : 0 < r_out := by linarith
  let r_q : ℝ := r_out / 4
  let r_mid : ℝ := (r_in + r_q) / 2
  have hr_q : 0 < r_q := by dsimp only [r_q]; linarith
  have hr_in_mid : r_in < r_mid := by dsimp only [r_mid, r_q]; linarith
  have hr_mid : 0 < r_mid := hr_in.trans hr_in_mid
  have hr_mid_q : r_mid < r_q := by dsimp only [r_mid, r_q]; linarith
  obtain ⟨β, C_β, hβ0, hβ1, hCβ_nn, hgrad⟩ :=
    quasilinear_halfSpace_grad_holder_radius hn ha_sm hb_sm hr_out hlam hLam hM₁ hMF
  let α : ℝ≥0 := ⟨β, hβ0.le⟩
  have hα_pos : 0 < α := by exact_mod_cast hβ0
  have hα_lt1 : α < 1 := by exact_mod_cast hβ1
  let K_mvt : ℝ := 1 + (3 * r_q) ^ (1 - β) + (3 * r_q) ^ (2 - β)
  have hKmvt_nn : 0 ≤ K_mvt := by
    dsimp only [K_mvt]
    have h1 : 0 ≤ (3 * r_q) ^ (1 - β) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ (3 * r_q) ^ (2 - β) := Real.rpow_nonneg (by positivity) _
    linarith
  let B_u : ℝ := max (M₁ * K_mvt) (max M₁ C_β)
  have hBu_nn : 0 ≤ B_u := (mul_nonneg hM₁ hKmvt_nn).trans (le_max_left _ _)
  obtain ⟨M_a, hMa_nn, hMa⟩ :=
    exists_matrix_holder_comp_parJet hr_q hβ0.le hβ1.le hBu_nn ha_sm
  obtain ⟨M_b, hMb_nn, hMb⟩ :=
    holder_comp_parJet hr_q hβ0.le hβ1.le hBu_nn hb_sm
  obtain ⟨C_S, hCS_pos, hsch⟩ :=
    linear_schauder_halfSpace_radii (n := n) hn hα_pos hα_lt1 hr_mid hr_mid_q hlam hLam hMa_nn
  let M_Fh : ℝ := M_F * K_mvt
  let B_S : ℝ := C_S * (M₁ + (M_b + M_Fh) + (M_b + M_Fh))
  have hBS_nn : 0 ≤ B_S := mul_nonneg hCS_pos.le (by positivity)
  let K_gt : ℝ := 2 + 2 / (r_mid - r_in) ^ (1 + β)
  have hKgt_nn : 0 ≤ K_gt := by
    dsimp only [K_gt]
    have hpos : 0 < (r_mid - r_in) ^ (1 + β) := Real.rpow_pos_of_pos (sub_pos.mpr hr_in_mid) _
    positivity
  let C₂ : ℝ := max M₁ (max 1 K_gt * B_S)
  let B_base : ℝ := max M₁ B_S
  let B₂ : ℝ := B_base * (1 + (3 * r_mid) ^ (1 - β) + (3 * r_mid) ^ (2 - β))
  have hC₂_nn : 0 ≤ C₂ := hM₁.trans (le_max_left _ _)
  have hBbase_nn : 0 ≤ B_base := hM₁.trans (le_max_left _ _)
  have hB₂_nn : 0 ≤ B₂ := by
    dsimp only [B₂]
    have h1 : 0 ≤ (3 * r_mid) ^ (1 - β) := Real.rpow_nonneg (by positivity) _
    have h2 : 0 ≤ (3 * r_mid) ^ (2 - β) := Real.rpow_nonneg (by positivity) _
    exact mul_nonneg hBbase_nn (by linarith)
  refine ⟨β, C₂, B₂, hβ0, hβ1, hC₂_nn, hB₂_nn,
    fun u F hu_cd hu_zero hF_diff hellip hpde hu_bd hF_bd ↦ ?_⟩
  have hrq_le : r_q ≤ r_out := by dsimp only [r_q]; linarith
  have hsq_q : -r_out ^ 2 ≤ -r_q ^ 2 := by nlinarith
  have hsub_q : halfParCyl hn r_q ⊆ halfParCyl hn r_out := fun z hz ↦
    ⟨⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1.1).trans hrq_le), hz.1.2⟩,
      ⟨hsq_q.trans hz.2.1, hz.2.2⟩⟩
  have hsq_mid : -r_q ^ 2 ≤ -r_mid ^ 2 := by nlinarith
  have hsub_mid_q : halfParCyl hn r_mid ⊆ halfParCyl hn r_q := fun z hz ↦
    ⟨⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1.1).trans hr_mid_q.le), hz.1.2⟩,
      ⟨hsq_mid.trans hz.2.1, hz.2.2⟩⟩
  have hsq_in : -r_mid ^ 2 ≤ -r_in ^ 2 := by nlinarith
  have hsub_in_mid : halfParCyl hn r_in ⊆ halfParCyl hn r_mid := fun z hz ↦
    ⟨⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1.1).trans hr_in_mid.le), hz.1.2⟩,
      ⟨hsq_in.trans hz.2.1, hz.2.2⟩⟩
  have hsub_cyl_q : halfParCyl hn r_q ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_q ×ˢ
      Icc (-r_q ^ 2) 0 := fun z hz ↦ ⟨hz.1.1, hz.2⟩
  have hu_h : HolderBoundOn β (halfParCyl hn r_q) B_u u :=
    (holderBoundOn_of_grad_dt_bound hr_q hβ0.le hβ1.le hM₁ inter_subset_left
      (convex_halfBall hn r_q)
      (fun z hz ↦ (contDiffAt_space_of_uncurry (hu_cd z (hsub_q hz))).differentiableAt (by decide))
      (fun z hz ↦ (contDiffAt_time_of_uncurry (hu_cd z (hsub_q hz))).differentiableAt (by decide))
      (fun z hz ↦ (hu_bd z (hsub_q hz)).1)
      (fun z hz ↦ by rw [← norm_gradient_eq_norm_fderiv]; exact (hu_bd z (hsub_q hz)).2.1)
      (fun z hz ↦ (hu_bd z (hsub_q hz)).2.2)).mono Subset.rfl (le_max_left _ _)
  have hgh := hgrad u F hu_cd hu_zero hF_diff hellip hpde
    (fun z hz ↦ ⟨(hu_bd z hz).1, (hu_bd z hz).2.1⟩) hF_bd
  have hDu_h : ∀ k : Fin n, HolderBoundOn β (halfParCyl hn r_q) B_u (parDeriv1 (some k) u) :=
      fun k ↦ by
    have hM₁_le : M₁ ≤ B_u := (le_max_left _ _).trans (le_max_right _ _)
    have hCβ_le : C_β ≤ B_u := (le_max_right _ _).trans (le_max_right _ _)
    refine ⟨hBu_nn, fun z hz ↦ ?_, fun z₁ h1 z₂ h2 ↦ ?_⟩
    · rw [parDeriv1_some_eq_fderiv ((hu_cd z (hsub_q hz)).differentiableAt (by decide)) k]
      have h1 := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fun y ↦ u y z.2) z.1) (EuclideanSpace.single k 1)
      rw [Real.norm_eq_abs, norm_euclideanSingle, mul_one, ← norm_gradient_eq_norm_fderiv] at h1
      exact (h1.trans (hu_bd z (hsub_q hz)).2.1).trans hM₁_le
    · rw [parDeriv1_some_eq_fderiv ((hu_cd z₁ (hsub_q h1)).differentiableAt (by decide)) k,
        parDeriv1_some_eq_fderiv ((hu_cd z₂ (hsub_q h2)).differentiableAt (by decide)) k]
      let D := fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 - fderiv ℝ (fun y ↦ u y z₂.2) z₂.1
      have hsub : fderiv ℝ (fun y ↦ u y z₁.2) z₁.1 (EuclideanSpace.single k 1) -
          fderiv ℝ (fun y ↦ u y z₂.2) z₂.1 (EuclideanSpace.single k 1) =
          D (EuclideanSpace.single k 1) := rfl
      rw [hsub]
      have h1' := ContinuousLinearMap.le_opNorm D (EuclideanSpace.single k 1)
      rw [Real.norm_eq_abs, norm_euclideanSingle, mul_one] at h1'
      have hD : ‖D‖ = ‖gradient (fun y ↦ u y z₁.2) z₁.1 - gradient (fun y ↦ u y z₂.2) z₂.1‖ :=
        norm_gradient_sub_eq_norm_fderiv_sub.symm
      rw [hD] at h1'
      exact (h1'.trans (hgh z₁ h1 z₂ h2)).trans
        (mul_le_mul_of_nonneg_right hCβ_le (Real.rpow_nonneg (parabolicDist_nonneg _ _) _))
  have ha_h := hMa (halfParCyl hn r_q) hsub_cyl_q u
    (fun z hz ↦ (hu_cd z (hsub_q hz)).differentiableAt (by decide)) hu_h hDu_h
  have hb_h := hMb (halfParCyl hn r_q) hsub_cyl_q u
    (fun z hz ↦ (hu_cd z (hsub_q hz)).differentiableAt (by decide)) hu_h hDu_h
  have hF_h : HolderBoundOn β (halfParCyl hn r_q) M_Fh F :=
    holderBoundOn_of_c1_bound hr_q hβ0.le hβ1.le hMF inter_subset_left (convex_halfBall hn r_q)
      (fun z hz ↦ hF_diff z (hsub_q hz))
      (fun z hz ↦ (hF_bd z (hsub_q hz)).1)
      (fun z hz ↦ (hF_bd z (hsub_q hz)).2)
  have hf_h : HolderBoundOn β (halfParCyl hn r_q) (M_b + M_Fh)
      (fun x t ↦ b x (u x t) (gradient (fun y ↦ u y t) x) + F x t) := hb_h.add hF_h
  have hS := hsch
    (a := fun i j x t ↦ a x (u x t) (gradient (fun y ↦ u y t) x) i j)
    (b := fun _ _ _ ↦ 0) (c := fun _ _ ↦ 0)
    (f := fun x t ↦ b x (u x t) (gradient (fun y ↦ u y t) x) + F x t)
    (u := u) (M₀ := M₁) (M_f := M_b + M_Fh) (H_f := M_b + M_Fh)
    hM₁ (add_nonneg hMb_nn (mul_nonneg hMF hKmvt_nn)) (add_nonneg hMb_nn (mul_nonneg hMF hKmvt_nn))
    (fun z hz ↦ hu_cd z (hsub_q hz))
    (fun z hz ↦ hu_zero z (hsub_q hz))
    (fun z hz ξ ↦ (isUniformlyParabolicMatrix_iff.mp (hellip z (hsub_q hz))).2.2.2 ξ)
    ha_h
    (fun _ ↦ (HolderBoundOn.zero β (halfParCyl hn r_q)).mono Subset.rfl hMa_nn)
    ((HolderBoundOn.zero β (halfParCyl hn r_q)).mono Subset.rfl hMa_nn)
    (fun z hz ↦ by
      have hp := hpde z (hsub_q hz)
      simp only [zero_mul, Finset.sum_const_zero, add_zero]
      simp_rw [← hessianMatrix_apply]
      linarith)
    (fun z hz ↦ (hu_bd z (hsub_q hz)).1)
    hf_h.2.1 hf_h.2.2
  have hgt := grad_time_holder_on_halfParCyl hn hr_in_mid hβ0.le hBS_nn
    (fun z hz ↦ hu_cd z (hsub_q (hsub_mid_q hz))) hS.1 hS.2.2.2.2.1 hS.2.2.2.2.2
  have hc2 : MemParabolicHolderC2Beta β C₂ (halfParCyl hn r_in) u :=
    memC2Beta_of_schauder_and_gradTime hβ0 hβ1 hM₁ hBS_nn hKgt_nn
      (fun z hz ↦ (hu_bd z (hsub_q (hsub_mid_q (hsub_in_mid hz)))).1)
      (fun z hz ↦ hS.1 z (hsub_in_mid hz))
      (fun z hz ↦ hS.2.1 z (hsub_in_mid hz))
      (fun z hz ↦ hS.2.2.1 z (hsub_in_mid hz))
      (fun z₁ h1 z₂ h2 ↦ hS.2.2.2.2.1 z₁ (hsub_in_mid h1) z₂ (hsub_in_mid h2))
      (fun z₁ h1 z₂ h2 ↦ hS.2.2.2.2.2 z₁ (hsub_in_mid h1) z₂ (hsub_in_mid h2))
      hgt
      (fun z hz ↦ hu_cd z (hsub_q (hsub_mid_q (hsub_in_mid hz))))
  have hwt := holderBoundOn_weight_le_two_of_schauder hr_mid hβ0.le hβ1.le hBbase_nn
    inter_subset_left (convex_halfBall hn r_mid)
    (fun z hz ↦ (hu_cd z (hsub_q (hsub_mid_q hz))).of_le (by decide))
    (fun z hz ↦ (hu_bd z (hsub_q (hsub_mid_q hz))).1.trans (le_max_left _ _))
    (fun z hz ↦ (hS.1 z hz).trans (le_max_right _ _))
    (fun z hz ↦ (hS.2.1 z hz).trans (le_max_right _ _))
    (fun z hz ↦ (hS.2.2.1 z hz).trans (le_max_right _ _))
    (fun z₁ h1 z₂ h2 ↦ (hS.2.2.2.1 z₁ h1 z₂ h2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
    (fun z₁ h1 z₂ h2 ↦ (hS.2.2.2.2.1 z₁ h1 z₂ h2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
    (fun z₁ h1 z₂ h2 ↦ (hS.2.2.2.2.2 z₁ h1 z₂ h2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)))
  exact ⟨hc2, hwt⟩

end

end

end TauCeti.PDE
