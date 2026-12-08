module

public import PaperLib.Analysis.NonlinearParabolicRegularity.CollarInteriorBounds
public import PaperLib.Analysis.NonlinearParabolicRegularity.QBoundaryFlatten

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local Boundary Regularity Estimates on Collar Neighborhoods

This module builds per-point local parabolic `C^{2,β}` and all-order `iteratedFDeriv` bounds around
boundary collar points `x₀ ∈ U_collar ∩ frontier Q` via boundary flattening, Seeley half-space
reflection, negative-time compatibility extension, and half-space quasilinear bootstrap.

## Main declarations

* `TauCeti.PDE.exists_boundary_point_c2beta_bound`,
  `TauCeti.PDE.exists_boundary_point_iteratedFDeriv_bound`: uniform horizon-independent local
  bounds around every boundary point `x₀ ∈ U_collar ∩ frontier Q`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function Matrix Metric Set Topology
open PaperLib.Analysis.NonlinearParabolicRegularity
open scoped ContDiff

variable {n : ℕ}

/-! ### Local boundary-point regularity bounds via flattening and Seeley extension -/

section BoundaryPointLocalBounds

private lemma contDiffAt_space_of_uncurry {k : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hf : ContDiffAt ℝ k (uncurry f) (x, t)) : ContDiffAt ℝ k (fun y ↦ f y t) x :=
  hf.comp x (contDiffAt_id.prodMk contDiffAt_const)

private lemma iteratedFDeriv_comp_zero_of_zero {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} {g : E → F} {x : E} {m : ℕ}
    (hf : ContDiffAt ℝ m f (g x)) (hg : ContDiffAt ℝ m g x)
    (hzero : ∀ i ≤ m, iteratedFDeriv ℝ i f (g x) = 0) :
    iteratedFDeriv ℝ m (f ∘ g) x = 0 := by
  obtain ⟨sf, hsf_nhds, hsf_cd⟩ := hf.contDiffOn (m := (m : ℕ)) (by simp) (by simp)
  obtain ⟨Of, hOf_sf, hOf_open, hgx_Of⟩ := _root_.mem_nhds_iff.mp hsf_nhds
  obtain ⟨sg, hsg_nhds, hsg_cd⟩ := hg.contDiffOn (m := (m : ℕ)) (by simp) (by simp)
  obtain ⟨Og0, hOg0_sg, hOg0_open, hx_Og0⟩ := _root_.mem_nhds_iff.mp hsg_nhds
  obtain ⟨Og1, hOg1_sub, hOg1_open, hx_Og1⟩ := _root_.mem_nhds_iff.mp
    (Filter.inter_mem (hOg0_open.mem_nhds hx_Og0)
      (hg.continuousAt.preimage_mem_nhds (hOf_open.mem_nhds hgx_Of)))
  let D : ℝ := 1 + ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i g x‖
  have hD_ge : 1 ≤ D := by
    dsimp only [D]
    have hsum : 0 ≤ ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i g x‖ :=
      Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    linarith
  have hbd := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ)
    (hsf_cd.mono hOf_sf) (hsg_cd.mono (hOg1_sub.trans (inter_subset_left.trans hOg0_sg)))
    le_rfl hOf_open.uniqueDiffOn hOg1_open.uniqueDiffOn
    (fun y hy ↦ (hOg1_sub hy).2) hx_Og1 (C := 0) (D := D)
    (fun i hi ↦ by
      rw [iteratedFDerivWithin_of_isOpen i hOf_open hgx_Of, hzero i hi, norm_zero])
    (fun i hi1 him ↦ by
      rw [iteratedFDerivWithin_of_isOpen i hOg1_open hx_Og1]
      have hle : ‖iteratedFDeriv ℝ i g x‖ ≤ D := by
        dsimp only [D]
        have := Finset.single_le_sum (f := fun j ↦ ‖iteratedFDeriv ℝ j g x‖)
          (fun j _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le him))
        linarith
      exact hle.trans (le_self_pow₀ hD_ge (by omega)))
  rw [iteratedFDerivWithin_of_isOpen m hOg1_open hx_Og1] at hbd
  simp only [zero_mul, mul_zero] at hbd
  exact norm_le_zero_iff.mp hbd

/-- Combined Seeley reflection and compatibility extension on a `BoundaryChart`: constructs a `C^K`
extension `w_ext` on `ball 0 r_seeley × (-∞, T]` matching
`w(y, t) = u(C.e.symm y, t) - g(C.e.symm y)`
on `(closedBall 0 r_out ∩ {0 ≤ y_{n-1}}) × [0, T]` with all derivatives up to order `K`, vanishing
on `{y_{n-1} = 0}`, uniformly parabolic, `C^{1;1}`-bounded, and solving the pullback quasilinear PDE
with forcing `F_chart(y, t) = compatForcing a b_ql u₀ K (chartPsi C y) t`. -/
private lemma boundary_chart_seeley_extension (hn : 0 < n)
    {Q U_collar : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    (C : BoundaryChart hn Q U_collar x₀)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {lam₀ Lam₀ M₁ M_P M_J M_K A_1 B_1 δ_K : ℝ}
    (hQ_open : IsOpen Q) (hU : IsOpen U_collar)
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2))
    (hg_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x)
    (hu₀_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ u₀ x)
    (hcompat : SatisfiesNonlinearParabolicCompatibility Q U_collar
      (fun x z p r ↦ (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p) g u₀)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₁ : 0 ≤ M₁)
    (hparA : ∀ (y : EuclideanSpace ℝ (Fin n)) (z : ℝ) (p : EuclideanSpace ℝ (Fin n))
      (lam Lam : ℝ), y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R →
      IsUniformlyParabolicMatrix lam Lam
        (a (chartPsi C y) (z + chartG C g y) (chartP C g y p)) →
      IsUniformlyParabolicMatrix (lam / M_K ^ 2) (Lam * M_J ^ 2) (chartA C a g y z p))
    (hc11A : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (M : ℝ), 0 ≤ M →
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R, ∀ t : ℝ,
        ContDiffAt ℝ 1 (fun x ↦ f x t) (C.e.symm y) →
        |f (C.e.symm y) t| + ‖gradient (fun x ↦ f x t) (C.e.symm y)‖ +
          |deriv (f (C.e.symm y)) t| ≤ M →
        |f (C.e.symm y) t - g (C.e.symm y)| ≤ A_1 * M + B_1 ∧
        ‖gradient (fun y' ↦ f (C.e.symm y') t - g (C.e.symm y')) y‖ ≤ A_1 * M + B_1 ∧
        |deriv (fun s ↦ f (C.e.symm y) s - g (C.e.symm y)) t| ≤ A_1 * M + B_1)
    {K : ℕ} (hK : 2 ≤ K)
    (hP_bd : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R,
      0 ≤ y ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ → ∀ t ∈ Icc (-δ_K) 0,
      IsUniformlyParabolicMatrix (lam₀ / 2) (2 * Lam₀)
        (a (C.e.symm y) (compatPoly a b_ql u₀ K (C.e.symm y) t)
          (gradient (fun x ↦ compatPoly a b_ql u₀ K x t) (C.e.symm y))) ∧
      |compatPoly a b_ql u₀ K (C.e.symm y) t| +
        ‖gradient (fun x ↦ compatPoly a b_ql u₀ K x t) (C.e.symm y)‖ +
        |deriv (compatPoly a b_ql u₀ K (C.e.symm y)) t| ≤ M_P)
    {r_out r_seeley T : ℝ} (hr_out : 0 < r_out) (hr_lt_seeley : r_out < r_seeley)
    (hr_seeley_R : ((K + 1 : ℕ) : ℝ) * r_seeley ≤ C.R) (hT : 0 < T)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu_cd : ∀ z ∈ (U_collar ∩ closure Q) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z)
    (hu_pde : ∀ x ∈ U_collar ∩ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t = qlOp a b_ql u x t)
    (hu_init : ∀ x ∈ U_collar ∩ closure Q, u x 0 = u₀ x)
    (hu_bdy : ∀ x ∈ U_collar ∩ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x)
    (hu_par : ∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
      IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x)))
    (hu_c11 : ∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
      |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| ≤ M₁) :
    let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    let w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ u (C.e.symm y) s - g (C.e.symm y)
    let F_chart : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      fun y s ↦ compatForcing a b_ql u₀ K (chartPsi C y) s
    ∃ w_ext : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_seeley ×ˢ Iic T,
        ContDiffAt ℝ K (uncurry w_ext) z) ∧
      (∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out ∩ {y | 0 ≤ y i_last}) ×ˢ Icc 0 T,
        w_ext z.1 z.2 = w z.1 z.2 ∧
        gradient (fun y ↦ w_ext y z.2) z.1 = gradient (fun y ↦ w y z.2) z.1 ∧
        deriv (w_ext z.1) z.2 = deriv (w z.1) z.2 ∧
        (∀ i j, hessianMatrix (fun y ↦ w_ext y z.2) z.1 i j =
          hessianMatrix (fun y ↦ w y z.2) z.1 i j) ∧
        (∀ m ≤ K, iteratedFDeriv ℝ m (uncurry w_ext) z = iteratedFDeriv ℝ m (uncurry w) z)) ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out, y i_last = 0 → ∀ t ≤ T,
        w_ext y t = 0) ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out, 0 ≤ y i_last →
        ∀ t ∈ Icc (-δ_K) T,
          IsUniformlyParabolicMatrix ((lam₀ / 2) / M_K ^ 2) ((2 * Lam₀) * M_J ^ 2)
            (chartA C a g y (w_ext y t) (gradient (fun y' ↦ w_ext y' t) y))) ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out, 0 ≤ y i_last →
        ∀ t ∈ Icc (-δ_K) T,
          deriv (w_ext y) t = qlOp (chartA C a g) (chartB C a b_ql g) w_ext y t + F_chart y t) ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out, 0 ≤ y i_last →
        ∀ t ∈ Icc (-δ_K) T,
          |w_ext y t| ≤ A_1 * max M₁ M_P + B_1 ∧
          ‖gradient (fun y' ↦ w_ext y' t) y‖ ≤ A_1 * max M₁ M_P + B_1 ∧
          |deriv (w_ext y) t| ≤ A_1 * max M₁ M_P + B_1) := by
  intro i_last w F_chart
  have hr_seeley_pos : 0 < r_seeley := hr_out.trans hr_lt_seeley
  have hr_seeley_le_R : r_seeley ≤ C.R := by
    have hK1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + 1)
    nlinarith
  have hr_out_le_R : r_out ≤ C.R := hr_lt_seeley.le.trans hr_seeley_le_R
  let P := compatPoly a b_ql u₀ K
  let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y t ↦ u (C.e.symm y) t - P (C.e.symm y) t
  have hmatch := iteratedFDeriv_sub_compatPoly_eq_zero hQ_open hU ha_sm hb_sm hu₀_sm hT
    hu_cd hu_pde hu_init K
  have hψ_st_cd : ∀ z : EuclideanSpace ℝ (Fin n) × ℝ,
      z.1 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R) →
      ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ (C.e.symm q.1, q.2)) z :=
    fun z hz ↦ ((C.symm_cd z.1 hz).comp z contDiffAt_fst).prodMk contDiffAt_snd
  have hv_cd : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R ∩
      {y | 0 ≤ y i_last}) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry v) z := by
    intro z hz
    have hzb := C.closedBall_sub_ball le_rfl hz.1.1
    have hxU : C.e.symm z.1 ∈ U_collar := C.symm_maps_U hzb
    have hxcl : C.e.symm z.1 ∈ closure Q := (C.symm_mem_closure_iff z.1 hzb).mpr hz.1.2
    have hdiff : ContDiffAt ℝ ∞ (uncurry (fun x t ↦ u x t - P x t)) (C.e.symm z.1, z.2) :=
      (hu_cd (C.e.symm z.1, z.2) ⟨⟨hxU, hxcl⟩, hz.2⟩).sub
        (contDiffAt_compatPoly ha_sm hb_sm (hu₀_sm _ hxU) K z.2)
    exact hdiff.comp z (hψ_st_cd z hzb)
  have hv_zero : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R, 0 ≤ y i_last →
      ∀ m ≤ K, iteratedFDeriv ℝ m (uncurry v) (y, 0) = 0 := by
    intro y hy hy_nn m hm
    have hyb := C.closedBall_sub_ball le_rfl hy
    have hxU : C.e.symm y ∈ U_collar := C.symm_maps_U hyb
    have hxcl : C.e.symm y ∈ closure Q := (C.symm_mem_closure_iff y hyb).mpr hy_nn
    have hdiff : ContDiffAt ℝ m (uncurry (fun x t ↦ u x t - P x t)) (C.e.symm y, 0) :=
      ((hu_cd (C.e.symm y, 0) ⟨⟨hxU, hxcl⟩, ⟨le_rfl, hT.le⟩⟩).sub
        (contDiffAt_compatPoly ha_sm hb_sm (hu₀_sm _ hxU) K 0)).of_le (by simp)
    have hg_cd : ContDiffAt ℝ m (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ (C.e.symm q.1, q.2))
        (y, 0) := (hψ_st_cd (y, 0) hyb).of_le (by simp)
    exact iteratedFDeriv_comp_zero_of_zero
      (g := fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ (C.e.symm q.1, q.2)) hdiff hg_cd
      fun i hi ↦ hmatch (C.e.symm y) ⟨hxU, hxcl⟩ i (hi.trans hm)
  obtain ⟨v_ext, hv_ext_pos, hv_ext_neg, hv_ext_cd⟩ :=
    seeley_halfSpace_extend_zero i_last hr_seeley_pos hr_seeley_R hT hv_cd hv_zero
  let w_ext : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun y t ↦ v_ext y t + (P (chartPsi C y) t - chartG C g y)
  have hPψ_cd : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_seeley ×ˢ (Set.univ : Set ℝ),
      ContDiffAt ℝ ∞ (uncurry (fun y t ↦ P (chartPsi C y) t - chartG C g y)) z := by
    intro z hz
    have hzR : z.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R :=
      (ball_subset_closedBall hz.1) |> closedBall_subset_closedBall hr_seeley_le_R
    have hxU : chartPsi C z.1 ∈ U_collar := by
      rw [chartPsi_eq_of_mem_closedBall C hzR]
      exact C.symm_maps_U (C.closedBall_sub_ball le_rfl hzR)
    have hPcd := contDiffAt_compatPoly ha_sm hb_sm (hu₀_sm _ hxU) K z.2
    have hmap : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ (chartPsi C q.1, q.2)) z :=
      ((contDiff_chartPsi C).contDiffAt.comp z contDiffAt_fst).prodMk contDiffAt_snd
    exact (hPcd.comp z hmap).sub ((contDiff_chartG C hg_sm).contDiffAt.comp z contDiffAt_fst)
  have hw_ext_cd : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_seeley ×ˢ Iic T,
      ContDiffAt ℝ K (uncurry w_ext) z := fun z hz ↦
    (hv_ext_cd z hz).add ((hPψ_cd z ⟨hz.1, mem_univ _⟩).of_le (by simp))
  have hw_cd : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out ∩
      {y | 0 ≤ y i_last}) ×ˢ Icc 0 T, ContDiffAt ℝ K (uncurry w) z := by
    intro z hz
    have hzb := C.closedBall_sub_ball hr_out_le_R hz.1.1
    have hxU := C.symm_maps_U hzb
    have hxcl := (C.symm_mem_closure_iff z.1 hzb).mpr hz.1.2
    have h1 := ((hu_cd (C.e.symm z.1, z.2) ⟨⟨hxU, hxcl⟩, hz.2⟩).comp z (hψ_st_cd z hzb)).sub
      (((hg_sm _ hxU).comp z.1 (C.symm_cd z.1 hzb)).comp z contDiffAt_fst)
    exact h1.of_le (by simp)
  have hw_ext_eq_w_pos : ∀ z ∈ (ball (0 : EuclideanSpace ℝ (Fin n)) r_seeley ∩
      {y | 0 < y i_last}) ×ˢ Ioo 0 T, w_ext z.1 z.2 = w z.1 z.2 := by
    intro z hz
    have hzR : z.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R :=
      closedBall_subset_closedBall hr_seeley_le_R (ball_subset_closedBall hz.1.1)
    dsimp only [w_ext, w]
    rw [hv_ext_pos z.1 hz.1.2.le z.2 hz.2.1.le, chartPsi_eq_of_mem_closedBall C hzR,
      chartG_eq_of_mem_closedBall C g hzR]
    dsimp only [v]
    ring
  have hderivs_pos := derivs_eq_of_eq_on_open_half_Ioo hn hK hr_lt_seeley hT
    (fun z hz ↦ hw_ext_cd z ⟨closedBall_subset_ball hr_lt_seeley hz.1.1, hz.2.2⟩)
    hw_cd hw_ext_eq_w_pos
  have hev_neg : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out, ∀ t : ℝ, t < 0 →
      uncurry w_ext =ᶠ[𝓝 (y, t)]
        uncurry (fun y' s ↦ P (C.e.symm y') s - g (C.e.symm y')) := by
    intro y hy t ht
    have hy_in : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_seeley :=
      closedBall_subset_ball hr_lt_seeley hy
    filter_upwards [(isOpen_ball.prod isOpen_Iio).mem_nhds ⟨hy_in, ht⟩] with q hq
    have hqR : q.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R :=
      closedBall_subset_closedBall hr_seeley_le_R (ball_subset_closedBall hq.1)
    simp only [uncurry, w_ext, hv_ext_neg q.1 q.2 hq.2, zero_add,
      chartPsi_eq_of_mem_closedBall C hqR, chartG_eq_of_mem_closedBall C g hqR]
  refine ⟨w_ext, hw_ext_cd, hderivs_pos, ?_, ?_, ?_, ?_⟩
  · intro y hy hy0 t ht
    have hyR : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R :=
      closedBall_subset_closedBall hr_out_le_R hy
    have hyb := C.closedBall_sub_ball le_rfl hyR
    have hxU := C.symm_maps_U hyb
    have hxfr : C.e.symm y ∈ frontier Q := (C.symm_mem_frontier_iff y hyb).mpr hy0
    dsimp only [w_ext]
    rw [chartPsi_eq_of_mem_closedBall C hyR, chartG_eq_of_mem_closedBall C g hyR]
    by_cases ht0 : 0 ≤ t
    · rw [hv_ext_pos y (by linarith) t ht0]
      dsimp only [v]
      rw [hu_bdy (C.e.symm y) ⟨hxU, hxfr⟩ t ⟨ht0, ht⟩]
      ring
    · push Not at ht0
      rw [hv_ext_neg y t ht0, zero_add]
      have hPg := compatPoly_eq_g_on_frontier ha_sm hb_sm hu₀_sm hcompat ⟨hxU, hxfr⟩ K t
      change P (C.e.symm y) t - g (C.e.symm y) = 0
      dsimp only [P]
      rw [hPg, sub_self]
  · intro y hy hy_nn t ht
    have hyR : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R :=
      closedBall_subset_closedBall hr_out_le_R hy
    have hyb := C.closedBall_sub_ball le_rfl hyR
    by_cases ht0 : 0 ≤ t
    · have hpos := hderivs_pos (y, t) ⟨⟨hy, hy_nn⟩, ⟨ht0, ht.2⟩⟩
      rw [hpos.1, hpos.2.1]
      have hxU := C.symm_maps_U hyb
      have hxcl := (C.symm_mem_closure_iff y hyb).mpr hy_nn
      have hu1 : ContDiffAt ℝ 1 (fun x ↦ u x t) (C.e.symm y) :=
        (contDiffAt_space_of_uncurry
          (hu_cd (C.e.symm y, t) ⟨⟨hxU, hxcl⟩, ⟨ht0, ht.2⟩⟩)).of_le (by simp)
      have hgrad := chart_grad_eq C hg_sm hyR hu1
      dsimp only at hgrad
      have hval : w y t + chartG C g y = u (C.e.symm y) t := by
        rw [chartG_eq_of_mem_closedBall C g hyR]; dsimp only [w]; ring
      refine hparA y (w y t) (gradient (fun y' ↦ w y' t) y) (lam₀ / 2) (2 * Lam₀) hyR ?_
      rw [chartPsi_eq_of_mem_closedBall C hyR, hval, ← hgrad]
      obtain ⟨hl, hle, hsym, hq⟩ := isUniformlyParabolicMatrix_iff.mp
        (hu_par (C.e.symm y) ⟨hxU, hxcl⟩ t ⟨ht0, ht.2⟩)
      exact isUniformlyParabolicMatrix_iff.mpr ⟨by linarith, by linarith, hsym, fun ξ ↦
        ⟨by nlinarith [(hq ξ).1, sq_nonneg ‖ξ‖], by nlinarith [(hq ξ).2, sq_nonneg ‖ξ‖]⟩⟩
    · push Not at ht0
      have hev := hev_neg y hy t ht0
      have hval : w_ext y t = P (C.e.symm y) t - g (C.e.symm y) := hev.self_of_nhds
      have hgr : gradient (fun y' ↦ w_ext y' t) y =
          gradient (fun y' ↦ P (C.e.symm y') t - g (C.e.symm y')) y := by
        have hevx : (fun y' ↦ w_ext y' t) =ᶠ[𝓝 y]
            fun y' ↦ P (C.e.symm y') t - g (C.e.symm y') :=
          hev.comp_tendsto (continuousAt_id.prodMk continuousAt_const)
        simp only [gradient, hevx.fderiv_eq]
      rw [hval, hgr]
      have hP1 : ContDiffAt ℝ 1 (fun x ↦ P x t) (C.e.symm y) :=
        (contDiffAt_space_of_uncurry
          (contDiffAt_compatPoly ha_sm hb_sm (hu₀_sm _ (C.symm_maps_U hyb)) K t)).of_le (by simp)
      have hgrad := chart_grad_eq C hg_sm hyR hP1
      dsimp only at hgrad
      have hval2 : (P (C.e.symm y) t - g (C.e.symm y)) + chartG C g y = P (C.e.symm y) t := by
        rw [chartG_eq_of_mem_closedBall C g hyR]; ring
      refine hparA y (P (C.e.symm y) t - g (C.e.symm y))
        (gradient (fun y' ↦ P (C.e.symm y') t - g (C.e.symm y')) y) (lam₀ / 2) (2 * Lam₀) hyR ?_
      rw [chartPsi_eq_of_mem_closedBall C hyR, hval2, ← hgrad]
      exact (hP_bd y hyR hy_nn t ⟨ht.1, ht0.le⟩).1
  · have hpde_pos : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out ∩
        {y | 0 ≤ y i_last}) ×ˢ Icc 0 T,
        deriv (w_ext z.1) z.2 =
          qlOp (chartA C a g) (chartB C a b_ql g) w_ext z.1 z.2 + F_chart z.1 z.2 := by
      have ha_c_sm := fun k l ↦ contDiff_chartA C ha_sm hg_sm k l
      have hb_c_sm := contDiff_chartB C ha_sm hb_sm hg_sm
      have h2K : (2 : WithTop ℕ∞) ≤ (K : WithTop ℕ∞) := by exact_mod_cast hK
      have hF_cont : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out ∩
          {y | 0 ≤ y i_last}) ×ˢ Icc 0 T, ContinuousAt (uncurry F_chart) z := fun z hz ↦ by
        have hzR := closedBall_subset_closedBall hr_out_le_R hz.1.1
        have hxU : chartPsi C z.1 ∈ U_collar := by
          rw [chartPsi_eq_of_mem_closedBall C hzR]
          exact C.symm_maps_U (C.closedBall_sub_ball le_rfl hzR)
        have hcdF := contDiffOn_compatForcing hU ha_sm hb_sm hu₀_sm (by omega : 1 ≤ K)
        have hF_at : ContDiffAt ℝ (K - 1 : ℕ) (uncurry (compatForcing a b_ql u₀ K))
            (chartPsi C z.1, z.2) :=
          hcdF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hxU, mem_univ z.2⟩)
        have hmap : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ (chartPsi C q.1, q.2)) z :=
          ((contDiff_chartPsi C).continuous.continuousAt.comp continuousAt_fst).prodMk
            continuousAt_snd
        exact ContinuousAt.comp
          (f := fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ (chartPsi C q.1, q.2))
          hF_at.continuousAt hmap
      have hql_cont : ∀ z ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r_out ∩
          {y | 0 ≤ y i_last}) ×ˢ Icc 0 T,
          ContinuousAt (uncurry (qlOp (chartA C a g) (chartB C a b_ql g) w_ext)) z := fun z hz ↦ by
        have hcd2 : ContDiffAt ℝ (2 : ℕ) (uncurry w_ext) z :=
          (hw_ext_cd z ⟨closedBall_subset_ball hr_lt_seeley hz.1.1, hz.2.2⟩).of_le h2K
        have hsum_c : ContinuousAt (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦
            ∑ k, ∑ l, chartA C a g q.1 (w_ext q.1 q.2) (gradient (fun y ↦ w_ext y q.2) q.1) k l *
              hessianMatrix (fun y ↦ w_ext y q.2) q.1 k l) z := by
          refine tendsto_finsetSum _ fun k _ ↦ tendsto_finsetSum _ fun l _ ↦ ?_
          exact ((contDiffAt_comp_parJet_nat (k := 0) (ha_c_sm k l)
            (hcd2.of_le (by decide))).continuousAt).mul (continuousAt_hess_of_contDiffAt2 hcd2 k l)
        exact hsum_c.add (contDiffAt_comp_parJet_nat (k := 0) hb_c_sm
          (hcd2.of_le (by decide))).continuousAt
      refine eq_of_eq_on_open_half_Ioo hn hr_lt_seeley hT
        (fun z hz ↦ continuousAt_deriv_of_contDiffAt2
          ((hw_ext_cd z ⟨closedBall_subset_ball hr_lt_seeley hz.1.1, hz.2.2⟩).of_le h2K))
        (fun z hz ↦ (hql_cont z hz).add (hF_cont z hz)) ?_
      intro z hz
      have hzR : z.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R :=
        closedBall_subset_closedBall hr_seeley_le_R (ball_subset_closedBall hz.1.1)
      have hzb := C.closedBall_sub_ball le_rfl hzR
      have hxU := C.symm_maps_U hzb
      have hxQ : C.e.symm z.1 ∈ Q := (C.symm_mem_Q_iff z.1 hzb).mpr hz.1.2
      have hO_open : IsOpen ((ball (0 : EuclideanSpace ℝ (Fin n)) r_seeley ∩
          {y | 0 < y i_last}) ×ˢ Ioo 0 T) :=
        (isOpen_ball.inter (isOpen_lt continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) i_last).continuous)).prod isOpen_Ioo
      have hev : uncurry w_ext =ᶠ[𝓝 z] uncurry w :=
        Filter.eventually_of_mem (hO_open.mem_nhds hz) fun q hq ↦ hw_ext_eq_w_pos q hq
      have hdt_eq : deriv (w_ext z.1) z.2 = deriv (u (C.e.symm z.1)) z.2 := by
        have hevt : w_ext z.1 =ᶠ[𝓝 z.2] w z.1 :=
          hev.comp_tendsto (ContinuousAt.prodMk (x := z.2) continuousAt_const continuousAt_id)
        rw [hevt.deriv_eq]
        have : w z.1 = fun s ↦ u (C.e.symm z.1) s - g (C.e.symm z.1) := rfl
        rw [this, deriv_sub_const]
      have hql_eq : qlOp (chartA C a g) (chartB C a b_ql g) w_ext z.1 z.2 =
          qlOp (chartA C a g) (chartB C a b_ql g) w z.1 z.2 := by
        have hval : w_ext z.1 z.2 = w z.1 z.2 := hev.self_of_nhds
        have hevx : (fun y ↦ w_ext y z.2) =ᶠ[𝓝 z.1] fun y ↦ w y z.2 :=
          hev.comp_tendsto (continuousAt_id.prodMk continuousAt_const)
        have hgr : gradient (fun y ↦ w_ext y z.2) z.1 = gradient (fun y ↦ w y z.2) z.1 := by
          simp only [gradient, hevx.fderiv_eq]
        have hhs : ∀ k l, hessianMatrix (fun y ↦ w_ext y z.2) z.1 k l =
            hessianMatrix (fun y ↦ w y z.2) z.1 k l := fun k l ↦ by
          simp only [hessianMatrix_apply, hevx.fderiv.fderiv_eq]
        simp only [qlOp_apply, hval, hgr, hhs]
      have hu2 : ContDiffAt ℝ 2 (fun x ↦ u x z.2) (C.e.symm z.1) :=
        (contDiffAt_space_of_uncurry
          (hu_cd (C.e.symm z.1, z.2) ⟨⟨hxU, subset_closure hxQ⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩)).of_le
          (by simp)
      have hF0 : F_chart z.1 z.2 = 0 := compatForcing_nonneg a b_ql u₀ K _ hz.2.1.le
      rw [hdt_eq, hql_eq, hF0, add_zero, hu_pde (C.e.symm z.1) ⟨hxU, hxQ⟩ z.2 ⟨hz.2.1, hz.2.2.le⟩]
      exact chart_qlOp_eq C a b_ql hg_sm hzR hu2
    intro y hy hy_nn t ht
    by_cases ht0 : 0 ≤ t
    · exact hpde_pos (y, t) ⟨⟨hy, hy_nn⟩, ⟨ht0, ht.2⟩⟩
    · push Not at ht0
      have hyR : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R :=
        closedBall_subset_closedBall hr_out_le_R hy
      have hyb := C.closedBall_sub_ball le_rfl hyR
      have hev := hev_neg y hy t ht0
      have hdt_eq : deriv (w_ext y) t = parDeriv1 none P (C.e.symm y) t := by
        have hevt : w_ext y =ᶠ[𝓝 t] fun s ↦ P (C.e.symm y) s - g (C.e.symm y) :=
          hev.comp_tendsto (ContinuousAt.prodMk (x := t) continuousAt_const continuousAt_id)
        rw [hevt.deriv_eq, deriv_sub_const]
        exact (parDeriv1_none_eq_deriv
          ((contDiffAt_compatPoly ha_sm hb_sm (hu₀_sm _ (C.symm_maps_U hyb)) K t).differentiableAt
            (by simp))).symm
      have hql_eq : qlOp (chartA C a g) (chartB C a b_ql g) w_ext y t =
          qlOp a b_ql P (C.e.symm y) t := by
        have hval : w_ext y t = P (C.e.symm y) t - g (C.e.symm y) := hev.self_of_nhds
        have hevx : (fun y' ↦ w_ext y' t) =ᶠ[𝓝 y]
            fun y' ↦ P (C.e.symm y') t - g (C.e.symm y') :=
          hev.comp_tendsto (continuousAt_id.prodMk continuousAt_const)
        have hgr : gradient (fun y' ↦ w_ext y' t) y =
            gradient (fun y' ↦ P (C.e.symm y') t - g (C.e.symm y')) y := by
          simp only [gradient, hevx.fderiv_eq]
        have hhs : ∀ k l, hessianMatrix (fun y' ↦ w_ext y' t) y k l =
            hessianMatrix (fun y' ↦ P (C.e.symm y') t - g (C.e.symm y')) y k l := fun k l ↦ by
          simp only [hessianMatrix_apply, hevx.fderiv.fderiv_eq]
        have h1 : qlOp (chartA C a g) (chartB C a b_ql g) w_ext y t =
            qlOp (chartA C a g) (chartB C a b_ql g)
              (fun y' s ↦ P (C.e.symm y') s - g (C.e.symm y')) y t := by
          simp only [qlOp_apply, hval, hgr, hhs]
        rw [h1]
        have hP2 : ContDiffAt ℝ 2 (fun x ↦ P x t) (C.e.symm y) :=
          (contDiffAt_space_of_uncurry
            (contDiffAt_compatPoly ha_sm hb_sm (hu₀_sm _ (C.symm_maps_U hyb)) K t)).of_le (by simp)
        exact (chart_qlOp_eq C a b_ql hg_sm hyR hP2).symm
      rw [hdt_eq, hql_eq]
      dsimp only [F_chart]
      rw [chartPsi_eq_of_mem_closedBall C hyR, compatForcing_neg a b_ql u₀ K _ ht0]
      ring
  · intro y hy hy_nn t ht
    have hyR : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R :=
      closedBall_subset_closedBall hr_out_le_R hy
    have hyb := C.closedBall_sub_ball le_rfl hyR
    by_cases ht0 : 0 ≤ t
    · have hpos := hderivs_pos (y, t) ⟨⟨hy, hy_nn⟩, ⟨ht0, ht.2⟩⟩
      rw [hpos.1, hpos.2.1, hpos.2.2.1]
      have hxU := C.symm_maps_U hyb
      have hxcl := (C.symm_mem_closure_iff y hyb).mpr hy_nn
      have hu1 : ContDiffAt ℝ 1 (fun x ↦ u x t) (C.e.symm y) :=
        (contDiffAt_space_of_uncurry
          (hu_cd (C.e.symm y, t) ⟨⟨hxU, hxcl⟩, ⟨ht0, ht.2⟩⟩)).of_le (by simp)
      exact hc11A u (max M₁ M_P) (hM₁.trans (le_max_left _ _)) y hyR t hu1
        ((hu_c11 (C.e.symm y) ⟨hxU, hxcl⟩ t ⟨ht0, ht.2⟩).trans (le_max_left _ _))
    · push Not at ht0
      have hev := hev_neg y hy t ht0
      have hval : w_ext y t = P (C.e.symm y) t - g (C.e.symm y) := hev.self_of_nhds
      have hgr : gradient (fun y' ↦ w_ext y' t) y =
          gradient (fun y' ↦ P (C.e.symm y') t - g (C.e.symm y')) y := by
        have hevx : (fun y' ↦ w_ext y' t) =ᶠ[𝓝 y]
            fun y' ↦ P (C.e.symm y') t - g (C.e.symm y') :=
          hev.comp_tendsto (continuousAt_id.prodMk continuousAt_const)
        simp only [gradient, hevx.fderiv_eq]
      have hdt : deriv (w_ext y) t = deriv (fun s ↦ P (C.e.symm y) s - g (C.e.symm y)) t := by
        have hevt : w_ext y =ᶠ[𝓝 t] fun s ↦ P (C.e.symm y) s - g (C.e.symm y) :=
          hev.comp_tendsto (ContinuousAt.prodMk (x := t) continuousAt_const continuousAt_id)
        exact hevt.deriv_eq
      rw [hval, hgr, hdt]
      have hP1 : ContDiffAt ℝ 1 (fun x ↦ P x t) (C.e.symm y) :=
        (contDiffAt_space_of_uncurry
          (contDiffAt_compatPoly ha_sm hb_sm (hu₀_sm _ (C.symm_maps_U hyb)) K t)).of_le (by simp)
      exact hc11A P (max M₁ M_P) (hM₁.trans (le_max_left _ _)) y hyR t hP1
        ((hP_bd y hyR hy_nn t ⟨ht.1, ht0.le⟩).2.trans (le_max_right _ _))

/-- Local boundary-point parabolic `C^{2,β}` bound around any `x₀ ∈ U_collar ∩ frontier Q`,
uniform in `T > 0`, `u`, and `t₀ ∈ [0, T]`. -/
theorem exists_boundary_point_c2beta_bound
    {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {lam₀ Lam₀ M₁ : ℝ}
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) (hU : IsOpen U_collar)
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (ha_symm : ∀ x z p, (a x z p).IsSymm)
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2))
    (hg_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x)
    (hu₀_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ u₀ x)
    (hcompat : SatisfiesNonlinearParabolicCompatibility Q U_collar
      (fun x z p r ↦ (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p) g u₀)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₁ : 0 ≤ M₁)
    (hpar₀ : ∀ x ∈ U_collar ∩ closure Q,
      IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u₀ x) (gradient u₀ x)))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U_collar ∩ frontier Q) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (r β C₂ : ℝ),
      IsOpen W ∧ x₀ ∈ W ∧ 0 < r ∧ 0 < β ∧ β < 1 ∧ 0 ≤ C₂ ∧
      ∀ T > 0, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        (∀ z ∈ (U_collar ∩ closure Q) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U_collar ∩ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t = qlOp a b_ql u x t) →
        (∀ x ∈ U_collar ∩ closure Q, u x 0 = u₀ x) →
        (∀ x ∈ U_collar ∩ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x) →
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) →
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| ≤ M₁) →
        ∀ t₀ ∈ Icc 0 T,
          MemParabolicHolderC2Beta β C₂
            ((W ∩ closure Q) ×ˢ (Icc 0 T ∩ Icc (t₀ - r ^ 2) t₀)) u := by
  have hQ_open : IsOpen Q := (isSmoothBoundedDomain_iff.mp hQ).1
  obtain ⟨C⟩ := exists_boundaryChart hn hQ hU hx₀
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let K_half : Set (EuclideanSpace ℝ (Fin n)) :=
    closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R ∩ {y | 0 ≤ y i_last}
  have hKhalf_comp : IsCompact K_half :=
    (isCompact_closedBall 0 C.R).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i_last).continuous)
  let K_x : Set (EuclideanSpace ℝ (Fin n)) := C.e.symm '' K_half
  have hKx_comp : IsCompact K_x := hKhalf_comp.image_of_continuousOn fun y hy ↦
    (C.symm_cd y (C.closedBall_sub_ball le_rfl hy.1)).continuousAt.continuousWithinAt
  have hKx_U : K_x ⊆ U_collar := by
    rintro _ ⟨y, hy, rfl⟩; exact C.symm_maps_U (C.closedBall_sub_ball le_rfl hy.1)
  have hKx_cl : K_x ⊆ closure Q := by
    rintro _ ⟨y, hy, rfl⟩
    exact (C.symm_mem_closure_iff y (C.closedBall_sub_ball le_rfl hy.1)).mpr hy.2
  obtain ⟨δ₃, hδ₃, M_P, _, hP_bd⟩ := exists_neg_time_compatPoly_bounds hU hKx_comp hKx_U
    ha_sm ha_symm hb_sm hu₀_sm hlam hLam (fun x hx ↦ hpar₀ x ⟨hKx_U hx, hKx_cl hx⟩) 3
  obtain ⟨M_J, M_K, hMJ, hMK, hparA⟩ := exists_parabolicity_chartA C
  obtain ⟨A_1, B_1, hA1, hB1, hc11A⟩ := exists_chart_C11_bound C hg_sm
  let r_seeley : ℝ := C.R / 4
  have hr_seeley : 0 < r_seeley := by dsimp only [r_seeley]; linarith [C.hR]
  have hr_seeley_R : ((3 + 1 : ℕ) : ℝ) * r_seeley ≤ C.R := by
    dsimp only [r_seeley]; push_cast; linarith
  let r_out : ℝ := min (r_seeley / 2) (Real.sqrt δ₃)
  have hr_out : 0 < r_out := lt_min (half_pos hr_seeley) (Real.sqrt_pos.mpr hδ₃)
  have hr_lt_seeley : r_out < r_seeley := (min_le_left _ _).trans_lt (by linarith)
  have hr_out_sq : r_out ^ 2 ≤ δ₃ := by
    have h2 : r_out ^ 2 ≤ (Real.sqrt δ₃) ^ 2 := pow_le_pow_left₀ hr_out.le (min_le_right _ _) 2
    rwa [Real.sq_sqrt hδ₃.le] at h2
  let r_in : ℝ := r_out / 5
  have hr_in : 0 < r_in := by dsimp only [r_in]; linarith
  have hr_lt : 4 * r_in < r_out := by dsimp only [r_in]; linarith
  have hr_in_le_R : r_in ≤ C.R := by dsimp only [r_in, r_seeley] at *; linarith [C.hR, hr_lt_seeley]
  let F_chart : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun y s ↦ compatForcing a b_ql u₀ 3 (chartPsi C y) s
  have hF_cd : ContDiffOn ℝ (2 : ℕ) (uncurry F_chart)
      (ball (0 : EuclideanSpace ℝ (Fin n)) C.R ×ˢ Set.univ) := by
    have h1 := contDiffOn_compatForcing hU ha_sm hb_sm hu₀_sm (by omega : 1 ≤ 3)
    have hmap : ContDiffOn ℝ (2 : ℕ) (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ (chartPsi C q.1, q.2))
        (ball (0 : EuclideanSpace ℝ (Fin n)) C.R ×ˢ Set.univ) :=
      (((contDiff_chartPsi C).comp contDiff_fst).prodMk contDiff_snd).contDiffOn.of_le (by simp)
    refine h1.comp hmap fun q hq ↦ ⟨?_, mem_univ _⟩
    dsimp only
    have hqR := ball_subset_closedBall hq.1
    rw [chartPsi_eq_of_mem_closedBall C hqR]
    exact C.symm_maps_U (C.closedBall_sub_ball le_rfl hqR)
  obtain ⟨M_F0, hMF0_nn, hF_bd⟩ := exists_forcing_parDeriv_bound_of_zero_nonneg
    (isCompact_closedBall 0 r_out) isOpen_ball
    (closedBall_subset_ball (hr_lt_seeley.trans_le (by dsimp only [r_seeley]; linarith [C.hR])))
    2 hF_cd (fun y _ t ht ↦ compatForcing_nonneg a b_ql u₀ 3 _ ht) δ₃
  let lam_c : ℝ := (lam₀ / 2) / M_K ^ 2
  let Lam_c : ℝ := (2 * Lam₀) * M_J ^ 2
  have hlam_c : 0 < lam_c := div_pos (by linarith) (by positivity)
  have hLam_c : lam_c ≤ Lam_c := by
    have h1 : lam₀ / 2 / M_K ^ 2 ≤ lam₀ / 2 := div_le_self (by linarith) (by nlinarith)
    have h2 : 2 * Lam₀ ≤ 2 * Lam₀ * M_J ^ 2 := le_mul_of_one_le_right (by linarith) (by nlinarith)
    dsimp only [lam_c, Lam_c]; linarith
  let M_w : ℝ := A_1 * max M₁ M_P + B_1
  let M_F : ℝ := (n + 1 : ℝ) * M_F0
  have hMw_nn : 0 ≤ M_w := by
    have : 0 ≤ max M₁ M_P := hM₁.trans (le_max_left _ _)
    dsimp only [M_w]; nlinarith
  have hMF_nn : 0 ≤ M_F := by dsimp only [M_F]; positivity
  obtain ⟨β, C_w, _, hβ0, hβ1, hCw_nn, _, hc2b⟩ := quasilinear_halfSpace_c2beta hn
    (contDiff_chartA C ha_sm hg_sm) (contDiff_chartB C ha_sm hb_sm hg_sm)
    hr_in hr_lt hlam_c hLam_c hMw_nn hMF_nn
  obtain ⟨K_u, hKu_nn, hback⟩ :=
    memParabolicHolderC2Beta_of_chart hn C hg_sm hr_in_le_R hβ0 hβ1
  let W : Set (EuclideanSpace ℝ (Fin n)) :=
    C.e.source ∩ C.e ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) r_in
  have hW_open : IsOpen W := C.e.open_source.inter (isOpen_ball.preimage C.toFun_cd.continuous)
  have hx₀_W : x₀ ∈ W := by
    refine ⟨C.x₀_mem, ?_⟩
    rw [mem_preimage, C.toFun_x₀]
    exact mem_ball_self hr_in
  refine ⟨W, r_in, β, K_u * (C_w + 1), hW_open, hx₀_W, hr_in, hβ0, hβ1, by positivity, ?_⟩
  intro T hT u hu_cd hu_pde hu_init hu_bdy hu_par hu_c11 t₀ ht₀
  obtain ⟨w_ext, hw_cd, hderivs_pos, hw_bdy, hw_par, hw_pde, hw_c11⟩ :=
    boundary_chart_seeley_extension hn C hQ_open hU ha_sm hb_sm hg_sm hu₀_sm hcompat
      hlam hLam hM₁
      (fun y z p lam Lam hy hpar ↦ hparA a g lam Lam y z p hy hpar)
      (fun f M hM y hy t hf hbd ↦ hc11A f M hM y hy t hf hbd)
      (K := 3) (by omega)
      (fun y hy hy_nn t ht ↦ hP_bd (C.e.symm y) ⟨y, ⟨hy, hy_nn⟩, rfl⟩ t ht)
      hr_out hr_lt_seeley hr_seeley_R hT hu_cd hu_pde hu_init hu_bdy hu_par hu_c11
  let w_sh := shiftST (0 : EuclideanSpace ℝ (Fin n)) t₀ w_ext
  let F_sh := shiftST (0 : EuclideanSpace ℝ (Fin n)) t₀ F_chart
  have hz_time : ∀ z : EuclideanSpace ℝ (Fin n) × ℝ,
      z ∈ halfParCyl hn r_out → -δ₃ ≤ t₀ + z.2 ∧ t₀ + z.2 ≤ T := by
    intro z hz
    obtain ⟨_, hz1, hz2⟩ := mem_halfParCyl.mp hz
    exact ⟨by linarith [ht₀.1, hr_out_sq], by linarith [ht₀.2]⟩
  have hw_sh_c2b := (hc2b w_sh F_sh
    (fun z hz ↦ by
      have hw_at : ContDiffAt ℝ (3 : ℕ) (uncurry w_ext) (0 + z.1, t₀ + z.2) := by
        rw [zero_add]
        exact hw_cd (z.1, t₀ + z.2)
          ⟨closedBall_subset_ball hr_lt_seeley hz.1.1, (hz_time z hz).2⟩
      exact contDiffAt_shiftST hw_at)
    (fun z hz hz0 ↦ by
      dsimp only [w_sh]
      rw [shiftST_apply, zero_add]
      exact hw_bdy z.1 hz.1.1 hz0 (t₀ + z.2) (hz_time z hz).2)
    (fun z hz ↦ by
      have hzR : z.1 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) C.R :=
        closedBall_subset_ball (hr_lt_seeley.trans_le (by dsimp only [r_seeley]; linarith [C.hR]))
          hz.1.1
      have hF_at : ContDiffAt ℝ (2 : ℕ) (uncurry F_chart) (0 + z.1, t₀ + z.2) := by
        rw [zero_add]
        exact hF_cd.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
          ⟨hzR, mem_univ (t₀ + z.2)⟩)
      exact (contDiffAt_shiftST (hF_at.of_le (by decide))).differentiableAt one_ne_zero)
    (fun z hz ↦ by
      dsimp only [w_sh]
      rw [shiftST_apply, gradient_shiftST, zero_add]
      exact hw_par z.1 hz.1.1 hz.1.2 (t₀ + z.2) (hz_time z hz))
    (fun z hz ↦ by
      dsimp only [w_sh, F_sh]
      rw [deriv_shiftST, shiftST_apply, gradient_shiftST, hessianMatrix_shiftST, shiftST_apply,
        zero_add]
      have hp := hw_pde z.1 hz.1.1 hz.1.2 (t₀ + z.2) (hz_time z hz)
      simpa only [qlOp_apply] using hp)
    (fun z hz ↦ by
      dsimp only [w_sh]
      rw [shiftST_apply, gradient_shiftST, deriv_shiftST, zero_add]
      exact hw_c11 z.1 hz.1.1 hz.1.2 (t₀ + z.2) (hz_time z hz))
    (fun z hz ↦ by
      dsimp only [F_sh]
      refine ⟨?_, ?_⟩
      · have h0 := hF_bd [] (by simp) z.1 hz.1.1 (t₀ + z.2) (hz_time z hz).1
        simpa only [shiftST_apply, zero_add, qbPDeriv_nil] using h0.trans (by
          dsimp only [M_F]; nlinarith [Nat.cast_nonneg (α := ℝ) n])
      · refine norm_fderiv_uncurry_le_of_parDeriv1 hMF0_nn fun d ↦ ?_
        have h1 := hF_bd [d] (by simp) z.1 hz.1.1 (t₀ + z.2) (hz_time z hz).1
        have hps := parDeriv_shiftST [d] 0 t₀ F_chart z.1 z.2
        rw [parDeriv_cons, qbPDeriv_nil, zero_add] at hps
        rw [parDeriv_cons, qbPDeriv_nil] at h1
        rwa [hps])).1
  have hshifted := memParabolicHolderC2Beta_of_shiftST hw_sh_c2b
  let S_y : Set (EuclideanSpace ℝ (Fin n)) :=
    closedBall (0 : EuclideanSpace ℝ (Fin n)) r_in ∩ {y | 0 ≤ y i_last}
  let I_t : Set ℝ := Icc 0 T ∩ Icc (t₀ - r_in ^ 2) t₀
  have hSyI_sub : S_y ×ˢ I_t ⊆
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ (0 + z.1, t₀ + z.2)) '' halfParCyl hn r_in := by
    rintro ⟨y, t⟩ ⟨hy, _, ht_in⟩
    refine ⟨(y, t - t₀), ⟨hy, ⟨by linarith [ht_in.1], by linarith [ht_in.2]⟩⟩,
      Prod.ext (zero_add y) (add_sub_cancel t₀ t)⟩
  have hw_c2b : MemParabolicHolderC2Beta β C_w (S_y ×ˢ I_t)
      (fun y s ↦ u (C.e.symm y) s - g (C.e.symm y)) := by
    refine memParabolicHolderC2Beta_congr (hshifted.mono hSyI_sub) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · have hp := hderivs_pos z ⟨⟨closedBall_subset_closedBall (by linarith : r_in ≤ r_out) hz.1.1,
        hz.1.2⟩, hz.2.1⟩
      exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
    · have hzb := C.closedBall_sub_ball hr_in_le_R hz.1.1
      have hxU := C.symm_maps_U hzb
      have hxcl := (C.symm_mem_closure_iff z.1 hzb).mpr hz.1.2
      have hmap : ContDiffAt ℝ ∞
          (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ (C.e.symm q.1, q.2)) z :=
        ((C.symm_cd z.1 hzb).comp z contDiffAt_fst).prodMk contDiffAt_snd
      have hcd := ((hu_cd (C.e.symm z.1, z.2) ⟨⟨hxU, hxcl⟩, hz.2.1⟩).comp z hmap).sub
        (((hg_sm _ hxU).comp z.1 (C.symm_cd z.1 hzb)).comp z contDiffAt_fst)
      exact ⟨hcd.of_le (by simp),
        (hcd.comp z.1 (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)⟩
  have hu_c2b := hback I_t u C_w
    (by
      rintro ⟨x, t⟩ ⟨⟨y, hy, rfl⟩, ht⟩
      have hyb := C.closedBall_sub_ball hr_in_le_R hy.1
      exact (hu_cd (C.e.symm y, t)
        ⟨⟨C.symm_maps_U hyb, (C.symm_mem_closure_iff y hyb).mpr hy.2⟩, ht.1⟩).of_le (by simp))
    hw_c2b
  refine hu_c2b.mono fun z hz ↦ ⟨?_, hz.2⟩
  have hy_in : C.e z.1 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_in := hz.1.1.2
  have hyb : C.e z.1 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R) :=
    C.closedBall_sub_ball hr_in_le_R (ball_subset_closedBall hy_in)
  refine ⟨C.e z.1, ⟨ball_subset_closedBall hy_in, ?_⟩, C.e.left_inv hz.1.1.1⟩
  exact (C.symm_mem_closure_iff (C.e z.1) hyb).mp (by rw [C.e.left_inv hz.1.1.1]; exact hz.1.2)

/-- Local boundary-point all-order `iteratedFDeriv` bound around any `x₀ ∈ U_collar ∩ frontier Q`,
uniform in `T > 0` and `u`. -/
theorem exists_boundary_point_iteratedFDeriv_bound
    {Q U_collar : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b_ql : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {lam₀ Lam₀ M₁ : ℝ}
    (hn : 0 < n) (hQ : IsSmoothBoundedDomain Q) (hU : IsOpen U_collar)
    (ha_sm : ∀ i j, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j))
    (ha_symm : ∀ x z p, (a x z p).IsSymm)
    (hb_sm : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × ℝ ×
      EuclideanSpace ℝ (Fin n) ↦ b_ql q.1 q.2.1 q.2.2))
    (hg_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ g x)
    (hu₀_sm : ∀ x ∈ U_collar, ContDiffAt ℝ ∞ u₀ x)
    (hcompat : SatisfiesNonlinearParabolicCompatibility Q U_collar
      (fun x z p r ↦ (∑ i, ∑ j, a x z p i j * r i j) + b_ql x z p) g u₀)
    (hlam : 0 < lam₀) (hLam : lam₀ ≤ Lam₀) (hM₁ : 0 ≤ M₁)
    (hpar₀ : ∀ x ∈ U_collar ∩ closure Q,
      IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u₀ x) (gradient u₀ x)))
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U_collar ∩ frontier Q) (m : ℕ) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin n))) (C_m : ℝ),
      IsOpen W ∧ x₀ ∈ W ∧ 0 ≤ C_m ∧
      ∀ T > 0, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
        (∀ z ∈ (U_collar ∩ closure Q) ×ˢ Icc 0 T, ContDiffAt ℝ ∞ (uncurry u) z) →
        (∀ x ∈ U_collar ∩ Q, ∀ t ∈ Ioc 0 T, deriv (u x) t = qlOp a b_ql u x t) →
        (∀ x ∈ U_collar ∩ closure Q, u x 0 = u₀ x) →
        (∀ x ∈ U_collar ∩ frontier Q, ∀ t ∈ Icc 0 T, u x t = g x) →
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          IsUniformlyParabolicMatrix lam₀ Lam₀ (a x (u x t) (gradient (fun y ↦ u y t) x))) →
        (∀ x ∈ U_collar ∩ closure Q, ∀ t ∈ Icc 0 T,
          |u x t| + ‖gradient (fun y ↦ u y t) x‖ + |deriv (u x) t| ≤ M₁) →
        ∀ z ∈ (W ∩ closure Q) ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ m (uncurry u) z‖ ≤ C_m := by
  let K : ℕ := 2 * m + 3
  have hQ_open : IsOpen Q := (isSmoothBoundedDomain_iff.mp hQ).1
  obtain ⟨C⟩ := exists_boundaryChart hn hQ hU hx₀
  let i_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let K_half : Set (EuclideanSpace ℝ (Fin n)) :=
    closedBall (0 : EuclideanSpace ℝ (Fin n)) C.R ∩ {y | 0 ≤ y i_last}
  have hKhalf_comp : IsCompact K_half :=
    (isCompact_closedBall 0 C.R).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i_last).continuous)
  let K_x : Set (EuclideanSpace ℝ (Fin n)) := C.e.symm '' K_half
  have hKx_comp : IsCompact K_x := hKhalf_comp.image_of_continuousOn fun y hy ↦
    (C.symm_cd y (C.closedBall_sub_ball le_rfl hy.1)).continuousAt.continuousWithinAt
  have hKx_U : K_x ⊆ U_collar := by
    rintro _ ⟨y, hy, rfl⟩; exact C.symm_maps_U (C.closedBall_sub_ball le_rfl hy.1)
  have hKx_cl : K_x ⊆ closure Q := by
    rintro _ ⟨y, hy, rfl⟩
    exact (C.symm_mem_closure_iff y (C.closedBall_sub_ball le_rfl hy.1)).mpr hy.2
  obtain ⟨δ_K, hδ_K, M_P, _, hP_bd⟩ := exists_neg_time_compatPoly_bounds hU hKx_comp hKx_U
    ha_sm ha_symm hb_sm hu₀_sm hlam hLam (fun x hx ↦ hpar₀ x ⟨hKx_U hx, hKx_cl hx⟩) K
  obtain ⟨M_J, M_K, hMJ, hMK, hparA⟩ := exists_parabolicity_chartA C
  obtain ⟨A_1, B_1, hA1, hB1, hc11A⟩ := exists_chart_C11_bound C hg_sm
  let r_seeley : ℝ := C.R / ((K + 1 : ℕ) : ℝ)
  have hK1_pos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
  have hr_seeley : 0 < r_seeley := div_pos C.hR hK1_pos
  have hr_seeley_R : ((K + 1 : ℕ) : ℝ) * r_seeley ≤ C.R := by
    dsimp only [r_seeley]; rw [mul_div_cancel₀ _ hK1_pos.ne']
  have hr_seeley_le_R : r_seeley ≤ C.R := by
    have hK1_ge : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + 1)
    exact div_le_self C.hR.le hK1_ge
  let r_out : ℝ := min (r_seeley / 2) (Real.sqrt δ_K)
  have hr_out : 0 < r_out := lt_min (half_pos hr_seeley) (Real.sqrt_pos.mpr hδ_K)
  have hr_lt_seeley : r_out < r_seeley := (min_le_left _ _).trans_lt (by linarith)
  have hr_out_sq : r_out ^ 2 ≤ δ_K := by
    have h2 : r_out ^ 2 ≤ (Real.sqrt δ_K) ^ 2 := pow_le_pow_left₀ hr_out.le (min_le_right _ _) 2
    rwa [Real.sq_sqrt hδ_K.le] at h2
  let r_in : ℝ := r_out / 5
  have hr_in : 0 < r_in := by dsimp only [r_in]; linarith
  have hr_lt : 4 * r_in < r_out := by dsimp only [r_in]; linarith
  have hr_in_le_R : r_in ≤ C.R := by linarith
  let F_chart : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun y s ↦ compatForcing a b_ql u₀ K (chartPsi C y) s
  have hF_cd : ContDiffOn ℝ (K - 1 : ℕ) (uncurry F_chart)
      (ball (0 : EuclideanSpace ℝ (Fin n)) C.R ×ˢ Set.univ) := by
    have h1 := contDiffOn_compatForcing hU ha_sm hb_sm hu₀_sm (K := K) (by dsimp only [K]; omega)
    have hmap : ContDiffOn ℝ (K - 1 : ℕ)
        (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ (chartPsi C q.1, q.2))
        (ball (0 : EuclideanSpace ℝ (Fin n)) C.R ×ˢ Set.univ) :=
      (((contDiff_chartPsi C).comp contDiff_fst).prodMk contDiff_snd).contDiffOn.of_le (by simp)
    refine h1.comp hmap fun q hq ↦ ⟨?_, mem_univ _⟩
    dsimp only
    have hqR := ball_subset_closedBall hq.1
    rw [chartPsi_eq_of_mem_closedBall C hqR]
    exact C.symm_maps_U (C.closedBall_sub_ball le_rfl hqR)
  obtain ⟨M_F, hMF_nn, hF_bd⟩ := exists_forcing_parDeriv_bound_of_zero_nonneg
    (isCompact_closedBall 0 r_out) isOpen_ball
    (closedBall_subset_ball (hr_lt_seeley.trans_le hr_seeley_le_R))
    (K - 1) hF_cd (fun y _ t ht ↦ compatForcing_nonneg a b_ql u₀ K _ ht) δ_K
  let lam_c : ℝ := (lam₀ / 2) / M_K ^ 2
  let Lam_c : ℝ := (2 * Lam₀) * M_J ^ 2
  have hlam_c : 0 < lam_c := div_pos (by linarith) (by positivity)
  have hLam_c : lam_c ≤ Lam_c := by
    have h1 : lam₀ / 2 / M_K ^ 2 ≤ lam₀ / 2 := div_le_self (by linarith) (by nlinarith)
    have h2 : 2 * Lam₀ ≤ 2 * Lam₀ * M_J ^ 2 := le_mul_of_one_le_right (by linarith) (by nlinarith)
    dsimp only [lam_c, Lam_c]; linarith
  let M_w : ℝ := A_1 * max M₁ M_P + B_1
  have hMw_nn : 0 ≤ M_w := by
    have : 0 ≤ max M₁ M_P := hM₁.trans (le_max_left _ _)
    dsimp only [M_w]; nlinarith
  choose C_i hCi_nn hit_i using fun i : ℕ ↦
    quasilinear_halfSpace_iteratedFDeriv_bound hn
      (contDiff_chartA C ha_sm hg_sm) (contDiff_chartB C ha_sm hb_sm hg_sm)
      hr_in hr_lt hlam_c hLam_c hMw_nn hMF_nn i
  let C_w : ℝ := ∑ i ∈ Finset.range (m + 1), C_i i
  have hCw_nn : 0 ≤ C_w := Finset.sum_nonneg fun i _ ↦ hCi_nn i
  obtain ⟨A_m, B_m, hAm_nn, hBm_nn, hback⟩ := norm_iteratedFDeriv_of_chart hn C hg_sm hr_in_le_R m
  let W : Set (EuclideanSpace ℝ (Fin n)) :=
    C.e.source ∩ C.e ⁻¹' ball (0 : EuclideanSpace ℝ (Fin n)) r_in
  have hW_open : IsOpen W := C.e.open_source.inter (isOpen_ball.preimage C.toFun_cd.continuous)
  have hx₀_W : x₀ ∈ W := by
    refine ⟨C.x₀_mem, ?_⟩
    rw [mem_preimage, C.toFun_x₀]
    exact mem_ball_self hr_in
  refine ⟨W, A_m * C_w + B_m, hW_open, hx₀_W, by positivity, ?_⟩
  intro T hT u hu_cd hu_pde hu_init hu_bdy hu_par hu_c11 z hz
  obtain ⟨w_ext, hw_cd, hderivs_pos, hw_bdy, hw_par, hw_pde, hw_c11⟩ :=
    boundary_chart_seeley_extension hn C hQ_open hU ha_sm hb_sm hg_sm hu₀_sm hcompat
      hlam hLam hM₁
      (fun y z p lam Lam hy hpar ↦ hparA a g lam Lam y z p hy hpar)
      (fun f M hM y hy t hf hbd ↦ hc11A f M hM y hy t hf hbd)
      (K := K) (by dsimp only [K]; omega)
      (fun y hy hy_nn t ht ↦ hP_bd (C.e.symm y) ⟨y, ⟨hy, hy_nn⟩, rfl⟩ t ht)
      hr_out hr_lt_seeley hr_seeley_R hT hu_cd hu_pde hu_init hu_bdy hu_par hu_c11
  let y := C.e z.1
  have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r_in := hz.1.1.2
  have hy_cb : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r_in := ball_subset_closedBall hy_ball
  have hyb : y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (2 * C.R) :=
    C.closedBall_sub_ball hr_in_le_R hy_cb
  have hψy : C.e.symm y = z.1 := C.e.left_inv hz.1.1.1
  have hy_nn : 0 ≤ y i_last := (C.symm_mem_closure_iff y hyb).mp (by rw [hψy]; exact hz.1.2)
  let t₀ := z.2
  have ht₀ : t₀ ∈ Icc 0 T := hz.2
  let w_sh := shiftST (0 : EuclideanSpace ℝ (Fin n)) t₀ w_ext
  let F_sh := shiftST (0 : EuclideanSpace ℝ (Fin n)) t₀ F_chart
  have hz_time : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ,
      q ∈ halfParCyl hn r_out → -δ_K ≤ t₀ + q.2 ∧ t₀ + q.2 ≤ T := by
    intro q hq
    obtain ⟨_, hq1, hq2⟩ := mem_halfParCyl.mp hq
    exact ⟨by linarith [ht₀.1, hr_out_sq], by linarith [ht₀.2]⟩
  have hw_i_bd : ∀ i ≤ m,
      ‖iteratedFDeriv ℝ i (uncurry (fun y' s ↦ u (C.e.symm y') s - g (C.e.symm y'))) (y, t₀)‖ ≤
        C_w := by
    intro i hi
    have hbd_i := hit_i i w_sh F_sh
      (fun q hq ↦ by
        have hw_at : ContDiffAt ℝ (K : ℕ) (uncurry w_ext) (0 + q.1, t₀ + q.2) := by
          rw [zero_add]
          exact hw_cd (q.1, t₀ + q.2)
            ⟨closedBall_subset_ball hr_lt_seeley hq.1.1, (hz_time q hq).2⟩
        exact (contDiffAt_shiftST hw_at).of_le
          (by exact_mod_cast (by dsimp only [K]; omega : 2 * i + 3 ≤ K)))
      (fun q hq hq0 ↦ by
        dsimp only [w_sh]
        rw [shiftST_apply, zero_add]
        exact hw_bdy q.1 hq.1.1 hq0 (t₀ + q.2) (hz_time q hq).2)
      (fun q hq ↦ by
        have hqR : q.1 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) C.R :=
          closedBall_subset_ball (hr_lt_seeley.trans_le hr_seeley_le_R) hq.1.1
        have hF_at : ContDiffAt ℝ (K - 1 : ℕ) (uncurry F_chart) (0 + q.1, t₀ + q.2) := by
          rw [zero_add]
          exact hF_cd.contDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
            ⟨hqR, mem_univ (t₀ + q.2)⟩)
        exact (contDiffAt_shiftST hF_at).of_le
          (by exact_mod_cast (by dsimp only [K]; omega : 2 * i + 1 ≤ K - 1)))
      (fun q hq ↦ by
        dsimp only [w_sh]
        rw [shiftST_apply, gradient_shiftST, zero_add]
        exact hw_par q.1 hq.1.1 hq.1.2 (t₀ + q.2) (hz_time q hq))
      (fun q hq ↦ by
        dsimp only [w_sh, F_sh]
        rw [deriv_shiftST, shiftST_apply, gradient_shiftST, hessianMatrix_shiftST, shiftST_apply,
          zero_add]
        have hp := hw_pde q.1 hq.1.1 hq.1.2 (t₀ + q.2) (hz_time q hq)
        simpa only [qlOp_apply] using hp)
      (fun q hq ↦ by
        dsimp only [w_sh]
        rw [shiftST_apply, gradient_shiftST, deriv_shiftST, zero_add]
        exact hw_c11 q.1 hq.1.1 hq.1.2 (t₀ + q.2) (hz_time q hq))
      (fun M hM q hq ↦ by
        dsimp only [F_sh]
        rw [parDeriv_shiftST, zero_add]
        exact hF_bd M (by dsimp only [K]; omega) q.1 hq.1.1 (t₀ + q.2) (hz_time q hq).1)
      (y, 0) ⟨⟨hy_cb, hy_nn⟩, ⟨by nlinarith [hr_in], le_rfl⟩⟩
    dsimp only [w_sh] at hbd_i
    rw [iteratedFDeriv_shiftST, zero_add, add_zero] at hbd_i
    have hpos := hderivs_pos (y, t₀)
      ⟨⟨closedBall_subset_closedBall (by linarith : r_in ≤ r_out) hy_cb, hy_nn⟩, ht₀⟩
    rw [← hpos.2.2.2.2 i (by dsimp only [K]; omega)]
    exact hbd_i.trans (Finset.single_le_sum (fun j _ ↦ hCi_nn j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
  have hu_cd_z : ContDiffAt ℝ m (uncurry u) (C.e.symm y, t₀) := by
    rw [hψy]
    exact (hu_cd z ⟨⟨C.symm_maps_U hyb |> fun h ↦ by rwa [hψy] at h, hz.1.2⟩, ht₀⟩).of_le (by simp)
  have hfinal := hback u C_w hCw_nn y hy_cb t₀ hu_cd_z hw_i_bd
  simpa only [hψy] using hfinal

end BoundaryPointLocalBounds

end TauCeti.PDE
