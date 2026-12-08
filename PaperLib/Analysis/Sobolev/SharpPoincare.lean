module

public import PaperLib.Analysis.PDE.RectangleSpectrum
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import TauCeti.Analysis.Fourier.Wirtinger
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Sobolev.Wkp.Local.Approximation

/-!
# Sharp $L^2$ Poincaré–Friedrichs and Box Neumann–Poincaré Inequalities

This module establishes sharp $\pi^{-1}$-constant $L^2$ Poincaré inequalities on Euclidean domains
in `TauCeti.W1p` and `TauCeti.W1p0`:

* **Sharp Poincaré–Friedrichs inequality** (`Sobolev.norm_value_le_diam_div_pi_mul_norm_gradient`):
  for every bounded open set $\Omega \subset \mathbb{R}^{n+1}$ and every
  $u \in W^{1,2}_0(\Omega)$,
  $$\|u\|_{L^2(\Omega)} \le \frac{\mathrm{diam}(\Omega)}{\pi} \|\nabla u\|_{L^2(\Omega)},$$
  derived by embedding $\Omega$ into tight coordinate boxes via zero extension and applying the
  exact first Dirichlet eigenvalue $\sum_i (\pi / (b_i - a_i))^2$ of $-\Delta$ on open boxes.
* **Sharp box Neumann–Poincaré inequality**
  (`Sobolev.norm_value_sub_average_le_side_div_pi_mul_norm_gradient`): for every open coordinate
  box $Q = \prod_{i=1}^n (a_i, b_i)$ with maximal side length $H = \max_i (b_i - a_i)$ and every
  $u \in W^{1,2}(Q)$,
  $$\|u - \bar{u}_Q\|_{L^2(Q)} \le \frac{H}{\pi} \|\nabla u\|_{L^2(Q)},$$
  proved via even reflection and Wirtinger's inequality in one dimension, orthogonal coordinate
  induction in $n$ dimensions, and inner box exhaustion with local smooth approximation.
* **Exact sharpness witnesses** on $(0, 1)$ for both inequalities via $\sin(\pi x)$ and
  $\cos(\pi x)$.
-/

public section

open scoped Real Topology InnerProductSpace ENNReal Interval Distributions
open MeasureTheory Metric Set Filter TopologicalSpace TauCeti TauCeti.PDE FiniteElement

namespace Sobolev

/-! ### Sharp Dirichlet Poincaré–Friedrichs inequalities -/

private lemma finiteElement_openBox_eq_pde_openBox {n : ℕ} (a b : Fin n → ℝ) :
    FiniteElement.openBox a b = TauCeti.PDE.openBox a b := by
  ext x
  simp [FiniteElement.mem_openBox_iff]

private lemma sum_pi_div_side_sq_mul_norm_value_sq_le_norm_gradient_sq_pde_openBox {n : ℕ}
    {a b : Fin (n + 1) → ℝ} (hab : ∀ i, a i < b i)
    (u : W1p0 volume (TauCeti.PDE.openBox a b) 2) :
    (∑ i : Fin (n + 1), (π / (b i - a i)) ^ 2) *
        ‖W1p.value (u : W1p volume (TauCeti.PDE.openBox a b) 2)‖ ^ 2 ≤
      ‖W1p.gradient (u : W1p volume (TauCeti.PDE.openBox a b) 2)‖ ^ 2 := by
  obtain ⟨hcoeff, hcoercive⟩ :=
    exists_isCoercive_laplacian_of_isBounded (TauCeti.PDE.isBounded_openBox a b)
  have hsymm : ∀ v w : W1p0 volume (TauCeti.PDE.openBox a b) 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0
          (v : W1p volume (TauCeti.PDE.openBox a b) 2)
          (w : W1p volume (TauCeti.PDE.openBox a b) 2) =
        energyFormH1 (fun _ ↦ (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) 0 0
          (w : W1p volume (TauCeti.PDE.openBox a b) 2)
          (v : W1p volume (TauCeti.PDE.openBox a b) 2) :=
    fun _ _ ↦ energyFormH1_comm_of_isSymm_ae (ae_of_all _ fun _ ↦ Matrix.isSymm_one) _ _
  have hray := firstDirichletEigenvalue_mul_norm_value_sq_le hcoeff hcoercive hsymm u
  rw [firstDirichletEigenvalue_laplacian_openBox hab hcoeff hcoercive,
    energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq] at hray
  exact hray

/-- **Anisotropic sharp Poincaré–Friedrichs inequality on an open box.**
For `a b : Fin (n + 1) → ℝ` with `a i < b i` for all `i` and any `u ∈ W^{1,2}_0(openBox a b)`,
`(∑ i, (π / (b i - a i)) ^ 2) * ‖u‖_{L²}² ≤ ‖∇ u‖_{L²}²`. -/
theorem sum_pi_div_side_sq_mul_norm_value_sq_le_norm_gradient_sq_openBox {n : ℕ}
    {a b : Fin (n + 1) → ℝ} (hab : ∀ i, a i < b i)
    (u : W1p0 volume (FiniteElement.openBox a b) 2) :
    (∑ i : Fin (n + 1), (π / (b i - a i)) ^ 2) *
        ‖W1p.value (u : W1p volume (FiniteElement.openBox a b) 2)‖ ^ 2 ≤
      ‖W1p.gradient (u : W1p volume (FiniteElement.openBox a b) 2)‖ ^ 2 := by
  have hle : FiniteElement.openBox a b ≤ TauCeti.PDE.openBox a b :=
    (finiteElement_openBox_eq_pde_openBox a b).le
  let v : W1p0 volume (TauCeti.PDE.openBox a b) 2 := W1p0.extendByZeroL hle u
  have h := sum_pi_div_side_sq_mul_norm_value_sq_le_norm_gradient_sq_pde_openBox hab v
  simpa [v, W1p0.norm_value_extendByZeroL, W1p0.norm_gradient_extendByZeroL] using h

private lemma norm_value_eq_zero_of_empty {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ∅)
    (u : W1p0 volume Ω 2) :
    ‖W1p.value (u : W1p volume Ω 2)‖ = 0 := by
  let g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ (W1p.value (u : W1p volume Ω 2) x) ^ 2
  have hsq : ‖W1p.value (u : W1p volume Ω 2)‖ ^ 2 = 0 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq]
    change ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), g x = 0
    rw [hne, setIntegral_empty]
  exact sq_eq_zero_iff.mp hsq

/-- **Sharp slab Poincaré–Friedrichs inequality in `W^{1,2}_0`.**
If a bounded open set `Ω ⊂ ℝ^{n+1}` lies in the slab `{x | a ≤ x i ≤ b}`, then every
`u ∈ W^{1,2}_0(Ω)` satisfies `‖u‖_{L²} ≤ ((b - a) / π) * ‖∇ u‖_{L²}`. -/
theorem norm_value_le_slab_width_div_pi_mul_norm_gradient {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {i₀ : Fin (n + 1)} {a b : ℝ} (hab : a ≤ b)
    (hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), x i₀ ∈ Icc a b)
    (u : W1p0 volume Ω 2) :
    ‖W1p.value (u : W1p volume Ω 2)‖ ≤
      ((b - a) / π) * ‖W1p.gradient (u : W1p volume Ω 2)‖ := by
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty
  · obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
    have hR0 : 0 ≤ R := by
      obtain ⟨x, hx⟩ := hne
      have hx' := hR hx
      rw [mem_closedBall_zero_iff] at hx'
      exact (norm_nonneg x).trans hx'
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    set gnorm : ℝ := ‖W1p.gradient (u : W1p volume Ω 2)‖
    set vnorm : ℝ := ‖W1p.value (u : W1p volume Ω 2)‖
    set ε : ℝ := min 1 (δ * π / (2 * (gnorm + 1)))
    have hε : 0 < ε := lt_min zero_lt_one (by positivity)
    let lo : Fin (n + 1) → ℝ := fun i ↦ if i = i₀ then a - ε else -(R + 1)
    let hi : Fin (n + 1) → ℝ := fun i ↦ if i = i₀ then b + ε else R + 1
    have hlohi : ∀ i, lo i < hi i := fun i ↦ by
      by_cases hi₀ : i = i₀ <;> simp [lo, hi, hi₀] <;> linarith
    have hsub : Ω ≤ FiniteElement.openBox lo hi := by
      intro x hx
      rw [FiniteElement.mem_openBox_iff]
      intro i
      by_cases hi₀ : i = i₀
      · subst hi₀
        have hx' := hslab x hx
        simp only [lo, hi, ↓reduceIte]
        constructor <;> linarith [hx'.1, hx'.2]
      · simp only [lo, hi, hi₀, ↓reduceIte]
        have hx' : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hx
        have hcoord : |x i| ≤ R := (PiLp.norm_apply_le x i).trans hx'
        rw [abs_le] at hcoord
        constructor <;> linarith [hcoord.1, hcoord.2]
    let v : W1p0 volume (FiniteElement.openBox lo hi) 2 := W1p0.extendByZeroL hsub u
    have hbox := sum_pi_div_side_sq_mul_norm_value_sq_le_norm_gradient_sq_openBox hlohi v
    have hterm : (π / (hi i₀ - lo i₀)) ^ 2 ≤ ∑ i : Fin (n + 1), (π / (hi i - lo i)) ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ (π / (hi i - lo i)) ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
    have hsq : (π / (hi i₀ - lo i₀)) ^ 2 * vnorm ^ 2 ≤ gnorm ^ 2 := by
      have hv1 : ‖W1p.value (v : W1p volume (FiniteElement.openBox lo hi) 2)‖ = vnorm :=
        W1p0.norm_value_extendByZeroL hsub u
      have hv2 : ‖W1p.gradient (v : W1p volume (FiniteElement.openBox lo hi) 2)‖ = gnorm :=
        W1p0.norm_gradient_extendByZeroL hsub u
      rw [hv1, hv2] at hbox
      exact (mul_le_mul_of_nonneg_right hterm (sq_nonneg vnorm)).trans hbox
    have hwidth : hi i₀ - lo i₀ = (b - a) + 2 * ε := by simp [lo, hi]; ring
    have hwidth_pos : 0 < hi i₀ - lo i₀ := by linarith [hlohi i₀]
    have hval_le : vnorm ≤ ((hi i₀ - lo i₀) / π) * gnorm := by
      have h1 : (π / (hi i₀ - lo i₀) * vnorm) ^ 2 ≤ gnorm ^ 2 := by simpa [mul_pow] using hsq
      have h2 : π / (hi i₀ - lo i₀) * vnorm ≤ gnorm := le_of_sq_le_sq h1 (norm_nonneg _)
      calc vnorm = ((hi i₀ - lo i₀) / π) * (π / (hi i₀ - lo i₀) * vnorm) := by
            field_simp [Real.pi_ne_zero, hwidth_pos.ne']
        _ ≤ ((hi i₀ - lo i₀) / π) * gnorm := mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [hwidth] at hval_le
    have hε_le : ε ≤ δ * π / (2 * (gnorm + 1)) := min_le_right _ _
    have hrem : (2 * ε / π) * gnorm ≤ δ := by
      have hden : 0 < gnorm + 1 := by positivity
      have hmul : 2 * ε / π ≤ δ / (gnorm + 1) := by
        rw [div_le_div_iff₀ Real.pi_pos hden]
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (gnorm + 1))).mp hε_le
        linarith
      calc (2 * ε / π) * gnorm ≤ (δ / (gnorm + 1)) * gnorm :=
            mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
        _ ≤ (δ / (gnorm + 1)) * (gnorm + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = δ := div_mul_cancel₀ δ hden.ne'
    calc vnorm ≤ (((b - a) + 2 * ε) / π) * gnorm := hval_le
      _ = ((b - a) / π) * gnorm + (2 * ε / π) * gnorm := by ring
      _ ≤ ((b - a) / π) * gnorm + δ := by linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact (norm_value_eq_zero_of_empty hne u).le.trans
      (mul_nonneg (div_nonneg (sub_nonneg.mpr hab) Real.pi_pos.le) (norm_nonneg _))

/-- **Sharp Poincaré–Friedrichs inequality on a bounded open set in `ℝ^{n+1}`.**
For every bounded open set `Ω ⊂ ℝ^{n+1}` and every `u ∈ W^{1,2}_0(Ω)`,
`‖u‖_{L²(Ω)} ≤ (diam(Ω) / π) * ‖∇ u‖_{L²(Ω)}`. -/
theorem norm_value_le_diam_div_pi_mul_norm_gradient {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (u : W1p0 volume Ω 2) :
    ‖W1p.value (u : W1p volume Ω 2)‖ ≤
      (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) / π) *
        ‖W1p.gradient (u : W1p volume Ω 2)‖ := by
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).Nonempty
  · let S : Set ℝ := (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x 0) ''
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
    have hSne : S.Nonempty := hne.image _
    have hlip : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x 0) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] using
          PiLp.norm_apply_le (x - y) 0
    have hSbdd : Bornology.IsBounded S := hlip.isBounded_image hΩ
    have hle : sInf S ≤ sSup S := by
      obtain ⟨s, hs⟩ := hSne
      exact (csInf_le hSbdd.bddBelow hs).trans (le_csSup hSbdd.bddAbove hs)
    have hslab : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        x 0 ∈ Icc (sInf S) (sSup S) := fun x hx ↦
      ⟨csInf_le hSbdd.bddBelow ⟨x, hx, rfl⟩, le_csSup hSbdd.bddAbove ⟨x, hx, rfl⟩⟩
    have hspan : sSup S - sInf S ≤ Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      rw [sub_le_iff_le_add]
      refine csSup_le hSne ?_
      rintro _ ⟨x, hx, rfl⟩
      have hinf : x 0 - Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≤ sInf S := by
        refine le_csInf hSne ?_
        rintro _ ⟨y, hy, rfl⟩
        have hd : dist x y ≤ Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
          Metric.dist_le_diam_of_mem hΩ hx hy
        have hc : |x 0 - y 0| ≤ dist x y := by
          simpa [Real.norm_eq_abs, dist_eq_norm] using PiLp.norm_apply_le (x - y) 0
        linarith [(abs_le.mp hc).2]
      linarith
    calc ‖W1p.value (u : W1p volume Ω 2)‖
        ≤ ((sSup S - sInf S) / π) * ‖W1p.gradient (u : W1p volume Ω 2)‖ :=
            norm_value_le_slab_width_div_pi_mul_norm_gradient hΩ hle hslab u
      _ ≤ (Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) / π) *
            ‖W1p.gradient (u : W1p volume Ω 2)‖ := by gcongr
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact (norm_value_eq_zero_of_empty hne u).le.trans
      (mul_nonneg (div_nonneg Metric.diam_nonneg Real.pi_pos.le) (norm_nonneg _))

/-- **Full $H^1$ norm bound on `W^{1,2}_0(Ω)` from the sharp Poincaré–Friedrichs inequality.**
For every bounded open set `Ω ⊂ ℝ^{n+1}` and `u ∈ W^{1,2}_0(Ω)`,
`‖u‖_{H¹(Ω)} ≤ (1 + diam(Ω) / π) * ‖∇ u‖_{L²(Ω)}`. -/
theorem norm_w1p0_le_one_add_diam_div_pi_mul_norm_gradient {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (u : W1p0 volume Ω 2) :
    ‖(u : W1p volume Ω 2)‖ ≤
      (1 + Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) / π) *
        ‖W1p.gradient (u : W1p volume Ω 2)‖ := by
  have h1 := W1p.norm_le_norm_value_add_norm_gradient (u : W1p volume Ω 2)
  have h2 := norm_value_le_diam_div_pi_mul_norm_gradient hΩ u
  linarith

/-! ### Sharp 1D and $n$-D box Neumann–Poincaré inequalities -/

/-- **Sharp 1D Neumann–Poincaré inequality for `C¹` functions on `[a, b]`.**
Derived by even reflection onto `[a, 2b - a]` and Wirtinger's inequality
(`TauCeti.integral_norm_sub_average_sq_le`). -/
theorem intervalIntegral_sq_sub_average_le_pi_sq {a b : ℝ} (hab : a < b)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hf' : ContinuousOn f' (Icc a b)) :
    ∫ x in a..b, (f x - ⨍ y in a..b, f y) ^ 2 ≤
      ((b - a) / π) ^ 2 * ∫ x in a..b, (f' x) ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h2ab : a < 2 * b - a := by linarith
  let F : ℝ → ℝ := fun t ↦ if t ≤ b then f t else f (2 * b - t)
  let F' : ℝ → ℝ := fun t ↦ if t ≤ b then f' t else -f' (2 * b - t)
  have hfc : ContinuousOn f (Icc a b) := fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt
  have hrefl_maps : MapsTo (fun s : ℝ ↦ 2 * b - s) (Icc b (2 * b - a)) (Icc a b) := fun s hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrefl_cont : Continuous (fun s : ℝ ↦ 2 * b - s) := continuous_const.sub continuous_id
  have hF_cont : ContinuousOn F (Icc a (2 * b - a)) := by
    have hleft : ContinuousOn F (Icc a b) := hfc.congr fun s hs ↦ by simp [F, hs.2]
    have hright : ContinuousOn F (Icc b (2 * b - a)) := by
      refine (hfc.comp hrefl_cont.continuousOn hrefl_maps).congr fun s hs ↦ ?_
      by_cases hsb : s ≤ b
      · have hseq : s = b := le_antisymm hsb hs.1
        subst hseq
        simp only [F, le_refl, ↓reduceIte]
        congr 1; ring
      · simp [F, hsb]
    have hsub : Icc a (2 * b - a) = Icc a b ∪ Icc b (2 * b - a) :=
      (Icc_union_Icc_eq_Icc hab.le (by linarith)).symm
    exact hsub ▸ hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
  have hF_deriv : ∀ t ∈ Ioo a (2 * b - a) \ ({b} : Set ℝ), HasDerivAt F (F' t) t := by
    rintro t ⟨ht, htb⟩
    rw [mem_singleton_iff] at htb
    rcases lt_or_gt_of_ne htb with hlt | hgt
    · have hev : F =ᶠ[𝓝 t] f := Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ by
        simp [F, le_of_lt hs]
      simpa [F', hlt.le] using (hf t ⟨ht.1.le, hlt.le⟩).congr_of_eventuallyEq hev
    · have hev : F =ᶠ[𝓝 t] fun s ↦ f (2 * b - s) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ by simp [F, not_le.mpr hs]
      have hcomp := (hf (2 * b - t) ⟨by linarith [ht.2], by linarith⟩).comp t
        ((hasDerivAt_const t (2 * b)).sub (hasDerivAt_id t))
      simpa [F', not_le.mpr hgt, mul_neg, mul_one] using hcomp.congr_of_eventuallyEq hev
  have hF'_int_left : IntervalIntegrable F' volume a b :=
    (hf'.intervalIntegrable_of_Icc hab.le).congr fun t ht ↦ by
      rw [uIoc_of_le hab.le] at ht; simp [F', ht.2]
  have hF'_int_right : IntervalIntegrable F' volume b (2 * b - a) := by
    have hcont : ContinuousOn (fun s ↦ -f' (2 * b - s)) (Icc b (2 * b - a)) :=
      (hf'.comp hrefl_cont.continuousOn hrefl_maps).neg
    exact (hcont.intervalIntegrable_of_Icc (by linarith)).congr fun t ht ↦ by
      rw [uIoc_of_le (by linarith)] at ht; simp [F', not_le.mpr ht.1]
  have hF'_int : IntervalIntegrable F' volume a (2 * b - a) := hF'_int_left.trans hF'_int_right
  have hF_ac : AbsolutelyContinuousOnInterval F a (2 * b - a) :=
    ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := {b})
      (by simpa [uIcc_of_le h2ab.le] using hF_cont) (Set.countable_singleton b)
      (by simpa [min_eq_left h2ab.le, max_eq_right h2ab.le] using hF_deriv) hF'_int
  have hF_ae : ∀ᵐ t, t ∈ uIoc a (2 * b - a) → HasDerivAt F (F' t) t := by
    have hnull : volume ({b, 2 * b - a} : Set ℝ) = 0 :=
      (Set.to_countable ({b, 2 * b - a} : Set ℝ)).measure_zero volume
    rw [ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) hnull
    push Not at ht
    rw [uIoc_of_le h2ab.le] at ht
    by_contra hnot
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    exact ht.2 (hF_deriv t ⟨⟨ht.1.1, lt_of_le_of_ne ht.1.2 hnot.2⟩, hnot.1⟩)
  have hF_eq : F a = F (2 * b - a) := by
    have hnot : ¬ (2 * b - a ≤ b) := by linarith
    simp [F, hab.le, hnot]
  have hF'_memLp : MemLp F' 2 (volume.restrict (Ioc a (2 * b - a))) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'
    refine MemLp.of_bound
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le h2ab.le).mp hF'_int).aestronglyMeasurable
      M ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    by_cases htb : t ≤ b
    · simp only [F', htb, ↓reduceIte]; exact hM t ⟨ht.1.le, htb⟩
    · simp only [F', htb, ↓reduceIte, norm_neg]
      exact hM (2 * b - t) ⟨by linarith [ht.2], by linarith [not_le.mp htb]⟩
  have hwirt := TauCeti.integral_norm_sub_average_sq_le h2ab hF_ac hF_ae hF_eq hF'_memLp
  have h_even_int : ∀ (g : ℝ → ℝ), ContinuousOn g (Icc a b) →
      ∫ t in a..(2 * b - a), (if t ≤ b then g t else g (2 * b - t)) =
        2 * ∫ t in a..b, g t := by
    intro g hg
    have hgL : IntervalIntegrable (fun t ↦ if t ≤ b then g t else g (2 * b - t)) volume a b :=
      (hg.intervalIntegrable_of_Icc hab.le).congr fun t ht ↦ by
        rw [uIoc_of_le hab.le] at ht; simp [ht.2]
    have hgR : IntervalIntegrable (fun t ↦ if t ≤ b then g t else g (2 * b - t)) volume b
        (2 * b - a) := by
      have hcont : ContinuousOn (fun t ↦ g (2 * b - t)) (Icc b (2 * b - a)) :=
        hg.comp hrefl_cont.continuousOn hrefl_maps
      exact (hcont.intervalIntegrable_of_Icc (by linarith)).congr fun t ht ↦ by
        rw [uIoc_of_le (by linarith)] at ht; simp [not_le.mpr ht.1]
    rw [← intervalIntegral.integral_add_adjacent_intervals hgL hgR]
    have hL : ∫ t in a..b, (if t ≤ b then g t else g (2 * b - t)) = ∫ t in a..b, g t :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
        rw [uIoc_of_le hab.le] at ht; simp [ht.2])
    have hR : ∫ t in b..(2 * b - a), (if t ≤ b then g t else g (2 * b - t)) =
        ∫ t in a..b, g t := by
      have h1 : ∫ t in b..(2 * b - a), (if t ≤ b then g t else g (2 * b - t)) =
          ∫ t in b..(2 * b - a), g (2 * b - t) :=
        intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
          rw [uIoc_of_le (by linarith)] at ht; simp [not_le.mpr ht.1])
      rw [h1, intervalIntegral.integral_comp_sub_left g (2 * b)]
      congr 1 <;> ring
    rw [hL, hR]; ring
  have havg : ⨍ y in a..(2 * b - a), F y = ⨍ y in a..b, f y := by
    have hFint : ∫ y in a..(2 * b - a), F y = 2 * ∫ y in a..b, f y := h_even_int f hfc
    have hlen : 2 * b - a - a = 2 * (b - a) := by ring
    rw [interval_average_eq, interval_average_eq, smul_eq_mul, smul_eq_mul, hFint, hlen]
    field_simp [hba.ne']
  have hlhs : ∫ x in a..(2 * b - a), ‖F x - ⨍ y in a..(2 * b - a), F y‖ ^ 2 =
      2 * ∫ x in a..b, (f x - ⨍ y in a..b, f y) ^ 2 := by
    rw [havg]
    have heq : (fun x ↦ ‖F x - ⨍ y in a..b, f y‖ ^ 2) =
        fun x ↦ if x ≤ b then (f x - ⨍ y in a..b, f y) ^ 2
          else (f (2 * b - x) - ⨍ y in a..b, f y) ^ 2 := by
      ext x; by_cases hx : x ≤ b <;> simp [F, hx, Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact h_even_int (fun t ↦ (f t - ⨍ y in a..b, f y) ^ 2)
      ((hfc.sub continuousOn_const).pow 2)
  have hrhs : ∫ x in a..(2 * b - a), ‖F' x‖ ^ 2 = 2 * ∫ x in a..b, (f' x) ^ 2 := by
    have heq : (fun x ↦ ‖F' x‖ ^ 2) =
        fun x ↦ if x ≤ b then (f' x) ^ 2 else (f' (2 * b - x)) ^ 2 := by
      ext x; by_cases hx : x ≤ b <;> simp [F', hx, Real.norm_eq_abs, sq_abs]
    rw [heq]
    exact h_even_int (fun t ↦ (f' t) ^ 2) (hf'.pow 2)
  have hconst : (2 * b - a - a) / (2 * π) = (b - a) / π := by
    have hlen : 2 * b - a - a = 2 * (b - a) := by ring
    rw [hlen]
    field_simp [Real.pi_ne_zero]
  rw [hlhs, hrhs, hconst] at hwirt
  linarith

private noncomputable def consZeroCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (Fin.cons (0 : ℝ) (WithLp.ofLp v))
      map_add' := fun u v ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
      map_smul' := fun r v ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp }

private lemma cons_eq_smul_add {n : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) t (WithLp.ofLp y)) =
      t • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) + consZeroCLM n y := by
  ext i
  refine Fin.cases ?_ ?_ i <;> simp [consZeroCLM]

private lemma continuous_cons_prod {n : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) p.2 (WithLp.ofLp p.1))) := by
  have h : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) p.2 (WithLp.ofLp p.1))) =
      fun p ↦ p.2 • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) + consZeroCLM n p.1 :=
    funext fun ⟨y, t⟩ ↦ cons_eq_smul_add t y
  rw [h]
  fun_prop

private lemma gradient_apply_eq_fderiv_single {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have h1 : ⟪gradient f x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
      fderiv ℝ f x (EuclideanSpace.single i 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have h2 : ⟪gradient f x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = gradient f x i := by
    rw [EuclideanSpace.inner_single_right]; simp
  exact h2.symm.trans h1

private lemma setIntegral_openBox_succ {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hab : ∀ i, a i < b i) {g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hg : IntegrableOn g (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∫ x in (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin (n + 1)))), g x =
      ∫ y in (FiniteElement.openBox (fun j : Fin n ↦ a j.succ) (fun j : Fin n ↦ b j.succ) :
          Set (EuclideanSpace ℝ (Fin n))),
        ∫ t in a 0..b 0, g (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))) := by
  let a' : Fin n → ℝ := fun j ↦ a j.succ
  let b' : Fin n → ℝ := fun j ↦ b j.succ
  let Q' : Set (EuclideanSpace ℝ (Fin n)) := (FiniteElement.openBox a' b' : Set _)
  let e : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun p ↦ WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp p.2))
  have hmp_prod : MeasurePreserving e (volume.prod volume) volume := by
    have h1 : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
        (volume : Measure (Fin (n + 1) → ℝ)) := by
      simpa [volume_pi] using
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ (volume : Measure ℝ)) 0).symm
    have h2 : MeasurePreserving
        (Prod.map (id : ℝ → ℝ) (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)))
        ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin n))))
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin n))
    have hcomp := ((PiLp.volume_preserving_toLp (Fin (n + 1))).comp h1).comp h2
    convert hcomp using 1
    ext ⟨t, y⟩ i
    refine Fin.cases ?_ ?_ i <;> simp [e]
  have hpre : e ⁻¹' (FiniteElement.openBox a b : Set _) = Ioo (a 0) (b 0) ×ˢ Q' := by
    ext ⟨t, y⟩
    simp only [mem_preimage, mem_prod, mem_Ioo, SetLike.mem_coe, FiniteElement.mem_openBox_iff,
      Q', a', b', e]
    constructor
    · intro h; exact ⟨h 0, fun j ↦ by simpa using h j.succ⟩
    · rintro ⟨h0, hj⟩ i
      refine Fin.cases ?_ ?_ i
      · simpa using h0
      · intro j; simpa using hj j
  have hmeas_e : MeasurableEmbedding e := by
    let e_equiv : ℝ × EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm).trans
        (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm).trans
          (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)))
    have heq : (e_equiv : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) = e := by
      ext ⟨t, y⟩ i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro j; rfl
    exact heq ▸ e_equiv.measurableEmbedding
  have h1 : ∫ x in (FiniteElement.openBox a b : Set _), g x =
      ∫ p in Ioo (a 0) (b 0) ×ˢ Q', g (e p) := by
    rw [← hpre]
    exact (hmp_prod.setIntegral_preimage_emb hmeas_e g _).symm
  rw [h1, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hint_prod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ g (e p))
      ((volume.restrict (Ioo (a 0) (b 0))).prod (volume.restrict Q')) := by
    rw [Measure.prod_restrict, ← hpre]
    exact (hmp_prod.integrableOn_comp_preimage hmeas_e).mpr hg
  rw [integral_prod_symm _ hint_prod]
  refine setIntegral_congr_fun (FiniteElement.openBox a' b').isOpen.measurableSet fun y _ ↦ ?_
  rw [intervalIntegral.integral_of_le (hab 0).le, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma intervalIntegral_sq_average_le {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc a b)) :
    (b - a) * (⨍ t in a..b, h t) ^ 2 ≤ ∫ t in a..b, (h t) ^ 2 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h0 : 0 ≤ ∫ t in a..b, (h t - ⨍ s in a..b, h s) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun t _ ↦ sq_nonneg _
  have hint1 : IntervalIntegrable (fun t ↦ (h t) ^ 2) volume a b :=
    (hh.pow 2).intervalIntegrable_of_Icc hab.le
  have hint2 : IntervalIntegrable (fun t ↦ 2 * (⨍ s in a..b, h s) * h t) volume a b :=
    (hh.const_mul _).intervalIntegrable_of_Icc hab.le
  have havg_mul : ∫ t in a..b, h t = (b - a) * ⨍ s in a..b, h s := by
    rw [interval_average_eq, smul_eq_mul]; field_simp [hba.ne']
  have hexp : ∫ t in a..b, (h t - ⨍ s in a..b, h s) ^ 2 =
      (∫ t in a..b, (h t) ^ 2) - (b - a) * (⨍ s in a..b, h s) ^ 2 := by
    have hfun : (fun t ↦ (h t - ⨍ s in a..b, h s) ^ 2) =
        fun t ↦ ((h t) ^ 2 - 2 * (⨍ s in a..b, h s) * h t) + (⨍ s in a..b, h s) ^ 2 := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_add (hint1.sub hint2) intervalIntegrable_const,
      intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, havg_mul]
    ring
  linarith

private lemma hasFDerivAt_intervalAverage_cons {n : ℕ} {a₀ b₀ : ℝ}
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : ContDiff ℝ 1 f)
    (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦
        ⨍ t in a₀..b₀, f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp z))))
      ((b₀ - a₀)⁻¹ • ∫ t in a₀..b₀,
        (fderiv ℝ f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y)))).comp (consZeroCLM n)) y := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun z t ↦ f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp z)))
  let F' : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun z t ↦ (fderiv ℝ f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp z)))).comp (consZeroCLM n)
  have hcons_fderiv : ∀ (t : ℝ) (z : EuclideanSpace ℝ (Fin n)),
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 (Fin.cons t (WithLp.ofLp w))) (consZeroCLM n) z := fun t z ↦ by
    have heq : (fun w : EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 (Fin.cons t (WithLp.ofLp w))) =
        fun w ↦ t • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) + consZeroCLM n w :=
      funext fun w ↦ cons_eq_smul_add t w
    rw [heq]
    exact (consZeroCLM n).hasFDerivAt.const_add _
  have hdiff : ∀ z t, HasFDerivAt (fun w ↦ F w t) (F' z t) z := fun z t ↦
    ((hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp z (hcons_fderiv t z)
  have hF'_cont : Continuous (Function.uncurry F') :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin (n + 1))) ℝ).flip (consZeroCLM n)).continuous.comp
      ((hf.continuous_fderiv one_ne_zero).comp continuous_cons_prod)
  obtain ⟨B, hB⟩ := (isCompact_closedBall y 1 |>.prod (isCompact_uIcc (a := a₀) (b := b₀)))
    |>.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hF_cont : ∀ z, Continuous (F z) := fun z ↦
    hf.continuous.comp (continuous_cons_prod.comp (continuous_const.prodMk continuous_id))
  have hbound : ∀ᵐ t ∂volume.restrict (Ι a₀ b₀), ∀ z ∈ Metric.ball y 1, ‖F' z t‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht z hz
    exact hB (z, t) ⟨Metric.ball_subset_closedBall hz, Ioc_subset_Icc_self ht⟩
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (s := Metric.ball y 1) (Metric.ball_mem_nhds y zero_lt_one)
    (Filter.Eventually.of_forall fun z ↦ (hF_cont z).aestronglyMeasurable)
    ((hF_cont y).intervalIntegrable a₀ b₀)
    ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    hbound intervalIntegrable_const (ae_of_all _ fun t z _ ↦ hdiff z t)
  have havg_fun : (fun z : EuclideanSpace ℝ (Fin n) ↦
      ⨍ t in a₀..b₀, f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp z)))) =
      fun z ↦ (b₀ - a₀)⁻¹ • ∫ t in a₀..b₀, F z t :=
    funext fun z ↦ interval_average_eq (F z) a₀ b₀
  rw [havg_fun]
  exact hmain.const_smul (b₀ - a₀)⁻¹

/-- **Anisotropic sharp Neumann–Poincaré inequality for `C¹` functions on an open coordinate box.**
For every `f ∈ C¹(ℝⁿ)` and open box `Q = ∏ (a_i, b_i)`,
`∫_Q (f - f̄_Q)² ≤ ∑_i ((b_i - a_i) / π)² ∫_Q (∂_i f)²`. -/
theorem setIntegral_sq_sub_average_le_anisotropic_of_contDiff :
    ∀ {n : ℕ} {a b : Fin n → ℝ} (_hab : ∀ i, a i < b i)
      {f : EuclideanSpace ℝ (Fin n) → ℝ} (_hf : ContDiff ℝ 1 f),
      ∫ x in (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin n))),
          (f x - ⨍ y in (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin n))), f y) ^ 2 ≤
        ∑ i : Fin n, ((b i - a i) / π) ^ 2 *
          ∫ x in (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin n))),
            (gradient f x i) ^ 2
  | 0, a, b, _hab, f, _hf => by
      have hconst : ∀ x y : EuclideanSpace ℝ (Fin 0), f x = f y := fun x y ↦
        congr_arg f (Subsingleton.elim x y)
      have havg : ⨍ y in (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin 0))), f y =
          f 0 := by
        have hpos : volume (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin 0))) ≠ 0 := by
          rw [FiniteElement.volume_openBox]; simp
        have hcongr : ∀ᵐ x ∂volume,
            x ∈ (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin 0))) → f x = f 0 :=
          ae_of_all _ fun x _ ↦ hconst x 0
        rw [setAverage_congr_fun (FiniteElement.openBox a b).isOpen.measurableSet hcongr,
          setAverage_const hpos (FiniteElement.volume_openBox_ne_top a b)]
      have hzero : ∫ x in (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin 0))),
          (f x - ⨍ y in (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin 0))), f y) ^ 2 =
            0 := by
        rw [havg]
        have : ∀ x : EuclideanSpace ℝ (Fin 0), (f x - f 0) ^ 2 = 0 := fun x ↦ by
          rw [hconst x 0, sub_self, zero_pow two_ne_zero]
        simp [this]
      simp [hzero]
  | n + 1, a, b, hab, f, hf => by
      let a' : Fin n → ℝ := fun j ↦ a j.succ
      let b' : Fin n → ℝ := fun j ↦ b j.succ
      have hab' : ∀ j, a' j < b' j := fun j ↦ hab j.succ
      let Q : Set (EuclideanSpace ℝ (Fin (n + 1))) := (FiniteElement.openBox a b : Set _)
      let Q' : Set (EuclideanSpace ℝ (Fin n)) := (FiniteElement.openBox a' b' : Set _)
      let g : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun y ↦ ⨍ t in a 0..b 0, f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y)))
      have hba0 : 0 < b 0 - a 0 := sub_pos.mpr (hab 0)
      have hvolQ : volume.real Q = (b 0 - a 0) * volume.real Q' := by
        simp only [Measure.real, Q, Q', FiniteElement.volume_openBox, Fin.prod_univ_succ,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hba0.le, a', b']
      have hvolQ'_pos : 0 < volume.real Q' :=
        ENNReal.toReal_pos (FiniteElement.volume_openBox_pos hab').ne'
          (FiniteElement.volume_openBox_ne_top a' b')
      have hQ_int : ∀ {h : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}, Continuous h →
          IntegrableOn h Q := fun hh ↦
        (hh.continuousOn.integrableOn_compact
          (FiniteElement.isBounded_openBox a b).isCompact_closure).mono_set subset_closure
      have hQ'_int : ∀ {h : EuclideanSpace ℝ (Fin n) → ℝ}, Continuous h →
          IntegrableOn h Q' := fun hh ↦
        (hh.continuousOn.integrableOn_compact
          (FiniteElement.isBounded_openBox a' b').isCompact_closure).mono_set subset_closure
      have hg_fderiv := fun y ↦ hasFDerivAt_intervalAverage_cons (a₀ := a 0) (b₀ := b 0) hf y
      have hg_diff : Differentiable ℝ g := fun y ↦ (hg_fderiv y).differentiableAt
      have hg_cont : Continuous g := hg_diff.continuous
      have hg_c1 : ContDiff ℝ 1 g := by
        rw [contDiff_one_iff_fderiv]
        refine ⟨hg_diff, ?_⟩
        rw [show fderiv ℝ g = fun y ↦ (b 0 - a 0)⁻¹ • ∫ t in a 0..b 0,
            (fderiv ℝ f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y)))).comp (consZeroCLM n) from
          funext fun y ↦ (hg_fderiv y).fderiv]
        refine Continuous.const_smul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
            (f := fun y t ↦
              (fderiv ℝ f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y)))).comp (consZeroCLM n))
            (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
              (EuclideanSpace ℝ (Fin (n + 1))) ℝ).flip (consZeroCLM n)).continuous.comp
              ((hf.continuous_fderiv one_ne_zero).comp continuous_cons_prod)) _ _)
          ((b 0 - a 0)⁻¹ : ℝ)
      have havg_eq : ⨍ x in Q, f x = ⨍ y in Q', g y := by
        rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hvolQ]
        have hfint : ∫ x in Q, f x =
            ∫ y in Q', ∫ t in a 0..b 0, f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))) :=
          setIntegral_openBox_succ hab (hQ_int hf.continuous)
        have hgin : ∫ y in Q', g y = (b 0 - a 0)⁻¹ *
            ∫ y in Q', ∫ t in a 0..b 0, f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))) := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun (FiniteElement.openBox a' b').isOpen.measurableSet
            fun y _ ↦ by simp [g, interval_average_eq]
        rw [hgin, ← hfint]
        field_simp [hba0.ne', hvolQ'_pos.ne']
      have hintA : IntegrableOn
          (fun y ↦ ∫ t in a 0..b 0,
            (f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))) - g y) ^ 2) Q' :=
        hQ'_int (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (((hf.continuous.comp continuous_cons_prod).sub (hg_cont.comp continuous_fst)).pow 2)
          _ _)
      have hpyth : ∫ x in Q, (f x - ⨍ y in Q, f y) ^ 2 =
          (∫ y in Q', ∫ t in a 0..b 0,
              (f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))) - g y) ^ 2) +
            (b 0 - a 0) * ∫ y in Q', (g y - ⨍ z in Q', g z) ^ 2 := by
        have hsq_cont : Continuous (fun x ↦ (f x - ⨍ y in Q, f y) ^ 2) :=
          (hf.continuous.sub continuous_const).pow 2
        have hfub : ∫ x in Q, (f x - ⨍ y in Q, f y) ^ 2 =
            ∫ y in Q', ∫ t in a 0..b 0,
              (f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))) - ⨍ z in Q, f z) ^ 2 :=
          setIntegral_openBox_succ hab (hQ_int hsq_cont)
        rw [hfub, havg_eq]
        have hsplit : ∀ y : EuclideanSpace ℝ (Fin n),
            ∫ t in a 0..b 0,
              (f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))) - ⨍ z in Q', g z) ^ 2 =
            (∫ t in a 0..b 0, (f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))) - g y) ^ 2) +
              (b 0 - a 0) * (g y - ⨍ z in Q', g z) ^ 2 := by
          intro y
          let h : ℝ → ℝ := fun t ↦ f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y)))
          have hh_cont : Continuous h :=
            hf.continuous.comp (continuous_cons_prod.comp (continuous_const.prodMk continuous_id))
          have h1 : IntervalIntegrable (fun t ↦ (h t - g y) ^ 2) volume (a 0) (b 0) :=
            ((hh_cont.sub continuous_const).pow 2).intervalIntegrable _ _
          have h2 : IntervalIntegrable (fun t ↦ 2 * (g y - ⨍ z in Q', g z) * (h t - g y))
              volume (a 0) (b 0) :=
            ((hh_cont.sub continuous_const).const_mul _).intervalIntegrable _ _
          have hid : (fun t ↦ (h t - ⨍ z in Q', g z) ^ 2) =
              fun t ↦ ((h t - g y) ^ 2 + 2 * (g y - ⨍ z in Q', g z) * (h t - g y)) +
                (g y - ⨍ z in Q', g z) ^ 2 := by ext t; ring
          have hmul_g : ∫ t in a 0..b 0, h t = (b 0 - a 0) * g y := by
            simp only [g, h, interval_average_eq, smul_eq_mul]; field_simp [hba0.ne']
          have hcross : ∫ t in a 0..b 0, (h t - g y) = 0 := by
            rw [intervalIntegral.integral_sub (hh_cont.intervalIntegrable _ _)
              intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, hmul_g]
            ring
          change ∫ t in a 0..b 0, (h t - ⨍ z in Q', g z) ^ 2 = _
          rw [hid, intervalIntegral.integral_add (h1.add h2) intervalIntegrable_const,
            intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
            hcross, mul_zero, add_zero, intervalIntegral.integral_const, smul_eq_mul]
        have hintB : IntegrableOn (fun y ↦ (b 0 - a 0) * (g y - ⨍ z in Q', g z) ^ 2) Q' :=
          hQ'_int (continuous_const.mul ((hg_cont.sub continuous_const).pow 2))
        rw [setIntegral_congr_fun (FiniteElement.openBox a' b').isOpen.measurableSet
          fun y _ ↦ hsplit y, integral_add hintA hintB, integral_const_mul]
      have hgrad_cont : ∀ i : Fin (n + 1), Continuous (fun x ↦ (gradient f x i) ^ 2) := fun i ↦ by
        have heq : (fun x ↦ (gradient f x i) ^ 2) =
            fun x ↦ (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2 :=
          funext fun x ↦ congr_arg (· ^ 2) (gradient_apply_eq_fderiv_single x i)
        rw [heq]
        exact ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
      have hterm0 : ∫ y in Q', ∫ t in a 0..b 0,
            (f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))) - g y) ^ 2 ≤
          ((b 0 - a 0) / π) ^ 2 * ∫ x in Q, (gradient f x 0) ^ 2 := by
        rw [setIntegral_openBox_succ hab (hQ_int (hgrad_cont 0)), ← integral_const_mul]
        have hintR : IntegrableOn
            (fun y ↦ ((b 0 - a 0) / π) ^ 2 * ∫ t in a 0..b 0,
              (gradient f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))) 0) ^ 2) Q' :=
          hQ'_int (continuous_const.mul
            (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (f := fun y t ↦ (gradient f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))) 0) ^ 2)
              ((hgrad_cont 0).comp continuous_cons_prod) _ _))
        refine setIntegral_mono_on hintA hintR (FiniteElement.openBox a' b').isOpen.measurableSet
          fun y _ ↦ ?_
        have hline_deriv : ∀ t ∈ Icc (a 0) (b 0),
            HasDerivAt (fun s ↦ f (WithLp.toLp 2 (Fin.cons s (WithLp.ofLp y))))
              (gradient f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))) 0) t := fun t _ ↦ by
          rw [gradient_apply_eq_fderiv_single]
          have hpath : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (Fin.cons s (WithLp.ofLp y)))
              (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) t := by
            simp_rw [cons_eq_smul_add]
            simpa using ((hasDerivAt_id t).smul_const
              (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ))).add_const (consZeroCLM n y)
          exact ((hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt
            t hpath
        have hline_cont : ContinuousOn
            (fun t ↦ gradient f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))) 0)
            (Icc (a 0) (b 0)) := by
          have hc : Continuous (fun t ↦
              gradient f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))) 0) := by
            simp_rw [gradient_apply_eq_fderiv_single]
            exact ((hf.continuous_fderiv one_ne_zero).comp
              (continuous_cons_prod.comp (continuous_const.prodMk continuous_id))).clm_apply
              continuous_const
          exact hc.continuousOn
        exact intervalIntegral_sq_sub_average_le_pi_sq (hab 0) hline_deriv hline_cont
      have hih := setIntegral_sq_sub_average_le_anisotropic_of_contDiff hab' hg_c1
      have hgrad_g_eq : ∀ (y : EuclideanSpace ℝ (Fin n)) (j : Fin n),
          gradient g y j =
            ⨍ t in a 0..b 0, gradient f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))) j.succ := by
        intro y j
        rw [gradient_apply_eq_fderiv_single, (hg_fderiv y).fderiv, smul_apply]
        have hι_single : consZeroCLM n (EuclideanSpace.single j (1 : ℝ)) =
            EuclideanSpace.single j.succ (1 : ℝ) := by
          ext i; refine Fin.cases ?_ ?_ i
          · simp [consZeroCLM]
          · intro k; simp [consZeroCLM, Pi.single_apply, Fin.succ_inj]
        have hcont_clm : Continuous (fun t : ℝ ↦
            (fderiv ℝ f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y)))).comp (consZeroCLM n)) :=
          ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
            (EuclideanSpace ℝ (Fin (n + 1))) ℝ).flip (consZeroCLM n)).continuous.comp
            ((hf.continuous_fderiv one_ne_zero).comp
              (continuous_cons_prod.comp (continuous_const.prodMk continuous_id)))
        have happly : (∫ t in a 0..b 0,
            (fderiv ℝ f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y)))).comp (consZeroCLM n))
            (EuclideanSpace.single j (1 : ℝ)) =
            ∫ t in a 0..b 0,
              fderiv ℝ f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y)))
                (EuclideanSpace.single j.succ 1) := by
          have hev := ContinuousLinearMap.intervalIntegral_comp_comm
            (L := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ)))
            (hcont_clm.intervalIntegrable (μ := volume) (a 0) (b 0))
          simpa [ContinuousLinearMap.apply_apply, hι_single] using hev.symm
        rw [happly]
        simp_rw [← gradient_apply_eq_fderiv_single]
        simp [interval_average_eq]
      have hjensen : ∀ j : Fin n,
          (b 0 - a 0) * ∫ y in Q', (gradient g y j) ^ 2 ≤
            ∫ x in Q, (gradient f x j.succ) ^ 2 := by
        intro j
        have hgg_cont : Continuous (fun y ↦ (b 0 - a 0) * (gradient g y j) ^ 2) := by
          have heq : (fun y ↦ (b 0 - a 0) * (gradient g y j) ^ 2) =
              fun y ↦ (b 0 - a 0) * (fderiv ℝ g y (EuclideanSpace.single j 1)) ^ 2 :=
            funext fun y ↦ by rw [gradient_apply_eq_fderiv_single]
          rw [heq]
          exact continuous_const.mul
            (((hg_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2)
        rw [← integral_const_mul, setIntegral_openBox_succ hab (hQ_int (hgrad_cont j.succ))]
        have hintR : IntegrableOn
            (fun y ↦ ∫ t in a 0..b 0,
              (gradient f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))) j.succ) ^ 2) Q' :=
          hQ'_int (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun y t ↦ (gradient f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))) j.succ) ^ 2)
            ((hgrad_cont j.succ).comp continuous_cons_prod) _ _)
        refine setIntegral_mono_on (hQ'_int hgg_cont) hintR
          (FiniteElement.openBox a' b').isOpen.measurableSet fun y _ ↦ ?_
        rw [hgrad_g_eq y j]
        have hslice_cont : Continuous
            (fun t ↦ gradient f (WithLp.toLp 2 (Fin.cons t (WithLp.ofLp y))) j.succ) := by
          simp_rw [gradient_apply_eq_fderiv_single]
          exact ((hf.continuous_fderiv one_ne_zero).comp
            (continuous_cons_prod.comp (continuous_const.prodMk continuous_id))).clm_apply
            continuous_const
        exact intervalIntegral_sq_average_le (hab 0) hslice_cont.continuousOn
      have hterm_rest : (b 0 - a 0) * ∫ y in Q', (g y - ⨍ z in Q', g z) ^ 2 ≤
          ∑ j : Fin n, ((b j.succ - a j.succ) / π) ^ 2 * ∫ x in Q, (gradient f x j.succ) ^ 2 := by
        calc (b 0 - a 0) * ∫ y in Q', (g y - ⨍ z in Q', g z) ^ 2
            ≤ (b 0 - a 0) * ∑ j : Fin n, ((b' j - a' j) / π) ^ 2 *
                ∫ y in Q', (gradient g y j) ^ 2 := mul_le_mul_of_nonneg_left hih hba0.le
          _ = ∑ j : Fin n, ((b' j - a' j) / π) ^ 2 *
                ((b 0 - a 0) * ∫ y in Q', (gradient g y j) ^ 2) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ ∑ j : Fin n, ((b j.succ - a j.succ) / π) ^ 2 *
                ∫ x in Q, (gradient f x j.succ) ^ 2 :=
                Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hjensen j) (sq_nonneg _)
      rw [Fin.sum_univ_succ]
      linarith

private lemma setIntegral_value_sub_average_sq_le_innerBox {n : ℕ} {a b a' b' : Fin n → ℝ}
    (hbox' : ∀ i, a i < a' i ∧ a' i < b' i ∧ b' i < b i)
    (u : W1p volume (FiniteElement.openBox a b) 2) :
    ∫ x in (FiniteElement.openBox a' b' : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value u x -
          ⨍ y in (FiniteElement.openBox a' b' : Set (EuclideanSpace ℝ (Fin n))),
            W1p.value u y) ^ 2 ≤
      (FiniteElement.boxMeshSize a b / π) ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
  let Q : Opens (EuclideanSpace ℝ (Fin n)) := FiniteElement.openBox a b
  let K : Opens (EuclideanSpace ℝ (Fin n)) := FiniteElement.openBox a' b'
  let μK : Measure (EuclideanSpace ℝ (Fin n)) :=
    volume.restrict (K : Set (EuclideanSpace ℝ (Fin n)))
  have hab' : ∀ i, a' i < b' i := fun i ↦ (hbox' i).2.1
  have hK_cl_sub : closure (K : Set (EuclideanSpace ℝ (Fin n))) ⊆ (Q : Set _) := by
    intro x hx
    have hcl : closure (K : Set (EuclideanSpace ℝ (Fin n))) ⊆
        {z | ∀ i, a' i ≤ z i ∧ z i ≤ b' i} := by
      refine closure_minimal (fun z hz i ↦ ?_) ?_
      · have hz' := (FiniteElement.mem_openBox_iff.mp hz) i
        exact ⟨hz'.1.le, hz'.2.le⟩
      · have : {z : EuclideanSpace ℝ (Fin n) | ∀ i, a' i ≤ z i ∧ z i ≤ b' i} =
            ⋂ i : Fin n, (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) ⁻¹' Icc (a' i) (b' i) := by
          ext z; simp [mem_Icc]
        rw [this]
        exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)
    have hx' := hcl hx
    rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff]
    intro i
    exact ⟨(hbox' i).1.trans_le (hx' i).1, (hx' i).2.trans_lt (hbox' i).2.2⟩
  have hK_le : K ≤ Q := subset_closure.trans hK_cl_sub
  have hK_cpt : IsCompact (closure (K : Set (EuclideanSpace ℝ (Fin n)))) :=
    (FiniteElement.isBounded_openBox a' b').isCompact_closure
  have hmem_cl := W1p.restrictL_mem_closure_range_ofTestFunctionₗ (mu := volume) (p := 2)
    (by norm_num) hK_cpt hK_cl_sub u
  have _ : IsFiniteMeasure μK :=
    ⟨by simpa [μK] using (FiniteElement.volume_openBox_ne_top a' b').lt_top⟩
  let Φ : W1p volume K 2 → ℝ := fun w ↦
    ‖W1p.valueL w - Lp.const 2 μK (⨍ y in (K : Set (EuclideanSpace ℝ (Fin n))),
      W1p.value w y)‖ ^ 2
  let Ψ : W1p volume K 2 → ℝ := fun w ↦
    (FiniteElement.boxMeshSize a b / π) ^ 2 * ‖W1p.gradientL w‖ ^ 2
  have hΦ_eq : ∀ w : W1p volume K 2,
      Φ w = ∫ x in (K : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value w x - ⨍ y in (K : Set (EuclideanSpace ℝ (Fin n))), W1p.value w y) ^ 2 := by
    intro w
    set c : ℝ := ⨍ y in (K : Set (EuclideanSpace ℝ (Fin n))), W1p.value w y
    have hsub : W1p.value (w - W1p.const c) = W1p.valueL w - Lp.const 2 μK c := by
      rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, W1p.value_const]
    have hae : (fun x ↦ (W1p.value (w - W1p.const c) x) ^ 2) =ᵐ[μK]
        fun x ↦ (W1p.value w x - c) ^ 2 := by
      have h1 : W1p.value (w - W1p.const c) =ᵐ[μK] fun x ↦ W1p.value w x - c := by
        filter_upwards [W1p.value_sub_ae w (W1p.const c), Lp.coeFn_const 2 μK c] with x hx1 hx2
        rw [hx1, Pi.sub_apply, W1p.value_const]
        exact congr_arg (fun t ↦ W1p.value w x - t) hx2
      exact h1.mono fun x hx ↦ congr_arg (fun t : ℝ ↦ t ^ 2) hx
    change ‖W1p.valueL w - Lp.const 2 μK c‖ ^ 2 = _
    rw [← hsub, ← W1p.integral_value_sq_eq_norm_value_sq (w - W1p.const c)]
    exact integral_congr_ae hae
  have hΦ_cont : Continuous Φ := by
    have havg_cont : Continuous fun w : W1p volume K 2 ↦
        ⨍ y in (K : Set (EuclideanSpace ℝ (Fin n))), W1p.value w y :=
      W1p.continuous_setAverage_value (subset_refl _)
    have hconst_cont : Continuous (fun c : ℝ ↦ Lp.const 2 μK c) :=
      (Lp.constL (μ := μK) (p := 2) (E := ℝ) ℝ).continuous
    exact ((W1p.valueL.continuous.sub (hconst_cont.comp havg_cont)).norm).pow 2
  have hΨ_cont : Continuous Ψ :=
    continuous_const.mul (W1p.gradientL.continuous.norm.pow 2)
  have htest : ∀ φ : 𝓓(Q, ℝ),
      Φ (W1p.restrictL hK_le (W1p.ofTestFunctionₗ volume Q 2 φ)) ≤
        Ψ (W1p.restrictL hK_le (W1p.ofTestFunctionₗ volume Q 2 φ)) := by
    intro φ
    let w := W1p.restrictL hK_le (W1p.ofTestFunctionₗ volume Q 2 φ)
    rw [hΦ_eq w]
    have hval_ae : W1p.value w =ᵐ[μK] (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
      W1p.value_restrictL_ofTestFunctionₗ_ae hK_le φ
    have hgrad_ae : W1p.gradient w =ᵐ[μK] gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
      have h1 := W1p.gradient_restrictL_ae hK_le (W1p.ofTestFunctionₗ volume Q 2 φ)
      have h2 : W1p.gradient (W1p.ofTestFunctionₗ volume Q 2 φ) =ᵐ[volume.restrict (Q : Set _)]
          gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
        rw [W1p.gradient_ofTestFunctionₗ]
        exact gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Q) 2 φ
      exact h1.trans (ae_restrict_of_ae_restrict_of_subset hK_le h2)
    have havg_φ : ⨍ y in (K : Set _), W1p.value w y = ⨍ y in (K : Set _), (φ : _ → ℝ) y := by
      simp only [setAverage_eq]; congr 1; exact integral_congr_ae hval_ae
    have hlhs_φ : ∫ x in (K : Set _), (W1p.value w x - ⨍ y in (K : Set _), W1p.value w y) ^ 2 =
        ∫ x in (K : Set _), ((φ : _ → ℝ) x - ⨍ y in (K : Set _), (φ : _ → ℝ) y) ^ 2 := by
      rw [havg_φ]
      exact integral_congr_ae (hval_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    have hrhs_φ : ‖W1p.gradient w‖ ^ 2 = ∫ x in (K : Set _), ‖gradient (φ : _ → ℝ) x‖ ^ 2 := by
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w]
      exact integral_congr_ae (hgrad_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hlhs_φ]
    have hc1 : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin n) → ℝ) := φ.contDiff.of_le (by simp)
    have hsm := setIntegral_sq_sub_average_le_anisotropic_of_contDiff hab' hc1
    have hside : ∀ i : Fin n, (b' i - a' i) / π ≤ FiniteElement.boxMeshSize a b / π := fun i ↦
      div_le_div_of_nonneg_right
        ((by linarith [(hbox' i).1, (hbox' i).2.2] : b' i - a' i ≤ b i - a i).trans
          (FiniteElement.le_boxMeshSize a b i)) Real.pi_pos.le
    have hint_i : ∀ i : Fin n,
        IntegrableOn (fun x ↦ (gradient (φ : _ → ℝ) x i) ^ 2) (K : Set _) := fun i ↦ by
      have hci : Continuous (fun x ↦ (gradient (φ : _ → ℝ) x i) ^ 2) := by
        have heq : (fun x ↦ (gradient (φ : _ → ℝ) x i) ^ 2) =
            fun x ↦ (fderiv ℝ (φ : _ → ℝ) x (EuclideanSpace.single i 1)) ^ 2 :=
          funext fun x ↦ congr_arg (· ^ 2) (gradient_apply_eq_fderiv_single x i)
        rw [heq]
        exact ((hc1.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
      exact (hci.continuousOn.integrableOn_compact hK_cpt).mono_set subset_closure
    calc ∫ x in (K : Set _), ((φ : _ → ℝ) x - ⨍ y in (K : Set _), (φ : _ → ℝ) y) ^ 2
        ≤ ∑ i : Fin n, ((b' i - a' i) / π) ^ 2 *
            ∫ x in (K : Set _), (gradient (φ : _ → ℝ) x i) ^ 2 := hsm
      _ ≤ ∑ i : Fin n, (FiniteElement.boxMeshSize a b / π) ^ 2 *
            ∫ x in (K : Set _), (gradient (φ : _ → ℝ) x i) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr (hab' i).le) Real.pi_pos.le)
                (hside i) 2) (integral_nonneg fun _ ↦ sq_nonneg _)
      _ = (FiniteElement.boxMeshSize a b / π) ^ 2 *
            ∫ x in (K : Set _), ∑ i : Fin n, (gradient (φ : _ → ℝ) x i) ^ 2 := by
            rw [← Finset.mul_sum, ← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
      _ = (FiniteElement.boxMeshSize a b / π) ^ 2 *
            ∫ x in (K : Set _), ‖gradient (φ : _ → ℝ) x‖ ^ 2 := by
            congr 1
            refine setIntegral_congr_fun K.isOpen.measurableSet fun x _ ↦ ?_
            rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      _ = Ψ w := by simp [Ψ, W1p.gradientL_apply, hrhs_φ]
  have hres := closure_minimal (by rintro _ ⟨φ, rfl⟩; exact htest φ)
    (isClosed_le hΦ_cont hΨ_cont) hmem_cl
  simp only [Set.mem_ofPred_eq] at hres
  rw [hΦ_eq] at hres
  have hval_res : W1p.value (W1p.restrictL hK_le u) =ᵐ[μK] W1p.value u :=
    W1p.value_restrictL_ae hK_le u
  have hgrad_res : ‖W1p.gradient (W1p.restrictL hK_le u)‖ ≤ ‖W1p.gradient u‖ := by
    have hsq1 : ‖W1p.gradient (W1p.restrictL hK_le u)‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 := by
      have hae_grad : (fun x ↦ ‖W1p.gradient (W1p.restrictL hK_le u) x‖ ^ 2) =ᵐ[μK]
          fun x ↦ ‖W1p.gradient u x‖ ^ 2 :=
        (W1p.gradient_restrictL_ae hK_le u).mono fun _ hx ↦ congr_arg (fun v ↦ ‖v‖ ^ 2) hx
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
        ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, integral_congr_ae hae_grad]
      exact setIntegral_mono_set (Lp.memLp (W1p.gradient u)).norm.integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _) (SetLike.coe_subset_coe.mpr hK_le).eventuallySubset
    exact le_of_sq_le_sq hsq1 (norm_nonneg _)
  have havg_res : ⨍ y in (K : Set _), W1p.value (W1p.restrictL hK_le u) y =
      ⨍ y in (K : Set _), W1p.value u y := by
    simp only [setAverage_eq]; congr 1; exact integral_congr_ae hval_res
  have hlhs_eq : ∫ x in (K : Set _), (W1p.value u x - ⨍ y in (K : Set _), W1p.value u y) ^ 2 =
      ∫ x in (K : Set _), (W1p.value (W1p.restrictL hK_le u) x -
        ⨍ y in (K : Set _), W1p.value (W1p.restrictL hK_le u) y) ^ 2 := by
    rw [havg_res]
    exact integral_congr_ae (hval_res.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hlhs_eq]
  simp only [Ψ, W1p.gradientL_apply] at hres
  exact hres.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hgrad_res 2) (sq_nonneg _))

/-- **Sharp box Neumann–Poincaré inequality in `W^{1,2}` (integral form).**
For every open coordinate box `Q = FiniteElement.openBox a b` with `a i < b i` and every
`u ∈ W^{1,2}(Q)`,
`∫_Q (u - ū_Q)² ≤ (boxMeshSize a b / π)² * ‖∇ u‖_{L²(Q)}²`. -/
theorem setIntegral_value_sub_average_sq_le_openBox {n : ℕ} {a b : Fin n → ℝ}
    (hab : ∀ i, a i < b i) (u : W1p volume (FiniteElement.openBox a b) 2) :
    ∫ x in (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin n))),
        (W1p.value u x -
          ⨍ y in (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin n))),
            W1p.value u y) ^ 2 ≤
      (FiniteElement.boxMeshSize a b / π) ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
  let Q : Opens (EuclideanSpace ℝ (Fin n)) := FiniteElement.openBox a b
  let δ : ℕ → ℝ := fun m ↦ 1 / (4 * ((m : ℝ) + 1))
  let am : ℕ → Fin n → ℝ := fun m i ↦ a i + δ m * (b i - a i)
  let bm : ℕ → Fin n → ℝ := fun m i ↦ b i - δ m * (b i - a i)
  let Km : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun m ↦ (FiniteElement.openBox (am m) (bm m) : Set _)
  have hbox_m : ∀ m i, a i < am m i ∧ am m i < bm m i ∧ bm m i < b i := fun m i ↦ by
    have hba : 0 < b i - a i := sub_pos.mpr (hab i)
    have hδp : 0 < δ m := by positivity
    have hδlt : δ m < 1 / 2 := by
      simp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ⟨by simp [am]; nlinarith, by simp [am, bm]; nlinarith, by simp [bm]; nlinarith⟩
  have hKm_sub : ∀ m, Km m ⊆ (Q : Set _) := fun m x hx ↦ by
    rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff]
    intro i
    have hx' := (FiniteElement.mem_openBox_iff.mp hx) i
    exact ⟨(hbox_m m i).1.trans hx'.1, hx'.2.trans (hbox_m m i).2.2⟩
  have hKm_meas : ∀ m, MeasurableSet (Km m) := fun m ↦
    (FiniteElement.openBox (am m) (bm m)).isOpen.measurableSet
  have hKm_tendsto_ind : ∀ x ∈ (Q : Set _),
      Tendsto (fun m ↦ (Km m).indicator (fun _ ↦ (1 : ℝ)) x) atTop (𝓝 1) := by
    intro x hx
    rw [SetLike.mem_coe, FiniteElement.mem_openBox_iff] at hx
    have hδ_zero : Tendsto δ atTop (𝓝 0) := by
      have hδeq : δ = fun m : ℕ ↦ (1 / 4 : ℝ) * (1 / ((m : ℝ) + 1)) := by
        ext m; simp [δ]; ring
      rw [hδeq]
      simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hev : ∀ᶠ m in atTop, x ∈ Km m := by
      have hcoord : ∀ i : Fin n, ∀ᶠ m in atTop, am m i < x i ∧ x i < bm m i := fun i ↦ by
        have h1 : Tendsto (fun m ↦ am m i) atTop (𝓝 (a i)) := by
          simpa [am] using tendsto_const_nhds.add (hδ_zero.mul tendsto_const_nhds)
        have h2 : Tendsto (fun m ↦ bm m i) atTop (𝓝 (b i)) := by
          simpa [bm] using tendsto_const_nhds.sub (hδ_zero.mul tendsto_const_nhds)
        exact (h1.eventually (gt_mem_nhds (hx i).1)).and (h2.eventually (lt_mem_nhds (hx i).2))
      exact (Filter.eventually_all.mpr hcoord).mono fun m hm ↦ FiniteElement.mem_openBox_iff.mpr hm
    exact tendsto_const_nhds.congr' (hev.mono fun m hm ↦ by simp [hm])
  have _ : IsFiniteMeasure (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨by simpa using (FiniteElement.volume_openBox_ne_top a b).lt_top⟩
  have hdom_lim : ∀ {F : EuclideanSpace ℝ (Fin n) → ℝ}, IntegrableOn F (Q : Set _) →
      Tendsto (fun m ↦ ∫ x in Km m, F x) atTop (𝓝 (∫ x in (Q : Set _), F x)) := by
    intro F hF
    have h1 : ∀ m, ∫ x in Km m, F x = ∫ x in (Q : Set _), (Km m).indicator F x := fun m ↦ by
      rw [integral_indicator (hKm_meas m), Measure.restrict_restrict (hKm_meas m),
        inter_eq_self_of_subset_left (hKm_sub m)]
    simp_rw [h1]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖F x‖)
      (fun m ↦ hF.aestronglyMeasurable.indicator (hKm_meas m)) hF.norm
      (fun m ↦ ae_of_all _ fun x ↦ by by_cases hx : x ∈ Km m <;> simp [hx]) ?_
    filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with x hx
    have hcongr : (fun m ↦ (Km m).indicator F x) =
        fun m ↦ (Km m).indicator (fun _ ↦ (1 : ℝ)) x * F x :=
      funext fun m ↦ by by_cases hm : x ∈ Km m <;> simp [hm]
    rw [hcongr]
    simpa using (hKm_tendsto_ind x hx).mul_const (F x)
  have hvol_lim : Tendsto (fun m ↦ volume.real (Km m)) atTop
      (𝓝 (volume.real (Q : Set (EuclideanSpace ℝ (Fin n))))) := by
    simpa [setIntegral_const, smul_eq_mul, mul_one] using
      hdom_lim (F := fun _ ↦ (1 : ℝ)) (integrable_const (1 : ℝ))
  have hu_int : IntegrableOn (W1p.value u) (Q : Set _) :=
    (Lp.memLp (W1p.value u)).integrable one_le_two
  have hu_sq_int : IntegrableOn (fun x ↦ (W1p.value u x) ^ 2) (Q : Set _) :=
    (Lp.memLp (W1p.value u)).integrable_sq
  have hvolQ_pos : 0 < volume.real (Q : Set (EuclideanSpace ℝ (Fin n))) :=
    ENNReal.toReal_pos (FiniteElement.volume_openBox_pos hab).ne'
      (FiniteElement.volume_openBox_ne_top a b)
  have havg_lim : Tendsto (fun m ↦ ⨍ y in Km m, W1p.value u y) atTop
      (𝓝 (⨍ y in (Q : Set _), W1p.value u y)) := by
    simp_rw [setAverage_eq, smul_eq_mul]
    exact (hvol_lim.inv₀ hvolQ_pos.ne').mul (hdom_lim hu_int)
  have hvar_eq : ∀ (S : Set (EuclideanSpace ℝ (Fin n))), S ⊆ (Q : Set _) →
      IntegrableOn (W1p.value u) S → IntegrableOn (fun x ↦ (W1p.value u x) ^ 2) S →
      volume.real S ≠ 0 →
      ∫ x in S, (W1p.value u x - ⨍ y in S, W1p.value u y) ^ 2 =
        (∫ x in S, (W1p.value u x) ^ 2) - volume.real S * (⨍ y in S, W1p.value u y) ^ 2 := by
    intro S hSQ hS1 hS2 hSvol
    set c : ℝ := ⨍ y in S, W1p.value u y
    have _ : IsFiniteMeasure (volume.restrict S) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono hSQ)
          (FiniteElement.volume_openBox_ne_top a b).lt_top⟩
    have hmul : ∫ x in S, W1p.value u x = volume.real S * c := by
      simp only [c, setAverage_eq, smul_eq_mul]; field_simp [hSvol]
    have hSsub : IntegrableOn (fun x ↦ (W1p.value u x) ^ 2 - 2 * c * W1p.value u x) S :=
      hS2.sub (hS1.const_mul (2 * c))
    rw [show (fun x ↦ (W1p.value u x - c) ^ 2) =
        fun x ↦ ((W1p.value u x) ^ 2 - 2 * c * W1p.value u x) + c ^ 2 by ext x; ring,
      integral_add hSsub (integrable_const (c ^ 2)),
      integral_sub hS2 (hS1.const_mul (2 * c)), integral_const_mul, setIntegral_const, smul_eq_mul,
      hmul]
    ring
  have hvar_lim : Tendsto
      (fun m ↦ ∫ x in Km m, (W1p.value u x - ⨍ y in Km m, W1p.value u y) ^ 2) atTop
      (𝓝 (∫ x in (Q : Set _), (W1p.value u x - ⨍ y in (Q : Set _), W1p.value u y) ^ 2)) := by
    have hKm_vol_ne : ∀ m, volume.real (Km m) ≠ 0 := fun m ↦
      (ENNReal.toReal_pos
        (FiniteElement.volume_openBox_pos fun i ↦ (hbox_m m i).2.1).ne'
        (FiniteElement.volume_openBox_ne_top (am m) (bm m))).ne'
    simp_rw [fun m ↦ hvar_eq (Km m) (hKm_sub m) (hu_int.mono_set (hKm_sub m))
      (hu_sq_int.mono_set (hKm_sub m)) (hKm_vol_ne m)]
    rw [hvar_eq (Q : Set _) (subset_refl _) hu_int hu_sq_int hvolQ_pos.ne']
    exact (hdom_lim hu_sq_int).sub (hvol_lim.mul (havg_lim.pow 2))
  exact le_of_tendsto hvar_lim (Filter.Eventually.of_forall fun m ↦
    setIntegral_value_sub_average_sq_le_innerBox (hbox_m m) u)

/-- **Sharp box Neumann–Poincaré inequality in `W^{1,2}` (`L²` norm form).**
For every open coordinate box `Q = FiniteElement.openBox a b` with `a i < b i` and every
`u ∈ W^{1,2}(Q)`,
`‖u - ū_Q‖_{L²(Q)} ≤ (boxMeshSize a b / π) * ‖∇ u‖_{L²(Q)}`. -/
theorem norm_value_sub_average_le_side_div_pi_mul_norm_gradient {n : ℕ} {a b : Fin n → ℝ}
    [IsFiniteMeasure (volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin n))))]
    (hab : ∀ i, a i < b i) (u : W1p volume (FiniteElement.openBox a b) 2) :
    ‖W1p.value u - Lp.const 2
        (volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin n))))
        (⨍ y in (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin n))),
          W1p.value u y)‖ ≤
      (FiniteElement.boxMeshSize a b / π) * ‖W1p.gradient u‖ := by
  let Q : Opens (EuclideanSpace ℝ (Fin n)) := FiniteElement.openBox a b
  let μQ : Measure (EuclideanSpace ℝ (Fin n)) :=
    volume.restrict (Q : Set (EuclideanSpace ℝ (Fin n)))
  set c : ℝ := ⨍ y in (Q : Set (EuclideanSpace ℝ (Fin n))), W1p.value u y
  have hsub : W1p.value (u - W1p.const c) = W1p.value u - Lp.const 2 μQ c := by
    rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, W1p.value_const]
  have hnorm_sq : ‖W1p.value u - Lp.const 2 μQ c‖ ^ 2 =
      ∫ x in (Q : Set (EuclideanSpace ℝ (Fin n))), (W1p.value u x - c) ^ 2 := by
    rw [← hsub, ← W1p.integral_value_sq_eq_norm_value_sq (u - W1p.const c)]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_sub_ae u (W1p.const c), Lp.coeFn_const 2 μQ c] with x hx1 hx2
    rw [hx1, Pi.sub_apply, W1p.value_const]
    have : W1p.value u x - Lp.const 2 μQ c x = W1p.value u x - c :=
      congr_arg (fun t ↦ W1p.value u x - t) hx2
    rw [this]
  have hsq : ‖W1p.value u - Lp.const 2 μQ c‖ ^ 2 ≤
      ((FiniteElement.boxMeshSize a b / π) * ‖W1p.gradient u‖) ^ 2 := by
    rw [hnorm_sq, mul_pow]
    exact setIntegral_value_sub_average_sq_le_openBox hab u
  have hH_nonneg : 0 ≤ FiniteElement.boxMeshSize a b :=
    FiniteElement.boxMeshSize_nonneg fun i ↦ (hab i).le
  exact le_of_sq_le_sq hsq (by positivity)

/-! ### Exact sharpness witnesses on `(0, 1)` -/

/-- **Sharpness of the Dirichlet Poincaré–Friedrichs constant `1 / π` on `(0, 1)`.**
The fundamental Dirichlet mode `sin(π x)` in `W^{1,2}_0((0, 1))` is nonzero and attains exact
equality `‖u‖_{L²} = (1 / π) * ‖∇ u‖_{L²}`. -/
theorem exists_sharp_dirichlet_poincare_unitInterval :
    ∃ u : W1p0 volume (FiniteElement.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)) 2,
      W1p.value (u : W1p volume (FiniteElement.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)) 2) ≠ 0 ∧
      ‖W1p.value (u : W1p volume (FiniteElement.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)) 2)‖ =
        (1 / π) *
          ‖W1p.gradient
            (u : W1p volume (FiniteElement.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)) 2)‖ := by
  have hab : ∀ i : Fin 1, (0 : Fin 1 → ℝ) i < (1 : Fin 1 → ℝ) i := fun _ ↦ zero_lt_one
  have hmode :
      ∃ u : W1p0 volume (TauCeti.PDE.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)) 2,
        W1p.value (u : W1p volume (TauCeti.PDE.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)) 2)
          =ᵐ[volume.restrict
            (TauCeti.PDE.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ) :
              Set (EuclideanSpace ℝ (Fin 1)))]
            TauCeti.PDE.boxSineMode (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ) (fun _ ↦ 1) ∧
        ∀ v : W1p0 volume (TauCeti.PDE.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)) 2,
          energyFormH1 (fun _ ↦ 1) 0 0
              (u : W1p volume (TauCeti.PDE.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)) 2)
              (v : W1p volume (TauCeti.PDE.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)) 2) =
            (∑ i : Fin 1,
              (((1 : ℕ) : ℝ) * π / ((1 : Fin 1 → ℝ) i - (0 : Fin 1 → ℝ) i)) ^ 2) *
              ⟪W1p.value
                  (u : W1p volume (TauCeti.PDE.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)) 2),
                W1p.value
                  (v : W1p volume (TauCeti.PDE.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)) 2)⟫_ℝ :=
    TauCeti.PDE.exists_value_ae_eq_boxSineMode_and_energyFormH1_eq (mu := volume) hab
      (fun _ : Fin 1 ↦ 1)
  obtain ⟨u0, hval, henergy⟩ := hmode
  have hle : TauCeti.PDE.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ) ≤
      FiniteElement.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ) :=
    (finiteElement_openBox_eq_pde_openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)).symm.le
  let u : W1p0 volume (FiniteElement.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)) 2 :=
    W1p0.extendByZeroL hle u0
  have hval_u :
      ‖W1p.value (u : W1p volume (FiniteElement.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)) 2)‖ =
      ‖W1p.value (u0 : W1p volume (TauCeti.PDE.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)) 2)‖ :=
    W1p0.norm_value_extendByZeroL hle u0
  have hgrad_u :
      ‖W1p.gradient (u : W1p volume (FiniteElement.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)) 2)‖ =
      ‖W1p.gradient (u0 : W1p volume (TauCeti.PDE.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)) 2)‖ :=
    W1p0.norm_gradient_extendByZeroL hle u0
  refine ⟨u, ?_, ?_⟩
  · intro h0
    have hnorm0 : ‖W1p.value (u0 : W1p volume (TauCeti.PDE.openBox (0 : Fin 1 → ℝ)
        (1 : Fin 1 → ℝ)) 2)‖ = 0 := by rw [← hval_u, h0, norm_zero]
    have hint_sq := TauCeti.PDE.setIntegral_sq_boxSineMode hab (k := fun _ : Fin 1 ↦ 1)
      (fun _ ↦ one_pos)
    have hzero_int : ∫ x in (TauCeti.PDE.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ) : Set _),
        TauCeti.PDE.boxSineMode (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ) (fun _ ↦ 1) x ^ 2 = 0 := by
      have hae : (fun x ↦ TauCeti.PDE.boxSineMode (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)
          (fun _ ↦ 1) x ^ 2) =ᵐ[volume.restrict
            (TauCeti.PDE.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ) : Set _)]
          fun x ↦ (W1p.value (u0 : W1p volume (TauCeti.PDE.openBox (0 : Fin 1 → ℝ)
            (1 : Fin 1 → ℝ)) 2) x) ^ 2 :=
        hval.symm.mono fun x hx ↦ congr_arg (fun t : ℝ ↦ t ^ 2) hx
      rw [integral_congr_ae hae, W1p.integral_value_sq_eq_norm_value_sq, hnorm0]
      norm_num
    rw [hzero_int] at hint_sq
    norm_num at hint_sq
  · rw [hval_u, hgrad_u]
    let vn : ℝ := ‖W1p.value (u0 : W1p volume (TauCeti.PDE.openBox (0 : Fin 1 → ℝ)
      (1 : Fin 1 → ℝ)) 2)‖
    let gn : ℝ := ‖W1p.gradient (u0 : W1p volume (TauCeti.PDE.openBox (0 : Fin 1 → ℝ)
      (1 : Fin 1 → ℝ)) 2)‖
    have hgrad_sq : gn ^ 2 = π ^ 2 * vn ^ 2 := by
      have h1 := henergy u0
      rw [energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq] at h1
      simpa [vn, gn] using h1
    have hsq : (π * vn) ^ 2 = gn ^ 2 := by rw [mul_pow, hgrad_sq]
    have hlin : π * vn = gn := (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp hsq
    change vn = (1 / π) * gn
    rw [← hlin]
    field_simp [Real.pi_ne_zero]

/-- **Sharpness of the box Neumann–Poincaré constant `H / π` on `(0, 1)`.**
The fundamental Neumann mode `cos(π x)` in `W^{1,2}((0, 1))` has mean zero, is nonzero, and
attains exact equality `‖u‖_{L²} = (boxMeshSize 0 1 / π) * ‖∇ u‖_{L²}`. -/
theorem exists_sharp_neumann_poincare_unitInterval :
    ∃ u : W1p volume (FiniteElement.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)) 2,
      W1p.value u ≠ 0 ∧
      ⨍ y in (FiniteElement.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ) :
        Set (EuclideanSpace ℝ (Fin 1))), W1p.value u y = 0 ∧
      ‖W1p.value u‖ =
        (FiniteElement.boxMeshSize (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ) / π) *
          ‖W1p.gradient u‖ := by
  let Q : Opens (EuclideanSpace ℝ (Fin 1)) := FiniteElement.openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.cos (π * x 0)
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hf_smooth : ContDiff ℝ 1 f :=
    (Real.contDiff_cos.comp (contDiff_const.mul proj0.contDiff)).of_le (by norm_cast)
  obtain ⟨u, hval, hgrad⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Q) (p := 2) (u := f) (U := Set.univ)
    (K := closure (Q : Set _)) isOpen_univ hf_smooth.contDiffOn
    (FiniteElement.isBounded_openBox (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)).isCompact_closure
    subset_closure (subset_univ _)
  have hgrad_f : ∀ x : EuclideanSpace ℝ (Fin 1),
      gradient f x = (-π * Real.sin (π * x 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    intro x
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))).injective
    ext v
    have hfd : HasFDerivAt f ((-π * Real.sin (π * x 0)) • proj0) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos (π * t)) (-π * Real.sin (π * x 0)) (x 0) := by
        have hraw : HasDerivAt (fun t : ℝ ↦ Real.cos (π * t)) (-Real.sin (π * x 0) * (π * 1))
            (x 0) :=
          (Real.hasDerivAt_cos (π * x 0)).comp (x 0) ((hasDerivAt_id (x 0)).const_mul π)
        convert hraw using 1
        ring
      exact h1.comp_hasFDerivAt x proj0.hasFDerivAt
    simp only [gradient, LinearIsometryEquiv.apply_symm_apply, hfd.fderiv,
      smul_apply, proj0, InnerProductSpace.toDual_apply_apply, inner_smul_left,
      EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.proj]
  have hQ_int_eq : ∀ g : ℝ → ℝ,
      ∫ x in (Q : Set (EuclideanSpace ℝ (Fin 1))), g (x 0) = ∫ t in (0 : ℝ)..1, g t := by
    intro g
    let e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
    have hmp : MeasurePreserving e volume volume :=
      (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
    have hpre : e ⁻¹' (Q : Set (EuclideanSpace ℝ (Fin 1))) = Ioo (0 : ℝ) 1 := by
      ext t; simp [Q, FiniteElement.mem_openBox_iff, e]
    have h1 : ∫ x in (Q : Set (EuclideanSpace ℝ (Fin 1))), g (x 0) =
        ∫ t in Ioo (0 : ℝ) 1, g (e t 0) := by
      rw [← hpre]
      exact (hmp.setIntegral_preimage_emb e.measurableEmbedding (fun x ↦ g (x 0)) _).symm
    have he0 : ∀ t : ℝ, e t 0 = t := fun _ ↦ by simp [e]
    simp_rw [he0] at h1
    rw [h1, intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hcos_avg : ∫ t in (0 : ℝ)..1, Real.cos (π * t) = 0 := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ Real.sin (π * s) / π) (Real.cos (π * t)) t := fun t _ ↦ by
      simpa [Real.pi_ne_zero] using
        ((Real.hasDerivAt_sin (π * t)).comp t ((hasDerivAt_id t).const_mul π)).div_const π
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
    simp
  have hcos_sq_int : IntervalIntegrable (fun t : ℝ ↦ Real.cos (π * t) ^ 2) volume 0 1 :=
    (Continuous.pow (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      2).intervalIntegrable 0 1
  have hcos_sq : ∫ t in (0 : ℝ)..1, Real.cos (π * t) ^ 2 = 1 / 2 := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s ↦ s / 2 + Real.sin (2 * π * s) / (4 * π)) (Real.cos (π * t) ^ 2) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
      have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * π * s) / (4 * π))
          (Real.cos (2 * π * t) / 2) t := by
        have hraw : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * π * s) / (4 * π))
            (Real.cos (2 * π * t) * (2 * π * 1) / (4 * π)) t :=
          ((Real.hasDerivAt_sin (2 * π * t)).comp t
            ((hasDerivAt_id t).const_mul (2 * π))).div_const (4 * π)
        convert hraw using 1
        field_simp [Real.pi_ne_zero]; ring
      convert h1.add h2 using 1
      have hdouble : Real.cos (2 * π * t) = 2 * Real.cos (π * t) ^ 2 - 1 := by
        simpa [mul_assoc] using Real.cos_two_mul (π * t)
      linarith
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcos_sq_int]
    simp [Real.sin_two_mul]
  have hsin_sq : ∫ t in (0 : ℝ)..1, Real.sin (π * t) ^ 2 = 1 / 2 := by
    have hsin_eq : (fun t : ℝ ↦ Real.sin (π * t) ^ 2) = fun t ↦ 1 - Real.cos (π * t) ^ 2 := by
      ext t; linarith [Real.sin_sq_add_cos_sq (π * t)]
    rw [hsin_eq, intervalIntegral.integral_sub intervalIntegrable_const hcos_sq_int,
      intervalIntegral.integral_const, smul_eq_mul, hcos_sq]
    norm_num
  have havg_u : ⨍ y in (Q : Set (EuclideanSpace ℝ (Fin 1))), W1p.value u y = 0 := by
    rw [setAverage_eq, integral_congr_ae hval, hQ_int_eq (fun t ↦ Real.cos (π * t)), hcos_avg,
      smul_zero]
  have hval_sq : ‖W1p.value u‖ ^ 2 = 1 / 2 := by
    have hval_sq_ae : (fun x ↦ (W1p.value u x) ^ 2) =ᵐ[volume.restrict (Q : Set _)]
        fun x ↦ (f x) ^ 2 := hval.mono fun _ hx ↦ congr_arg (fun t : ℝ ↦ t ^ 2) hx
    rw [← W1p.integral_value_sq_eq_norm_value_sq, integral_congr_ae hval_sq_ae,
      hQ_int_eq (fun t ↦ Real.cos (π * t) ^ 2), hcos_sq]
  have hgrad_sq : ‖W1p.gradient u‖ ^ 2 = π ^ 2 / 2 := by
    have hgrad_sq_ae : (fun x ↦ ‖W1p.gradient u x‖ ^ 2) =ᵐ[volume.restrict (Q : Set _)]
        fun x ↦ ‖gradient f x‖ ^ 2 := hgrad.mono fun _ hx ↦ congr_arg (fun v ↦ ‖v‖ ^ 2) hx
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, integral_congr_ae hgrad_sq_ae]
    have hnorm : ∀ x : EuclideanSpace ℝ (Fin 1),
        ‖gradient f x‖ ^ 2 = π ^ 2 * Real.sin (π * x 0) ^ 2 := fun x ↦ by
      rw [hgrad_f x, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [hnorm]
    rw [hQ_int_eq (fun t ↦ π ^ 2 * Real.sin (π * t) ^ 2), intervalIntegral.integral_const_mul,
      hsin_sq]
    ring
  refine ⟨u, ?_, havg_u, ?_⟩
  · intro h0; rw [h0] at hval_sq; norm_num at hval_sq
  · rw [FiniteElement.boxMeshSize_zero_one one_pos]
    have hsq : ‖W1p.value u‖ ^ 2 = ((1 / π) * ‖W1p.gradient u‖) ^ 2 := by
      rw [mul_pow, hval_sq, hgrad_sq]; field_simp [Real.pi_ne_zero]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

end Sobolev
