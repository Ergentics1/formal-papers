module

public import PaperLib.Analysis.FractionalCalculus.DirichletGreen
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

/-!
# Higher-Order Fractional Derivatives and Classical/Fractional Dirichlet Lyapunov Inequalities

Higher-order left-sided Riemann–Liouville and integer-exact Caputo derivatives, Green's integral
representations, and sharp strict Lyapunov inequalities for classical second-order, Ferreira
Riemann–Liouville ($1 < \alpha \le 2$), and Ferreira Caputo ($1 < \alpha \le 2$) two-point
Dirichlet BVPs on $[a, b]$.

## Main declarations

- `MeasureTheory.riemannLiouvilleDerivHigh`, `MeasureTheory.caputoDerivExact`.
- `ODE.IsClassicalDirichletSol`, `.eq_green_integral`, `ODE.classical_lyapunov_lt`.
- `ODE.IsRiemannLiouvilleDirichletSol`, `.eq_green_integral`,
  `ODE.ferreira_riemannLiouville_lyapunov_lt`, `ODE.ferreira_riemannLiouville_lyapunov_two_lt`.
- `ODE.caputoDirichletGreenKernel`, `ODE.abs_caputoDirichletGreenKernel_le`,
  `ODE.abs_caputoDirichletGreenKernel_lt_of_ne`, `ODE.kernelSupNormIcc_caputoDirichletGreenKernel`,
  `ODE.caputoDirichletGreenKernel_neg_witness`, `ODE.IsCaputoDirichletSol`, `.eq_green_integral`,
  `ODE.ferreira_caputo_lyapunov_lt`, `ODE.ferreira_caputo_lyapunov_two_lt`, and witnesses.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

private lemma hasDerivAt_rlIntegral_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b x : ℝ} {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (riemannLiouvilleIntegral 1 a f) (f x) x := by
  refine (intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
    ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
    (hf.continuousAt (Icc_mem_nhds hx.1 hx.2))).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  rw [riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hy.1.le,
    integral_Ioc_eq_integral_Ioo]

namespace MeasureTheory

/-! ### Higher-Order Riemann–Liouville and Integer-Exact Caputo Derivatives -/

section HigherOrderFractionalDeriv
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided higher-order RL derivative
$(D_{a^+}^\alpha f)(x) = (D_{a^+}^{\lfloor\alpha\rfloor_+ + 1, \alpha} f)(x)$. -/
noncomputable def riemannLiouvilleDerivHigh (α a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  riemannLiouvilleDerivOrder (Nat.floor α + 1) α a f x

/-- Definitional unfolding of `MeasureTheory.riemannLiouvilleDerivHigh`. -/
lemma riemannLiouvilleDerivHigh_def (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDerivHigh α a f x = riemannLiouvilleDerivOrder (Nat.floor α + 1) α a f x := rfl

/-- For $0 < \alpha \in (m - 1, m)$,
`riemannLiouvilleDerivHigh α a f x = (I^{m - \alpha} f)^{(m)}(x)`. -/
theorem riemannLiouvilleDerivHigh_eq_iteratedDeriv_of_mem_Ioo {m : ℕ} {α a : ℝ} {f : ℝ → E}
    {x : ℝ} (hα0 : 0 < α) (hm1 : (m : ℝ) - 1 < α) (hm2 : α < m) :
    riemannLiouvilleDerivHigh α a f x =
      iteratedDeriv m (riemannLiouvilleIntegral ((m : ℝ) - α) a f) x := by
  have hm_pos : 1 ≤ m := by by_contra h; rw [show m = 0 by omega, Nat.cast_zero] at hm2; linarith
  have hfl : Nat.floor α = m - 1 := by
    rw [Nat.floor_eq_iff hα0.le, Nat.cast_sub hm_pos, Nat.cast_one]; exact ⟨hm1.le, by linarith⟩
  rw [riemannLiouvilleDerivHigh_def, riemannLiouvilleDerivOrder_def,
    show Nat.floor α + 1 = m by omega]

/-- On a real Banach space, `riemannLiouvilleDerivHigh 2 a f = iteratedDeriv 2 f` on $(a, b)$
for $f$ continuous on $[a, b]$. -/
theorem riemannLiouvilleDerivHigh_two_eq_iteratedDeriv_two [CompleteSpace E] {a b x : ℝ}
    {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Ioo a b) :
    riemannLiouvilleDerivHigh 2 a f x = iteratedDeriv 2 f x := by
  rw [riemannLiouvilleDerivHigh_def, riemannLiouvilleDerivOrder_def,
    show Nat.floor (2 : ℝ) = 2 by norm_num, show (((2 + 1 : ℕ) : ℝ) - 2) = 1 by norm_num,
    iteratedDeriv_succ']
  exact EqOn.iteratedDeriv_of_isOpen (fun _ hy ↦ (hasDerivAt_rlIntegral_one hf hy).deriv)
    isOpen_Ioo 2 hx

/-- Integer-exact left-sided Caputo derivative: $f^{(\lceil\alpha\rceil_+)}$ at integer orders
and `caputoDerivOrder ⌈α⌉₊ α a f` otherwise. -/
noncomputable def caputoDerivExact (α a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  if α = (Nat.ceil α : ℝ) then iteratedDeriv (Nat.ceil α) f x
  else caputoDerivOrder (Nat.ceil α) α a f x

/-- Definitional unfolding of `MeasureTheory.caputoDerivExact`. -/
lemma caputoDerivExact_def (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivExact α a f x = if α = (Nat.ceil α : ℝ) then iteratedDeriv (Nat.ceil α) f x
      else caputoDerivOrder (Nat.ceil α) α a f x := rfl

@[simp, grind =] theorem caputoDerivExact_natCast (n : ℕ) (a : ℝ) (f : ℝ → E) (x : ℝ) :
    caputoDerivExact (n : ℝ) a f x = iteratedDeriv n f x := by simp [caputoDerivExact_def]

/-- For $\alpha \in (m - 1, m)$, `caputoDerivExact` equals `caputoDerivOrder m α a f x`. -/
theorem caputoDerivExact_eq_caputoDerivOrder_of_mem_Ioo {m : ℕ} {α a : ℝ} {f : ℝ → E} {x : ℝ}
    (hm1 : (m : ℝ) - 1 < α) (hm2 : α < m) :
    caputoDerivExact α a f x = caputoDerivOrder m α a f x := by
  have hceil : Nat.ceil α = m := by
    rcases m.eq_zero_or_pos with rfl | hm_pos
    · exact Nat.ceil_eq_zero.mpr (by simpa using hm2.le)
    · rw [Nat.ceil_eq_iff hm_pos.ne', Nat.cast_sub hm_pos, Nat.cast_one]; exact ⟨hm1, hm2.le⟩
  simp [caputoDerivExact_def, hceil, hm2.ne]

@[simp, grind =] theorem caputoDerivExact_zero_fun (α a x : ℝ) :
    caputoDerivExact α a (0 : ℝ → E) x = 0 := by rw [caputoDerivExact_def]; split_ifs <;> simp

end HigherOrderFractionalDeriv
end MeasureTheory

namespace ODE

/-! ### Semigroup and Double-Integral Infrastructure for Order-2 BVPs -/

private lemma gamma_two : Real.Gamma 2 = 1 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]

private lemma rlIntegral_eq_intervalIntegral {α a t : ℝ} {g : ℝ → ℝ} (hat : a ≤ t) :
    riemannLiouvilleIntegral α a g t = ∫ u in a..t, ((t - u) ^ (α - 1) / Real.Gamma α) * g u := by
  rw [riemannLiouvilleIntegral_def, intervalIntegral.integral_of_le hat,
    integral_Ioc_eq_integral_Ioo]; simp_rw [smul_eq_mul]

private lemma integrableOn_rpow_mul_rpow_Ioo {α β s x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hsx : s < x) :
    IntegrableOn (fun t : ℝ ↦ (x - t) ^ (α - 1) * (t - s) ^ (β - 1)) (Ioo s x) := by
  let m : ℝ := (s + x) / 2
  have hsm : s ≤ m := by dsimp only [m]; linarith
  have hmx : m ≤ x := by dsimp only [m]; linarith
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le hsx.le).mp
    (IntervalIntegrable.trans (b := m)
      ((show IntervalIntegrable (fun t : ℝ ↦ (t - s) ^ (β - 1)) volume s m by
        simpa [sub_self] using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := m - s)
          (by linarith)).comp_sub_right s).continuousOn_mul (uIcc_of_le hsm ▸
          ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun _ ht ↦
            Or.inl (sub_ne_zero.mpr (by dsimp only [m] at ht; linarith [ht.2]))))
      ((show IntervalIntegrable (fun t : ℝ ↦ (x - t) ^ (α - 1)) volume m x by
        simpa [sub_self] using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x - m)
          (by linarith)).comp_sub_left x).symm).mul_continuousOn (uIcc_of_le hmx ▸
          ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const) fun _ ht ↦
            Or.inl (sub_ne_zero.mpr (by dsimp only [m] at ht; linarith [ht.1])))))

private lemma riemannLiouvilleIntegral_semigroup_two {α β a b x : ℝ} {h : ℝ → ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 2)
    (hh : IntervalIntegrable h volume a b) (hx : x ∈ Icc a b) :
    riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a h) x =
      ∫ s in a..x, (x - s) * h s := by
  rcases hx.1.eq_or_lt with rfl | hax
  · simp
  · have hh_int : IntegrableOn h (Ioo a x) := (intervalIntegrable_iff_integrableOn_Ioo_of_le
      hax.le).mp (hh.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hx.1 hx.2)))
    let μ : Measure ℝ := volume.restrict (Ioo a x)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
    let Φ (t s : ℝ) : ℝ := ((x - t) ^ (α - 1) / Real.Gamma α) * ((t - s) ^ (β - 1) / Real.Gamma β)
    let K : ℝ × ℝ → ℝ := S.indicator fun p ↦ Φ p.1 p.2 * h p.2
    have hGα := Real.Gamma_pos_of_pos hα; have hGβ := Real.Gamma_pos_of_pos hβ
    have hres {s} (hs : s ∈ Ioo a x) : μ.restrict (Ioo s x) = volume.restrict (Ioo s x) :=
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le)
    have hK_meas : AEStronglyMeasurable K (μ.prod μ) := AEStronglyMeasurable.indicator
      (((((measurable_const.sub measurable_fst).pow_const _).div_const _).mul
        (((measurable_fst.sub measurable_snd).pow_const _).div_const _)).aestronglyMeasurable.mul
        hh_int.aestronglyMeasurable.comp_snd)
      (isOpen_lt continuous_snd continuous_fst).measurableSet
    have hinner : ∀ s ∈ Ioo a x, ∫ t in Ioo s x, Φ t s = x - s := fun s hs ↦ by
      rw [show ∫ t in Ioo s x, Φ t s = (Real.Gamma β)⁻¹ *
          riemannLiouvilleIntegral α s (fun t ↦ (t - s) ^ (β - 1)) x by
        rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
          dsimp only [Φ]; rw [smul_eq_mul]; ring,
        riemannLiouvilleIntegral_sub_rpow hα (by linarith) hs.2, show β - 1 + 1 = β by ring,
        show α + (β - 1) + 1 = 2 by linarith, show α + (β - 1) = 1 by linarith, Real.rpow_one,
        gamma_two]; field_simp [hGβ.ne']
    have hK_s : ∀ s ∈ Ioo a x, ∀ t ∈ Ioo a x,
        K (t, s) = (Ioo s x).indicator (fun t ↦ Φ t s * h s) t := fun s _ t ht ↦ by
      by_cases hst : s < t <;> simp [K, S, hst, indicator_of_mem, ht.2]
    have hK_swap : Integrable (fun p : ℝ × ℝ ↦ K p.swap) (μ.prod μ) := by
      rw [integrable_prod_iff hK_meas.prod_swap]
      refine ⟨?_, (hh_int.norm.const_mul (x - a)).mono'
        hK_meas.prod_swap.norm.integral_prod_right' ?_⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        refine Integrable.congr (by
          rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn, hres hs]
          exact (integrableOn_rpow_mul_rpow_Ioo hα hβ hs.2).const_mul
            (h s / (Real.Gamma α * Real.Gamma β))) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        dsimp only [Prod.swap]; rw [hK_s s hs t ht]
        by_cases hmem : t ∈ Ioo s x <;> simp [hmem, Φ]; ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hae : ∫ t, ‖K (t, s)‖ ∂μ = ∫ t, (Ioo s x).indicator (fun t ↦ Φ t s * |h s|) t ∂μ :=
          integral_congr_ae <| by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            rw [hK_s s hs t ht]; by_cases hmem : t ∈ Ioo s x
            · rw [indicator_of_mem hmem, indicator_of_mem hmem, Real.norm_eq_abs, abs_mul,
                abs_of_nonneg (by have := sub_nonneg.mpr hmem.2.le; have := sub_nonneg.mpr hmem.1.le
                                  dsimp only [Φ]; positivity)]
            · simp [hmem]
        dsimp only [Prod.swap]
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hae,
          integral_indicator measurableSet_Ioo, hres hs, integral_mul_const, hinner s hs,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (by linarith [hs.1]) (abs_nonneg _)
    rw [show riemannLiouvilleIntegral α a (riemannLiouvilleIntegral β a h) x =
        ∫ t, (∫ s, K (t, s) ∂μ) ∂μ by
      rw [riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [setIntegral_congr_fun measurableSet_Ioo (fun s hs ↦ show K (t, s) = (Ioo a t).indicator
          (fun s ↦ ((x - t) ^ (α - 1) / Real.Gamma α) * (((t - s) ^ (β - 1) / Real.Gamma β) * h s))
          s by by_cases hst : s < t <;> simp [K, S, Φ, hst, hs.1, mul_assoc]),
        integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le),
        integral_const_mul, riemannLiouvilleIntegral_def]; simp_rw [smul_eq_mul],
      integral_integral_swap (f := fun t s ↦ K (t, s)) hK_swap.swap,
      intervalIntegral.integral_of_le hax.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioo (hK_s s hs), integral_indicator measurableSet_Ioo,
        hres hs, integral_mul_const, hinner s hs]

private lemma exists_linear_add_double_integral {a b : ℝ} {y : ℝ → ℝ}
    (hab : a < b) (hy_cont : ContinuousOn y (Icc a b))
    (hy_diff : DifferentiableOn ℝ y (Ioo a b)) (hyd_diff : DifferentiableOn ℝ (deriv y) (Ioo a b))
    (hy2_int : IntervalIntegrable (iteratedDeriv 2 y) volume a b) :
    ∃ c : ℝ, ∀ t ∈ Icc a b,
      y t = y a + c * (t - a) + ∫ s in a..t, (t - s) * iteratedDeriv 2 y s := by
  let m : ℝ := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  let v : ℝ → ℝ := fun t ↦ deriv y m + ∫ s in m..t, iteratedDeriv 2 y s
  have hv_eq : ∀ t ∈ Ioo a b, deriv y t = v t := fun t ht ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hyd_diff.differentiableAt (isOpen_Ioo.mem_nhds (by
        rcases le_total m t with h | h
        · rw [uIcc_of_le h] at hs; exact ⟨by linarith [hm.1, hs.1], by linarith [ht.2, hs.2]⟩
        · rw [uIcc_of_ge h] at hs; exact ⟨by linarith [ht.1, hs.1], by linarith [hm.2, hs.2]⟩
      ))).hasDerivAt) (hy2_int.mono_set (uIcc_subset_uIcc
        (mem_uIcc_of_le hm.1.le hm.2.le) (mem_uIcc_of_le ht.1.le ht.2.le)))
    dsimp only [v]; linarith
  have hv_cont : ContinuousOn v (Icc a b) := continuousOn_const.add <| by
    simpa [uIcc_of_le hab.le] using intervalIntegral.continuousOn_primitive_interval' hy2_int
      (mem_uIcc_of_le hm.1.le hm.2.le)
  refine ⟨v a, fun t ht ↦ ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (((continuousOn_const.sub continuousOn_id).mul (hv_cont.mono (Icc_subset_Icc_right ht.2))).add
      (hy_cont.mono (Icc_subset_Icc_right ht.2)))
    (fun s hs ↦ by
      have hs_ab : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hv_d : HasDerivAt v (iteratedDeriv 2 y s) s :=
        ((hyd_diff.differentiableAt (isOpen_Ioo.mem_nhds hs_ab)).hasDerivAt.congr_of_eventuallyEq
          (by filter_upwards [isOpen_Ioo.mem_nhds hs_ab] with u hu; exact (hv_eq u hu).symm)
        ).congr_deriv (by rw [iteratedDeriv_succ, iteratedDeriv_one])
      have hy_d : HasDerivAt y (v s) s :=
        hv_eq s hs_ab ▸ (hy_diff.differentiableAt (isOpen_Ioo.mem_nhds hs_ab)).hasDerivAt
      simpa using (((hasDerivAt_const s t).sub (hasDerivAt_id s)).mul hv_d).add hy_d)
    ((hy2_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (mem_uIcc_of_le ht.1 ht.2))).continuousOn_mul (continuousOn_const.sub continuousOn_id))
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id_eq, sub_self, zero_mul, zero_add] at hftc
  linarith

private lemma exists_linear_sub_double_integral {a b : ℝ} {F g : ℝ → ℝ}
    (hab : a < b) (hF_cont : ContinuousOn F (Icc a b)) (hF_diff : DifferentiableOn ℝ F (Ioo a b))
    (hFd_diff : DifferentiableOn ℝ (deriv F) (Ioo a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hF2 : ∀ t ∈ Ioo a b, iteratedDeriv 2 F t + g t = 0) :
    ∃ c : ℝ, ∀ t ∈ Icc a b, F t = F a + c * (t - a) - ∫ u in a..t, (t - u) * g u := by
  obtain ⟨c, hc⟩ := exists_linear_add_double_integral hab hF_cont hF_diff hFd_diff <|
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr <|
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
        (hg_cont.intervalIntegrable_of_Icc hab.le)).neg.congr_fun
        (fun u hu ↦ by dsimp only [Pi.neg_apply]; linarith [hF2 u hu]) measurableSet_Ioo
  refine ⟨c, fun t ht ↦ ?_⟩
  have hneg : ∫ s in a..t, (t - s) * iteratedDeriv 2 F s = -(∫ u in a..t, (t - u) * g u) := by
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      rw [show iteratedDeriv 2 F u = -g u by linarith [hF2 u ⟨hu.1, hu.2.trans_le ht.2⟩]]; ring
  linarith [hc t ht, hneg]

private lemma intervalIntegrable_iteratedDeriv_two_of_contDiffOn {a b : ℝ} {y : ℝ → ℝ}
    (hab : a < b) (hy : ContDiffOn ℝ 2 y (Icc a b)) :
    IntervalIntegrable (iteratedDeriv 2 y) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr <|
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      ((hy.continuousOn_iteratedDerivWithin (m := 2) le_rfl
        (uniqueDiffOn_Icc hab)).intervalIntegrable_of_Icc hab.le)).congr_fun
      (fun t ht ↦ iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
        (hy.contDiffAt (Icc_mem_nhds ht.1 ht.2)) (Ioo_subset_Icc_self ht)) measurableSet_Ioo

private lemma lyapunov_of_fractionalPowerProfile_green {α a b : ℝ} {q y : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (hq : ContinuousOn q (Icc a b))
    (hy : ContinuousOn y (Icc a b)) (hy_ne : ∃ t ∈ Icc a b, y t ≠ 0)
    (hrep : ∀ t ∈ Icc a b, y t =
      ∫ u in a..b, profileGreenKernel (fractionalPowerProfile α) a b t u * (q u * y u)) :
    Real.Gamma α * (4 / (b - a)) ^ (α - 1) < ∫ u in a..b, |q u| := by
  have hlyap := div_midpoint_sq_lt_integral_abs_of_profileGreenKernel_homogeneous (P := 1)
    (p := fun _ ↦ 1) hab (fractionalPowerProfile_zero hα₁)
    (continuousOn_fractionalPowerProfile hα₁.le (b - a))
    (strictMonoOn_fractionalPowerProfile hα₁ (b - a))
    (concaveOn_fractionalPowerProfile hα₁.le hα₂ (b - a)) hq hy hy_ne
    (fun t ht ↦ by rw [one_mul]; exact hrep t ht) (fun _ _ ↦ by norm_num)
  have hba := sub_pos.mpr hab; have hGα := Real.Gamma_pos_of_pos (by linarith : 0 < α)
  have hmid := profileGreenKernel_fractionalPowerProfile_midpoint hab.le hα₁
  rw [profileGreenKernel_midpoint (fractionalPowerProfile_zero hα₁)] at hmid
  rwa [show fractionalPowerProfile α (b - a) / (1 * (fractionalPowerProfile α ((b - a) / 2)) ^ 2) =
      Real.Gamma α * (4 / (b - a)) ^ (α - 1) by
    rw [one_mul, ← inv_div, hmid, inv_div, Real.div_rpow hba.le (by positivity : (0 : ℝ) ≤ 4),
      Real.div_rpow (by positivity : (0 : ℝ) ≤ 4) hba.le]
    field_simp [hGα.ne', (Real.rpow_pos_of_pos hba (α - 1)).ne']] at hlyap

/-! ### Classical Second-Order Dirichlet BVP and Lyapunov Inequality -/

/-- Solution predicate for $y'' + q y = 0$ on $(a, b)$ with $y \in C([a, b])$, $y, y'$
differentiable on $(a, b)$, and $y(a) = y(b) = 0$. -/
def IsClassicalDirichletSol (a b : ℝ) (q y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Icc a b) ∧ DifferentiableOn ℝ y (Ioo a b) ∧
    DifferentiableOn ℝ (deriv y) (Ioo a b) ∧ y a = 0 ∧ y b = 0 ∧
    ∀ t ∈ Ioo a b, iteratedDeriv 2 y t + q t * y t = 0

@[simp, grind =] theorem isClassicalDirichletSol_iff (a b : ℝ) (q y : ℝ → ℝ) :
    IsClassicalDirichletSol a b q y ↔
      ContinuousOn y (Icc a b) ∧ DifferentiableOn ℝ y (Ioo a b) ∧
        DifferentiableOn ℝ (deriv y) (Ioo a b) ∧ y a = 0 ∧ y b = 0 ∧
        ∀ t ∈ Ioo a b, iteratedDeriv 2 y t + q t * y t = 0 := Iff.rfl

/-- Constructs `ODE.IsClassicalDirichletSol` from $C^2$ interior regularity on $(a, b)$. -/
theorem IsClassicalDirichletSol.of_contDiffOn {a b : ℝ} {q y : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Icc a b)) (hy_cd : ContDiffOn ℝ 2 y (Ioo a b))
    (hya : y a = 0) (hyb : y b = 0)
    (heq : ∀ t ∈ Ioo a b, iteratedDeriv 2 y t + q t * y t = 0) :
    IsClassicalDirichletSol a b q y :=
  ⟨hy_cont, hy_cd.differentiableOn (by norm_num),
    (hy_cd.deriv_of_isOpen isOpen_Ioo (by norm_num)).differentiableOn one_ne_zero, hya, hyb, heq⟩

/-- Green's integral representation for `ODE.IsClassicalDirichletSol` ($a < b$, continuous $q$). -/
theorem IsClassicalDirichletSol.eq_green_integral {a b : ℝ} {q y : ℝ → ℝ}
    (hab : a < b) (hq : ContinuousOn q (Icc a b)) (hsol : IsClassicalDirichletSol a b q y) :
    ∀ t ∈ Icc a b, y t =
      ∫ u in a..b, profileGreenKernel (fractionalPowerProfile 2) a b t u * (q u * y u) := by
  obtain ⟨hy_cont, hy_diff, hyd_diff, hya, hyb, heq⟩ := hsol
  have hqy_cont : ContinuousOn (fun u ↦ q u * y u) (Icc a b) := hq.mul hy_cont
  obtain ⟨c, hc⟩ := exists_linear_sub_double_integral hab hy_cont hy_diff hyd_diff hqy_cont heq
  have hc_val : c = (∫ u in a..b, (b - u) * (q u * y u)) / (b - a) := by
    rw [eq_div_iff (sub_pos.mpr hab).ne']; linarith [hc b ⟨hab.le, le_rfl⟩, hya, hyb]
  intro t ht
  rw [integral_profileGreenKernel_mul_eq_sub (fractionalPowerProfile_zero one_lt_two)
    (continuousOn_fractionalPowerProfile one_le_two (b - a)) ht
    (hqy_cont.intervalIntegrable_of_Icc hab.le)]
  simp only [fractionalPowerProfile_two]; rw [hc t ht, hya, zero_add, hc_val]; ring

/-- **Classical Lyapunov inequality**: $\frac{4}{b - a} < \int_a^b |q(u)|\,\mathrm{d}u$ for any
nontrivial solution of `ODE.IsClassicalDirichletSol a b q y` with $a < b$ and continuous $q$. -/
theorem classical_lyapunov_lt {a b : ℝ} {q y : ℝ → ℝ}
    (hab : a < b) (hq : ContinuousOn q (Icc a b))
    (hsol : IsClassicalDirichletSol a b q y) (hy_ne : ∃ t ∈ Icc a b, y t ≠ 0) :
    4 / (b - a) < ∫ u in a..b, |q u| := by
  have h := lyapunov_of_fractionalPowerProfile_green one_lt_two le_rfl hab hq hsol.1 hy_ne
    (hsol.eq_green_integral hab hq)
  rwa [gamma_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, one_mul] at h

/-! ### Ferreira's Riemann–Liouville Fractional Dirichlet BVP and Lyapunov Inequality -/

/-- Solution predicate for Ferreira's Riemann–Liouville Dirichlet BVP
$(D_{a^+}^\alpha y)(t) + q(t) y(t) = 0$ on $(a, b)$ with $y \in C([a, b])$, $y(a) = y(b) = 0$,
and $C^{\lfloor\alpha\rfloor_+ + 1}$ regularity of $I_{a^+}^{\lfloor\alpha\rfloor_+ + 1 - \alpha} y$
on $(a, b)$. -/
def IsRiemannLiouvilleDirichletSol (α a b : ℝ) (q y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Icc a b) ∧ y a = 0 ∧ y b = 0 ∧
    ContDiffOn ℝ (Nat.floor α + 1 : ℕ)
      (riemannLiouvilleIntegral (((Nat.floor α + 1 : ℕ) : ℝ) - α) a y) (Ioo a b) ∧
    ∀ t ∈ Ioo a b, riemannLiouvilleDerivHigh α a y t + q t * y t = 0

@[simp, grind =] theorem isRiemannLiouvilleDirichletSol_iff (α a b : ℝ) (q y : ℝ → ℝ) :
    IsRiemannLiouvilleDirichletSol α a b q y ↔
      ContinuousOn y (Icc a b) ∧ y a = 0 ∧ y b = 0 ∧
        ContDiffOn ℝ (Nat.floor α + 1 : ℕ)
          (riemannLiouvilleIntegral (((Nat.floor α + 1 : ℕ) : ℝ) - α) a y) (Ioo a b) ∧
        ∀ t ∈ Ioo a b, riemannLiouvilleDerivHigh α a y t + q t * y t = 0 := Iff.rfl

private lemma eq_zero_of_riemannLiouvilleIntegral_eq_zero {β a b : ℝ} {w : ℝ → ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hab : a < b) (hw : ContinuousOn w (Icc a b))
    (hzero : ∀ t ∈ Icc a b, riemannLiouvilleIntegral β a w t = 0) :
    ∀ t ∈ Icc a b, w t = 0 := by
  have hint0 : ∀ t ∈ Icc a b, riemannLiouvilleIntegral 1 a w t = 0 := fun t ht ↦ by
    have hsemi := riemannLiouvilleIntegral_riemannLiouvilleIntegral (sub_pos.mpr hβ1) hβ0 hw ht
    rw [sub_add_cancel] at hsemi
    rw [← hsemi, riemannLiouvilleIntegral_congr (g := (0 : ℝ → ℝ))
      (fun s hs ↦ hzero s ⟨hs.1.le, hs.2.le.trans ht.2⟩), riemannLiouvilleIntegral_zero]
  have hsub : Icc a b ⊆ {t ∈ Icc a b | w t = 0} := by
    conv_lhs => rw [← closure_Ioo hab.ne]
    refine closure_minimal (fun t ht ↦ ⟨Ioo_subset_Icc_self ht, ?_⟩)
      (hw.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    exact (hasDerivAt_rlIntegral_one hw ht).unique <| (hasDerivAt_const t 0).congr_of_eventuallyEq
      (by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; exact hint0 s (Ioo_subset_Icc_self hs))
  exact fun t ht ↦ (hsub ht).2

/-- Green's integral representation for `ODE.IsRiemannLiouvilleDirichletSol`
($1 < \alpha \le 2$). -/
theorem IsRiemannLiouvilleDirichletSol.eq_green_integral {α a b : ℝ} {q y : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (hq : ContinuousOn q (Icc a b))
    (hsol : IsRiemannLiouvilleDirichletSol α a b q y) :
    ∀ t ∈ Icc a b, y t =
      ∫ u in a..b, profileGreenKernel (fractionalPowerProfile α) a b t u * (q u * y u) := by
  obtain ⟨hy_cont, hya, hyb, haux_cd, heq⟩ := hsol
  rcases hα₂.eq_or_lt with rfl | hα₂_lt
  · rw [show Nat.floor (2 : ℝ) = 2 by norm_num,
      show (((2 + 1 : ℕ) : ℝ) - 2) = 1 by norm_num] at haux_cd
    exact (IsClassicalDirichletSol.of_contDiffOn hy_cont
      ((haux_cd.deriv_of_isOpen isOpen_Ioo (by norm_num)).congr fun _ ht ↦
        (hasDerivAt_rlIntegral_one hy_cont ht).deriv.symm) hya hyb fun t ht ↦ by
      rw [← riemannLiouvilleDerivHigh_two_eq_iteratedDeriv_two hy_cont ht]; exact heq t ht
    ).eq_green_integral hab hq
  · rw [show Nat.floor α = 1 by rw [Nat.floor_eq_iff (by linarith)]; norm_num; exact ⟨hα₁.le,
        hα₂_lt⟩, show (((1 + 1 : ℕ) : ℝ) - α) = 2 - α by norm_num] at haux_cd
    have hqy_cont : ContinuousOn (fun u ↦ q u * y u) (Icc a b) := hq.mul hy_cont
    obtain ⟨c, hc⟩ := exists_linear_sub_double_integral hab
      (continuousOn_riemannLiouvilleIntegral (sub_pos.mpr hα₂_lt) hab.le hy_cont)
      (haux_cd.differentiableOn (by norm_num))
      ((haux_cd.deriv_of_isOpen isOpen_Ioo (by norm_num)).differentiableOn one_ne_zero) hqy_cont
      fun t ht ↦ by
        have hrl := riemannLiouvilleDerivHigh_eq_iteratedDeriv_of_mem_Ioo (m := 2) (α := α)
          (a := a) (f := y) (x := t) (by linarith) (by norm_num; linarith)
          (by norm_num; exact hα₂_lt)
        norm_num at hrl; linarith [heq t ht, hrl]
    let c₁ : ℝ := c / Real.Gamma α; have hGα := Real.Gamma_pos_of_pos (by linarith : 0 < α)
    have hpow_c : ContinuousOn (fun s : ℝ ↦ c₁ * (s - a) ^ (α - 1)) (Icc a b) :=
      continuousOn_const.mul ((continuous_id.sub continuous_const).rpow_const
        fun _ ↦ Or.inr (sub_nonneg.mpr hα₁.le)).continuousOn
    have hIqy_c := continuousOn_riemannLiouvilleIntegral (by linarith : 0 < α) hab.le hqy_cont
    have hw_zero := eq_zero_of_riemannLiouvilleIntegral_eq_zero (sub_pos.mpr hα₂_lt) (by linarith)
      hab ((hy_cont.sub hpow_c).add hIqy_c) fun t ht ↦ by
        have hI {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :=
          ContinuousOn.riemannLiouvilleIntegrable (sub_pos.mpr hα₂_lt)
            (hf.mono (Icc_subset_Icc_right ht.2))
        have hsp := riemannLiouvilleIntegral_add ((hI hy_cont).sub (hI hpow_c)) (hI hIqy_c)
        rw [riemannLiouvilleIntegral_sub (hI hy_cont) (hI hpow_c)] at hsp
        have ht2 : riemannLiouvilleIntegral (2 - α) a (fun s ↦ c₁ * (s - a) ^ (α - 1)) t =
            c * (t - a) := by
          rcases ht.1.eq_or_lt with rfl | hat
          · simp
          · rw [show (fun s ↦ c₁ * (s - a) ^ (α - 1)) = c₁ • fun s ↦ (s - a) ^ (α - 1) from rfl,
              riemannLiouvilleIntegral_const_smul, smul_eq_mul,
              riemannLiouvilleIntegral_sub_rpow (sub_pos.mpr hα₂_lt) (by linarith) hat,
              show α - 1 + 1 = α by ring, show 2 - α + (α - 1) + 1 = 2 by ring,
              show 2 - α + (α - 1) = 1 by ring, Real.rpow_one, gamma_two, div_one]
            dsimp only [c₁]; field_simp [hGα.ne']
        linarith [hsp, ht2, hc t ht, riemannLiouvilleIntegral_same (2 - α) a y,
          riemannLiouvilleIntegral_semigroup_two (sub_pos.mpr hα₂_lt) (by linarith : 0 < α)
            (by ring) (hqy_cont.intervalIntegrable_of_Icc hab.le) ht]
    have hy_eq : ∀ t ∈ Icc a b, y t = c₁ * (t - a) ^ (α - 1) -
        ∫ u in a..t, fractionalPowerProfile α (t - u) * (q u * y u) := fun t ht ↦ by
      have h0 := hw_zero t ht; dsimp only [Pi.add_apply, Pi.sub_apply] at h0
      rw [rlIntegral_eq_intervalIntegral ht.1] at h0
      simp only [fractionalPowerProfile_def]; linarith
    have hba_ne := (Real.rpow_pos_of_pos (sub_pos.mpr hab) (α - 1)).ne'
    have hc₁_val : c₁ = (∫ u in a..b, fractionalPowerProfile α (b - u) * (q u * y u)) /
        (b - a) ^ (α - 1) := by rw [eq_div_iff hba_ne]; linarith [hy_eq b ⟨hab.le, le_rfl⟩, hyb]
    intro t ht
    rw [integral_profileGreenKernel_mul_eq_sub (fractionalPowerProfile_zero hα₁)
      (continuousOn_fractionalPowerProfile hα₁.le (b - a)) ht
      (hqy_cont.intervalIntegrable_of_Icc hab.le),
      hy_eq t ht, hc₁_val, fractionalPowerProfile_def, fractionalPowerProfile_def]
    field_simp [hGα.ne', hba_ne]

/-- **Ferreira's Riemann–Liouville fractional Lyapunov inequality** ($1 < \alpha \le 2$):
$\Gamma(\alpha)\bigl(\frac{4}{b - a}\bigr)^{\alpha - 1} < \int_a^b |q(u)|\,\mathrm{d}u$. -/
theorem ferreira_riemannLiouville_lyapunov_lt {α a b : ℝ} {q y : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (hq : ContinuousOn q (Icc a b))
    (hsol : IsRiemannLiouvilleDirichletSol α a b q y) (hy_ne : ∃ t ∈ Icc a b, y t ≠ 0) :
    Real.Gamma α * (4 / (b - a)) ^ (α - 1) < ∫ u in a..b, |q u| :=
  lyapunov_of_fractionalPowerProfile_green hα₁ hα₂ hab hq hsol.1 hy_ne
    (hsol.eq_green_integral hα₁ hα₂ hab hq)

/-- Specialization of Ferreira's Riemann–Liouville Lyapunov inequality at $\alpha = 2$. -/
theorem ferreira_riemannLiouville_lyapunov_two_lt {a b : ℝ} {q y : ℝ → ℝ}
    (hab : a < b) (hq : ContinuousOn q (Icc a b))
    (hsol : IsRiemannLiouvilleDirichletSol 2 a b q y) (hy_ne : ∃ t ∈ Icc a b, y t ≠ 0) :
    4 / (b - a) < ∫ u in a..b, |q u| := by
  have h := ferreira_riemannLiouville_lyapunov_lt one_lt_two le_rfl hab hq hsol hy_ne
  rwa [gamma_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, one_mul] at h

/-! ### Caputo Dirichlet Green's Kernel and Ferreira's Caputo Lyapunov Inequality -/

/-- Ferreira's two-point Dirichlet Green's kernel for the Caputo fractional BVP:
$G_C(t, u) = \frac{t - a}{b - a} \frac{(b - u)^{\alpha - 1}}{\Gamma(\alpha)} -
\mathbf{1}_{u \le t} \frac{(t - u)^{\alpha - 1}}{\Gamma(\alpha)}$. -/
noncomputable def caputoDirichletGreenKernel (α a b t u : ℝ) : ℝ :=
  if u ≤ t then
    ((t - a) / (b - a)) * ((b - u) ^ (α - 1) / Real.Gamma α) - (t - u) ^ (α - 1) / Real.Gamma α
  else ((t - a) / (b - a)) * ((b - u) ^ (α - 1) / Real.Gamma α)

/-- Definitional unfolding of `ODE.caputoDirichletGreenKernel`. -/
lemma caputoDirichletGreenKernel_def (α a b t u : ℝ) :
    caputoDirichletGreenKernel α a b t u =
      if u ≤ t then ((t - a) / (b - a)) * ((b - u) ^ (α - 1) / Real.Gamma α) -
        (t - u) ^ (α - 1) / Real.Gamma α
      else ((t - a) / (b - a)) * ((b - u) ^ (α - 1) / Real.Gamma α) := rfl

/-- Lower-triangular branch ($u \le t$). -/
theorem caputoDirichletGreenKernel_of_le (α a b : ℝ) {t u : ℝ} (hut : u ≤ t) :
    caputoDirichletGreenKernel α a b t u = ((t - a) / (b - a)) *
      ((b - u) ^ (α - 1) / Real.Gamma α) - (t - u) ^ (α - 1) / Real.Gamma α := by
  simp [caputoDirichletGreenKernel_def, hut]

/-- Strict upper-triangular branch ($t < u$). -/
theorem caputoDirichletGreenKernel_of_lt (α a b : ℝ) {t u : ℝ} (htu : t < u) :
    caputoDirichletGreenKernel α a b t u =
      ((t - a) / (b - a)) * ((b - u) ^ (α - 1) / Real.Gamma α) := by
  simp [caputoDirichletGreenKernel_def, not_le.mpr htu]

/-- Closed upper-triangular branch ($t \le u$) for $\alpha > 1$. -/
theorem caputoDirichletGreenKernel_of_ge {α : ℝ} (hα : 1 < α) (a b : ℝ) {t u : ℝ} (htu : t ≤ u) :
    caputoDirichletGreenKernel α a b t u =
      ((t - a) / (b - a)) * ((b - u) ^ (α - 1) / Real.Gamma α) := by
  rcases htu.eq_or_lt with rfl | hlt
  · rw [caputoDirichletGreenKernel_of_le α a b le_rfl, sub_self,
      Real.zero_rpow (sub_ne_zero.mpr hα.ne'), zero_div, sub_zero]
  · exact caputoDirichletGreenKernel_of_lt α a b hlt

@[simp, grind =] theorem caputoDirichletGreenKernel_diag {α : ℝ} (hα : 1 < α) (a b u : ℝ) :
    caputoDirichletGreenKernel α a b u u =
      ((u - a) / (b - a)) * ((b - u) ^ (α - 1) / Real.Gamma α) :=
  caputoDirichletGreenKernel_of_ge hα a b le_rfl

@[simp, grind =] theorem caputoDirichletGreenKernel_left_eq_zero {α a b u : ℝ}
    (hα : 1 < α) (hau : a ≤ u) : caputoDirichletGreenKernel α a b a u = 0 := by
  rw [caputoDirichletGreenKernel_of_ge hα a b hau, sub_self, zero_div, zero_mul]

@[simp, grind =] theorem caputoDirichletGreenKernel_right_eq_zero {α a b u : ℝ}
    (hab : a < b) (hub : u ≤ b) : caputoDirichletGreenKernel α a b b u = 0 := by
  rw [caputoDirichletGreenKernel_of_le α a b hub, div_self (sub_pos.mpr hab).ne', one_mul, sub_self]

/-- At $\alpha = 2$, `caputoDirichletGreenKernel` agrees with `profileGreenKernel`. -/
theorem caputoDirichletGreenKernel_two (a b t u : ℝ) :
    caputoDirichletGreenKernel 2 a b t u =
      profileGreenKernel (fractionalPowerProfile 2) a b t u := by
  rw [caputoDirichletGreenKernel_def, profileGreenKernel_def]
  simp only [fractionalPowerProfile_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    gamma_two, div_one, div_mul_eq_mul_div]

/-- Joint continuity of `ODE.caputoDirichletGreenKernel` on $[a, b]^2$ for $\alpha > 1$. -/
theorem continuousOn_caputoDirichletGreenKernel {α a b : ℝ} (hα : 1 < α) :
    ContinuousOn (Function.uncurry (caputoDirichletGreenKernel α a b)) (Icc a b ×ˢ Icc a b) := by
  have hc : Continuous fun p : ℝ × ℝ ↦ ((p.1 - a) / (b - a)) *
      ((b - p.2) ^ (α - 1) / Real.Gamma α) - (max (p.1 - p.2) 0) ^ (α - 1) / Real.Gamma α :=
    (((continuous_fst.sub continuous_const).div_const _).mul (((continuous_const.sub
      continuous_snd).rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hα.le)).div_const _)).sub
      ((((continuous_fst.sub continuous_snd).max continuous_const).rpow_const
        fun _ ↦ Or.inr (sub_nonneg.mpr hα.le)).div_const _)
  refine hc.continuousOn.congr fun p _ ↦ ?_
  dsimp only [Function.uncurry]
  by_cases hle : p.2 ≤ p.1
  · simp [caputoDirichletGreenKernel_of_le α a b hle, max_eq_left (sub_nonneg.mpr hle)]
  · have hlt := lt_of_not_ge hle
    simp [caputoDirichletGreenKernel_of_lt α a b hlt, max_eq_right (sub_nonpos.mpr hlt.le),
      Real.zero_rpow (sub_ne_zero.mpr hα.ne')]

/-- Upper-triangular nonnegativity ($a \le t \le u \le b$). -/
theorem caputoDirichletGreenKernel_nonneg_of_le {α a b t u : ℝ}
    (hα : 1 < α) (hab : a < b) (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) (htu : t ≤ u) :
    0 ≤ caputoDirichletGreenKernel α a b t u := by
  rw [caputoDirichletGreenKernel_of_ge hα a b htu]
  have := sub_pos.mpr hab; have := Real.Gamma_pos_of_pos (by linarith : 0 < α)
  have := sub_nonneg.mpr ht.1; have := sub_nonneg.mpr hu.2; positivity

/-- Exact evaluation at $t = u = a + \frac{b - a}{\alpha}$. -/
theorem caputoDirichletGreenKernel_maxPoint {α a b : ℝ} (hα : 1 < α) (hab : a < b) :
    caputoDirichletGreenKernel α a b (a + (b - a) / α) (a + (b - a) / α) =
      ((α - 1) * (b - a)) ^ (α - 1) / (Real.Gamma α * α ^ α) := by
  have hα0 : 0 < α := by linarith
  have hba := sub_pos.mpr hab
  rw [caputoDirichletGreenKernel_diag hα,
    show (a + (b - a) / α - a) / (b - a) = 1 / α by field_simp [hα0.ne', hba.ne']; ring,
    show b - (a + (b - a) / α) = ((α - 1) * (b - a)) / α by field_simp [hα0.ne']; ring,
    Real.div_rpow (mul_nonneg (sub_nonneg.mpr hα.le) hba.le) hα0.le,
    show α ^ α = α * α ^ (α - 1) by
      rw [show α ^ α = α ^ (1 + (α - 1)) by ring_nf, Real.rpow_add hα0, Real.rpow_one]]; ring

private lemma self_le_rpow_of_le_one {x p : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hp1 : p ≤ 1) :
    x ≤ x ^ p := by simpa using Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hp1

private lemma caputo_bound_scale {α a b : ℝ} (hα₁ : 1 < α) (hab : a < b) :
    (b - a) ^ (α - 1) / Real.Gamma α * ((α - 1) ^ (α - 1) / α ^ α) =
      ((α - 1) * (b - a)) ^ (α - 1) / (Real.Gamma α * α ^ α) := by
  rw [Real.mul_rpow (sub_nonneg.mpr hα₁.le) (sub_nonneg.mpr hab.le)]; ring

private lemma mul_one_sub_rpow_lt_of_ne {p s : ℝ} (hp : 0 < p) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hne : s ≠ 1 / (1 + p)) : s * (1 - s) ^ p < p ^ p / (1 + p) ^ (1 + p) := by
  have h1p : 0 < 1 + p := by linarith
  have hpp := Real.rpow_pos_of_pos hp p; have hx1 : 0 ≤ (1 + p) * s := by positivity
  have hx2 : 0 ≤ ((1 + p) / p) * (1 - s) := by have := sub_nonneg.mpr hs1; positivity
  have hgm := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos (by positivity : 0 < 1 / (1 + p))
    (by positivity : 0 < p / (1 + p)) hx1 hx2 (by field_simp [h1p.ne'])).mpr fun heq ↦ hne (by
      have : (1 + p) * s * p = (1 + p) * (1 - s) := by rw [heq]; field_simp [hp.ne']
      field_simp [h1p.ne']; nlinarith)
  rw [show 1 / (1 + p) * ((1 + p) * s) + p / (1 + p) * (((1 + p) / p) * (1 - s)) = 1 by
    field_simp [h1p.ne', hp.ne']; ring] at hgm
  have hrp := mul_lt_mul_of_pos_right (Real.rpow_lt_rpow (by positivity) hgm h1p) hpp
  rw [Real.one_rpow, one_mul, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx1,
    ← Real.rpow_mul hx2, one_div_mul_cancel h1p.ne', div_mul_cancel₀ _ h1p.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (sub_nonneg.mpr hs1), Real.div_rpow h1p.le hp.le] at hrp
  rw [lt_div_iff₀ (Real.rpow_pos_of_pos h1p _)]
  rwa [show (1 + p) * s * ((1 + p) ^ p / p ^ p * (1 - s) ^ p) * p ^ p = s * (1 - s) ^ p *
    (1 + p) ^ (1 + p) by rw [Real.rpow_add h1p, Real.rpow_one]; field_simp [hpp.ne']] at hrp

private lemma rpow_sub_self_lt {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx : 0 ≤ x) :
    x ^ p - x < p ^ p / (1 + p) ^ (1 + p) := by
  have h1p := sub_pos.mpr hp1; have h1p_add : 0 < 1 + p := by linarith
  let c : ℝ := p ^ (1 / (1 - p)); have hc_pos := Real.rpow_pos_of_pos hp0 (1 / (1 - p))
  have hstep1 : x ^ p - x ≤ (1 - p) * p ^ (p / (1 - p)) := by
    have ham := mul_le_mul_of_nonneg_right (Real.geom_mean_le_arith_mean2_weighted hp0.le h1p.le
      (div_nonneg hx hc_pos.le) zero_le_one (by ring)) (Real.rpow_pos_of_pos hc_pos p).le
    have hcp : c ^ p = p ^ (p / (1 - p)) := by
      dsimp only [c]; rw [← Real.rpow_mul hp0.le, one_div_mul_eq_div]
    have hpx : p * (x / c) * c ^ p = x := by
      rw [show p * (x / c) * c ^ p = x * (p * (c⁻¹ * c ^ p)) by ring, ← Real.rpow_neg_one,
        ← Real.rpow_add hc_pos, neg_add_eq_sub, show c ^ (p - 1) = p⁻¹ by
          dsimp only [c]; rw [← Real.rpow_mul hp0.le,
            show 1 / (1 - p) * (p - 1) = -1 by field_simp [h1p.ne']; ring, Real.rpow_neg_one],
        mul_inv_cancel₀ hp0.ne', mul_one]
    rw [Real.one_rpow, mul_one, mul_one, Real.div_rpow hx hc_pos.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hc_pos p).ne', add_mul, hpx, hcp] at ham; linarith
  have hprod_le : (1 - p) * (1 + p) ^ (1 + p) ≤ 1 := by
    rw [show (1 - p) * (1 + p) ^ (1 + p) = (1 - p ^ 2) * (1 + p) ^ p by
      rw [Real.rpow_add h1p_add, Real.rpow_one]; ring]
    exact (mul_le_mul (by linarith [Real.add_one_le_exp (-(p ^ 2))])
      ((Real.rpow_le_rpow h1p_add.le (by linarith [Real.add_one_le_exp p] : 1 + p ≤ Real.exp p)
        hp0.le).trans_eq (by rw [← Real.exp_mul, ← sq]))
      (Real.rpow_pos_of_pos h1p_add p).le (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
  refine hstep1.trans_lt <| (lt_div_iff₀ (Real.rpow_pos_of_pos h1p_add _)).mpr ?_
  rw [show (1 - p) * p ^ (p / (1 - p)) * (1 + p) ^ (1 + p) =
    ((1 - p) * (1 + p) ^ (1 + p)) * p ^ (p / (1 - p)) by ring]
  exact ((mul_le_mul_of_nonneg_right hprod_le (Real.rpow_pos_of_pos hp0 _).le).trans_eq
    (one_mul _)).trans_lt
    (Real.rpow_lt_rpow_of_exponent_gt hp0 hp1 (by rw [lt_div_iff₀ h1p]; nlinarith))

private lemma caputoDirichletGreenKernel_le_diag {α a b t u : ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) :
    caputoDirichletGreenKernel α a b t u ≤ caputoDirichletGreenKernel α a b u u := by
  have hba := sub_pos.mpr hab; have hG := Real.Gamma_pos_of_pos (by linarith : 0 < α)
  rcases le_or_gt t u with htu | hut
  · rw [caputoDirichletGreenKernel_of_ge hα₁ a b htu, caputoDirichletGreenKernel_diag hα₁]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (sub_le_sub_right htu a) hba.le)
      (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _) hG.le)
  · rw [caputoDirichletGreenKernel_of_le α a b hut.le, caputoDirichletGreenKernel_diag hα₁]
    have htu_pos := sub_pos.mpr hut; have hbu_pos : 0 < b - u := by linarith [ht.2]
    have hdiv := div_le_div_of_nonneg_right
      ((by gcongr; linarith [hu.1] : (t - u) / (b - a) * (b - u) ^ (α - 1) ≤
        (t - u) / (b - u) * (b - u) ^ (α - 1)).trans <| (mul_le_mul_of_nonneg_right
        (self_le_rpow_of_le_one (p := α - 1) (div_pos htu_pos hbu_pos)
          ((div_le_one hbu_pos).mpr (by linarith [ht.2])) (by linarith))
        (Real.rpow_pos_of_pos hbu_pos _).le).trans_eq <| by
        rw [Real.div_rpow htu_pos.le hbu_pos.le,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hbu_pos _).ne']) hG.le
    rw [mul_div_assoc] at hdiv
    linarith [show ((t - a) / (b - a) - (u - a) / (b - a)) * ((b - u) ^ (α - 1) / Real.Gamma α) =
      ((t - u) / (b - a)) * ((b - u) ^ (α - 1) / Real.Gamma α) by congr 1; ring]

private lemma neg_caputoDirichletGreenKernel_lt_bound {α a b t u : ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) :
    -caputoDirichletGreenKernel α a b t u <
      ((α - 1) * (b - a)) ^ (α - 1) / (Real.Gamma α * α ^ α) := by
  have hba := sub_pos.mpr hab; have hα0 : 0 < α := by linarith
  have hG := Real.Gamma_pos_of_pos hα0
  have hbound_pos : 0 < ((α - 1) * (b - a)) ^ (α - 1) / (Real.Gamma α * α ^ α) := by
    have := mul_pos (sub_pos.mpr hα₁) hba; positivity
  rcases le_or_gt t u with htu | hut
  · linarith [caputoDirichletGreenKernel_nonneg_of_le hα₁ hab ht hu htu]
  · rcases hα₂.eq_or_lt with rfl | hα₂_lt
    · rw [caputoDirichletGreenKernel_two]
      linarith [profileGreenKernel_nonneg (fractionalPowerProfile_zero one_lt_two)
        (strictMonoOn_fractionalPowerProfile one_lt_two _).monotoneOn
        (concaveOn_fractionalPowerProfile one_le_two le_rfl _) (by simp [hba]) ht hu]
    · rw [caputoDirichletGreenKernel_of_le α a b hut.le]
      have htu_pos := sub_pos.mpr hut; have hbu_pos : 0 < b - u := by linarith [ht.2]
      let x : ℝ := (t - u) / (b - u); have hx_pos : 0 < x := div_pos htu_pos hbu_pos
      have h1 : (t - u) ^ (α - 1) - ((t - a) / (b - a)) * (b - u) ^ (α - 1) ≤
          (b - a) ^ (α - 1) * (x ^ (α - 1) - x) :=
        (show _ ≤ (b - u) ^ (α - 1) * (x ^ (α - 1) - x) by
          rw [show (t - u) ^ (α - 1) = (b - u) ^ (α - 1) * x ^ (α - 1) by
            dsimp only [x]; rw [Real.div_rpow htu_pos.le hbu_pos.le,
              mul_div_cancel₀ _ (Real.rpow_pos_of_pos hbu_pos _).ne']]
          linarith [mul_le_mul_of_nonneg_right (show x ≤ (t - a) / (b - a) by
            dsimp only [x]; rw [div_le_div_iff₀ hbu_pos hba]; nlinarith [ht.2, hu.1])
            (Real.rpow_pos_of_pos hbu_pos (α - 1)).le]).trans
          (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hbu_pos.le (by linarith [hu.1]) (sub_nonneg.mpr hα₁.le))
            (sub_nonneg.mpr <| self_le_rpow_of_le_one hx_pos
              ((div_le_one hbu_pos).mpr (by linarith [ht.2])) (by linarith)))
      have hstep2 := rpow_sub_self_lt (sub_pos.mpr hα₁) (by linarith) hx_pos.le
      rw [show 1 + (α - 1) = α by ring] at hstep2
      have hcalc := ((div_le_div_of_nonneg_right h1 hG.le).trans_eq (by ring)).trans_lt
        (mul_lt_mul_of_pos_left hstep2 (div_pos (Real.rpow_pos_of_pos hba (α - 1)) hG))
      rwa [show ((t - u) ^ (α - 1) - (t - a) / (b - a) * (b - u) ^ (α - 1)) / Real.Gamma α =
          -(((t - a) / (b - a)) * ((b - u) ^ (α - 1) / Real.Gamma α) -
            (t - u) ^ (α - 1) / Real.Gamma α) by ring, caputo_bound_scale hα₁ hab] at hcalc

/-- Strict global bound away from $u = a + \frac{b - a}{\alpha}$ ($1 < \alpha \le 2$, $a < b$). -/
theorem abs_caputoDirichletGreenKernel_lt_of_ne {α a b t u : ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (ht : t ∈ Icc a b) (hu : u ∈ Icc a b)
    (hne : u ≠ a + (b - a) / α) :
    |caputoDirichletGreenKernel α a b t u| <
      ((α - 1) * (b - a)) ^ (α - 1) / (Real.Gamma α * α ^ α) := by
  have hba := sub_pos.mpr hab; have hα0 : 0 < α := by linarith
  refine abs_lt.mpr ⟨by linarith [neg_caputoDirichletGreenKernel_lt_bound hα₁ hα₂ hab ht hu],
    (caputoDirichletGreenKernel_le_diag hα₁ hα₂ hab ht hu).trans_lt ?_⟩
  rw [caputoDirichletGreenKernel_diag hα₁]
  let s : ℝ := (u - a) / (b - a); have hs1 : s ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hu.2 a)
  have hlt := mul_one_sub_rpow_lt_of_ne (sub_pos.mpr hα₁)
    (div_nonneg (sub_nonneg.mpr hu.1) hba.le) hs1 (fun heq ↦ hne (by
      rw [show 1 + (α - 1) = α by ring] at heq
      have := (div_eq_div_iff hba.ne' hα0.ne').mp heq; field_simp [hα0.ne']; linarith))
  rw [show 1 + (α - 1) = α by ring] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt
    (div_pos (Real.rpow_pos_of_pos hba (α - 1)) (Real.Gamma_pos_of_pos hα0))
  rwa [show (b - a) ^ (α - 1) / Real.Gamma α * (s * (1 - s) ^ (α - 1)) =
      (u - a) / (b - a) * ((b - u) ^ (α - 1) / Real.Gamma α) by
      rw [show b - u = (b - a) * (1 - s) by dsimp only [s]; field_simp [hba.ne']; ring,
        Real.mul_rpow hba.le (sub_nonneg.mpr hs1)]; ring, caputo_bound_scale hα₁ hab] at hmul

/-- Sharp global bound for `ODE.caputoDirichletGreenKernel` on $[a, b]^2$ ($1 < \alpha \le 2$). -/
theorem abs_caputoDirichletGreenKernel_le {α a b t u : ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) :
    |caputoDirichletGreenKernel α a b t u| ≤
      ((α - 1) * (b - a)) ^ (α - 1) / (Real.Gamma α * α ^ α) := by
  by_cases hne : u = a + (b - a) / α
  · exact abs_le.mpr ⟨by linarith [neg_caputoDirichletGreenKernel_lt_bound hα₁ hα₂ hab ht hu],
      (caputoDirichletGreenKernel_le_diag hα₁ hα₂ hab ht hu).trans
        (by rw [hne, caputoDirichletGreenKernel_maxPoint hα₁ hab])⟩
  · exact (abs_caputoDirichletGreenKernel_lt_of_ne hα₁ hα₂ hab ht hu hne).le

/-- Exact global kernel supremum norm of `ODE.caputoDirichletGreenKernel` on $[a, b]^2$. -/
theorem kernelSupNormIcc_caputoDirichletGreenKernel {α a b : ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) :
    kernelSupNormIcc a b (caputoDirichletGreenKernel α a b) =
      ((α - 1) * (b - a)) ^ (α - 1) / (Real.Gamma α * α ^ α) := by
  have hba := sub_pos.mpr hab; have hα0 : 0 < α := by linarith
  have hcont := continuousOn_caputoDirichletGreenKernel (a := a) (b := b) hα₁
  have hu₀ : a + (b - a) / α ∈ Icc a b :=
    ⟨by linarith [div_pos hba hα0], by linarith [div_le_self hba.le hα₁.le]⟩
  refine le_antisymm ((kernelSupNormIcc_le_iff hab.le hcont).mpr fun t ht u hu ↦
    abs_caputoDirichletGreenKernel_le hα₁ hα₂ hab ht hu) ?_
  have hnn : 0 ≤ ((α - 1) * (b - a)) ^ (α - 1) / (Real.Gamma α * α ^ α) := by
    have := mul_pos (sub_pos.mpr hα₁) hba; have := Real.Gamma_pos_of_pos hα0; positivity
  rw [← abs_of_nonneg hnn, ← caputoDirichletGreenKernel_maxPoint hα₁ hab]
  exact abs_le_kernelSupNormIcc hcont hu₀ hu₀

/-- Sign-change witness: for $\alpha = 3/2$ on $[0, 1]$, $G_C(1/4, 0) < 0$. -/
theorem caputoDirichletGreenKernel_neg_witness :
    caputoDirichletGreenKernel (3 / 2) 0 1 (1 / 4) 0 < 0 := by
  have hsqrt : (1 / 4 : ℝ) ^ ((3 / 2 : ℝ) - 1) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [caputoDirichletGreenKernel_of_le (3 / 2) 0 1 (by norm_num : (0 : ℝ) ≤ 1 / 4), sub_zero,
    sub_zero, div_one, Real.one_rpow, hsqrt, show 1 / 4 * (1 / Real.Gamma (3 / 2)) -
      1 / 2 / Real.Gamma (3 / 2) = -(1 / 4) / Real.Gamma (3 / 2) by ring]
  exact div_neg_of_neg_of_pos (by norm_num) (Real.Gamma_pos_of_pos (by norm_num))

/-- Integral decomposition of the Caputo Dirichlet Green's operator on $[a, b]$ ($\alpha > 1$). -/
theorem integral_caputoDirichletGreenKernel_mul_eq_sub {α a b t : ℝ} {g : ℝ → ℝ}
    (hα : 1 < α) (ht : t ∈ Icc a b) (hg : IntervalIntegrable g volume a b) :
    ∫ u in a..b, caputoDirichletGreenKernel α a b t u * g u =
      ((t - a) / (b - a)) * (∫ u in a..b, ((b - u) ^ (α - 1) / Real.Gamma α) * g u) -
        ∫ u in a..t, ((t - u) ^ (α - 1) / Real.Gamma α) * g u := by
  rcases (ht.1.trans ht.2).eq_or_lt with rfl | hab
  · rw [show t = a by linarith [ht.1, ht.2]]; simp
  · let φ := fractionalPowerProfile α
    let d : ℝ := (t - a) / (b - a) - φ (t - a) / φ (b - a)
    have hφ_cont := continuousOn_fractionalPowerProfile hα.le (b - a)
    have hG_c : ContinuousOn (fun u ↦ profileGreenKernel φ a b t u) (uIcc a b) :=
      uIcc_of_le hab.le ▸ (continuousOn_profileGreenKernel (fractionalPowerProfile_zero hα)
        hφ_cont).comp (continuousOn_const.prodMk continuousOn_id) fun _ hu ↦ ⟨ht, hu⟩
    have hφb_c : ContinuousOn (fun u ↦ φ (b - u)) (uIcc a b) :=
      uIcc_of_le hab.le ▸ hφ_cont.comp (continuous_const.sub continuous_id).continuousOn
        fun _ hu ↦ ⟨sub_nonneg.mpr hu.2, sub_le_sub_left hu.1 b⟩
    rw [intervalIntegral.integral_congr fun u _ ↦ show caputoDirichletGreenKernel α a b t u * g u =
        profileGreenKernel φ a b t u * g u + d * (φ (b - u) * g u) by
        by_cases hut : u ≤ t <;> simp only [caputoDirichletGreenKernel_def, profileGreenKernel_def,
          hut, ↓reduceIte, φ, d, fractionalPowerProfile_def] <;> ring,
      intervalIntegral.integral_add (hg.continuousOn_mul hG_c)
        ((hg.continuousOn_mul hφb_c).const_mul d), intervalIntegral.integral_const_mul,
      integral_profileGreenKernel_mul_eq_sub (fractionalPowerProfile_zero hα) hφ_cont ht hg]
    dsimp only [d, φ, fractionalPowerProfile_def]; ring

/-- Solution predicate for Ferreira's Caputo Dirichlet BVP
$({}^C D_{a^+}^\alpha y)(t) + q(t) y(t) = 0$ on $(a, b)$ using `MeasureTheory.caputoDerivExact`,
with $y \in C([a, b])$, $y, y'$ differentiable on $(a, b)$, $y''$ interval-integrable on $a..b$,
and $y(a) = y(b) = 0$. -/
def IsCaputoDirichletSol (α a b : ℝ) (q y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Icc a b) ∧ DifferentiableOn ℝ y (Ioo a b) ∧
    DifferentiableOn ℝ (deriv y) (Ioo a b) ∧ IntervalIntegrable (iteratedDeriv 2 y) volume a b ∧
    y a = 0 ∧ y b = 0 ∧ ∀ t ∈ Ioo a b, caputoDerivExact α a y t + q t * y t = 0

@[simp, grind =] theorem isCaputoDirichletSol_iff (α a b : ℝ) (q y : ℝ → ℝ) :
    IsCaputoDirichletSol α a b q y ↔
      ContinuousOn y (Icc a b) ∧ DifferentiableOn ℝ y (Ioo a b) ∧
        DifferentiableOn ℝ (deriv y) (Ioo a b) ∧
        IntervalIntegrable (iteratedDeriv 2 y) volume a b ∧ y a = 0 ∧ y b = 0 ∧
        ∀ t ∈ Ioo a b, caputoDerivExact α a y t + q t * y t = 0 := Iff.rfl

/-- Constructs `ODE.IsCaputoDirichletSol` from $C^2$ regularity on $[a, b]$ ($a < b$). -/
theorem IsCaputoDirichletSol.of_contDiffOn {α a b : ℝ} {q y : ℝ → ℝ}
    (hab : a < b) (hy : ContDiffOn ℝ 2 y (Icc a b)) (hya : y a = 0) (hyb : y b = 0)
    (heq : ∀ t ∈ Ioo a b, caputoDerivExact α a y t + q t * y t = 0) :
    IsCaputoDirichletSol α a b q y :=
  ⟨hy.continuousOn, (hy.mono Ioo_subset_Icc_self).differentiableOn (by norm_num),
    ((hy.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_num)).differentiableOn
      one_ne_zero, intervalIntegrable_iteratedDeriv_two_of_contDiffOn hab hy, hya, hyb, heq⟩

/-- Green's integral representation for `ODE.IsCaputoDirichletSol` ($1 < \alpha \le 2$). -/
theorem IsCaputoDirichletSol.eq_green_integral {α a b : ℝ} {q y : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (hq : ContinuousOn q (Icc a b))
    (hsol : IsCaputoDirichletSol α a b q y) :
    ∀ t ∈ Icc a b, y t =
      ∫ u in a..b, caputoDirichletGreenKernel α a b t u * (q u * y u) := by
  obtain ⟨hy_cont, hy_diff, hyd_diff, hy2_int, hya, hyb, heq⟩ := hsol
  rcases hα₂.eq_or_lt with rfl | hα₂_lt
  · have hcl : IsClassicalDirichletSol a b q y := ⟨hy_cont, hy_diff, hyd_diff, hya, hyb,
      fun s hs ↦ by have h := heq s hs; rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        caputoDerivExact_natCast] at h⟩
    intro t ht; rw [hcl.eq_green_integral hab hq t ht]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [caputoDirichletGreenKernel_two]
  · obtain ⟨c, hc⟩ := exists_linear_add_double_integral hab hy_cont hy_diff hyd_diff hy2_int
    have hrep : ∀ t ∈ Icc a b, y t = c * (t - a) -
        ∫ u in a..t, ((t - u) ^ (α - 1) / Real.Gamma α) * (q u * y u) := fun t ht ↦ by
      have hI : ∫ s in a..t, (t - s) * iteratedDeriv 2 y s =
          -(∫ u in a..t, ((t - u) ^ (α - 1) / Real.Gamma α) * (q u * y u)) := by
        rw [← riemannLiouvilleIntegral_semigroup_two (by linarith : 0 < α)
            (sub_pos.mpr hα₂_lt) (by ring) hy2_int ht,
          riemannLiouvilleIntegral_congr (g := -(fun u ↦ q u * y u)) fun s hs ↦ by
            have hcap := caputoDerivExact_eq_caputoDerivOrder_of_mem_Ioo (m := 2) (α := α)
              (a := a) (f := y) (x := s) (by norm_num; linarith) (by norm_num; exact hα₂_lt)
            rw [caputoDerivOrder_def] at hcap; norm_num at hcap
            dsimp only [Pi.neg_apply]; linarith [heq s ⟨hs.1, hs.2.trans_le ht.2⟩, hcap],
          riemannLiouvilleIntegral_neg, rlIntegral_eq_intervalIntegral ht.1]
      linarith [hc t ht, hya, hI]
    have hc_val : c = (∫ u in a..b, ((b - u) ^ (α - 1) / Real.Gamma α) * (q u * y u)) /
        (b - a) := by rw [eq_div_iff (sub_pos.mpr hab).ne']; linarith [hrep b ⟨hab.le, le_rfl⟩, hyb]
    intro t ht
    rw [integral_caputoDirichletGreenKernel_mul_eq_sub (g := fun u ↦ q u * y u) hα₁ ht
      ((hq.mul hy_cont).intervalIntegrable_of_Icc hab.le), hrep t ht, hc_val]; ring

/-- **Ferreira's Caputo fractional Lyapunov inequality** ($1 < \alpha \le 2$):
$\frac{\Gamma(\alpha)\alpha^\alpha}{((\alpha - 1)(b - a))^{\alpha - 1}} <
\int_a^b |q(u)|\,\mathrm{d}u$. -/
theorem ferreira_caputo_lyapunov_lt {α a b : ℝ} {q y : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (hq : ContinuousOn q (Icc a b))
    (hsol : IsCaputoDirichletSol α a b q y) (hy_ne : ∃ t ∈ Icc a b, y t ≠ 0) :
    Real.Gamma α * α ^ α / ((α - 1) * (b - a)) ^ (α - 1) < ∫ u in a..b, |q u| := by
  have hy_cont := hsol.1; have hrep := hsol.eq_green_integral hα₁ hα₂ hab hq
  have hM_pos := supNormIcc_pos_of_exists_ne_zero hy_cont hy_ne
  obtain ⟨t₀, ht₀, hyt₀⟩ := exists_mem_Icc_abs_eq_supNormIcc hab.le hy_cont
  let G := caputoDirichletGreenKernel α a b; let uStar : ℝ := a + (b - a) / α
  let M_C : ℝ := ((α - 1) * (b - a)) ^ (α - 1) / (Real.Gamma α * α ^ α)
  have hba := sub_pos.mpr hab; have hα0 : 0 < α := by linarith
  have hGt_cont : ContinuousOn (fun u ↦ G t₀ u) (Icc a b) :=
    (continuousOn_caputoDirichletGreenKernel hα₁).comp
      (continuousOn_const.prodMk continuousOn_id) fun _ hu ↦ ⟨ht₀, hu⟩
  obtain ⟨u₀, hu₀, hu₀_ne, hqu₀⟩ : ∃ u₀ ∈ Ioo a b, u₀ ≠ uStar ∧ q u₀ ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hae : ∀ᵐ u ∂(volume.restrict (Ioc a b)), G t₀ u * (q u * y u) = 0 := by
      have hnull : volume.restrict (Ioc a b) ({b, uStar} : Set ℝ) = 0 := le_antisymm
        ((Measure.restrict_apply_le _ _).trans ((Set.to_countable _).measure_zero volume).le) bot_le
      filter_upwards [ae_restrict_mem measurableSet_Ioc, compl_mem_ae_iff.mpr hnull] with u hu hnot
      simp [hnone u ⟨hu.1, lt_of_le_of_ne hu.2 fun h ↦ hnot (by simp [h])⟩
        fun h ↦ hnot (by simp [h])]
    linarith [show supNormIcc a b y = 0 by rw [← hyt₀, hrep t₀ ht₀,
      intervalIntegral.integral_of_le hab.le, integral_eq_zero_of_ae hae, abs_zero]]
  have hGq_int : IntervalIntegrable (fun u ↦ |G t₀ u| * |q u|) volume a b :=
    (hGt_cont.abs.mul hq.abs).intervalIntegrable_of_Icc hab.le
  have hint_strict : ∫ u in a..b, |G t₀ u| * |q u| < M_C * ∫ u in a..b, |q u| := by
    have hdiff : 0 < ∫ u in a..b, (M_C - |G t₀ u|) * |q u| :=
      intervalIntegral.integral_pos hab ((continuousOn_const.sub hGt_cont.abs).mul hq.abs)
        (fun u hu ↦ mul_nonneg (sub_nonneg.mpr (abs_caputoDirichletGreenKernel_le hα₁ hα₂ hab ht₀
          (Ioc_subset_Icc_self hu))) (abs_nonneg _))
        ⟨u₀, Ioo_subset_Icc_self hu₀, mul_pos (sub_pos.mpr (abs_caputoDirichletGreenKernel_lt_of_ne
          hα₁ hα₂ hab ht₀ (Ioo_subset_Icc_self hu₀) hu₀_ne)) (abs_pos.mpr hqu₀)⟩
    rw [intervalIntegral.integral_congr (fun _ _ ↦ sub_mul _ _ _), intervalIntegral.integral_sub
      ((hq.abs.intervalIntegrable_of_Icc hab.le).const_mul M_C) hGq_int,
      intervalIntegral.integral_const_mul] at hdiff; linarith
  have h1_lt : 1 < M_C * ∫ u in a..b, |q u| := lt_of_mul_lt_mul_left (by
    rw [mul_one]; conv_lhs => rw [← hyt₀, hrep t₀ ht₀]
    exact (((intervalIntegral.abs_integral_le_integral_abs hab.le).trans
      (intervalIntegral.integral_mono_on hab.le
        ((hGt_cont.mul (hq.mul hy_cont)).abs.intervalIntegrable_of_Icc hab.le)
        (hGq_int.const_mul (supNormIcc a b y)) fun u hu ↦ by
          dsimp only [Pi.mul_apply]
          rw [abs_mul, abs_mul, show supNormIcc a b y * (|G t₀ u| * |q u|) =
            |G t₀ u| * (|q u| * supNormIcc a b y) by ring]
          gcongr; exact abs_le_supNormIcc hy_cont hu)).trans_eq
      (intervalIntegral.integral_const_mul _ _)).trans_lt
      (mul_lt_mul_of_pos_left hint_strict hM_pos)) hM_pos.le
  dsimp only [M_C] at h1_lt
  rw [div_mul_eq_mul_div, one_lt_div (mul_pos (Real.Gamma_pos_of_pos hα0)
    (Real.rpow_pos_of_pos hα0 α))] at h1_lt
  rw [div_lt_iff₀ (Real.rpow_pos_of_pos (mul_pos (sub_pos.mpr hα₁) hba) _)]; linarith

/-- Specialization of Ferreira's Caputo Lyapunov inequality at $\alpha = 2$. -/
theorem ferreira_caputo_lyapunov_two_lt {a b : ℝ} {q y : ℝ → ℝ}
    (hab : a < b) (hq : ContinuousOn q (Icc a b))
    (hsol : IsCaputoDirichletSol 2 a b q y) (hy_ne : ∃ t ∈ Icc a b, y t ≠ 0) :
    4 / (b - a) < ∫ u in a..b, |q u| := by
  have h := ferreira_caputo_lyapunov_lt one_lt_two le_rfl hab hq hsol hy_ne
  rwa [gamma_two, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num,
    one_mul, one_mul, Real.rpow_one] at h

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

private lemma iteratedDeriv_two_sin (t : ℝ) : iteratedDeriv 2 Real.sin t = -Real.sin t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_sin, Real.deriv_cos]

private lemma exists_sin_ne_zero_Icc : ∃ t ∈ Icc (0 : ℝ) π, Real.sin t ≠ 0 :=
  ⟨π / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, by simp⟩

/-- Positive non-vacuity witness for `ODE.IsClassicalDirichletSol`. -/
theorem exists_nontrivial_isClassicalDirichletSol :
    ∃ (a b : ℝ) (q y : ℝ → ℝ), a < b ∧ ContinuousOn q (Icc a b) ∧
      IsClassicalDirichletSol a b q y ∧ ∃ t ∈ Icc a b, y t ≠ 0 :=
  ⟨0, π, fun _ ↦ 1, Real.sin, Real.pi_pos, continuousOn_const,
    IsClassicalDirichletSol.of_contDiffOn Real.continuous_sin.continuousOn
      Real.contDiff_sin.contDiffOn Real.sin_zero Real.sin_pi
      (fun t _ ↦ by rw [iteratedDeriv_two_sin]; ring), exists_sin_ne_zero_Icc⟩

/-- Negative non-tautology witness for `ODE.IsClassicalDirichletSol`. -/
theorem exists_not_isClassicalDirichletSol :
    ∃ (a b : ℝ) (q y : ℝ → ℝ), ¬ IsClassicalDirichletSol a b q y :=
  ⟨0, 1, fun _ ↦ 0, fun _ ↦ 1, fun h ↦ one_ne_zero h.2.2.2.1⟩

/-- Positive non-vacuity witness for `ODE.IsRiemannLiouvilleDirichletSol`. -/
theorem exists_nontrivial_isRiemannLiouvilleDirichletSol :
    ∃ (α a b : ℝ) (q y : ℝ → ℝ), 1 < α ∧ α ≤ 2 ∧ a < b ∧ ContinuousOn q (Icc a b) ∧
      IsRiemannLiouvilleDirichletSol α a b q y ∧ ∃ t ∈ Icc a b, y t ≠ 0 := by
  refine ⟨2, 0, π, fun _ ↦ 1, Real.sin, one_lt_two, le_rfl, Real.pi_pos, continuousOn_const,
    ⟨Real.continuous_sin.continuousOn, Real.sin_zero, Real.sin_pi, ?_, fun t ht ↦ ?_⟩,
    exists_sin_ne_zero_Icc⟩
  · rw [show Nat.floor (2 : ℝ) = 2 by norm_num, show (((2 + 1 : ℕ) : ℝ) - 2) = 1 by norm_num]
    exact ((contDiff_const (c := (1 : ℝ))).sub (Real.contDiff_cos.of_le le_top)).contDiffOn.congr
      fun t ht ↦ by rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.1.le, integral_sin, Real.cos_zero]
  · rw [riemannLiouvilleDerivHigh_two_eq_iteratedDeriv_two Real.continuous_sin.continuousOn ht,
      iteratedDeriv_two_sin]; ring

/-- Negative non-tautology witness for `ODE.IsRiemannLiouvilleDirichletSol`. -/
theorem exists_not_isRiemannLiouvilleDirichletSol :
    ∃ (α a b : ℝ) (q y : ℝ → ℝ), ¬ IsRiemannLiouvilleDirichletSol α a b q y :=
  ⟨2, 0, 1, fun _ ↦ 0, fun _ ↦ 1, fun h ↦ one_ne_zero h.2.1⟩

/-- Positive non-vacuity witness for `ODE.IsCaputoDirichletSol`. -/
theorem exists_nontrivial_isCaputoDirichletSol :
    ∃ (α a b : ℝ) (q y : ℝ → ℝ), 1 < α ∧ α ≤ 2 ∧ a < b ∧ ContinuousOn q (Icc a b) ∧
      IsCaputoDirichletSol α a b q y ∧ ∃ t ∈ Icc a b, y t ≠ 0 :=
  ⟨2, 0, π, fun _ ↦ 1, Real.sin, one_lt_two, le_rfl, Real.pi_pos, continuousOn_const,
    IsCaputoDirichletSol.of_contDiffOn Real.pi_pos Real.contDiff_sin.contDiffOn Real.sin_zero
      Real.sin_pi (fun t _ ↦ by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, caputoDerivExact_natCast,
          iteratedDeriv_two_sin]; ring), exists_sin_ne_zero_Icc⟩

/-- Negative non-tautology witness for `ODE.IsCaputoDirichletSol`. -/
theorem exists_not_isCaputoDirichletSol :
    ∃ (α a b : ℝ) (q y : ℝ → ℝ), ¬ IsCaputoDirichletSol α a b q y :=
  ⟨2, 0, 1, fun _ ↦ 0, fun _ ↦ 1, fun h ↦ one_ne_zero h.2.2.2.2.1⟩

end ODE
