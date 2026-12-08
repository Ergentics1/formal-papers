/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.SpectralPowers

/-!
# Spectral Fractional Power Composition and Spectral Square Laws

This module extends `PaperLib.Analysis.UnboundedOperator.SpectralPowers` with:
* Composition law `LinearPMap.borelFunc_borelFunc` for the unbounded Borel functional calculus
  and the fractional-power composition law `(L^p)^q = L^{p q}` (`LinearPMap.rpow_rpow`) for
  `p > 0`, `q ∈ ℝ`.
* Iterated-domain characterization `LinearPMap.mem_rpow_two_domain_iff`, action
  `LinearPMap.rpow_two_apply`, and lower-bound squaring `LinearPMap.hasLowerBound_rpow_two` for
  the spectral square `L^2`.
* Full domain `LinearPMap.rpow_zero_domain` and identity action `LinearPMap.rpow_zero_apply`
  for the zeroth spectral power `L^0`.

## Main declarations

* `LinearPMap.borelFunc_borelFunc`, `LinearPMap.rpow_rpow`
* `LinearPMap.mem_rpow_two_domain_iff`, `LinearPMap.rpow_two_apply`,
  `LinearPMap.hasLowerBound_rpow_two`
* `LinearPMap.rpow_zero_domain`, `LinearPMap.rpow_zero_apply`
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Private spectral-measure helpers -/

section Helpers

private lemma pmap_congr_apply {𝕜 E F : Type*} [Ring 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] {S T : E →ₗ.[𝕜] F} (h : S = T) {x : E}
    (hxS : x ∈ S.domain) (hxT : x ∈ T.domain) : S ⟨x, hxS⟩ = T ⟨x, hxT⟩ := by subst h; rfl

private lemma borelFunc_congr_op {A₁ A₂ : H →ₗ.[ℂ] H} (h : A₁ = A₂)
    (h₁ : IsSelfAdjoint A₁) (h₂ : IsSelfAdjoint A₂) (f : ℝ → ℝ) (hf : Measurable f) :
    A₁.borelFunc h₁ f hf = A₂.borelFunc h₂ f hf := by subst h; rfl

private lemma pvm_integral_add (P : ProjValMeasure ℝ H) (f g : BoundedBorelFunction ℝ) :
    P.integral (f + g) = P.integral f + P.integral g := by simp

private lemma pvm_integral_zero (P : ProjValMeasure ℝ H) : P.integral 0 = 0 := by simp

private lemma spectralPVM_diag_apply {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) (u : L.domain) :
    (L.spectralPVM hL).diag (L u) =
      ((L.spectralPVM hL).diag (u : H)).withDensity (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2)) := by
  set P := L.spectralPVM hL; have hId := borelFunc_id hL
  have hu_id : (u : H) ∈ (borelFunc L hL id measurable_id).domain := hId.symm ▸ u.2
  have hlim : Tendsto (fun n : ℕ ↦ P.integral (borelCutSymbol id measurable_id n) (u : H))
      atTop (𝓝 (L u)) := by
    have h := tendsto_borelFunc_apply hL measurable_id ⟨(u : H), hu_id⟩
    rwa [pmap_congr_apply hId hu_id u.2] at h
  have hint_sq := (mem_domain_iff_integrable_sq hL (u : H)).mp u.2
  refine Measure.ext fun B hB ↦ ?_; rw [withDensity_apply _ hB]
  have hproj_lim : Tendsto
      (fun n : ℕ ↦ ‖P.proj B hB (P.integral (borelCutSymbol id measurable_id n) (u : H))‖ ^ 2)
      atTop (𝓝 (‖P.proj B hB (L u)‖ ^ 2)) :=
    (((P.proj B hB).continuous.tendsto (L u) |>.comp hlim).norm).pow 2
  have hstep (n : ℕ) :
      ‖P.proj B hB (P.integral (borelCutSymbol id measurable_id n) (u : H))‖ ^ 2 =
        ∫ r : ℝ, B.indicator (fun r ↦ if |r| ≤ (n : ℝ) then r ^ 2 else 0) r ∂(P.diag (u : H)) := by
    rw [← P.integral_indicator hB, ← mul_apply_eq_comp, ← map_mul, P.norm_sq_integral_apply]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    by_cases hr : r ∈ B
    · simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.indicator_apply,
        Set.indicator_of_mem hr, BoundedBorelFunction.one_apply, one_mul, borelCutSymbol_apply,
        id_eq]; split_ifs <;> simp [Complex.norm_real, sq_abs]
    · simp [hr]
  simp_rw [hstep] at hproj_lim
  have hdom_lim : Tendsto
      (fun n : ℕ ↦ ∫ r : ℝ, B.indicator (fun r ↦ if |r| ≤ (n : ℝ) then r ^ 2 else 0) r
        ∂(P.diag (u : H)))
      atTop (𝓝 (∫ r : ℝ, B.indicator (fun r ↦ r ^ 2) r ∂(P.diag (u : H)))) := by
    refine tendsto_integral_of_dominated_convergence (bound := fun r : ℝ ↦ r ^ 2)
      (fun _ ↦ (((measurable_id.pow_const 2).ite
        (measurableSet_Iic.preimage continuous_abs.measurable) measurable_const).indicator
        hB).aestronglyMeasurable)
      hint_sq (fun _ ↦ Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun r ↦ ?_)
    · by_cases hr : r ∈ B
      · simp only [Set.indicator_of_mem hr]; split_ifs <;> simp [sq_nonneg]
      · simp [hr, sq_nonneg]
    · obtain ⟨N, hN⟩ := exists_nat_ge |r|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      by_cases hr : r ∈ B <;> simp [hr, hN.trans (Nat.cast_le.mpr hn)]
  have hreal_eq : ‖P.proj B hB (L u)‖ ^ 2 = ∫ r in B, r ^ 2 ∂(P.diag (u : H)) := by
    rw [← integral_indicator hB]; exact tendsto_nhds_unique hproj_lim hdom_lim
  have hdiag_norm : (P.diag (L u) B).toReal = ‖P.proj B hB (L u)‖ ^ 2 := by
    have h1 := congrArg RCLike.re (P.inner_proj B hB (L u))
    rw [P.inner_proj_eq_inner_proj_proj, inner_self_eq_norm_sq, RCLike.re_to_complex,
      Complex.ofReal_re] at h1; exact h1.symm
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P.diag (L u)) B), hdiag_norm, hreal_eq,
    ofReal_integral_eq_lintegral_ofReal hint_sq.integrableOn
      (Eventually.of_forall fun _ ↦ sq_nonneg _)]

private lemma integrable_sq_withDensity_sq_iff (μ : Measure ℝ) :
    Integrable (fun r : ℝ ↦ r ^ 2) (μ.withDensity (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2))) ↔
      Integrable (fun r : ℝ ↦ r ^ 2 * r ^ 2) μ := by
  have hm : Measurable (fun r : ℝ ↦ r ^ 2) := measurable_id'.pow_const 2
  have hfn : (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2) * ‖r ^ 2‖ₑ) = fun r : ℝ ↦ ‖r ^ 2 * r ^ 2‖ₑ := by
    ext r; rw [Real.eNorm_eq_ofReal (sq_nonneg r),
      Real.eNorm_eq_ofReal (mul_nonneg (sq_nonneg r) (sq_nonneg r)),
      ENNReal.ofReal_mul (sq_nonneg r)]
  refine ⟨fun h ↦ ⟨(hm.mul hm).aestronglyMeasurable, ?_⟩, fun h ↦ ⟨hm.aestronglyMeasurable, ?_⟩⟩
  · have hfin := h.hasFiniteIntegral
    rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul₀
      hm.ennreal_ofReal.aemeasurable hm.eNorm.aemeasurable] at hfin
    change ∫⁻ a : ℝ, ENNReal.ofReal (a ^ 2) * ‖a ^ 2‖ₑ ∂μ < ⊤ at hfin; rwa [hfn] at hfin
  · rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul₀
      hm.ennreal_ofReal.aemeasurable hm.eNorm.aemeasurable]
    change ∫⁻ a : ℝ, ENNReal.ofReal (a ^ 2) * ‖a ^ 2‖ₑ ∂μ < ⊤; rw [hfn]; exact h.hasFiniteIntegral

end Helpers

/-! ### Borel functional calculus composition and spectral square laws -/

section SpectralComposition

/-- Composition law for the unbounded Borel functional calculus: applying `borelFunc` with symbol
`g` to `borelFunc A hA f hf` coincides with `borelFunc A hA (g ∘ f)`. -/
theorem borelFunc_borelFunc {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    borelFunc (borelFunc A hA f hf) (isSelfAdjoint_borelFunc hA hf) g hg =
      borelFunc A hA (g ∘ f) (hg.comp hf) := by
  set B := borelFunc A hA f hf
  have hB : IsSelfAdjoint B := isSelfAdjoint_borelFunc hA hf
  have hdom : (borelFunc B hB g hg).domain = (borelFunc A hA (g ∘ f) (hg.comp hf)).domain := by
    ext x; rw [mem_borelFunc_domain_iff, mem_borelFunc_domain_iff, spectralPVM_borelFunc,
      ProjValMeasure.map_diag,
      integrable_map_measure ((hg.pow_const 2).aestronglyMeasurable) hf.aemeasurable]; rfl
  refine LinearPMap.ext hdom fun x hx1 hx2 ↦ ?_
  have hcut (n : ℕ) : (B.spectralPVM hB).integral (borelCutSymbol g hg n) x =
      (A.spectralPVM hA).integral (borelCutSymbol (g ∘ f) (hg.comp hf) n) x := by
    rw [spectralPVM_borelFunc, ProjValMeasure.integral_map]
    congr 2; ext r; simp [BoundedBorelFunction.compStarAlgHom'_apply]
  have h1 := tendsto_borelFunc_apply hB hg ⟨x, hx1⟩; simp_rw [hcut] at h1
  exact tendsto_nhds_unique h1 (tendsto_borelFunc_apply hA (hg.comp hf) ⟨x, hx2⟩)

/-- **Fractional-power composition law `(L^p)^q = L^(p * q)`.** For any nonnegative self-adjoint
operator `L` on a complex Hilbert space, `p > 0`, and `q : ℝ`, taking the `q`-th spectral power of
the `p`-th spectral power gives the `(p * q)`-th spectral power. -/
theorem rpow_rpow {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) (hL_nn : L.IsNonnegative)
    {p : ℝ} (hp : 0 < p) (q : ℝ) :
    (L.rpow hL hL_nn p).rpow (isSelfAdjoint_rpow hL hL_nn p) (isNonnegative_rpow hL hL_nn p) q =
      L.rpow hL hL_nn (p * q) := by
  rw [rpow_def (L.rpow hL hL_nn p),
    borelFunc_congr_op (rpow_def L hL hL_nn p) (isSelfAdjoint_rpow hL hL_nn p)
      (isSelfAdjoint_borelFunc hL (measurable_max_zero_rpow p)),
    borelFunc_borelFunc, rpow_def L hL hL_nn (p * q)]
  refine borelFunc_congr_ae hL ((measurable_max_zero_rpow q).comp (measurable_max_zero_rpow p))
    (measurable_max_zero_rpow (p * q)) (Eventually.of_forall fun r ↦ ?_)
  dsimp only [Function.comp_apply]
  rcases lt_or_ge 0 r with hr | hr
  · rw [max_eq_left hr.le, max_eq_left (Real.rpow_pos_of_pos hr p).le, ← Real.rpow_mul hr.le]
  · rw [max_eq_right hr, Real.zero_rpow hp.ne', max_self]
    by_cases hq : q = 0
    · subst hq; simp
    · rw [Real.zero_rpow hq, Real.zero_rpow (mul_ne_zero hp.ne' hq)]

/-- **Iterated-domain characterization of the spectral square `L^2`.** For a nonnegative
self-adjoint operator `L`, `u ∈ dom(L^2) ↔ u ∈ dom(L) ∧ L u ∈ dom(L)`. -/
theorem mem_rpow_two_domain_iff {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) (hL_nn : L.IsNonnegative)
    (u : H) :
    u ∈ (L.rpow hL hL_nn 2).domain ↔ ∃ hu : u ∈ L.domain, L ⟨u, hu⟩ ∈ L.domain := by
  set P := L.spectralPVM hL
  have hcongr : (fun r : ℝ ↦ ((max r 0) ^ (2 : ℝ)) ^ 2) =ᵐ[P.diag u] fun r : ℝ ↦ r ^ 2 * r ^ 2 := by
    filter_upwards [P.ae_diag_of_ae u (hL_nn.spectralPVM_ae_nonneg hL)] with r hr
    rw [max_eq_left hr, Real.rpow_two, sq]
  refine ⟨fun hu2 ↦ ?_, fun ⟨hu1, hLu1⟩ ↦ ?_⟩
  · have hu1 : u ∈ L.domain := by
      have h := rpow_domain_le_of_le hL hL_nn zero_lt_one one_le_two hu2
      rwa [rpow_one hL hL_nn] at h
    refine ⟨hu1, (mem_domain_iff_integrable_sq hL (L ⟨u, hu1⟩)).mpr ?_⟩
    rw [spectralPVM_diag_apply hL ⟨u, hu1⟩, integrable_sq_withDensity_sq_iff]
    exact ((mem_rpow_domain_iff hL hL_nn 2 u).mp hu2).congr hcongr
  · rw [mem_rpow_domain_iff]; refine Integrable.congr ?_ hcongr.symm
    rw [← integrable_sq_withDensity_sq_iff, ← spectralPVM_diag_apply hL ⟨u, hu1⟩]
    exact (mem_domain_iff_integrable_sq hL (L ⟨u, hu1⟩)).mp hLu1

/-- **Action of the spectral square `L^2` as the iterated operator `u ↦ L (L u)`.** -/
theorem rpow_two_apply {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) (hL_nn : L.IsNonnegative)
    {u : H} (hu : u ∈ L.domain) (hLu : L ⟨u, hu⟩ ∈ L.domain) :
    L.rpow hL hL_nn 2 ⟨u, (mem_rpow_two_domain_iff hL hL_nn u).mpr ⟨hu, hLu⟩⟩ =
      L ⟨L ⟨u, hu⟩, hLu⟩ := by
  set P := L.spectralPVM hL
  have hz : -(1 : ℂ) ∈ L.resolventSet := by
    simpa using hL_nn.neg_ofReal_mem_resolventSet hL zero_lt_one
  set sSym : BoundedBorelFunction ℝ := -nonnegResolventSymbol 1 zero_lt_one
  set R : H →L[ℂ] H := -L.resolvent (-(1 : ℂ))
  have hR_eq : R = P.integral sSym := by
    symm; refine eq_neg_iff_add_eq_zero.mpr ?_
    have hres := hL_nn.spectralPVM_resolvent_neg_ofReal hL zero_lt_one
    rw [Complex.ofReal_one] at hres
    rw [← hres, ← pvm_integral_add, neg_add_cancel, pvm_integral_zero]
  have hR_inj : Function.Injective R := by
    rw [injective_iff_map_eq_zero]; intro y hy
    have hy0 : L.resolvent (-(1 : ℂ)) y = 0 := neg_eq_zero.mp hy
    have hinv := L.apply_resolvent hz y
    rw [show (⟨L.resolvent (-(1 : ℂ)) y, L.resolvent_mem_domain hz y⟩ : L.domain) = 0 from
      Subtype.ext hy0, L.map_zero, hy0, smul_zero, zero_sub] at hinv
    exact neg_eq_zero.mp hinv.symm
  have hRL (x : L.domain) : R (L x) = (x : H) - R (x : H) := by
    have hsol := L.resolvent_smul_sub_apply hz x
    rw [neg_one_smul, show -((x : H)) - L x = -((x : H) + L x) by abel,
      (L.resolvent (-(1 : ℂ))).map_neg, (L.resolvent (-(1 : ℂ))).map_add, neg_add] at hsol
    exact eq_sub_of_add_eq' hsol
  have hiter : R (R (L ⟨L ⟨u, hu⟩, hLu⟩)) = ((1 - R) * (1 - R)) u := by
    rw [hRL ⟨L ⟨u, hu⟩, hLu⟩, R.map_sub, hRL ⟨u, hu⟩]
    simp only [mul_apply_eq_comp, _root_.sub_apply, one_apply_eq_self]
  set hu2 : u ∈ (L.rpow hL hL_nn 2).domain := (mem_rpow_two_domain_iff hL hL_nn u).mpr ⟨hu, hLu⟩
  have hsSym_apply (r : ℝ) : sSym r = (((1 + max r 0)⁻¹ : ℝ) : ℂ) := by
    simp only [sSym, BoundedBorelFunction.neg_apply, nonnegResolventSymbol_apply,
      Complex.ofReal_one]
    rw [show -(1 : ℂ) - ((max r 0 : ℝ) : ℂ) = -(((1 + max r 0 : ℝ) : ℂ)) by push_cast; ring,
      inv_neg, neg_neg, Complex.ofReal_inv]
  have hlim1 : Tendsto
      (fun n : ℕ ↦ (R * R) (P.integral
        (borelCutSymbol (fun r : ℝ ↦ (max r 0) ^ (2 : ℝ)) (measurable_max_zero_rpow 2) n) u))
      atTop (𝓝 ((R * R) (L.rpow hL hL_nn 2 ⟨u, hu2⟩))) :=
    ((R * R).continuous.tendsto _).comp (tendsto_rpow_apply hL hL_nn 2 ⟨u, hu2⟩)
  have hstep (n : ℕ) :
      (R * R) (P.integral
        (borelCutSymbol (fun r : ℝ ↦ (max r 0) ^ (2 : ℝ)) (measurable_max_zero_rpow 2) n) u) =
        P.integral (sSym * sSym *
          borelCutSymbol (fun r : ℝ ↦ (max r 0) ^ (2 : ℝ)) (measurable_max_zero_rpow 2) n) u := by
    rw [hR_eq, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
  simp_rw [hstep] at hlim1
  have hlim2 : Tendsto
      (fun n : ℕ ↦ P.integral (sSym * sSym *
        borelCutSymbol (fun r : ℝ ↦ (max r 0) ^ (2 : ℝ)) (measurable_max_zero_rpow 2) n) u)
      atTop (𝓝 (P.integral ((1 - sSym) * (1 - sSym)) u)) := by
    refine P.tendsto_integral_apply_filter_of_dominated_convergence (M := 1)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun r ↦ ?_)
      (Eventually.of_forall fun r ↦ ?_) u
    · set t : ℝ := max r 0; have ht : 0 ≤ t := le_max_right r 0
      have hpos : 0 < 1 + t := by linarith
      simp only [BoundedBorelFunction.mul_apply, hsSym_apply, borelCutSymbol_apply]; split_ifs
      · rw [Real.rpow_two, show ((t : ℝ) ^ 2 : ℝ) = t * t from sq t]
        have hval : (((1 + t)⁻¹ : ℝ) : ℂ) * (((1 + t)⁻¹ : ℝ) : ℂ) * ((t * t : ℝ) : ℂ) =
            (((t / (1 + t)) ^ 2 : ℝ) : ℂ) := by push_cast; field_simp [hpos.ne']
        rw [hval, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [(div_le_one hpos).mpr (by linarith : t ≤ 1 + t), div_nonneg ht hpos.le]
      · simp
    · set t : ℝ := max r 0; have ht : 0 ≤ t := le_max_right r 0
      have hpos : 0 < 1 + t := by linarith
      obtain ⟨N, hN⟩ := exists_nat_ge |t ^ (2 : ℝ)|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hrn : |max r 0 ^ (2 : ℝ)| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.sub_apply,
        BoundedBorelFunction.one_apply, borelCutSymbol_apply, hrn, ↓reduceIte, hsSym_apply]
      rw [Real.rpow_two]
      have hreal : (1 + t)⁻¹ * (1 + t)⁻¹ * t ^ 2 = (1 - (1 + t)⁻¹) * (1 - (1 + t)⁻¹) := by
        field_simp [hpos.ne']; ring
      exact_mod_cast hreal
  have h1s : P.integral (1 - sSym) = 1 - R :=
    eq_sub_iff_add_eq.mpr (by rw [hR_eq, ← pvm_integral_add, sub_add_cancel, map_one])
  have hRR_eq : R (R (L.rpow hL hL_nn 2 ⟨u, hu2⟩)) = R (R (L ⟨L ⟨u, hu⟩, hLu⟩)) := by
    have h := tendsto_nhds_unique hlim1 hlim2
    rwa [mul_apply_eq_comp, map_mul, h1s, ← hiter] at h
  exact hR_inj (hR_inj hRR_eq)

/-- Lower bound squaring for nonnegative self-adjoint operators: if `L` has positive lower bound
`c₀ > 0`, then `L^2` has lower bound `c₀ ^ 2`. -/
theorem hasLowerBound_rpow_two {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) (hL_nn : L.IsNonnegative)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hLb : L.HasLowerBound c₀) :
    (L.rpow hL hL_nn 2).HasLowerBound (c₀ ^ 2) := by
  intro x; obtain ⟨hx1, hx2⟩ := (mem_rpow_two_domain_iff hL hL_nn (x : H)).mp x.2
  rw [show x = ⟨(x : H), (mem_rpow_two_domain_iff hL hL_nn (x : H)).mpr ⟨hx1, hx2⟩⟩ from
      Subtype.ext rfl, rpow_two_apply hL hL_nn hx1 hx2,
    (hL.isFormalAdjoint ⟨(x : H), hx1⟩ ⟨L ⟨(x : H), hx1⟩, hx2⟩).symm, inner_self_eq_norm_sq]
  have hcs : c₀ * ‖(x : H)‖ ^ 2 ≤ ‖(x : H)‖ * ‖L ⟨(x : H), hx1⟩‖ :=
    (hLb ⟨(x : H), hx1⟩).trans
      ((RCLike.re_le_norm _).trans (norm_inner_le_norm (x : H) (L ⟨(x : H), hx1⟩)))
  rcases eq_or_lt_of_le (norm_nonneg (x : H)) with h0 | hpos
  · rw [← h0, zero_pow two_ne_zero, mul_zero]; exact sq_nonneg _
  · exact (mul_pow c₀ ‖(x : H)‖ 2).symm.trans_le (pow_le_pow_left₀ (by positivity) (by nlinarith) 2)

/-- For any nonnegative self-adjoint operator `L`, the `0`-th spectral power `L^0` has full
domain `⊤` and acts as the identity `x ↦ x`. -/
@[simp]
theorem rpow_zero_domain {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) (hL_nn : L.IsNonnegative) :
    (L.rpow hL hL_nn 0).domain = ⊤ := by
  ext u
  simp only [Submodule.mem_top, iff_true, mem_rpow_domain_iff, Real.rpow_zero, one_pow]
  exact integrable_const (1 : ℝ)

/-- Action of `L^0` as the identity map `x ↦ x`. -/
@[simp]
theorem rpow_zero_apply {L : H →ₗ.[ℂ] H} (hL : IsSelfAdjoint L) (hL_nn : L.IsNonnegative)
    (x : (L.rpow hL hL_nn 0).domain) :
    L.rpow hL hL_nn 0 x = (x : H) := by
  set P := L.spectralPVM hL
  have hlim := tendsto_rpow_apply hL hL_nn 0 x
  have hconst : ∀ n : ℕ, 1 ≤ n →
      P.integral (borelCutSymbol (fun r : ℝ ↦ (max r 0) ^ (0 : ℝ))
        (measurable_max_zero_rpow 0) n) (x : H) = (x : H) := by
    intro n hn
    have hsym : borelCutSymbol (fun r : ℝ ↦ (max r 0) ^ (0 : ℝ))
        (measurable_max_zero_rpow 0) n = 1 := by
      ext r
      simp only [borelCutSymbol_apply, Real.rpow_zero, abs_one, BoundedBorelFunction.one_apply]
      rw [ite_eq_left (Nat.one_le_cast.mpr hn), Complex.ofReal_one]
    rw [hsym, map_one, one_apply_eq_self]
  exact tendsto_nhds_unique hlim
    (tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ hconst n hn)

end SpectralComposition

end LinearPMap

end
