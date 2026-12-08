module

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.SectorialCalculus.ExtendedCalculus
public import PaperLib.Analysis.UnboundedOperator.WeylSpectrum
public import Mathlib.Topology.Compactification.OnePoint.Basic

import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Normed.Operator.Resolvent.Spectrum
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Characterization
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping

/-!
# Extended Sectorial Symbol Evaluation and Unbounded Fredholm Spectra

Extended symbol evaluation on `OnePoint ℂ` for the unital sectorial algebra
`Complex.extendedHInftySubalg`, together with unbounded point spectrum, Fredholm shifts, Fredholm
index, Fredholm essential spectrum, extended spectrum, extended essential spectrum, agreement with
bounded `ContinuousLinearMap` spectra, similarity invariance under `ContinuousLinearEquiv`, and the
normalized-resolvent reduction $(z I - A) R(\zeta, A) = (z - \zeta) R(\zeta, A) + I$.

## Main declarations

- **Extended symbol evaluation**: `Complex.extendedHInftyLimitAtInfty`,
  `Complex.extendedHInftyLimitAtZero`, `Complex.extendedHInftyEval`,
  `Complex.extendedHInftyEvalAlgHom`, `Complex.extendedHInftyLimitAtInfty_eq_of_decomp`,
  `Complex.extendedHInftyLimitAtZero_eq_of_decomp`,
  `Complex.tendsto_openSector_extendedHInftyLimitAtInfty`,
  `Complex.tendsto_openSector_extendedHInftyLimitAtZero`,
  `Complex.tendsto_extendedHInftyLimitAtInfty`, `Complex.tendsto_extendedHInftyLimitAtZero`.
- **Unbounded Fredholm spectra**: `LinearPMap.shiftLinearMap`,
  `LinearPMap.IsFredholmShift`, `LinearPMap.fredholmIndex`, `LinearPMap.essentialSpectrum`,
  `LinearPMap.extendedSpectrum`, `LinearPMap.extendedEssentialSpectrum`.
- **Bounded agreement & similarity invariance**:
  `LinearPMap.isFredholmShift_toPMap_iff`, `LinearPMap.fredholmIndex_toPMap_eq`,
  `LinearPMap.essentialSpectrum_toPMap_eq`, `LinearPMap.extendedSpectrum_toPMap_eq`,
  `LinearPMap.extendedEssentialSpectrum_toPMap_eq`,
  `LinearPMap.pointSpectrum_eq_of_conj`, `LinearPMap.isFredholmShift_iff_of_conj`,
  `LinearPMap.fredholmIndex_eq_of_conj`, `LinearPMap.essentialSpectrum_eq_of_conj`,
  `LinearPMap.extendedSpectrum_eq_of_conj`, `LinearPMap.extendedEssentialSpectrum_eq_of_conj`.
- **Normalized-resolvent equivalence**:
  `LinearPMap.range_shiftLinearMap_eq_range_normalizedShift`,
  `LinearPMap.finrank_ker_shiftLinearMap_eq`,
  `LinearPMap.finrank_quotient_range_shiftLinearMap_eq`,
  `LinearPMap.injective_shiftLinearMap_iff_normalizedShift`,
  `LinearPMap.surjective_shiftLinearMap_iff_normalizedShift`,
  `LinearPMap.fredholmIndex_eq_index_normalizedShift`,
  `LinearPMap.isFredholmShift_iff_isFredholm_normalizedShift`,
  `LinearPMap.mem_essentialSpectrum_resolvent_iff`,
  `LinearPMap.infty_mem_extendedSpectrum_iff_domain_ne_top`,
  `LinearPMap.zero_mem_spectrum_resolvent_iff`,
  `LinearPMap.zero_mem_essentialSpectrum_resolvent_iff`,
  `LinearPMap.infty_mem_extendedEssentialSpectrum_iff_extendedSpectrum`.
- **Non-vacuity witnesses**: `LinearPMap.infty_notMem_extendedSpectrum_diagOneTwoPMap`,
  `LinearPMap.isFredholmShift_idPMap`, `LinearPMap.not_isFredholmShift_zero_of_zeroPMap`.
-/

public section

open Filter Metric Set Topology
open scoped OnePoint

/-! ### Part 1: Extended values of `Complex.extendedHInftySubalg` -/

namespace Complex

section ExtendedEval

variable {θ : ℝ}

/-- The limit at $\infty$ of $f = f_0 + c \cdot 1 + d \cdot R_{-1} \in
\widetilde{H}^\infty_0(\Sigma_\theta)$, namely $c$. -/
noncomputable def extendedHInftyLimitAtInfty (hθ : θ < Real.pi)
    (f : extendedHInftySubalg θ hθ) : ℂ :=
  (mem_extendedHInftySubalg_iff.mp f.2).choose_spec.2.choose

/-- Definitional unfolding of `extendedHInftyLimitAtInfty`. -/
lemma extendedHInftyLimitAtInfty_def (hθ : θ < Real.pi) (f : extendedHInftySubalg θ hθ) :
    extendedHInftyLimitAtInfty hθ f =
      (mem_extendedHInftySubalg_iff.mp f.2).choose_spec.2.choose := by rfl

/-- The limit at $0^+$ of $f = f_0 + c \cdot 1 + d \cdot R_{-1} \in
\widetilde{H}^\infty_0(\Sigma_\theta)$, namely $c - d$. -/
noncomputable def extendedHInftyLimitAtZero (hθ : θ < Real.pi)
    (f : extendedHInftySubalg θ hθ) : ℂ :=
  let h := mem_extendedHInftySubalg_iff.mp f.2
  h.choose_spec.2.choose - h.choose_spec.2.choose_spec.choose

/-- Definitional unfolding of `extendedHInftyLimitAtZero`. -/
lemma extendedHInftyLimitAtZero_def (hθ : θ < Real.pi) (f : extendedHInftySubalg θ hθ) :
    extendedHInftyLimitAtZero hθ f =
      let h := mem_extendedHInftySubalg_iff.mp f.2
      h.choose_spec.2.choose - h.choose_spec.2.choose_spec.choose := by rfl

/-- Evaluation of $f \in \widetilde{H}^\infty_0(\Sigma_\theta)$ on `OnePoint ℂ`. -/
noncomputable def extendedHInftyEval (hθ : θ < Real.pi)
    (f : extendedHInftySubalg θ hθ) : OnePoint ℂ → ℂ
  | ∞ => extendedHInftyLimitAtInfty hθ f
  | (z : ℂ) => if z = 0 then extendedHInftyLimitAtZero hθ f else bcfZeroExtend f.1.1 z

/-- Definitional unfolding of `extendedHInftyEval`. -/
lemma extendedHInftyEval_def (hθ : θ < Real.pi) (f : extendedHInftySubalg θ hθ) (z : OnePoint ℂ) :
    extendedHInftyEval hθ f z = match z with
      | ∞ => extendedHInftyLimitAtInfty hθ f
      | (w : ℂ) =>
        if w = 0 then extendedHInftyLimitAtZero hθ f else bcfZeroExtend f.1.1 w := by rfl

@[simp, grind =]
lemma extendedHInftyEval_infty (hθ : θ < Real.pi) (f : extendedHInftySubalg θ hθ) :
    extendedHInftyEval hθ f ∞ = extendedHInftyLimitAtInfty hθ f := by rfl

@[simp, grind =]
lemma extendedHInftyEval_zero (hθ : θ < Real.pi) (f : extendedHInftySubalg θ hθ) :
    extendedHInftyEval hθ f (0 : ℂ) = extendedHInftyLimitAtZero hθ f := by
  simp [extendedHInftyEval_def]

@[simp, grind =]
lemma extendedHInftyEval_coe_of_ne_zero (hθ : θ < Real.pi) (f : extendedHInftySubalg θ hθ)
    {z : ℂ} (hz : z ≠ 0) : extendedHInftyEval hθ f (z : ℂ) = bcfZeroExtend f.1.1 z := by
  simp [extendedHInftyEval_def, hz]

/-- Evaluation of `extendedHInftyEval` on points of `openSector θ`. -/
lemma extendedHInftyEval_coe_of_mem_openSector (hθ : θ < Real.pi) (f : extendedHInftySubalg θ hθ)
    {z : ℂ} (hz : z ∈ openSector θ) :
    extendedHInftyEval hθ f (z : ℂ) = bcfZeroExtend f.1.1 z :=
  extendedHInftyEval_coe_of_ne_zero hθ f (mem_openSector_iff.mp hz).1

/-- Recovery of `extendedHInftyLimitAtInfty` from any direct-sum decomposition ($0 < \theta < \pi$).
-/
theorem extendedHInftyLimitAtInfty_eq_of_decomp (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (f : extendedHInftySubalg θ hθ) {f₀ : HInftyBanachAlg (openSector θ)}
    (hf₀ : f₀ ∈ HInftyZeroIdeal θ) {c d : ℂ}
    (heq : f.1 = f₀ + c • (1 : HInftyBanachAlg (openSector θ)) +
      d • sectorResolvent θ (neg_one_notMem_closedSector hθ)) :
    extendedHInftyLimitAtInfty hθ f = c :=
  (extendedHInftySubalg_decomp_unique hθ0 hθ (mem_extendedHInftySubalg_iff.mp f.2).choose_spec.1
    hf₀ ((mem_extendedHInftySubalg_iff.mp f.2).choose_spec.2.choose_spec.choose_spec.symm.trans
      heq)).2.1

/-- Recovery of `extendedHInftyLimitAtZero` from any direct-sum decomposition ($0 < \theta < \pi$).
-/
theorem extendedHInftyLimitAtZero_eq_of_decomp (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (f : extendedHInftySubalg θ hθ) {f₀ : HInftyBanachAlg (openSector θ)}
    (hf₀ : f₀ ∈ HInftyZeroIdeal θ) {c d : ℂ}
    (heq : f.1 = f₀ + c • (1 : HInftyBanachAlg (openSector θ)) +
      d • sectorResolvent θ (neg_one_notMem_closedSector hθ)) :
    extendedHInftyLimitAtZero hθ f = c - d := by
  obtain ⟨_, hc, hd⟩ := extendedHInftySubalg_decomp_unique hθ0 hθ
    (mem_extendedHInftySubalg_iff.mp f.2).choose_spec.1 hf₀
    ((mem_extendedHInftySubalg_iff.mp f.2).choose_spec.2.choose_spec.choose_spec.symm.trans heq)
  rw [extendedHInftyLimitAtZero_def]; exact congrArg₂ (· - ·) hc hd

/-- Pointwise evaluation of a decomposed element of $\widetilde{H}^\infty_0(\Sigma_\theta)$ on the
open sector $\Sigma_\theta$. -/
lemma bcfZeroExtend_decomp_apply (hθ : θ < Real.pi)
    {f₀ : HInftyBanachAlg (openSector θ)} {c d : ℂ} {z : ℂ} (hz : z ∈ openSector θ) :
    bcfZeroExtend (f₀ + c • (1 : HInftyBanachAlg (openSector θ)) +
        d • sectorResolvent θ (neg_one_notMem_closedSector hθ)).1 z =
      bcfZeroExtend f₀.1 z + c + d * (-1 - z)⁻¹ := by
  rw [bcfZeroExtend_add_of_mem _ _ hz, bcfZeroExtend_add_of_mem _ _ hz,
    bcfZeroExtend_smul_of_mem _ _ hz, bcfZeroExtend_one_of_mem hz,
    bcfZeroExtend_smul_of_mem _ _ hz,
    bcfZeroExtend_of_mem (sectorResolvent θ (neg_one_notMem_closedSector hθ)).1 hz,
    coe_sectorResolvent_apply, mul_one]

/-- Sector-wide limit at $\infty$: $f(z) \to f(\infty)$ as $\|z\| \to \infty$ in $\Sigma_\theta$. -/
theorem tendsto_openSector_extendedHInftyLimitAtInfty (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (f : extendedHInftySubalg θ hθ) :
    Tendsto (bcfZeroExtend f.1.1) (comap norm atTop ⊓ 𝓟 (openSector θ))
      (𝓝 (extendedHInftyLimitAtInfty hθ f)) := by
  obtain ⟨f₀, hf₀, c, d, hf_eq⟩ := mem_extendedHInftySubalg_iff.mp f.2
  rw [extendedHInftyLimitAtInfty_eq_of_decomp hθ0 hθ f hf₀ hf_eq]
  obtain ⟨s, hs, M, hM, hb⟩ := isSectorDecay_iff_min_rpow.mp (mem_hInftyZeroIdeal_iff.mp hf₀)
  have hf₀_lim : Tendsto (bcfZeroExtend f₀.1) (comap norm atTop ⊓ 𝓟 (openSector θ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (mem_inf_principal.mpr ((eventually_gt_atTop (0 : ℝ)).comap norm |>.mono fun z _ hzo ↦
        (hb z hzo).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le)))
      (((tendsto_rpow_neg_atTop hs).const_mul M |>.comp tendsto_comap).mono_left inf_le_left
        |>.trans_eq (by simp))
  have hR_lim : Tendsto (fun z : ℂ ↦ (-1 - z)⁻¹) (comap norm atTop ⊓ 𝓟 (openSector θ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (mem_inf_principal.mpr ((eventually_gt_atTop (2 : ℝ)).comap norm |>.mono fun z hz _ ↦ ?_))
      (((tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).inv_tendsto_atTop.comp
        tendsto_comap).mono_left inf_le_left)
    change ‖(-1 - z)⁻¹‖ ≤ (‖z‖ + -1)⁻¹
    rw [norm_inv, show (-1 : ℂ) - z = -(z + 1) by ring, norm_neg]
    exact inv_anti₀ (by change 2 < ‖z‖ at hz; linarith)
      (by have := norm_sub_norm_le z (-1); simpa [sub_neg_eq_add] using this)
  exact (show Tendsto (fun z : ℂ ↦ bcfZeroExtend f₀.1 z + c + d * (-1 - z)⁻¹) _ (𝓝 c) by
      simpa using (hf₀_lim.add tendsto_const_nhds).add (hR_lim.const_mul d)).congr'
    (mem_inf_of_right fun z hz ↦ (by
      change bcfZeroExtend f₀.1 z + c + d * (-1 - z)⁻¹ = bcfZeroExtend f.1.1 z
      rw [hf_eq, bcfZeroExtend_decomp_apply hθ hz]))

/-- Sector-wide limit at $0$: $f(z) \to f(0)$ as $z \to 0$ in $\Sigma_\theta$. -/
theorem tendsto_openSector_extendedHInftyLimitAtZero (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (f : extendedHInftySubalg θ hθ) :
    Tendsto (bcfZeroExtend f.1.1) (𝓝[openSector θ] 0) (𝓝 (extendedHInftyLimitAtZero hθ f)) := by
  obtain ⟨f₀, hf₀, c, d, hf_eq⟩ := mem_extendedHInftySubalg_iff.mp f.2
  rw [extendedHInftyLimitAtZero_eq_of_decomp hθ0 hθ f hf₀ hf_eq]
  obtain ⟨s, hs, M, hM, hb⟩ := isSectorDecay_iff_min_rpow.mp (mem_hInftyZeroIdeal_iff.mp hf₀)
  have hf₀_lim : Tendsto (bcfZeroExtend f₀.1) (𝓝[openSector θ] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun z : ℂ ↦ M * ‖z‖ ^ s) (𝓝[openSector θ] 0) (𝓝 0) := by
      have h0 : Tendsto (fun z : ℂ ↦ M * ‖z‖ ^ s) (𝓝 0) (𝓝 (M * ‖(0 : ℂ)‖ ^ s)) :=
        (((Real.continuous_rpow_const hs.le).comp continuous_norm).tendsto (0 : ℂ)).const_mul M
      rw [norm_zero, Real.zero_rpow hs.ne', mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_of_forall fun z hz ↦
        (hb z hz).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hM.le)) hupper
  have hR_lim : Tendsto (fun z : ℂ ↦ (-1 - z)⁻¹) (𝓝[openSector θ] 0) (𝓝 (-1 : ℂ)) := by
    have hcont : ContinuousAt (fun z : ℂ ↦ (-1 - z)⁻¹) 0 :=
      (continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)
    have ht : Tendsto (fun z : ℂ ↦ (-1 - z)⁻¹) (𝓝 0) (𝓝 (-1 : ℂ)) := by
      simpa using hcont.tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  exact (show Tendsto (fun z : ℂ ↦ bcfZeroExtend f₀.1 z + c + d * (-1 - z)⁻¹) _ (𝓝 (c - d)) by
      simpa [sub_eq_add_neg] using (hf₀_lim.add tendsto_const_nhds).add (hR_lim.const_mul d)).congr'
    (eventually_nhdsWithin_of_forall fun z hz ↦ by
      rw [hf_eq, bcfZeroExtend_decomp_apply hθ hz])

/-- Radial limit at $+\infty$: $f(t) \to f(\infty)$ as $t \to +\infty$ along $(0, \infty)$. -/
theorem tendsto_extendedHInftyLimitAtInfty (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (f : extendedHInftySubalg θ hθ) :
    Tendsto (fun t : ℝ ↦ bcfZeroExtend f.1.1 (t : ℂ)) atTop
      (𝓝 (extendedHInftyLimitAtInfty hθ f)) :=
  (tendsto_openSector_extendedHInftyLimitAtInfty hθ0 hθ f).comp <| tendsto_inf.mpr
    ⟨tendsto_comap_iff.mpr (tendsto_id.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
        change t = ‖(t : ℂ)‖; rw [Complex.norm_real, Real.norm_of_nonneg ht.le])),
      tendsto_principal.mpr ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦
        ofReal_mem_openSector ht hθ0)⟩

/-- Radial limit at $0^+$: $f(t) \to f(0)$ as $t \to 0^+$ along $(0, \infty)$. -/
theorem tendsto_extendedHInftyLimitAtZero (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (f : extendedHInftySubalg θ hθ) :
    Tendsto (fun t : ℝ ↦ bcfZeroExtend f.1.1 (t : ℂ)) (𝓝[>] 0)
      (𝓝 (extendedHInftyLimitAtZero hθ f)) :=
  (tendsto_openSector_extendedHInftyLimitAtZero hθ0 hθ f).comp <| tendsto_nhdsWithin_iff.mpr
    ⟨by
        have h0 : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝 0) (𝓝 (0 : ℂ)) := by
          simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ))
        exact h0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ ht ↦ ofReal_mem_openSector ht hθ0⟩

private lemma lim_ops {l : Filter ℝ} [l.NeBot] (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    {L : extendedHInftySubalg θ hθ → ℂ}
    (hL : ∀ f, Tendsto (fun t : ℝ ↦ bcfZeroExtend f.1.1 (t : ℂ)) l (𝓝 (L f)))
    (hpos : ∀ᶠ t : ℝ in l, 0 < t) :
    (∀ f g, L (f + g) = L f + L g) ∧ (∀ f g, L (f * g) = L f * L g) ∧
    (∀ (a : ℂ) f, L (a • f) = a * L f) :=
  ⟨fun f g ↦ tendsto_nhds_unique ((hL (f + g)).congr' (hpos.mono fun _ ht ↦
      bcfZeroExtend_add_of_mem f.1 g.1 (ofReal_mem_openSector ht hθ0))) ((hL f).add (hL g)),
    fun f g ↦ tendsto_nhds_unique ((hL (f * g)).congr' (hpos.mono fun _ ht ↦
      bcfZeroExtend_mul_of_mem f.1 g.1 (ofReal_mem_openSector ht hθ0))) ((hL f).mul (hL g)),
    fun a f ↦ tendsto_nhds_unique ((hL (a • f)).congr' (hpos.mono fun _ ht ↦
      bcfZeroExtend_smul_of_mem a f.1 (ofReal_mem_openSector ht hθ0))) ((hL f).const_mul a)⟩

@[simp]
lemma extendedHInftyLimitAtInfty_one (hθ0 : 0 < θ) (hθ : θ < Real.pi) :
    extendedHInftyLimitAtInfty hθ 1 = 1 :=
  extendedHInftyLimitAtInfty_eq_of_decomp hθ0 hθ 1 (Ideal.zero_mem _) (c := 1) (d := 0) (by simp)

@[simp]
lemma extendedHInftyLimitAtZero_one (hθ0 : 0 < θ) (hθ : θ < Real.pi) :
    extendedHInftyLimitAtZero hθ 1 = 1 := by
  simpa using extendedHInftyLimitAtZero_eq_of_decomp hθ0 hθ 1 (Ideal.zero_mem _) (c := 1) (d := 0)
    (by simp)

@[simp]
lemma extendedHInftyLimitAtInfty_zero (hθ0 : 0 < θ) (hθ : θ < Real.pi) :
    extendedHInftyLimitAtInfty hθ 0 = 0 :=
  extendedHInftyLimitAtInfty_eq_of_decomp hθ0 hθ 0 (Ideal.zero_mem _) (c := 0) (d := 0) (by simp)

@[simp]
lemma extendedHInftyLimitAtZero_zero (hθ0 : 0 < θ) (hθ : θ < Real.pi) :
    extendedHInftyLimitAtZero hθ 0 = 0 := by
  simpa using extendedHInftyLimitAtZero_eq_of_decomp hθ0 hθ 0 (Ideal.zero_mem _) (c := 0) (d := 0)
    (by simp)

@[simp]
lemma extendedHInftyLimitAtInfty_add (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (f g : extendedHInftySubalg θ hθ) :
    extendedHInftyLimitAtInfty hθ (f + g) =
      extendedHInftyLimitAtInfty hθ f + extendedHInftyLimitAtInfty hθ g :=
  (lim_ops hθ0 hθ (tendsto_extendedHInftyLimitAtInfty hθ0 hθ) (eventually_gt_atTop 0)).1 f g

@[simp]
lemma extendedHInftyLimitAtZero_add (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (f g : extendedHInftySubalg θ hθ) :
    extendedHInftyLimitAtZero hθ (f + g) =
      extendedHInftyLimitAtZero hθ f + extendedHInftyLimitAtZero hθ g :=
  (lim_ops hθ0 hθ (tendsto_extendedHInftyLimitAtZero hθ0 hθ) self_mem_nhdsWithin).1 f g

@[simp]
lemma extendedHInftyLimitAtInfty_mul (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (f g : extendedHInftySubalg θ hθ) :
    extendedHInftyLimitAtInfty hθ (f * g) =
      extendedHInftyLimitAtInfty hθ f * extendedHInftyLimitAtInfty hθ g :=
  (lim_ops hθ0 hθ (tendsto_extendedHInftyLimitAtInfty hθ0 hθ) (eventually_gt_atTop 0)).2.1 f g

@[simp]
lemma extendedHInftyLimitAtZero_mul (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (f g : extendedHInftySubalg θ hθ) :
    extendedHInftyLimitAtZero hθ (f * g) =
      extendedHInftyLimitAtZero hθ f * extendedHInftyLimitAtZero hθ g :=
  (lim_ops hθ0 hθ (tendsto_extendedHInftyLimitAtZero hθ0 hθ) self_mem_nhdsWithin).2.1 f g

@[simp]
lemma extendedHInftyLimitAtInfty_smul (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (a : ℂ) (f : extendedHInftySubalg θ hθ) :
    extendedHInftyLimitAtInfty hθ (a • f) = a * extendedHInftyLimitAtInfty hθ f :=
  (lim_ops hθ0 hθ (tendsto_extendedHInftyLimitAtInfty hθ0 hθ) (eventually_gt_atTop 0)).2.2 a f

@[simp]
lemma extendedHInftyLimitAtZero_smul (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (a : ℂ) (f : extendedHInftySubalg θ hθ) :
    extendedHInftyLimitAtZero hθ (a • f) = a * extendedHInftyLimitAtZero hθ f :=
  (lim_ops hθ0 hθ (tendsto_extendedHInftyLimitAtZero hθ0 hθ) self_mem_nhdsWithin).2.2 a f

@[simp]
lemma extendedHInftyLimitAtInfty_neg (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (f : extendedHInftySubalg θ hθ) :
    extendedHInftyLimitAtInfty hθ (-f) = -extendedHInftyLimitAtInfty hθ f := by
  have h : -f = (-1 : ℂ) • f := Subtype.ext (by
    rw [Subalgebra.coe_neg, Subalgebra.coe_smul, neg_one_smul])
  rw [h, extendedHInftyLimitAtInfty_smul hθ0 hθ]; ring

@[simp]
lemma extendedHInftyLimitAtZero_neg (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (f : extendedHInftySubalg θ hθ) :
    extendedHInftyLimitAtZero hθ (-f) = -extendedHInftyLimitAtZero hθ f := by
  have h : -f = (-1 : ℂ) • f := Subtype.ext (by
    rw [Subalgebra.coe_neg, Subalgebra.coe_smul, neg_one_smul])
  rw [h, extendedHInftyLimitAtZero_smul hθ0 hθ]; ring

@[simp]
lemma extendedHInftyLimitAtInfty_sub (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (f g : extendedHInftySubalg θ hθ) :
    extendedHInftyLimitAtInfty hθ (f - g) =
      extendedHInftyLimitAtInfty hθ f - extendedHInftyLimitAtInfty hθ g := by
  have h : f - g = f + (-1 : ℂ) • g := Subtype.ext (by
    rw [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_smul, neg_one_smul, sub_eq_add_neg])
  rw [h, extendedHInftyLimitAtInfty_add hθ0 hθ, extendedHInftyLimitAtInfty_smul hθ0 hθ]; ring

@[simp]
lemma extendedHInftyLimitAtZero_sub (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (f g : extendedHInftySubalg θ hθ) :
    extendedHInftyLimitAtZero hθ (f - g) =
      extendedHInftyLimitAtZero hθ f - extendedHInftyLimitAtZero hθ g := by
  have h : f - g = f + (-1 : ℂ) • g := Subtype.ext (by
    rw [Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_smul, neg_one_smul, sub_eq_add_neg])
  rw [h, extendedHInftyLimitAtZero_add hθ0 hθ, extendedHInftyLimitAtZero_smul hθ0 hθ]; ring

@[simp]
lemma extendedHInftyLimitAtInfty_sectorResolvent (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    {ζ : ℂ} (hζ : ζ ∉ closedSector θ) :
    extendedHInftyLimitAtInfty hθ
      ⟨sectorResolvent θ hζ, sectorResolvent_mem_extendedHInftySubalg hθ hζ⟩ = 0 :=
  extendedHInftyLimitAtInfty_eq_of_decomp hθ0 hθ
    ⟨sectorResolvent θ hζ, sectorResolvent_mem_extendedHInftySubalg hθ hζ⟩
    (Ideal.mul_mem_left _ _ (sectorRegularizer_mem_hInftyZeroIdeal θ hθ))
    (sectorResolvent_decomp hθ hζ)

@[simp]
lemma extendedHInftyLimitAtZero_sectorResolvent (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    {ζ : ℂ} (hζ : ζ ∉ closedSector θ) :
    extendedHInftyLimitAtZero hθ
      ⟨sectorResolvent θ hζ, sectorResolvent_mem_extendedHInftySubalg hθ hζ⟩ = ζ⁻¹ := by
  simpa using extendedHInftyLimitAtZero_eq_of_decomp hθ0 hθ
    ⟨sectorResolvent θ hζ, sectorResolvent_mem_extendedHInftySubalg hθ hζ⟩
    (Ideal.mul_mem_left _ _ (sectorRegularizer_mem_hInftyZeroIdeal θ hθ))
    (sectorResolvent_decomp hθ hζ)

/-- Evaluation of the constant function `1` on `Σ_θ ∪ {0, ∞}`. -/
lemma extendedHInftyEval_one (hθ0 : 0 < θ) (hθ : θ < Real.pi) {z : OnePoint ℂ}
    (hz : z = ∞ ∨ z = (0 : ℂ) ∨ ∃ w ∈ openSector θ, z = (w : ℂ)) :
    extendedHInftyEval hθ 1 z = 1 := by
  rcases hz with rfl | rfl | ⟨w, hw, rfl⟩
  · simp [hθ0]
  · simp [hθ0]
  · rw [extendedHInftyEval_coe_of_mem_openSector hθ 1 hw]; exact bcfZeroExtend_one_of_mem hw

@[simp]
lemma extendedHInftyEval_zero_arg (hθ0 : 0 < θ) (hθ : θ < Real.pi) (z : OnePoint ℂ) :
    extendedHInftyEval hθ 0 z = 0 := by
  cases z with
  | infty => exact extendedHInftyLimitAtInfty_zero hθ0 hθ
  | coe w =>
    by_cases hw0 : w = 0
    · subst hw0; simp [hθ0]
    · rw [extendedHInftyEval_coe_of_ne_zero hθ 0 hw0]
      change bcfZeroExtend (0 : HInftyBanachAlg (openSector θ)).1 w = 0
      by_cases hw : w ∈ openSector θ
      · rw [bcfZeroExtend_of_mem _ hw]; rfl
      · exact bcfZeroExtend_of_notMem _ hw

/-- Additivity of `extendedHInftyEval` at every point of `OnePoint ℂ`. -/
lemma extendedHInftyEval_add (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (f g : extendedHInftySubalg θ hθ) (z : OnePoint ℂ) :
    extendedHInftyEval hθ (f + g) z = extendedHInftyEval hθ f z + extendedHInftyEval hθ g z := by
  cases z with
  | infty => exact extendedHInftyLimitAtInfty_add hθ0 hθ f g
  | coe w =>
    by_cases hw0 : w = 0
    · subst hw0; simp [hθ0]
    · simp only [extendedHInftyEval_coe_of_ne_zero hθ _ hw0]
      by_cases hw : w ∈ openSector θ
      · exact bcfZeroExtend_add_of_mem f.1 g.1 hw
      · simp [bcfZeroExtend_of_notMem _ hw]

/-- Multiplicativity of `extendedHInftyEval` at every point of `OnePoint ℂ`. -/
lemma extendedHInftyEval_mul (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (f g : extendedHInftySubalg θ hθ) (z : OnePoint ℂ) :
    extendedHInftyEval hθ (f * g) z = extendedHInftyEval hθ f z * extendedHInftyEval hθ g z := by
  cases z with
  | infty => exact extendedHInftyLimitAtInfty_mul hθ0 hθ f g
  | coe w =>
    by_cases hw0 : w = 0
    · subst hw0; simp [hθ0]
    · simp only [extendedHInftyEval_coe_of_ne_zero hθ _ hw0]
      by_cases hw : w ∈ openSector θ
      · exact bcfZeroExtend_mul_of_mem f.1 g.1 hw
      · simp [bcfZeroExtend_of_notMem _ hw]

/-- `ℂ`-linearity of `extendedHInftyEval` under scalar multiplication. -/
lemma extendedHInftyEval_smul (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    (a : ℂ) (f : extendedHInftySubalg θ hθ) (z : OnePoint ℂ) :
    extendedHInftyEval hθ (a • f) z = a * extendedHInftyEval hθ f z := by
  cases z with
  | infty => exact extendedHInftyLimitAtInfty_smul hθ0 hθ a f
  | coe w =>
    by_cases hw0 : w = 0
    · subst hw0; simp [hθ0]
    · simp only [extendedHInftyEval_coe_of_ne_zero hθ _ hw0]
      by_cases hw : w ∈ openSector θ
      · exact bcfZeroExtend_smul_of_mem a f.1 hw
      · simp [bcfZeroExtend_of_notMem _ hw]

/-- Extended evaluation at any point $z \in \Sigma_\theta \cup \{0, \infty\}$ as a unital
$\mathbb{C}$-algebra homomorphism $\widetilde{H}^\infty_0(\Sigma_\theta) \to \mathbb{C}$. -/
noncomputable def extendedHInftyEvalAlgHom (hθ0 : 0 < θ) (hθ : θ < Real.pi) {z : OnePoint ℂ}
    (hz : z = ∞ ∨ z = (0 : ℂ) ∨ ∃ w ∈ openSector θ, z = (w : ℂ)) :
    extendedHInftySubalg θ hθ →ₐ[ℂ] ℂ where
  toFun f := extendedHInftyEval hθ f z
  map_one' := extendedHInftyEval_one hθ0 hθ hz
  map_mul' f g := extendedHInftyEval_mul hθ0 hθ f g z
  map_zero' := extendedHInftyEval_zero_arg hθ0 hθ z
  map_add' f g := extendedHInftyEval_add hθ0 hθ f g z
  commutes' a := by
    change extendedHInftyEval hθ (algebraMap ℂ (extendedHInftySubalg θ hθ) a) z = a
    rw [Algebra.algebraMap_eq_smul_one, extendedHInftyEval_smul hθ0 hθ,
      extendedHInftyEval_one hθ0 hθ hz, mul_one]

@[simp, grind =]
lemma extendedHInftyEvalAlgHom_apply (hθ0 : 0 < θ) (hθ : θ < Real.pi) {z : OnePoint ℂ}
    (hz : z = ∞ ∨ z = (0 : ℂ) ∨ ∃ w ∈ openSector θ, z = (w : ℂ))
    (f : extendedHInftySubalg θ hθ) :
    extendedHInftyEvalAlgHom hθ0 hθ hz f = extendedHInftyEval hθ f z := by rfl

/-- Value of `extendedHInftyEval` on the sectorial resolvent `z ↦ (ζ - z)⁻¹`. -/
lemma extendedHInftyEval_sectorResolvent (hθ0 : 0 < θ) (hθ : θ < Real.pi)
    {ζ : ℂ} (hζ : ζ ∉ closedSector θ) (z : OnePoint ℂ)
    (hz : z = ∞ ∨ z = (0 : ℂ) ∨ ∃ w ∈ openSector θ, z = (w : ℂ)) :
    extendedHInftyEval hθ
      ⟨sectorResolvent θ hζ, sectorResolvent_mem_extendedHInftySubalg hθ hζ⟩ z =
      match z with | ∞ => 0 | (w : ℂ) => (ζ - w)⁻¹ := by
  rcases hz with rfl | rfl | ⟨w, hw, rfl⟩
  · simp [hθ0]
  · simp [hθ0]
  · rw [extendedHInftyEval_coe_of_mem_openSector hθ _ hw,
      bcfZeroExtend_of_mem (sectorResolvent θ hζ).1 hw, coe_sectorResolvent_apply]

end ExtendedEval

end Complex

/-! ### Part 2: Point spectrum, unbounded Fredholm shifts, and extended spectra -/

namespace LinearPMap

section UnboundedSpectra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The shifted operator $z I - A : D(A) \to X$ as a $\mathbb{C}$-linear map. -/
def shiftLinearMap (A : X →ₗ.[ℂ] X) (z : ℂ) : A.domain →ₗ[ℂ] X where
  toFun x := z • (x : X) - A x
  map_add' x y := by rw [Submodule.coe_add, smul_add, map_add]; abel
  map_smul' c x := by
    simp only [SetLike.val_smul, map_smul, RingHom.id_apply, smul_sub, smul_comm c z]

/-- Definitional unfolding of `LinearPMap.shiftLinearMap`. -/
lemma shiftLinearMap_def (A : X →ₗ.[ℂ] X) (z : ℂ) (x : A.domain) :
    A.shiftLinearMap z x = z • (x : X) - A x := by rfl

@[simp, grind =]
lemma shiftLinearMap_apply (A : X →ₗ.[ℂ] X) (z : ℂ) (x : A.domain) :
    A.shiftLinearMap z x = z • (x : X) - A x := by rfl

/-- $z \in \sigma_{\mathrm{p}}(A)$ iff $z I - A : D(A) \to X$ fails to be injective. -/
lemma mem_pointSpectrum_iff_not_injective_shiftLinearMap (A : X →ₗ.[ℂ] X) (z : ℂ) :
    z ∈ A.pointSpectrum ↔ ¬ Function.Injective (A.shiftLinearMap z) := by
  rw [mem_pointSpectrum_iff, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; push Not
  exact ⟨fun ⟨x, hx0, hAx⟩ ↦ ⟨x, by rw [LinearMap.mem_ker, shiftLinearMap_apply, hAx, sub_self],
      fun h0 ↦ hx0 (by simpa using congrArg Subtype.val h0)⟩,
    fun ⟨x, hxker, hx0⟩ ↦ ⟨x, fun h0 ↦ hx0 (Subtype.ext h0),
      (sub_eq_zero.mp (LinearMap.mem_ker.mp hxker)).symm⟩⟩

/-- An unbounded shift $z I - A : D(A) \to X$ is **Fredholm** if its range is closed in $X$ and
both its kernel and cokernel are finite-dimensional. -/
def IsFredholmShift (A : X →ₗ.[ℂ] X) (z : ℂ) : Prop :=
  _root_.IsClosed (LinearMap.range (A.shiftLinearMap z) : Set X) ∧
    FiniteDimensional ℂ (LinearMap.ker (A.shiftLinearMap z)) ∧
    FiniteDimensional ℂ (X ⧸ LinearMap.range (A.shiftLinearMap z))

/-- Definitional unfolding of `LinearPMap.IsFredholmShift`. -/
lemma isFredholmShift_def (A : X →ₗ.[ℂ] X) (z : ℂ) :
    A.IsFredholmShift z = (_root_.IsClosed (LinearMap.range (A.shiftLinearMap z) : Set X) ∧
      FiniteDimensional ℂ (LinearMap.ker (A.shiftLinearMap z)) ∧
      FiniteDimensional ℂ (X ⧸ LinearMap.range (A.shiftLinearMap z))) := by rfl

@[simp, grind =]
lemma isFredholmShift_iff (A : X →ₗ.[ℂ] X) (z : ℂ) :
    A.IsFredholmShift z ↔ _root_.IsClosed (LinearMap.range (A.shiftLinearMap z) : Set X) ∧
      FiniteDimensional ℂ (LinearMap.ker (A.shiftLinearMap z)) ∧
      FiniteDimensional ℂ (X ⧸ LinearMap.range (A.shiftLinearMap z)) := Iff.rfl

/-- The **Fredholm index** $\mathrm{ind}(z I - A) = \dim \ker(z I - A) -
\dim(X / \mathrm{ran}(z I - A))$ of an unbounded shift. -/
noncomputable def fredholmIndex (A : X →ₗ.[ℂ] X) (z : ℂ) : ℤ :=
  (Module.finrank ℂ (LinearMap.ker (A.shiftLinearMap z)) : ℤ) -
    (Module.finrank ℂ (X ⧸ LinearMap.range (A.shiftLinearMap z)) : ℤ)

/-- Definitional unfolding of `LinearPMap.fredholmIndex`. -/
lemma fredholmIndex_def (A : X →ₗ.[ℂ] X) (z : ℂ) :
    A.fredholmIndex z = (Module.finrank ℂ (LinearMap.ker (A.shiftLinearMap z)) : ℤ) -
      (Module.finrank ℂ (X ⧸ LinearMap.range (A.shiftLinearMap z)) : ℤ) := by rfl

/-- The **Fredholm essential spectrum** $\sigma_{\mathrm{ess}}(A) = \{z \in \mathbb{C} :
z I - A \text{ is not Fredholm}\}$. -/
def essentialSpectrum (A : X →ₗ.[ℂ] X) : Set ℂ := {z | ¬ A.IsFredholmShift z}

/-- Definitional unfolding of `LinearPMap.essentialSpectrum`. -/
lemma essentialSpectrum_def (A : X →ₗ.[ℂ] X) :
    A.essentialSpectrum = {z | ¬ A.IsFredholmShift z} := by rfl

@[simp, grind =]
lemma mem_essentialSpectrum_iff (A : X →ₗ.[ℂ] X) {z : ℂ} :
    z ∈ A.essentialSpectrum ↔ ¬ A.IsFredholmShift z := Iff.rfl

/-- The **extended spectrum** $\tilde{\sigma}(A) \subseteq \mathbb{C} \cup \{\infty\}$, adjoining
$\infty$ precisely when $A$ is not everywhere defined and bounded. -/
def extendedSpectrum (A : X →ₗ.[ℂ] X) : Set (OnePoint ℂ) :=
  ((↑) '' A.spectrum) ∪
    {w | w = ∞ ∧ ¬ (A.domain = ⊤ ∧ ∃ T : X →L[ℂ] X, ∀ x : A.domain, A x = T x)}

/-- Definitional unfolding of `LinearPMap.extendedSpectrum`. -/
lemma extendedSpectrum_def (A : X →ₗ.[ℂ] X) :
    A.extendedSpectrum = ((↑) '' A.spectrum) ∪
      {w | w = ∞ ∧ ¬ (A.domain = ⊤ ∧ ∃ T : X →L[ℂ] X, ∀ x : A.domain, A x = T x)} := by rfl

@[simp, grind =]
lemma coe_mem_extendedSpectrum_iff (A : X →ₗ.[ℂ] X) (z : ℂ) :
    (z : OnePoint ℂ) ∈ A.extendedSpectrum ↔ z ∈ A.spectrum := by simp [extendedSpectrum_def]

@[simp, grind =]
lemma infty_mem_extendedSpectrum_iff (A : X →ₗ.[ℂ] X) :
    ∞ ∈ A.extendedSpectrum ↔ ¬ (A.domain = ⊤ ∧ ∃ T : X →L[ℂ] X, ∀ x : A.domain, A x = T x) := by
  simp [extendedSpectrum_def]

/-- The **extended essential spectrum** $\tilde{\sigma}_{\mathrm{ess}}(A) \subseteq
\mathbb{C} \cup \{\infty\}$, adjoining $\infty$ precisely when $D(A)$ has infinite codimension. -/
def extendedEssentialSpectrum (A : X →ₗ.[ℂ] X) : Set (OnePoint ℂ) :=
  ((↑) '' A.essentialSpectrum) ∪ {w | w = ∞ ∧ ¬ FiniteDimensional ℂ (X ⧸ A.domain)}

/-- Definitional unfolding of `LinearPMap.extendedEssentialSpectrum`. -/
lemma extendedEssentialSpectrum_def (A : X →ₗ.[ℂ] X) :
    A.extendedEssentialSpectrum =
      ((↑) '' A.essentialSpectrum) ∪ {w | w = ∞ ∧ ¬ FiniteDimensional ℂ (X ⧸ A.domain)} := by rfl

@[simp, grind =]
lemma coe_mem_extendedEssentialSpectrum_iff (A : X →ₗ.[ℂ] X) (z : ℂ) :
    (z : OnePoint ℂ) ∈ A.extendedEssentialSpectrum ↔ z ∈ A.essentialSpectrum := by
  simp [extendedEssentialSpectrum_def]

@[simp, grind =]
lemma infty_mem_extendedEssentialSpectrum_iff (A : X →ₗ.[ℂ] X) :
    ∞ ∈ A.extendedEssentialSpectrum ↔ ¬ FiniteDimensional ℂ (X ⧸ A.domain) := by
  simp [extendedEssentialSpectrum_def]

/-- The essential spectrum is contained in the spectrum: $\sigma_{\mathrm{ess}}(A) \subseteq
\sigma(A)$. -/
theorem essentialSpectrum_subset_spectrum (A : X →ₗ.[ℂ] X) :
    A.essentialSpectrum ⊆ A.spectrum := fun z hz ↦ (mem_spectrum_iff A z).mpr fun hres ↦ hz <| by
  have hbij : Function.Bijective (A.shiftLinearMap z) := smul_sub_bijective hres
  rw [isFredholmShift_iff, LinearMap.ker_eq_bot.mpr hbij.1, LinearMap.range_eq_top.mpr hbij.2]
  exact ⟨isClosed_univ, inferInstance, inferInstance⟩

/-! #### Agreement with bounded `ContinuousLinearMap` spectra -/

private lemma range_shiftLinearMap_toPMap (T : X →L[ℂ] X) (z : ℂ) :
    LinearMap.range ((T.toLinearMap.toPMap ⊤).shiftLinearMap z) =
      LinearMap.range (T - z • (1 : X →L[ℂ] X)).toLinearMap := by
  ext y
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨-(x : X), ?_⟩
    have hx' : z • (x : X) - T (x : X) = y := hx
    change T (-(x : X)) - z • -(x : X) = y
    rw [_root_.map_neg, smul_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]; exact hx'
  · rintro ⟨x, hx⟩
    refine ⟨⟨-x, Submodule.mem_top⟩, ?_⟩
    have hx' : T x - z • x = y := hx
    change z • -x - T (-x) = y
    rw [smul_neg, _root_.map_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]; exact hx'

private def kerShiftToPMapEquiv (T : X →L[ℂ] X) (z : ℂ) :
    LinearMap.ker ((T.toLinearMap.toPMap ⊤).shiftLinearMap z) ≃ₗ[ℂ]
      LinearMap.ker (T - z • (1 : X →L[ℂ] X)).toLinearMap :=
  LinearEquiv.ofLinearMap
    { toFun := fun x ↦ ⟨(x.1 : X), by
        have h : z • (x.1 : X) - T (x.1 : X) = 0 := LinearMap.mem_ker.mp x.2
        change T (x.1 : X) - z • (x.1 : X) = 0
        exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    { toFun := fun x ↦ ⟨⟨x.1, Submodule.mem_top⟩, by
        have h : T x.1 - z • x.1 = 0 := LinearMap.mem_ker.mp x.2
        change z • x.1 - T x.1 = 0
        exact sub_eq_zero.mpr (sub_eq_zero.mp h).symm⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (by ext; rfl) (by ext; rfl)

/-- For a globally defined bounded operator $T \in \mathcal{B}(X)$ on a Banach space $X$,
$z I - T$ is an unbounded Fredholm shift iff $T - z I$ is a bounded Fredholm operator. -/
theorem isFredholmShift_toPMap_iff [CompleteSpace X] (T : X →L[ℂ] X) (z : ℂ) :
    (T.toLinearMap.toPMap ⊤).IsFredholmShift z ↔ (T - z • (1 : X →L[ℂ] X)).IsFredholm := by
  rw [isFredholmShift_iff, TauCeti.isFredholm_iff_finite_ker_coker, range_shiftLinearMap_toPMap]
  exact ⟨fun ⟨_, _, hcoker⟩ ↦ ⟨(kerShiftToPMapEquiv T z).finiteDimensional, hcoker⟩,
    fun ⟨_, hcoker⟩ ↦ ⟨ContinuousLinearMap.isClosed_range_of_finite_coker _,
      (kerShiftToPMapEquiv T z).symm.finiteDimensional, hcoker⟩⟩

/-- For a globally defined bounded operator $T \in \mathcal{B}(X)$, the unbounded Fredholm index of
$z I - T$ agrees with the bounded Fredholm index of $T - z I$. -/
theorem fredholmIndex_toPMap_eq (T : X →L[ℂ] X) (z : ℂ) :
    (T.toLinearMap.toPMap ⊤).fredholmIndex z = (T - z • (1 : X →L[ℂ] X)).index := by
  rw [fredholmIndex_def, ContinuousLinearMap.index_eq_finrank_sub,
    (kerShiftToPMapEquiv T z).finrank_eq, range_shiftLinearMap_toPMap]

/-- For a globally defined bounded operator $T \in \mathcal{B}(X)$ on a Banach space $X$, the
unbounded essential spectrum agrees with `ContinuousLinearMap.essentialSpectrum`. -/
theorem essentialSpectrum_toPMap_eq [CompleteSpace X] (T : X →L[ℂ] X) :
    (T.toLinearMap.toPMap ⊤).essentialSpectrum = ContinuousLinearMap.essentialSpectrum ℂ T := by
  ext z; rw [mem_essentialSpectrum_iff, ContinuousLinearMap.mem_essentialSpectrum_iff,
    isFredholmShift_toPMap_iff]

/-- For a globally defined bounded operator $T \in \mathcal{B}(X)$, the extended spectrum agrees
with the embedded bounded spectrum `((↑) '' spectrum ℂ T)`. -/
theorem extendedSpectrum_toPMap_eq (T : X →L[ℂ] X) :
    (T.toLinearMap.toPMap ⊤).extendedSpectrum = (↑) '' _root_.spectrum ℂ T := by
  ext w; cases w with
  | infty =>
    simp only [infty_mem_extendedSpectrum_iff, Set.mem_image, OnePoint.coe_ne_infty, and_false,
      exists_false, iff_false, not_not]
    exact ⟨rfl, T, fun _ ↦ rfl⟩
  | coe z =>
    simp only [coe_mem_extendedSpectrum_iff, Set.mem_image, OnePoint.coe_eq_coe, exists_eq_right,
      mem_spectrum_iff, spectrum.mem_iff, not_iff_not]
    refine ⟨fun hres ↦ ?_, fun hu ↦ ?_⟩
    · refine ⟨⟨z • (1 : X →L[ℂ] X) - T, (T.toLinearMap.toPMap ⊤).resolvent z, ?_, ?_⟩, ?_⟩
      · ext x; simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using
          smul_sub_apply_resolvent hres x
      · ext x; simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.one_def] using
          resolvent_smul_sub_apply hres ⟨x, Submodule.mem_top⟩
      · rw [Algebra.algebraMap_eq_smul_one]
    · obtain ⟨U, hU⟩ := hu
      have hU_app : ∀ v : X, (U : X →L[ℂ] X) v = z • v - T v := fun v ↦ by
        rw [hU, _root_.sub_apply, Algebra.algebraMap_eq_smul_one, _root_.smul_apply,
          ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
      refine mem_resolventSet_iff.mpr ⟨(↑U⁻¹ : X →L[ℂ] X), fun _ ↦ Submodule.mem_top,
        fun y ↦ ?_, fun x ↦ ?_⟩
      · change z • (↑U⁻¹ : X →L[ℂ] X) y - T ((↑U⁻¹ : X →L[ℂ] X) y) = y
        rw [← hU_app, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
          Units.mul_inv, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
      · change (↑U⁻¹ : X →L[ℂ] X) (z • (x : X) - T (x : X)) = (x : X)
        rw [← hU_app, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
          Units.inv_mul, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]

/-- For a globally defined bounded operator $T \in \mathcal{B}(X)$ on a Banach space $X$, the
extended essential spectrum agrees with the embedded bounded essential spectrum. -/
theorem extendedEssentialSpectrum_toPMap_eq [CompleteSpace X] (T : X →L[ℂ] X) :
    (T.toLinearMap.toPMap ⊤).extendedEssentialSpectrum =
      (↑) '' ContinuousLinearMap.essentialSpectrum ℂ T := by
  ext w; cases w with
  | infty =>
    simp only [infty_mem_extendedEssentialSpectrum_iff, Set.mem_image, OnePoint.coe_ne_infty,
      and_false, exists_false, iff_false, not_not]
    change FiniteDimensional ℂ (X ⧸ (⊤ : Submodule ℂ X)); infer_instance
  | coe z =>
    simp [essentialSpectrum_toPMap_eq]

/-! #### Similarity invariance under `ContinuousLinearEquiv` -/

section Similarity

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

private def domainEquivOfConj {A : X →ₗ.[ℂ] X} {B : Y →ₗ.[ℂ] Y} (e : X ≃L[ℂ] Y)
    (hdom : B.domain = A.domain.map e.toLinearMap) : A.domain ≃ₗ[ℂ] B.domain :=
  LinearEquiv.ofLinearMap
    { toFun := fun x ↦ ⟨e x.1, hdom ▸ ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext (_root_.map_add e _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (_root_.map_smul e _ _) }
    { toFun := fun y ↦ ⟨e.symm y.1, by
        obtain ⟨x, hx, hxy⟩ := (hdom ▸ y.2 : y.1 ∈ A.domain.map e.toLinearMap)
        have h : e.symm y.1 = x := by rw [← hxy]; exact e.symm_apply_apply x
        exact h ▸ hx⟩
      map_add' := fun _ _ ↦ Subtype.ext (_root_.map_add e.symm _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (_root_.map_smul e.symm _ _) }
    (by ext y; exact e.apply_symm_apply y.1)
    (by ext x; exact e.symm_apply_apply x.1)

private lemma shiftLinearMap_conj {A : X →ₗ.[ℂ] X} {B : Y →ₗ.[ℂ] Y} (e : X ≃L[ℂ] Y)
    (hdom : B.domain = A.domain.map e.toLinearMap)
    (hconj : ∀ x : A.domain, B ⟨e x.1, hdom ▸ ⟨x.1, x.2, rfl⟩⟩ = e (A x)) (z : ℂ) :
    (B.shiftLinearMap z).comp (domainEquivOfConj e hdom).toLinearMap =
      e.toLinearMap.comp (A.shiftLinearMap z) := by
  ext x; change z • e x.1 - B ⟨e x.1, _⟩ = e (z • x.1 - A x)
  rw [hconj x, _root_.map_sub, _root_.map_smul]

/-- Similarity invariance of the point spectrum under a `ContinuousLinearEquiv`. -/
theorem pointSpectrum_eq_of_conj {A : X →ₗ.[ℂ] X} {B : Y →ₗ.[ℂ] Y} (e : X ≃L[ℂ] Y)
    (hdom : B.domain = A.domain.map e.toLinearMap)
    (hconj : ∀ x : A.domain, B ⟨e x.1, hdom ▸ ⟨x.1, x.2, rfl⟩⟩ = e (A x)) :
    B.pointSpectrum = A.pointSpectrum := by
  ext z; rw [mem_pointSpectrum_iff_not_injective_shiftLinearMap,
    mem_pointSpectrum_iff_not_injective_shiftLinearMap, not_iff_not]
  have hc : ⇑(B.shiftLinearMap z) ∘ ⇑(domainEquivOfConj e hdom) = ⇑e ∘ ⇑(A.shiftLinearMap z) := by
    ext x; exact LinearMap.congr_fun (shiftLinearMap_conj e hdom hconj z) x
  constructor
  · intro hB; exact Function.Injective.of_comp (f := e) (by
      rw [← hc]; exact hB.comp (domainEquivOfConj e hdom).injective)
  · intro hA
    have hcomp : Function.Injective (⇑(B.shiftLinearMap z) ∘ ⇑(domainEquivOfConj e hdom)) := by
      rw [hc]; exact e.injective.comp hA
    exact (Function.Injective.of_comp_iff' _ (domainEquivOfConj e hdom).bijective).mp hcomp

private lemma range_shiftLinearMap_conj {A : X →ₗ.[ℂ] X} {B : Y →ₗ.[ℂ] Y} (e : X ≃L[ℂ] Y)
    (hdom : B.domain = A.domain.map e.toLinearMap)
    (hconj : ∀ x : A.domain, B ⟨e x.1, hdom ▸ ⟨x.1, x.2, rfl⟩⟩ = e (A x)) (z : ℂ) :
    LinearMap.range (B.shiftLinearMap z) = (LinearMap.range (A.shiftLinearMap z)).map e.toLinearMap
    := by
  rw [← LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range (domainEquivOfConj e hdom)),
    shiftLinearMap_conj e hdom hconj z, LinearMap.range_comp]

private def kerShiftEquivOfConj {A : X →ₗ.[ℂ] X} {B : Y →ₗ.[ℂ] Y} (e : X ≃L[ℂ] Y)
    (hdom : B.domain = A.domain.map e.toLinearMap)
    (hconj : ∀ x : A.domain, B ⟨e x.1, hdom ▸ ⟨x.1, x.2, rfl⟩⟩ = e (A x)) (z : ℂ) :
    LinearMap.ker (A.shiftLinearMap z) ≃ₗ[ℂ] LinearMap.ker (B.shiftLinearMap z) :=
  LinearEquiv.ofLinearMap
    { toFun := fun x ↦ ⟨domainEquivOfConj e hdom x.1, by
        have h := LinearMap.congr_fun (shiftLinearMap_conj e hdom hconj z) x.1
        rw [LinearMap.mem_ker]; change (B.shiftLinearMap z) (domainEquivOfConj e hdom x.1) = 0
        exact h.trans (by
          change e ((A.shiftLinearMap z) x.1) = 0
          rw [LinearMap.mem_ker.mp x.2, _root_.map_zero])⟩
      map_add' := fun _ _ ↦ Subtype.ext (_root_.map_add (domainEquivOfConj e hdom) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (_root_.map_smul (domainEquivOfConj e hdom) _ _) }
    { toFun := fun y ↦ ⟨(domainEquivOfConj e hdom).symm y.1, by
        have h := LinearMap.congr_fun (shiftLinearMap_conj e hdom hconj z)
          ((domainEquivOfConj e hdom).symm y.1)
        have h' : e ((A.shiftLinearMap z) ((domainEquivOfConj e hdom).symm y.1)) = 0 := by
          change (e.toLinearMap.comp (A.shiftLinearMap z)) _ = 0
          rw [← h, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
          exact LinearMap.mem_ker.mp y.2
        exact LinearMap.mem_ker.mpr (e.injective (h'.trans (_root_.map_zero e).symm))⟩
      map_add' := fun _ _ ↦ Subtype.ext (_root_.map_add (domainEquivOfConj e hdom).symm _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (_root_.map_smul (domainEquivOfConj e hdom).symm _ _) }
    (by ext y; exact congrArg Subtype.val (LinearEquiv.apply_symm_apply _ y.1))
    (by ext x; exact congrArg Subtype.val (LinearEquiv.symm_apply_apply _ x.1))

private def quotientMapEquiv (e : X ≃L[ℂ] Y) (S : Submodule ℂ X) :
    (X ⧸ S) ≃ₗ[ℂ] (Y ⧸ S.map e.toLinearMap) :=
  LinearEquiv.ofLinearMap
    (Submodule.mapQ S (S.map e.toLinearMap) e.toLinearMap (fun x hx ↦ ⟨x, hx, rfl⟩))
    (Submodule.mapQ (S.map e.toLinearMap) S e.symm.toLinearMap (by
      rintro _ ⟨x, hx, rfl⟩
      change e.symm (e x) ∈ S
      rwa [e.symm_apply_apply]))
    (by
      ext y; change Submodule.Quotient.mk (e (e.symm y)) = Submodule.Quotient.mk y
      rw [e.apply_symm_apply])
    (by
      ext x; change Submodule.Quotient.mk (e.symm (e x)) = Submodule.Quotient.mk x
      rw [e.symm_apply_apply])

/-- Similarity invariance of Fredholm shifts under a `ContinuousLinearEquiv`. -/
theorem isFredholmShift_iff_of_conj {A : X →ₗ.[ℂ] X} {B : Y →ₗ.[ℂ] Y} (e : X ≃L[ℂ] Y)
    (hdom : B.domain = A.domain.map e.toLinearMap)
    (hconj : ∀ x : A.domain, B ⟨e x.1, hdom ▸ ⟨x.1, x.2, rfl⟩⟩ = e (A x)) (z : ℂ) :
    B.IsFredholmShift z ↔ A.IsFredholmShift z := by
  rw [isFredholmShift_iff, isFredholmShift_iff, range_shiftLinearMap_conj e hdom hconj z]
  have hcl : _root_.IsClosed (((LinearMap.range (A.shiftLinearMap z)).map e.toLinearMap) : Set Y) ↔
      _root_.IsClosed (LinearMap.range (A.shiftLinearMap z) : Set X) := by
    have heq : (((LinearMap.range (A.shiftLinearMap z)).map e.toLinearMap) : Set Y) =
        e '' (LinearMap.range (A.shiftLinearMap z) : Set X) := rfl
    rw [heq]; exact e.toHomeomorph.isClosed_image
  have hker : FiniteDimensional ℂ (LinearMap.ker (B.shiftLinearMap z)) ↔
      FiniteDimensional ℂ (LinearMap.ker (A.shiftLinearMap z)) :=
    ⟨fun _ ↦ (kerShiftEquivOfConj e hdom hconj z).symm.finiteDimensional,
      fun _ ↦ (kerShiftEquivOfConj e hdom hconj z).finiteDimensional⟩
  have hcoker : FiniteDimensional ℂ (Y ⧸ (LinearMap.range (A.shiftLinearMap z)).map e.toLinearMap) ↔
      FiniteDimensional ℂ (X ⧸ LinearMap.range (A.shiftLinearMap z)) :=
    ⟨fun _ ↦ (quotientMapEquiv e _).symm.finiteDimensional,
      fun _ ↦ (quotientMapEquiv e _).finiteDimensional⟩
  rw [hcl, hker, hcoker]

/-- Similarity invariance of the Fredholm index under a `ContinuousLinearEquiv`. -/
theorem fredholmIndex_eq_of_conj {A : X →ₗ.[ℂ] X} {B : Y →ₗ.[ℂ] Y} (e : X ≃L[ℂ] Y)
    (hdom : B.domain = A.domain.map e.toLinearMap)
    (hconj : ∀ x : A.domain, B ⟨e x.1, hdom ▸ ⟨x.1, x.2, rfl⟩⟩ = e (A x)) (z : ℂ) :
    B.fredholmIndex z = A.fredholmIndex z := by
  rw [fredholmIndex_def, fredholmIndex_def, range_shiftLinearMap_conj e hdom hconj z,
    (kerShiftEquivOfConj e hdom hconj z).finrank_eq.symm,
    (quotientMapEquiv e (LinearMap.range (A.shiftLinearMap z))).finrank_eq.symm]

/-- Similarity invariance of the essential spectrum under a `ContinuousLinearEquiv`. -/
theorem essentialSpectrum_eq_of_conj {A : X →ₗ.[ℂ] X} {B : Y →ₗ.[ℂ] Y} (e : X ≃L[ℂ] Y)
    (hdom : B.domain = A.domain.map e.toLinearMap)
    (hconj : ∀ x : A.domain, B ⟨e x.1, hdom ▸ ⟨x.1, x.2, rfl⟩⟩ = e (A x)) :
    B.essentialSpectrum = A.essentialSpectrum := by
  ext z; rw [mem_essentialSpectrum_iff, mem_essentialSpectrum_iff,
    isFredholmShift_iff_of_conj e hdom hconj z]

/-- Similarity invariance of the extended spectrum under a `ContinuousLinearEquiv`. -/
theorem extendedSpectrum_eq_of_conj {A : X →ₗ.[ℂ] X} {B : Y →ₗ.[ℂ] Y} (e : X ≃L[ℂ] Y)
    (hdom : B.domain = A.domain.map e.toLinearMap)
    (hconj : ∀ x : A.domain, B ⟨e x.1, hdom ▸ ⟨x.1, x.2, rfl⟩⟩ = e (A x)) :
    B.extendedSpectrum = A.extendedSpectrum := by
  ext w; cases w with
  | infty =>
    rw [infty_mem_extendedSpectrum_iff, infty_mem_extendedSpectrum_iff, not_iff_not]
    constructor
    · rintro ⟨hBtop, T, hT⟩
      refine ⟨by ext x; simp only [Submodule.mem_top, iff_true]
                 have hmem : e x ∈ B.domain := hBtop ▸ Submodule.mem_top
                 obtain ⟨x', hx', heq⟩ := (hdom ▸ hmem : e x ∈ A.domain.map e.toLinearMap)
                 have heq' : e x' = e x := heq
                 exact (e.injective heq') ▸ hx',
        e.symm.toContinuousLinearMap.comp (T.comp e.toContinuousLinearMap), fun x ↦ by
          change A x = e.symm (T (e x.1))
          rw [← hT ⟨e x.1, hdom ▸ ⟨x.1, x.2, rfl⟩⟩, hconj x, e.symm_apply_apply]⟩
    · rintro ⟨hAtop, T, hT⟩
      refine ⟨by rw [hdom, hAtop]; ext y; simp only [Submodule.mem_map, Submodule.mem_top, true_and,
                   Submodule.mem_top, iff_true]; exact ⟨e.symm y, e.apply_symm_apply y⟩,
        e.toContinuousLinearMap.comp (T.comp e.symm.toContinuousLinearMap), fun y ↦ by
          obtain ⟨x, hx, hxy⟩ := (hdom ▸ y.2 : y.1 ∈ A.domain.map e.toLinearMap)
          have hxy' : e x = y.1 := hxy
          have hy_eq : y = ⟨e x, hdom ▸ ⟨x, hx, rfl⟩⟩ := Subtype.ext hxy'.symm
          rw [hy_eq, hconj ⟨x, hx⟩, hT ⟨x, hx⟩]
          change e (T x) = e (T (e.symm (e x)))
          rw [e.symm_apply_apply]⟩
  | coe z =>
    rw [coe_mem_extendedSpectrum_iff, coe_mem_extendedSpectrum_iff, mem_spectrum_iff,
      mem_spectrum_iff, not_iff_not]
    constructor
    · intro hB
      set R : X →L[ℂ] X :=
        e.symm.toContinuousLinearMap.comp ((B.resolvent z).comp e.toContinuousLinearMap)
      have hR_mem : ∀ x : X, R x ∈ A.domain := fun x ↦ by
        have hm := resolvent_mem_domain hB (e x)
        obtain ⟨x', hx', hxx'⟩ := (hdom ▸ hm : B.resolvent z (e x) ∈ A.domain.map e.toLinearMap)
        have hxx'' : e x' = B.resolvent z (e x) := hxx'
        change e.symm (B.resolvent z (e x)) ∈ A.domain
        rw [← hxx'', e.symm_apply_apply]; exact hx'
      refine mem_resolventSet_iff.mpr ⟨R, hR_mem, fun x ↦ ?_, fun x ↦ ?_⟩
      · set v : B.domain := ⟨B.resolvent z (e x), resolvent_mem_domain hB (e x)⟩
        obtain ⟨x', hx', hxx'⟩ := (hdom ▸ v.2 : v.1 ∈ A.domain.map e.toLinearMap)
        have hxx'' : e x' = v.1 := hxx'
        have hv_eq : v = ⟨e x', hdom ▸ ⟨x', hx', rfl⟩⟩ := Subtype.ext hxx''.symm
        have h1 : R x = x' := by change e.symm v.1 = x'; rw [← hxx'', e.symm_apply_apply]
        have h2 := smul_sub_apply_resolvent hB (e x)
        have h3 : z • x' - A ⟨x', hx'⟩ = x := e.injective (by
          rw [_root_.map_sub, _root_.map_smul, ← hconj ⟨x', hx'⟩, ← hv_eq, hxx'']; exact h2)
        have hsub : (⟨R x, hR_mem x⟩ : A.domain) = ⟨x', hx'⟩ := Subtype.ext h1
        rw [hsub, h1]; exact h3
      · change e.symm (B.resolvent z (e (z • (x : X) - A x))) = (x : X)
        rw [_root_.map_sub, _root_.map_smul, ← hconj x,
          resolvent_smul_sub_apply hB ⟨e x.1, hdom ▸ ⟨x.1, x.2, rfl⟩⟩, e.symm_apply_apply]
    · intro hA
      refine mem_resolventSet_iff.mpr
        ⟨e.toContinuousLinearMap.comp ((A.resolvent z).comp e.symm.toContinuousLinearMap),
          fun y ↦ hdom ▸ ⟨A.resolvent z (e.symm y), resolvent_mem_domain hA (e.symm y), rfl⟩,
          fun y ↦ by
            change z • e (A.resolvent z (e.symm y)) - B ⟨e (A.resolvent z (e.symm y)), _⟩ = y
            rw [hconj ⟨A.resolvent z (e.symm y), resolvent_mem_domain hA (e.symm y)⟩,
              ← _root_.map_smul e, ← _root_.map_sub e, smul_sub_apply_resolvent hA (e.symm y),
              e.apply_symm_apply],
          fun y ↦ by
            obtain ⟨x, hx, hxy⟩ := (hdom ▸ y.2 : y.1 ∈ A.domain.map e.toLinearMap)
            have hxy' : e x = y.1 := hxy
            have hy_eq : y = ⟨e x, hdom ▸ ⟨x, hx, rfl⟩⟩ := Subtype.ext hxy'.symm
            rw [hy_eq, hconj ⟨x, hx⟩]
            change e (A.resolvent z (e.symm (z • e x - e (A ⟨x, hx⟩)))) = e x
            rw [← _root_.map_smul e, ← _root_.map_sub e, e.symm_apply_apply,
              resolvent_smul_sub_apply hA ⟨x, hx⟩]⟩

/-- Similarity invariance of the extended essential spectrum under a `ContinuousLinearEquiv`. -/
theorem extendedEssentialSpectrum_eq_of_conj {A : X →ₗ.[ℂ] X} {B : Y →ₗ.[ℂ] Y} (e : X ≃L[ℂ] Y)
    (hdom : B.domain = A.domain.map e.toLinearMap)
    (hconj : ∀ x : A.domain, B ⟨e x.1, hdom ▸ ⟨x.1, x.2, rfl⟩⟩ = e (A x)) :
    B.extendedEssentialSpectrum = A.extendedEssentialSpectrum := by
  ext w; cases w with
  | infty =>
    rw [infty_mem_extendedEssentialSpectrum_iff, infty_mem_extendedEssentialSpectrum_iff, hdom,
      not_iff_not]
    exact ⟨fun _ ↦ (quotientMapEquiv e A.domain).symm.finiteDimensional,
      fun _ ↦ (quotientMapEquiv e A.domain).finiteDimensional⟩
  | coe z =>
    rw [coe_mem_extendedEssentialSpectrum_iff, coe_mem_extendedEssentialSpectrum_iff,
      essentialSpectrum_eq_of_conj e hdom hconj]

end Similarity

/-! #### Normalized-resolvent reduction -/

private noncomputable def resolventDomainLinearEquiv {A : X →ₗ.[ℂ] X} {ζ : ℂ}
    (hζ : ζ ∈ A.resolventSet) : X ≃ₗ[ℂ] A.domain where
  toFun y := ⟨A.resolvent ζ y, resolvent_mem_domain hζ y⟩
  invFun x := ζ • (x : X) - A x
  left_inv y := smul_sub_apply_resolvent hζ y
  right_inv x := Subtype.ext (resolvent_smul_sub_apply hζ x)
  map_add' y₁ y₂ := Subtype.ext (_root_.map_add (A.resolvent ζ) y₁ y₂)
  map_smul' c y := Subtype.ext (_root_.map_smul (A.resolvent ζ) c y)

private lemma shiftLinearMap_comp_resolventDomainLinearEquiv {A : X →ₗ.[ℂ] X} {ζ : ℂ}
    (hζ : ζ ∈ A.resolventSet) (z : ℂ) :
    (A.shiftLinearMap z).comp (resolventDomainLinearEquiv hζ).toLinearMap =
      ((z - ζ) • A.resolvent ζ + ContinuousLinearMap.id ℂ X).toLinearMap := by
  ext y; change z • A.resolvent ζ y - A ⟨A.resolvent ζ y, resolvent_mem_domain hζ y⟩ =
    ((z - ζ) • A.resolvent ζ + ContinuousLinearMap.id ℂ X) y
  rw [apply_resolvent hζ, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
    sub_smul]; abel

/-- Range equality: $\mathrm{ran}(z I - A) = \mathrm{ran}((z - \zeta) R(\zeta, A) + I)$. -/
theorem range_shiftLinearMap_eq_range_normalizedShift {A : X →ₗ.[ℂ] X} {ζ : ℂ}
    (hζ : ζ ∈ A.resolventSet) (z : ℂ) :
    LinearMap.range (A.shiftLinearMap z) =
      LinearMap.range ((z - ζ) • A.resolvent ζ + ContinuousLinearMap.id ℂ X).toLinearMap := by
  rw [← shiftLinearMap_comp_resolventDomainLinearEquiv hζ z,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

private noncomputable def kerNormalizedShiftEquivKerShift {A : X →ₗ.[ℂ] X} {ζ : ℂ}
    (hζ : ζ ∈ A.resolventSet) (z : ℂ) :
    LinearMap.ker ((z - ζ) • A.resolvent ζ + ContinuousLinearMap.id ℂ X).toLinearMap ≃ₗ[ℂ]
      LinearMap.ker (A.shiftLinearMap z) :=
  LinearEquiv.ofLinearMap
    { toFun := fun y ↦ ⟨resolventDomainLinearEquiv hζ y.1,
        (LinearMap.congr_fun (shiftLinearMap_comp_resolventDomainLinearEquiv hζ z) y.1).trans
          (LinearMap.mem_ker.mp y.2)⟩
      map_add' := fun _ _ ↦ Subtype.ext (_root_.map_add (resolventDomainLinearEquiv hζ) _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (_root_.map_smul (resolventDomainLinearEquiv hζ) _ _) }
    { toFun := fun x ↦ ⟨(resolventDomainLinearEquiv hζ).symm x.1, by
        have h := LinearMap.congr_fun (shiftLinearMap_comp_resolventDomainLinearEquiv hζ z)
          ((resolventDomainLinearEquiv hζ).symm x.1)
        rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h
        exact h.symm.trans (LinearMap.mem_ker.mp x.2)⟩
      map_add' := fun _ _ ↦ Subtype.ext (_root_.map_add (resolventDomainLinearEquiv hζ).symm _ _)
      map_smul' := fun _ _ ↦
        Subtype.ext (_root_.map_smul (resolventDomainLinearEquiv hζ).symm _ _) }
    (by ext x; exact congrArg Subtype.val (LinearEquiv.apply_symm_apply _ x.1))
    (by ext y; exact LinearEquiv.symm_apply_apply _ y.1)

/-- Kernel dimension equality $\dim \ker(z I - A) = \dim \ker((z - \zeta) R(\zeta, A) + I)$. -/
theorem finrank_ker_shiftLinearMap_eq {A : X →ₗ.[ℂ] X} {ζ : ℂ} (hζ : ζ ∈ A.resolventSet) (z : ℂ) :
    Module.finrank ℂ (LinearMap.ker (A.shiftLinearMap z)) =
      Module.finrank ℂ
        (LinearMap.ker ((z - ζ) • A.resolvent ζ + ContinuousLinearMap.id ℂ X).toLinearMap) :=
  (kerNormalizedShiftEquivKerShift hζ z).finrank_eq.symm

/-- Cokernel dimension equality $\dim(X / \mathrm{ran}(z I - A)) =
\dim(X / \mathrm{ran}((z - \zeta) R(\zeta, A) + I))$. -/
theorem finrank_quotient_range_shiftLinearMap_eq {A : X →ₗ.[ℂ] X} {ζ : ℂ}
    (hζ : ζ ∈ A.resolventSet) (z : ℂ) :
    Module.finrank ℂ (X ⧸ LinearMap.range (A.shiftLinearMap z)) =
      Module.finrank ℂ
        (X ⧸ LinearMap.range ((z - ζ) • A.resolvent ζ + ContinuousLinearMap.id ℂ X).toLinearMap) :=
  by rw [range_shiftLinearMap_eq_range_normalizedShift hζ z]

/-- Injectivity equivalence between $z I - A$ and $(z - \zeta) R(\zeta, A) + I$. -/
theorem injective_shiftLinearMap_iff_normalizedShift {A : X →ₗ.[ℂ] X} {ζ : ℂ}
    (hζ : ζ ∈ A.resolventSet) (z : ℂ) :
    Function.Injective (A.shiftLinearMap z) ↔
      Function.Injective ((z - ζ) • A.resolvent ζ + ContinuousLinearMap.id ℂ X) := by
  have hcomp : ⇑((z - ζ) • A.resolvent ζ + ContinuousLinearMap.id ℂ X) =
      (A.shiftLinearMap z) ∘ (resolventDomainLinearEquiv hζ) := by
    ext y; exact (LinearMap.congr_fun (shiftLinearMap_comp_resolventDomainLinearEquiv hζ z) y).symm
  rw [hcomp]
  exact ⟨fun h ↦ h.comp (resolventDomainLinearEquiv hζ).injective,
    (Function.Injective.of_comp_iff' _ (resolventDomainLinearEquiv hζ).bijective).mp⟩

/-- Surjectivity equivalence between $z I - A$ and $(z - \zeta) R(\zeta, A) + I$. -/
theorem surjective_shiftLinearMap_iff_normalizedShift {A : X →ₗ.[ℂ] X} {ζ : ℂ}
    (hζ : ζ ∈ A.resolventSet) (z : ℂ) :
    Function.Surjective (A.shiftLinearMap z) ↔
      Function.Surjective ((z - ζ) • A.resolvent ζ + ContinuousLinearMap.id ℂ X) := by
  rw [← LinearMap.range_eq_top, range_shiftLinearMap_eq_range_normalizedShift hζ z,
    LinearMap.range_eq_top]; rfl

/-- Exact Fredholm index match between $z I - A$ and $(z - \zeta) R(\zeta, A) + I$. -/
theorem fredholmIndex_eq_index_normalizedShift {A : X →ₗ.[ℂ] X} {ζ : ℂ}
    (hζ : ζ ∈ A.resolventSet) (z : ℂ) :
    A.fredholmIndex z = ((z - ζ) • A.resolvent ζ + ContinuousLinearMap.id ℂ X).index := by
  rw [fredholmIndex_def, ContinuousLinearMap.index_eq_finrank_sub,
    finrank_ker_shiftLinearMap_eq hζ z, range_shiftLinearMap_eq_range_normalizedShift hζ z]

/-- Exact Fredholm equivalence on a Banach space: $z I - A$ is Fredholm iff
$(z - \zeta) R(\zeta, A) + I$ is a bounded Fredholm operator. -/
theorem isFredholmShift_iff_isFredholm_normalizedShift [CompleteSpace X] {A : X →ₗ.[ℂ] X} {ζ : ℂ}
    (hζ : ζ ∈ A.resolventSet) (z : ℂ) :
    A.IsFredholmShift z ↔ ((z - ζ) • A.resolvent ζ + ContinuousLinearMap.id ℂ X).IsFredholm := by
  rw [isFredholmShift_iff, TauCeti.isFredholm_iff_finite_ker_coker,
    range_shiftLinearMap_eq_range_normalizedShift hζ z]
  exact ⟨fun ⟨_, _, hcoker⟩ ↦ ⟨(kerNormalizedShiftEquivKerShift hζ z).symm.finiteDimensional,
      hcoker⟩,
    fun ⟨_, hcoker⟩ ↦ ⟨ContinuousLinearMap.isClosed_range_of_finite_coker _,
      (kerNormalizedShiftEquivKerShift hζ z).finiteDimensional, hcoker⟩⟩

/-- Spectral mapping for the essential spectrum of a resolvent at nonzero points:
$\mu \in \sigma_{\mathrm{ess}}(R(\zeta, A)) \iff \zeta - \mu^{-1} \in \sigma_{\mathrm{ess}}(A)$.
-/
theorem mem_essentialSpectrum_resolvent_iff [CompleteSpace X] {A : X →ₗ.[ℂ] X} {ζ : ℂ}
    (hζ : ζ ∈ A.resolventSet) {μ : ℂ} (hμ : μ ≠ 0) :
    μ ∈ ContinuousLinearMap.essentialSpectrum ℂ (A.resolvent ζ) ↔
      ζ - μ⁻¹ ∈ A.essentialSpectrum := by
  rw [ContinuousLinearMap.mem_essentialSpectrum_iff, mem_essentialSpectrum_iff,
    isFredholmShift_iff_isFredholm_normalizedShift hζ, not_iff_not,
    show A.resolvent ζ - μ • (1 : X →L[ℂ] X) =
      (-μ) • (((ζ - μ⁻¹) - ζ) • A.resolvent ζ + ContinuousLinearMap.id ℂ X) by
        rw [sub_sub_cancel_left, smul_add, smul_smul, neg_mul, mul_neg, neg_neg,
          mul_inv_cancel₀ hμ, one_smul, neg_smul, ContinuousLinearMap.one_def, sub_eq_add_neg]]
  exact ⟨fun h ↦ by
      have h' := h.smul (inv_ne_zero (neg_ne_zero.mpr hμ))
      rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hμ), one_smul] at h',
    fun h ↦ h.smul (neg_ne_zero.mpr hμ)⟩

private lemma range_resolvent_eq_domain {A : X →ₗ.[ℂ] X} {ζ : ℂ} (hζ : ζ ∈ A.resolventSet) :
    LinearMap.range (A.resolvent ζ).toLinearMap = A.domain := by
  ext x; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ resolvent_mem_domain hζ y,
    fun hx ↦ ⟨ζ • x - A ⟨x, hx⟩, resolvent_smul_sub_apply hζ ⟨x, hx⟩⟩⟩

private lemma injective_resolvent {A : X →ₗ.[ℂ] X} {ζ : ℂ} (hζ : ζ ∈ A.resolventSet) :
    Function.Injective (A.resolvent ζ) := fun x y hxy ↦ by
  rw [← smul_sub_apply_resolvent hζ x, ← smul_sub_apply_resolvent hζ y]
  exact congrArg₂ (· - ·) (congrArg (ζ • ·) hxy)
    (congrArg A (Subtype.ext hxy : (⟨A.resolvent ζ x, resolvent_mem_domain hζ x⟩ : A.domain) = _))

/-- Closed Graph Theorem characterization of $\infty \in \tilde{\sigma}(A)$ for a closed operator
on a Banach space. -/
theorem infty_mem_extendedSpectrum_iff_domain_ne_top [CompleteSpace X] {A : X →ₗ.[ℂ] X}
    (hAc : A.IsClosed) : ∞ ∈ A.extendedSpectrum ↔ A.domain ≠ ⊤ := by
  rw [infty_mem_extendedSpectrum_iff]
  refine ⟨fun h hdom ↦ h ⟨hdom, ?_⟩, fun h h' ↦ h h'.1⟩
  let g : X →ₗ[ℂ] X :=
    { toFun := fun x ↦ A ⟨x, hdom ▸ Submodule.mem_top⟩
      map_add' := fun x y ↦ A.map_add ⟨x, _⟩ ⟨y, _⟩
      map_smul' := fun c x ↦ by simpa using A.map_smul c ⟨x, hdom ▸ Submodule.mem_top⟩ }
  have hgraph : _root_.IsClosed (g.graph : Set (X × X)) := by
    suffices (g.graph : Set (X × X)) = (A.graph : Set (X × X)) from this ▸ hAc
    ext p; simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, LinearPMap.mem_graph_iff]
    exact ⟨fun hp ↦ ⟨⟨p.1, hdom ▸ Submodule.mem_top⟩, rfl, hp.symm⟩,
      fun ⟨x, hx1, hx2⟩ ↦ by change p.2 = A ⟨p.1, _⟩; rw [← hx2]; congr 1; exact Subtype.ext hx1⟩
  exact ⟨ContinuousLinearMap.ofIsClosedGraph hgraph, fun _ ↦ rfl⟩

/-- $0 \in \sigma(R(\zeta, A)) \iff \infty \in \tilde{\sigma}(A)$ for any $\zeta \in \rho(A)$ on
a Banach space. -/
theorem zero_mem_spectrum_resolvent_iff [CompleteSpace X] {A : X →ₗ.[ℂ] X} {ζ : ℂ}
    (hζ : ζ ∈ A.resolventSet) :
    (0 : ℂ) ∈ _root_.spectrum ℂ (A.resolvent ζ) ↔ ∞ ∈ A.extendedSpectrum := by
  rw [infty_mem_extendedSpectrum_iff_domain_ne_top (isClosed_of_mem_resolventSet hζ),
    spectrum.mem_iff, _root_.map_zero, zero_sub, IsUnit.neg_iff,
    ContinuousLinearMap.isUnit_iff_bijective, not_iff_not]
  exact ⟨fun hbij ↦ by rw [← range_resolvent_eq_domain hζ, LinearMap.range_eq_top]; exact hbij.2,
    fun hdom ↦ ⟨injective_resolvent hζ, fun y ↦
      LinearMap.mem_range.mp (by rw [range_resolvent_eq_domain hζ, hdom]; trivial)⟩⟩

/-- $0 \in \sigma_{\mathrm{ess}}(R(\zeta, A)) \iff \infty \in \tilde{\sigma}_{\mathrm{ess}}(A)$
for any $\zeta \in \rho(A)$ on a Banach space. -/
theorem zero_mem_essentialSpectrum_resolvent_iff [CompleteSpace X] {A : X →ₗ.[ℂ] X} {ζ : ℂ}
    (hζ : ζ ∈ A.resolventSet) :
    (0 : ℂ) ∈ ContinuousLinearMap.essentialSpectrum ℂ (A.resolvent ζ) ↔
      ∞ ∈ A.extendedEssentialSpectrum := by
  rw [ContinuousLinearMap.zero_mem_essentialSpectrum_iff, infty_mem_extendedEssentialSpectrum_iff,
    TauCeti.isFredholm_iff_finite_ker_coker, range_resolvent_eq_domain hζ, not_iff_not,
    LinearMap.ker_eq_bot.mpr (injective_resolvent hζ)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨inferInstance, h⟩⟩

/-- For a densely defined operator on a Banach space with nonempty resolvent set,
$\infty \in \tilde{\sigma}_{\mathrm{ess}}(A) \iff \infty \in \tilde{\sigma}(A)$. -/
theorem infty_mem_extendedEssentialSpectrum_iff_extendedSpectrum [CompleteSpace X] {A : X →ₗ.[ℂ] X}
    (hAd : Dense (A.domain : Set X)) {ζ : ℂ} (hζ : ζ ∈ A.resolventSet) :
    ∞ ∈ A.extendedEssentialSpectrum ↔ ∞ ∈ A.extendedSpectrum := by
  rw [infty_mem_extendedEssentialSpectrum_iff,
    infty_mem_extendedSpectrum_iff_domain_ne_top (isClosed_of_mem_resolventSet hζ), not_iff_not]
  refine ⟨fun hfin ↦ ?_, fun hdom ↦ hdom ▸ inferInstance⟩
  have hcl : _root_.IsClosed (A.domain : Set X) := by
    rw [← range_resolvent_eq_domain hζ]
    have : FiniteDimensional ℂ (X ⧸ LinearMap.range (A.resolvent ζ).toLinearMap) := by
      rwa [range_resolvent_eq_domain hζ]
    exact ContinuousLinearMap.isClosed_range_of_finite_coker (A.resolvent ζ)
  exact SetLike.coe_injective (by rw [Submodule.top_coe, ← hcl.closure_eq, hAd.closure_eq])

end UnboundedSpectra

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive witness: `∞ ∉ extendedSpectrum diagOneTwoPMap` since `diagOneTwoPMap` is bounded on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem infty_notMem_extendedSpectrum_diagOneTwoPMap : ∞ ∉ diagOneTwoPMap.extendedSpectrum :=
  (infty_mem_extendedSpectrum_iff_domain_ne_top isSectorialOfAngle_diagOneTwoPMap.isClosed).not.mpr
    (not_not.mpr <| SetLike.coe_injective <| by
      rw [Submodule.top_coe, ← diagOneTwoPMap.domain.isClosed_of_finiteDimensional.closure_eq,
        isSectorialOfAngle_diagOneTwoPMap.dense_domain.closure_eq])

/-- Positive witness: on any nontrivial complex Banach space $X$, the identity operator has
Fredholm shift at every $z \neq 1$ with index $0$ and eigenvalue $1 \in \sigma_{\mathrm{p}}(I)$. -/
theorem isFredholmShift_idPMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [Nontrivial X] {z : ℂ} (hz : z ≠ 1) :
    ((ContinuousLinearMap.id ℂ X).toLinearMap.toPMap ⊤).IsFredholmShift z ∧
      ((ContinuousLinearMap.id ℂ X).toLinearMap.toPMap ⊤).fredholmIndex z = 0 ∧
      (1 : ℂ) ∈ ((ContinuousLinearMap.id ℂ X).toLinearMap.toPMap ⊤).pointSpectrum := by
  have hunit : IsUnit ((ContinuousLinearMap.id ℂ X) - z • (1 : X →L[ℂ] X)) := by
    have hnz : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
    refine ⟨⟨(1 - z) • (1 : X →L[ℂ] X), (1 - z)⁻¹ • (1 : X →L[ℂ] X),
      by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hnz, one_smul],
      by rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hnz, one_smul]⟩,
      by change (1 - z) • (1 : X →L[ℂ] X) = ContinuousLinearMap.id ℂ X - z • 1
         rw [sub_smul, one_smul, ContinuousLinearMap.one_def]⟩
  refine ⟨(isFredholmShift_toPMap_iff _ z).mpr
      (ContinuousLinearMap.IsInvertible.of_inverse (hunit.unit.val_inv) (hunit.unit.inv_val)
        |>.isFredholm),
    by rw [fredholmIndex_toPMap_eq]
       exact ContinuousLinearMap.index_eq_zero_of_bijective _
         (ContinuousLinearMap.isUnit_iff_bijective.mp hunit), ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact ⟨⟨x, Submodule.mem_top⟩, hx, by simp⟩

/-- Negative witness: on an infinite-dimensional complex normed space $X$, the zero operator on $X$
is not a Fredholm shift at $0$ (its kernel is all of $X$, which is infinite-dimensional). -/
theorem not_isFredholmShift_zero_of_zeroPMap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (hinf : ¬ FiniteDimensional ℂ X) :
    ¬ ((0 : X →ₗ[ℂ] X).toPMap ⊤).IsFredholmShift 0 := by
  intro hfred
  let e : X ≃ₗ[ℂ] LinearMap.ker (((0 : X →ₗ[ℂ] X).toPMap ⊤).shiftLinearMap 0) :=
    LinearEquiv.ofLinearMap
      { toFun := fun x ↦ ⟨⟨x, Submodule.mem_top⟩, by
          simp only [LinearMap.mem_ker, shiftLinearMap_apply, zero_smul, zero_sub, neg_eq_zero]
          rfl⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      { toFun := fun x ↦ (x.1 : X), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (by ext; rfl) (by ext; rfl)
  have _ : FiniteDimensional ℂ (LinearMap.ker (((0 : X →ₗ[ℂ] X).toPMap ⊤).shiftLinearMap 0)) :=
    hfred.2.1
  exact hinf (Module.Finite.equiv e.symm)

end LinearPMap
