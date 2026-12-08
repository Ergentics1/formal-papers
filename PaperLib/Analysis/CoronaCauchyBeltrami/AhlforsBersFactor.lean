module

public import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersStoilow
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.EntireInjection
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Normalized Beltrami Maps, Inversion at Zero, and Cutoff Factorization

This module develops the global normalization, antipodal inversion, and two-step cutoff
factorization (`w^μ = normalize(F_in) ∘ H_out`) for smooth compactly supported Beltrami
coefficients, yielding two main results independent of the support radius `R`:

1. **Two-step cutoff factorization** (`exists_cutoff_factorization`):
   every `(0, 1)`-normalized smooth compactly supported `k`-Beltrami homeomorphism `w^μ` factors as
   `w^μ = normalize(F_in) ∘ H_out`, where `H_out = invert(F_out - F_out 0)` has outer coefficient
   `μ̃` supported in `closedBall 0 2` and `F_in` has a continuous Beltrami coefficient `lam`
   supported in a fixed ball `closedBall 0 R_in(k, p)` with `‖lam η‖ ≤ ‖μ (H_out.symm η)‖`.
2. **Uniform bounds and equicontinuity** (`exists_uniform_bounds_equicontinuous_smoothBeltrami`):
   for every `0 ≤ k < 1` and `S ≥ 0`, all `(0, 1)`-normalized smooth compactly supported
   `k`-Beltrami homeomorphisms `w^μ` and their inverses `(w^μ)⁻¹` are uniformly bounded and
   uniformly equicontinuous on `closedBall 0 S`, with constants depending only on `(k, S)`.

The companion small-dilatation linear stability estimate
(`exists_linear_bound_smoothBeltrami_small`) is proved from `exists_cutoff_factorization` in
`PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersSmall`.
-/

@[expose] public section

namespace Complex.AhlforsBers

open Set Metric Filter MeasureTheory Topology Function
open scoped NNReal ENNReal ComplexConjugate ContDiff

/-! ### Section 1: `C¹` Beltrami rigidity, inverse diffeomorphism, and quasiconformal promotion -/

/-- An injective entire function fixing `0` and `1` is the identity. -/
theorem entire_injective_eq_id_of_zero_one {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hinj : Function.Injective h) (h0 : h 0 = 0) (h1 : h 1 = 1) :
    ∀ z, h z = z := by
  obtain ⟨a, b, _, hab⟩ := hh.exists_eq_mul_add_of_injective hinj
  have hb : b = 0 := by simpa [h0] using (hab 0).symm
  have ha : a = 1 := by simpa [h1, hb] using (hab 1).symm
  intro z
  simp [hab z, ha, hb]

/-- If `HasFDerivAt f (wirtingerCLM a 0) z`, then `HasDerivAt f a z`. -/
theorem hasDerivAt_of_hasFDerivAt_wirtingerCLM_zero {f : ℂ → ℂ} {a z : ℂ}
    (h : HasFDerivAt f (wirtingerCLM a 0) z) : HasDerivAt f a z := by
  rw [hasDerivAt_iff_isLittleO]
  have h' := h.isLittleO
  simpa [wirtingerCLM_apply, smul_eq_mul, mul_comm] using h'

/-- If `HasDerivAt f a z`, then `HasFDerivAt f (wirtingerCLM a 0) z`. -/
theorem hasFDerivAt_wirtingerCLM_zero_of_hasDerivAt {f : ℂ → ℂ} {a z : ℂ}
    (h : HasDerivAt f a z) : HasFDerivAt f (wirtingerCLM a 0) z := by
  rw [hasFDerivAt_iff_isLittleO]
  have h' := h.isLittleO
  simpa [wirtingerCLM_apply, smul_eq_mul, mul_comm] using h'

/-- If a homeomorphism `e : ℂ ≃ₜ ℂ` is `C¹` with invertible Beltrami Fréchet derivative
`wirtingerCLM (a z) (μ z * a z)` (`a z ≠ 0`, `‖μ z‖ < 1`), then `e.symm` is `C¹` with
inverse derivative `(wirtingerCLE ...).symm`. -/
theorem c1_homeomorph_symm_of_wirtingerCLM {e : ℂ ≃ₜ ℂ} {a μ : ℂ → ℂ}
    (he_cd : ContDiff ℝ 1 e) (ha : ∀ z, a z ≠ 0) (hμ : ∀ z, ‖μ z‖ < 1)
    (he_deriv : ∀ z, HasFDerivAt e (wirtingerCLM (a z) (μ z * a z)) z) :
    ContDiff ℝ 1 e.symm ∧
      ∀ w, HasFDerivAt e.symm
        ((wirtingerCLE (a (e.symm w)) (μ (e.symm w)) (ha (e.symm w)) (hμ (e.symm w))).symm :
          ℂ →L[ℝ] ℂ) w := by
  let L : ℂ → (ℂ ≃L[ℝ] ℂ) := fun z ↦ wirtingerCLE (a z) (μ z) (ha z) (hμ z)
  have hL : ∀ z, HasFDerivAt e (L z : ℂ →L[ℝ] ℂ) z := fun z ↦ by
    simpa [L, wirtingerCLE_toContinuousLinearMap] using he_deriv z
  refine ⟨?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro w
    set z := e.symm w
    have hstrict := he_cd.contDiffAt.hasStrictFDerivAt (hL z) one_ne_zero
    have hev : ∀ᶠ y in 𝓝 (e z), e.symm y = hstrict.localInverse e (L z) z y :=
      hstrict.localInverse_unique (Eventually.of_forall fun x ↦ e.symm_apply_apply x)
    have hcd_loc : ContDiffAt ℝ 1 (hstrict.localInverse e (L z) z) (e z) :=
      he_cd.contDiffAt.to_localInverse (hL z) one_ne_zero
    have hez : e z = w := e.apply_symm_apply w
    rw [← hez]
    exact hcd_loc.congr_of_eventuallyEq hev
  · intro w
    set z := e.symm w
    have hstrict := he_cd.contDiffAt.hasStrictFDerivAt (hL z) one_ne_zero
    have hd := (hstrict.to_local_left_inverse
      (Eventually.of_forall fun x ↦ e.symm_apply_apply x)).hasFDerivAt
    have hez : e z = w := e.apply_symm_apply w
    rwa [hez] at hd

/-- Two `C¹` global Beltrami diffeomorphisms with the same Beltrami coefficient `μ` differ by
post-composition with an entire function. -/
theorem c1_beltrami_comp_symm_differentiable {w₁ w₂ : ℂ ≃ₜ ℂ} {a₁ a₂ μ : ℂ → ℂ}
    (hw₂_cd : ContDiff ℝ 1 w₂) (ha₂ : ∀ z, a₂ z ≠ 0) (hμ : ∀ z, ‖μ z‖ < 1)
    (hw₁ : ∀ z, HasFDerivAt w₁ (wirtingerCLM (a₁ z) (μ z * a₁ z)) z)
    (hw₂ : ∀ z, HasFDerivAt w₂ (wirtingerCLM (a₂ z) (μ z * a₂ z)) z) :
    Differentiable ℂ (w₁ ∘ w₂.symm) := by
  have hsymm := (c1_homeomorph_symm_of_wirtingerCLM hw₂_cd ha₂ hμ hw₂).2
  intro w
  set z := w₂.symm w
  have hd_inv : HasFDerivAt w₂.symm
      (wirtingerCLM
        (conj (a₂ z) / (((1 - ‖μ z‖ ^ 2) * ‖a₂ z‖ ^ 2 : ℝ) : ℂ))
        (-(μ z * a₂ z) / (((1 - ‖μ z‖ ^ 2) * ‖a₂ z‖ ^ 2 : ℝ) : ℂ))) w := by
    simpa [z, wirtingerCLE_symm_toContinuousLinearMap] using hsymm w
  have hcomp := (hw₁ z).comp w hd_inv
  rw [wirtingerCLM_comp] at hcomp
  have hJ_pos : 0 < (1 - ‖μ z‖ ^ 2) * ‖a₂ z‖ ^ 2 := by
    have h1 : 0 < 1 - ‖μ z‖ ^ 2 := by nlinarith [hμ z, norm_nonneg (μ z)]
    have h2 : 0 < ‖a₂ z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (ha₂ z))
    positivity
  have hJ_ne : (((1 - ‖μ z‖ ^ 2) * ‖a₂ z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hJ_pos.ne'
  have hbar_zero : a₁ z * (-(μ z * a₂ z) / (((1 - ‖μ z‖ ^ 2) * ‖a₂ z‖ ^ 2 : ℝ) : ℂ)) +
      μ z * a₁ z * conj (conj (a₂ z) / (((1 - ‖μ z‖ ^ 2) * ‖a₂ z‖ ^ 2 : ℝ) : ℂ)) = 0 := by
    rw [map_div₀, Complex.conj_conj, Complex.conj_ofReal]
    field_simp [hJ_ne]
    ring
  rw [hbar_zero] at hcomp
  exact (hasDerivAt_of_hasFDerivAt_wirtingerCLM_zero hcomp).differentiableAt

/-- Uniqueness of `(0, 1)`-normalized `C¹` Beltrami diffeomorphisms with the same `μ`. -/
theorem c1_beltrami_eq_of_zero_one {w₁ w₂ : ℂ ≃ₜ ℂ} {a₁ a₂ μ : ℂ → ℂ}
    (hw₂_cd : ContDiff ℝ 1 w₂) (ha₂ : ∀ z, a₂ z ≠ 0) (hμ : ∀ z, ‖μ z‖ < 1)
    (hw₁ : ∀ z, HasFDerivAt w₁ (wirtingerCLM (a₁ z) (μ z * a₁ z)) z)
    (hw₂ : ∀ z, HasFDerivAt w₂ (wirtingerCLM (a₂ z) (μ z * a₂ z)) z)
    (h10 : w₁ 0 = 0) (h11 : w₁ 1 = 1) (h20 : w₂ 0 = 0) (h21 : w₂ 1 = 1) :
    w₁ = w₂ := by
  have hd : Differentiable ℂ (w₁ ∘ w₂.symm) :=
    c1_beltrami_comp_symm_differentiable hw₂_cd ha₂ hμ hw₁ hw₂
  have h0 : (w₁ ∘ w₂.symm) 0 = 0 := by
    have hs0 : w₂.symm 0 = 0 := w₂.injective (by rw [w₂.apply_symm_apply, h20])
    simp [hs0, h10]
  have h1 : (w₁ ∘ w₂.symm) 1 = 1 := by
    have hs1 : w₂.symm 1 = 1 := w₂.injective (by rw [w₂.apply_symm_apply, h21])
    simp [hs1, h11]
  have hid := entire_injective_eq_id_of_zero_one hd (w₁.injective.comp w₂.symm.injective) h0 h1
  ext z
  have := hid (w₂ z)
  simpa using this

/-- Every `C¹` global homeomorphism `w : ℂ ≃ₜ ℂ` fixing `0` and `1` with Beltrami derivative
`wirtingerCLM (a z) (μ z * a z)` (`a z ≠ 0`, `‖μ z‖ ≤ k` a.e.) induces a normalized spherical
`k`-Beltrami solution `onePointHomeomorph w`. -/
theorem isNormalizedSphericalBeltramiSolution_of_c1 {k : ℝ} (hk : IsBeltramiCoeff k)
    {μ a : ℂ → ℂ} {w : ℂ ≃ₜ ℂ} (hw_cd : ContDiff ℝ 1 w) (ha : ∀ z, a z ≠ 0)
    (hw_deriv : ∀ z, HasFDerivAt w (wirtingerCLM (a z) (μ z * a z)) z)
    (hμ_le : ∀ᵐ z ∂volume, ‖μ z‖ ≤ k) (h0 : w 0 = 0) (h1 : w 1 = 1) :
    IsNormalizedSphericalBeltramiSolution k μ (onePointHomeomorph w) := by
  change IsNormalizedPlanarBeltramiSolution k μ w
  rw [isNormalizedPlanarBeltramiSolution_iff_map_zero_one, isPlanarBeltramiSolution_iff_univ]
  refine ⟨⟨hk, ?_, ?_⟩, h0, h1⟩
  · rw [isQuasiconformalHomeomorphOn_iff]
    refine ⟨one_le_maximalDilatation hk, ?_, isACLOn_of_contDiffOn hw_cd.contDiffOn, ?_, ?_, ?_, ?_⟩
    · refine ⟨{ toFun := fun z ↦ ⟨w z.1, trivial⟩
                invFun := fun z ↦ ⟨w.symm z.1, trivial⟩
                left_inv := fun z ↦ Subtype.ext (w.symm_apply_apply z.1)
                right_inv := fun z ↦ Subtype.ext (w.apply_symm_apply z.1)
                continuous_toFun := (w.continuous.comp continuous_subtype_val).subtype_mk _
                continuous_invFun := (w.symm.continuous.comp continuous_subtype_val).subtype_mk _ },
        fun _ ↦ rfl⟩
    · exact ((hw_cd.continuous_fderiv one_ne_zero).norm.pow
        2).locallyIntegrable.locallyIntegrableOn _
    · exact Eventually.of_forall fun z ↦ (hw_deriv z).differentiableAt
    · simp only [Measure.restrict_univ]
      filter_upwards [hμ_le] with z hz
      rw [complexJacobian_apply, planarWirtingerDeriv_of_hasFDerivAt_wirtingerCLM (hw_deriv z),
        planarWirtingerDerivBar_of_hasFDerivAt_wirtingerCLM (hw_deriv z), norm_mul, mul_pow]
      have h1 : 0 < 1 - ‖μ z‖ ^ 2 := by
        have hlt : ‖μ z‖ < 1 := hz.trans_lt hk.lt_one
        nlinarith [norm_nonneg (μ z)]
      have h2 : 0 < ‖a z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (ha z))
      nlinarith
    · simp only [Measure.restrict_univ]
      filter_upwards [hμ_le] with z hz
      rw [beltramiEccentricity_maximalDilatation hk.lt_one,
        planarWirtingerDeriv_of_hasFDerivAt_wirtingerCLM (hw_deriv z),
        planarWirtingerDerivBar_of_hasFDerivAt_wirtingerCLM (hw_deriv z), norm_mul]
      exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  · exact Eventually.of_forall fun z ↦ by
      rw [planarWirtingerDeriv_of_hasFDerivAt_wirtingerCLM (hw_deriv z),
        planarWirtingerDerivBar_of_hasFDerivAt_wirtingerCLM (hw_deriv z)]

/-! ### Section 2: `(0, 1)`-normalization of homeomorphisms and Beltrami maps -/

/-- Affine `(0, 1)`-normalization `z ↦ (e z - e 0) / (e 1 - e 0)` of a homeomorphism
`e : ℂ ≃ₜ ℂ`. -/
noncomputable def normalizeHomeomorphZeroOne (e : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ where
  toFun z := (e z - e 0) / (e 1 - e 0)
  invFun w := e.symm (e 0 + (e 1 - e 0) * w)
  left_inv z := by
    dsimp only
    have hne : e 1 - e 0 ≠ 0 := sub_ne_zero.2 fun h ↦ one_ne_zero (e.injective h)
    have : e 0 + (e 1 - e 0) * ((e z - e 0) / (e 1 - e 0)) = e z := by
      field_simp [hne]; ring
    rw [this, e.symm_apply_apply]
  right_inv w := by
    dsimp only
    have hne : e 1 - e 0 ≠ 0 := sub_ne_zero.2 fun h ↦ one_ne_zero (e.injective h)
    rw [e.apply_symm_apply]
    field_simp [hne]; ring
  continuous_toFun := (e.continuous.sub continuous_const).div_const _
  continuous_invFun :=
    e.symm.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))

/-- Evaluation formula for `normalizeHomeomorphZeroOne`. -/
@[simp]
theorem normalizeHomeomorphZeroOne_apply (e : ℂ ≃ₜ ℂ) (z : ℂ) :
    normalizeHomeomorphZeroOne e z = (e z - e 0) / (e 1 - e 0) := rfl

/-- `normalizeHomeomorphZeroOne e` fixes `0`. -/
theorem normalizeHomeomorphZeroOne_zero (e : ℂ ≃ₜ ℂ) :
    normalizeHomeomorphZeroOne e 0 = 0 := by simp

/-- `normalizeHomeomorphZeroOne e` fixes `1`. -/
theorem normalizeHomeomorphZeroOne_one (e : ℂ ≃ₜ ℂ) :
    normalizeHomeomorphZeroOne e 1 = 1 := by
  have hne : e 1 - e 0 ≠ 0 := sub_ne_zero.2 fun h ↦ one_ne_zero (e.injective h)
  simp [div_self hne]

/-- Inverse evaluation formula for `normalizeHomeomorphZeroOne`. -/
@[simp]
theorem normalizeHomeomorphZeroOne_symm_apply (e : ℂ ≃ₜ ℂ) (w : ℂ) :
    (normalizeHomeomorphZeroOne e).symm w = e.symm (e 0 + (e 1 - e 0) * w) := rfl

/-- The `(0, 1)`-normalized Beltrami homeomorphism `w^μ` associated to a compactly supported
`k`-Beltrami coefficient `μ`. -/
noncomputable def normalizedBeltramiHomeomorph {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p)
    [Fact (1 ≤ (p : ℝ≥0∞))] {k : ℝ} {μ : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hμ : IsGlobalBeltramiCoeff k μ) (hsupp : support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) : ℂ ≃ₜ ℂ :=
  normalizeHomeomorphZeroOne (principalBeltramiHomeomorph hp2 hR hμ hsupp hcontr)

/-- Evaluation formula for `normalizedBeltramiHomeomorph`. -/
@[simp]
theorem normalizedBeltramiHomeomorph_apply {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p)
    [Fact (1 ≤ (p : ℝ≥0∞))] {k : ℝ} {μ : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hμ : IsGlobalBeltramiCoeff k μ) (hsupp : support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) (z : ℂ) :
    normalizedBeltramiHomeomorph hp2 hR hμ hsupp hcontr z =
      (principalBeltramiHomeomorph hp2 hR hμ hsupp hcontr z -
        principalBeltramiHomeomorph hp2 hR hμ hsupp hcontr 0) /
      (principalBeltramiHomeomorph hp2 hR hμ hsupp hcontr 1 -
        principalBeltramiHomeomorph hp2 hR hμ hsupp hcontr 0) := rfl

/-- For smooth compactly supported `μ`, `normalizedBeltramiHomeomorph` is a global `C¹`
diffeomorphism with nonvanishing continuous `∂`-derivative satisfying the Beltrami equation
everywhere, and induces a normalized spherical `k`-Beltrami solution. -/
theorem smooth_normalizedBeltramiHomeomorph_c1 {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p)
    [Fact (1 ≤ (p : ℝ≥0∞))] {k : ℝ} {μ : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hμ : IsGlobalBeltramiCoeff k μ) (hμ_sm : ContDiff ℝ ∞ μ)
    (hsupp : support μ ⊆ closedBall 0 R)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    let w := normalizedBeltramiHomeomorph hp2 hR hμ hsupp hcontr
    ∃ a : ℂ → ℂ, Continuous a ∧ (∀ z, a z ≠ 0) ∧ ContDiff ℝ 1 w ∧ ContDiff ℝ 1 w.symm ∧
      (∀ z, HasFDerivAt w (wirtingerCLM (a z) (μ z * a z)) z) ∧
      IsNormalizedSphericalBeltramiSolution k μ (onePointHomeomorph w) := by
  dsimp only
  let F := principalBeltramiHomeomorph hp2 hR hμ hsupp hcontr
  let w := normalizedBeltramiHomeomorph hp2 hR hμ hsupp hcontr
  obtain ⟨e, s, he_eq, hs_cont, _, he_cd, he_symm_cd, he_deriv, _⟩ :=
    smooth_principalBeltramiMap_exists_homeomorph hp2 hR hμ hμ_sm hsupp hcontr
  have hFe : F = e := by
    ext z
    exact (he_eq z).symm
  have hF_cd : ContDiff ℝ 1 F := hFe ▸ he_cd
  have hF_symm_cd : ContDiff ℝ 1 F.symm := hFe ▸ he_symm_cd
  have hF_deriv : ∀ z, HasFDerivAt F (wirtingerCLM (Complex.exp (s z))
      (μ z * Complex.exp (s z))) z := fun z ↦ hFe ▸ he_deriv z
  let c : ℂ := F 1 - F 0
  have hc_ne : c ≠ 0 := sub_ne_zero.2 fun h ↦ one_ne_zero (F.injective h)
  let a : ℂ → ℂ := fun z ↦ Complex.exp (s z) / c
  have ha_cont : Continuous a := (Complex.continuous_exp.comp hs_cont).div_const c
  have ha_ne : ∀ z, a z ≠ 0 := fun z ↦ div_ne_zero (Complex.exp_ne_zero _) hc_ne
  have hw_cd : ContDiff ℝ 1 w := by
    have heq : (w : ℂ → ℂ) = fun z ↦ (c⁻¹ : ℂ) * (F z - F 0) := by
      ext z; simp [w, F, c, div_eq_inv_mul]
    rw [heq]
    exact contDiff_const.mul (hF_cd.sub contDiff_const)
  have hw_symm_cd : ContDiff ℝ 1 w.symm := by
    have heq : (w.symm : ℂ → ℂ) = fun u ↦ F.symm (F 0 + c * u) := by
      ext u; rfl
    rw [heq]
    exact hF_symm_cd.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
  have hw_deriv : ∀ z, HasFDerivAt w (wirtingerCLM (a z) (μ z * a z)) z := by
    intro z
    have h1 : HasFDerivAt (fun x ↦ F x - F 0)
        (wirtingerCLM (Complex.exp (s z)) (μ z * Complex.exp (s z))) z :=
      (hF_deriv z).sub_const (F 0)
    have h2 : HasFDerivAt (fun x ↦ wirtingerCLM c⁻¹ 0 (F x - F 0))
        ((wirtingerCLM c⁻¹ 0).comp
          (wirtingerCLM (Complex.exp (s z)) (μ z * Complex.exp (s z)))) z :=
      (wirtingerCLM c⁻¹ 0).hasFDerivAt.comp z h1
    have hclm : (wirtingerCLM c⁻¹ 0).comp
        (wirtingerCLM (Complex.exp (s z)) (μ z * Complex.exp (s z))) =
        wirtingerCLM (a z) (μ z * a z) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, wirtingerCLM_apply, zero_mul, add_zero, a]
      ring
    rw [hclm] at h2
    have heq : (w : ℂ → ℂ) = fun x ↦ wirtingerCLM c⁻¹ 0 (F x - F 0) := by
      ext x; simp [w, F, c, div_eq_inv_mul, wirtingerCLM_apply]
    rwa [heq]
  have hsol := isNormalizedSphericalBeltramiSolution_of_c1 hμ.isBeltramiCoeff hw_cd ha_ne hw_deriv
    hμ.ae_norm_le (normalizeHomeomorphZeroOne_zero F) (normalizeHomeomorphZeroOne_one F)
  exact ⟨a, ha_cont, ha_ne, hw_cd, hw_symm_cd, hw_deriv, hsol⟩

/-! ### Section 3: Inversion at zero `invertHomeomorphAtZero` -/

/-- Conjugation of a planar homeomorphism `w : ℂ ≃ₜ ℂ` fixing `0` by the inversion `z ↦ z⁻¹`,
extended by `0 ↦ 0`. -/
noncomputable def invertHomeomorphAtZero (w : ℂ ≃ₜ ℂ) (hw0 : w 0 = 0) : ℂ ≃ₜ ℂ where
  toFun ζ := if ζ = 0 then 0 else (w ζ⁻¹)⁻¹
  invFun η := if η = 0 then 0 else (w.symm η⁻¹)⁻¹
  left_inv ζ := by
    by_cases hζ : ζ = 0
    · simp [hζ]
    · have hw_ne : w ζ⁻¹ ≠ 0 := fun h ↦ inv_ne_zero hζ (w.injective (h.trans hw0.symm))
      simp [hζ, hw_ne]
  right_inv η := by
    by_cases hη : η = 0
    · simp [hη]
    · have hw0' : w.symm 0 = 0 := w.injective (by rw [w.apply_symm_apply, hw0])
      have hws_ne : w.symm η⁻¹ ≠ 0 := fun h ↦ inv_ne_zero hη (w.symm.injective (h.trans hw0'.symm))
      simp [hη, hws_ne]
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro ζ
    by_cases hζ : ζ = 0
    · subst hζ
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hK : IsCompact (w.symm '' closedBall (0 : ℂ) ε⁻¹) :=
        (isCompact_closedBall (0 : ℂ) ε⁻¹).image w.symm.continuous
      obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      let M₁ : ℝ := max M 0 + 1
      have hM₁_pos : 0 < M₁ := by positivity
      refine ⟨M₁⁻¹, inv_pos.2 hM₁_pos, fun x hx ↦ ?_⟩
      by_cases hx0 : x = 0
      · simp [hx0, hε]
      · simp only [↓reduceIte, hx0, dist_zero_right, norm_inv]
        have hinv_gt : M₁ < ‖x⁻¹‖ := by
          rw [norm_inv]
          have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
          have hx_lt : ‖x‖ < M₁⁻¹ := by simpa [dist_zero_right] using hx
          exact (lt_inv_comm₀ hM₁_pos hx_pos).2 hx_lt
        have hnot : x⁻¹ ∉ w.symm '' closedBall (0 : ℂ) ε⁻¹ := by
          intro hmem
          have hle : ‖x⁻¹‖ ≤ M := by simpa [mem_closedBall, dist_zero_right] using hM hmem
          have : M < M₁ := by linarith [le_max_left M 0]
          linarith
        have hwx_gt : ε⁻¹ < ‖w x⁻¹‖ := by
          by_contra hle
          push Not at hle
          exact hnot ⟨w x⁻¹, by simpa [mem_closedBall, dist_zero_right] using hle,
            w.symm_apply_apply _⟩
        have hwx_pos : 0 < ‖w x⁻¹‖ := (inv_pos.2 hε).trans hwx_gt
        exact (inv_lt_comm₀ hwx_pos hε).2 hwx_gt
    · have hw_ne : w ζ⁻¹ ≠ 0 := fun h ↦ inv_ne_zero hζ (w.injective (h.trans hw0.symm))
      have hev : (fun x ↦ if x = 0 then (0 : ℂ) else (w x⁻¹)⁻¹) =ᶠ[𝓝 ζ] fun x ↦ (w x⁻¹)⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds hζ] with x hx
        simp [hx]
      refine ContinuousAt.congr ?_ hev.symm
      exact ((w.continuous.continuousAt (x := ζ⁻¹)).comp (continuousAt_inv₀ hζ)).inv₀ hw_ne
  continuous_invFun := by
    have hw0' : w.symm 0 = 0 := w.injective (by rw [w.apply_symm_apply, hw0])
    rw [continuous_iff_continuousAt]
    intro η
    by_cases hη : η = 0
    · subst hη
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hK : IsCompact (w '' closedBall (0 : ℂ) ε⁻¹) :=
        (isCompact_closedBall (0 : ℂ) ε⁻¹).image w.continuous
      obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
      let M₁ : ℝ := max M 0 + 1
      have hM₁_pos : 0 < M₁ := by positivity
      refine ⟨M₁⁻¹, inv_pos.2 hM₁_pos, fun x hx ↦ ?_⟩
      by_cases hx0 : x = 0
      · simp [hx0, hε]
      · simp only [↓reduceIte, hx0, dist_zero_right, norm_inv]
        have hinv_gt : M₁ < ‖x⁻¹‖ := by
          rw [norm_inv]
          have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
          have hx_lt : ‖x‖ < M₁⁻¹ := by simpa [dist_zero_right] using hx
          exact (lt_inv_comm₀ hM₁_pos hx_pos).2 hx_lt
        have hnot : x⁻¹ ∉ w '' closedBall (0 : ℂ) ε⁻¹ := by
          intro hmem
          have hle : ‖x⁻¹‖ ≤ M := by simpa [mem_closedBall, dist_zero_right] using hM hmem
          have : M < M₁ := by linarith [le_max_left M 0]
          linarith
        have hwx_gt : ε⁻¹ < ‖w.symm x⁻¹‖ := by
          by_contra hle
          push Not at hle
          exact hnot ⟨w.symm x⁻¹, by simpa [mem_closedBall, dist_zero_right] using hle,
            w.apply_symm_apply _⟩
        have hwx_pos : 0 < ‖w.symm x⁻¹‖ := (inv_pos.2 hε).trans hwx_gt
        exact (inv_lt_comm₀ hwx_pos hε).2 hwx_gt
    · have hws_ne : w.symm η⁻¹ ≠ 0 := fun h ↦ inv_ne_zero hη (w.symm.injective (h.trans hw0'.symm))
      have hev : (fun x ↦ if x = 0 then (0 : ℂ) else (w.symm x⁻¹)⁻¹) =ᶠ[𝓝 η]
          fun x ↦ (w.symm x⁻¹)⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds hη] with x hx
        simp [hx]
      refine ContinuousAt.congr ?_ hev.symm
      exact ((w.symm.continuous.continuousAt (x := η⁻¹)).comp (continuousAt_inv₀ hη)).inv₀ hws_ne

/-- `invertHomeomorphAtZero w hw0` maps `0` to `0`. -/
@[simp]
theorem invertHomeomorphAtZero_zero (w : ℂ ≃ₜ ℂ) (hw0 : w 0 = 0) :
    invertHomeomorphAtZero w hw0 0 = 0 := by simp [invertHomeomorphAtZero]

/-- Evaluation of `invertHomeomorphAtZero w hw0` away from `0`. -/
@[simp]
theorem invertHomeomorphAtZero_of_ne_zero (w : ℂ ≃ₜ ℂ) (hw0 : w 0 = 0) {ζ : ℂ} (hζ : ζ ≠ 0) :
    invertHomeomorphAtZero w hw0 ζ = (w ζ⁻¹)⁻¹ := by
  simp [invertHomeomorphAtZero, hζ]

/-- Inverse evaluation of `invertHomeomorphAtZero w hw0` away from `0`. -/
@[simp]
theorem invertHomeomorphAtZero_symm_of_ne_zero (w : ℂ ≃ₜ ℂ) (hw0 : w 0 = 0) {η : ℂ} (hη : η ≠ 0) :
    (invertHomeomorphAtZero w hw0).symm η = (w.symm η⁻¹)⁻¹ := by
  simp [invertHomeomorphAtZero, hη]

/-- `invertHomeomorphAtZero` preserves fixing `1`. -/
theorem invertHomeomorphAtZero_one (w : ℂ ≃ₜ ℂ) (hw0 : w 0 = 0) (hw1 : w 1 = 1) :
    invertHomeomorphAtZero w hw0 1 = 1 := by
  simp [invertHomeomorphAtZero, hw1]

/-- For a `C¹` global Beltrami diffeomorphism `w` fixing `0` whose continuous Beltrami coefficient
`μ` is supported in `closedBall 0 R`, `invertHomeomorphAtZero w hw0` is a global `C¹`
diffeomorphism whose Beltrami coefficient is `antipodalBeltramiPushforward μ` everywhere. -/
theorem invertHomeomorphAtZero_c1 {w : ℂ ≃ₜ ℂ} (hw0 : w 0 = 0) {a μ : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hw_cd : ContDiff ℝ 1 w) (ha_ne : ∀ z, a z ≠ 0)
    (hμ_lt1 : ∀ z, ‖μ z‖ < 1) (hsupp : support μ ⊆ closedBall 0 R)
    (hw_deriv : ∀ z, HasFDerivAt w (wirtingerCLM (a z) (μ z * a z)) z) :
    let w' := invertHomeomorphAtZero w hw0
    ∃ a' : ℂ → ℂ, Continuous a' ∧ (∀ ζ, a' ζ ≠ 0) ∧ ContDiff ℝ 1 w' ∧ ContDiff ℝ 1 w'.symm ∧
      ∀ ζ, HasFDerivAt w'
        (wirtingerCLM (a' ζ) (antipodalBeltramiPushforward μ ζ * a' ζ)) ζ := by
  dsimp only
  let w' := invertHomeomorphAtZero w hw0
  let μ' := antipodalBeltramiPushforward μ
  -- Step 1: Derivative away from `0` by the chain rule.
  have hderiv_ne : ∀ {ζ : ℂ} (hζ : ζ ≠ 0),
      HasFDerivAt w'
        (wirtingerCLM (a ζ⁻¹ / ((w ζ⁻¹) ^ 2 * ζ ^ 2))
          (μ' ζ * (a ζ⁻¹ / ((w ζ⁻¹) ^ 2 * ζ ^ 2)))) ζ := by
    intro ζ hζ
    have hw_ne : w ζ⁻¹ ≠ 0 := fun h ↦ inv_ne_zero hζ (w.injective (h.trans hw0.symm))
    have hd_inv1 : HasFDerivAt (fun x : ℂ ↦ x⁻¹) (wirtingerCLM (-(ζ ^ 2)⁻¹) 0) ζ :=
      hasFDerivAt_wirtingerCLM_zero_of_hasDerivAt (hasDerivAt_inv hζ)
    have hd_w : HasFDerivAt w (wirtingerCLM (a ζ⁻¹) (μ ζ⁻¹ * a ζ⁻¹)) ζ⁻¹ := hw_deriv ζ⁻¹
    have hd_inv2 : HasFDerivAt (fun u : ℂ ↦ u⁻¹) (wirtingerCLM (-((w ζ⁻¹) ^ 2)⁻¹) 0) (w ζ⁻¹) :=
      hasFDerivAt_wirtingerCLM_zero_of_hasDerivAt (hasDerivAt_inv hw_ne)
    have hcomp1 := hd_w.comp ζ hd_inv1
    have hcomp2 := hd_inv2.comp ζ hcomp1
    rw [wirtingerCLM_comp, wirtingerCLM_comp] at hcomp2
    have h1_eq : -((w ζ⁻¹) ^ 2)⁻¹ * (a ζ⁻¹ * -(ζ ^ 2)⁻¹ + μ ζ⁻¹ * a ζ⁻¹ * conj 0) +
        0 * conj (a ζ⁻¹ * 0 + μ ζ⁻¹ * a ζ⁻¹ * conj (-(ζ ^ 2)⁻¹)) =
        a ζ⁻¹ / ((w ζ⁻¹) ^ 2 * ζ ^ 2) := by
      simp only [map_zero, mul_zero, add_zero, zero_mul]
      field_simp [hw_ne, hζ]
    have h2_eq : -((w ζ⁻¹) ^ 2)⁻¹ * (a ζ⁻¹ * 0 + μ ζ⁻¹ * a ζ⁻¹ * conj (-(ζ ^ 2)⁻¹)) +
        0 * conj (a ζ⁻¹ * -(ζ ^ 2)⁻¹ + μ ζ⁻¹ * a ζ⁻¹ * conj 0) =
        μ' ζ * (a ζ⁻¹ / ((w ζ⁻¹) ^ 2 * ζ ^ 2)) := by
      simp only [map_zero, mul_zero, zero_add, add_zero, zero_mul, map_neg, map_inv₀,
        μ', antipodalBeltramiPushforward_of_ne_zero μ hζ]
      have hconj_ne : conj (ζ ^ 2) ≠ 0 :=
        (map_ne_zero (starRingEnd ℂ)).2 (pow_ne_zero 2 hζ)
      field_simp [hw_ne, hζ, hconj_ne]
    rw [h1_eq, h2_eq] at hcomp2
    have hev : (w' : ℂ → ℂ) =ᶠ[𝓝 ζ] fun x ↦ (w x⁻¹)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hζ] with x hx
      simp [w', hx]
    exact hcomp2.congr_of_eventuallyEq hev
  -- Step 2: Holomorphicity on `ball 0 (R + 1)⁻¹` via removable singularity at `0`.
  let r₀ : ℝ := (R + 1)⁻¹
  have hr₀_pos : 0 < r₀ := inv_pos.2 (by linarith)
  have hdiff_ball : DifferentiableOn ℂ w' (ball 0 r₀) := by
    rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.ball_mem_nhds 0 hr₀_pos)]
    refine ⟨?_, w'.continuous.continuousAt⟩
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := hζ.2
    have hζ_norm : ‖ζ‖ < r₀ := by simpa [mem_ball, dist_zero_right] using hζ.1
    have hinv_gt : R < ‖ζ⁻¹‖ := by
      rw [norm_inv]
      have h1 : R + 1 < ‖ζ‖⁻¹ :=
        (lt_inv_comm₀ (by linarith : 0 < R + 1) (norm_pos_iff.2 hζ0)).2 hζ_norm
      linarith
    have hμ0 : μ ζ⁻¹ = 0 := notMem_support.1 fun hmem ↦ by
      have hle : ‖ζ⁻¹‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hsupp hmem
      linarith
    have hμ'0 : μ' ζ = 0 := by simp [μ', antipodalBeltramiPushforward_of_ne_zero μ hζ0, hμ0]
    have hd := hderiv_ne hζ0
    rw [hμ'0, zero_mul] at hd
    exact (hasDerivAt_of_hasFDerivAt_wirtingerCLM_zero hd).differentiableAt.differentiableWithinAt
  have hd0_ne : deriv w' 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hdiff_ball isOpen_ball w'.injective.injOn
      (mem_ball_self hr₀_pos)
  have hderiv_0 : HasFDerivAt w'
      (wirtingerCLM (deriv w' 0) (μ' 0 * deriv w' 0)) 0 := by
    rw [show μ' 0 = 0 from antipodalBeltramiPushforward_zero μ, zero_mul]
    exact hasFDerivAt_wirtingerCLM_zero_of_hasDerivAt
      ((hdiff_ball.differentiableAt (Metric.ball_mem_nhds 0 hr₀_pos)).hasDerivAt)
  -- Step 3: `ContDiff ℝ 1 w'` everywhere.
  have hw'_cd : ContDiff ℝ 1 w' := by
    rw [contDiff_iff_contDiffAt]
    intro ζ
    by_cases hζ : ζ = 0
    · subst hζ
      have hcd_on : ContDiffOn ℝ 1 w' (ball 0 r₀) :=
        ((hdiff_ball.contDiffOn isOpen_ball).restrict_scalars ℝ).of_le le_top
      exact hcd_on.contDiffAt (Metric.ball_mem_nhds 0 hr₀_pos)
    · have hw_ne : w ζ⁻¹ ≠ 0 := fun h ↦ inv_ne_zero hζ (w.injective (h.trans hw0.symm))
      have hev : (w' : ℂ → ℂ) =ᶠ[𝓝 ζ] fun x ↦ (w x⁻¹)⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds hζ] with x hx
        simp [w', hx]
      have hcd_inv1 : ContDiffAt ℝ 1 (fun x : ℂ ↦ x⁻¹) ζ :=
        contDiffAt_inv (𝕜 := ℝ) hζ
      have hcd_inv2 : ContDiffAt ℝ 1 (fun u : ℂ ↦ u⁻¹) (w ζ⁻¹) :=
        contDiffAt_inv (𝕜 := ℝ) hw_ne
      have hcomp : ContDiffAt ℝ 1 (fun x : ℂ ↦ (w x⁻¹)⁻¹) ζ :=
        hcd_inv2.comp ζ (hw_cd.contDiffAt.comp ζ hcd_inv1)
      exact hcomp.congr_of_eventuallyEq hev
  -- Step 4: Set `a' := planarWirtingerDeriv w'`.
  let a' : ℂ → ℂ := planarWirtingerDeriv w'
  have ha'_cont : Continuous a' := by
    have heq : a' = fun ζ ↦ (2 : ℂ)⁻¹ * (fderiv ℝ w' ζ 1 - I * fderiv ℝ w' ζ I) :=
      funext (planarWirtingerDeriv_eq_fderiv w')
    rw [heq]
    have hfd := hw'_cd.continuous_fderiv one_ne_zero
    exact continuous_const.mul ((hfd.clm_apply continuous_const).sub
      (continuous_const.mul (hfd.clm_apply continuous_const)))
  have ha'_deriv : ∀ ζ, HasFDerivAt w' (wirtingerCLM (a' ζ) (μ' ζ * a' ζ)) ζ := by
    intro ζ
    by_cases hζ : ζ = 0
    · subst hζ
      have heq : a' 0 = deriv w' 0 := planarWirtingerDeriv_of_hasFDerivAt_wirtingerCLM hderiv_0
      rwa [heq]
    · have hd := hderiv_ne hζ
      have heq : a' ζ = a ζ⁻¹ / ((w ζ⁻¹) ^ 2 * ζ ^ 2) :=
        planarWirtingerDeriv_of_hasFDerivAt_wirtingerCLM hd
      rwa [heq]
  have ha'_ne : ∀ ζ, a' ζ ≠ 0 := by
    intro ζ
    dsimp only [a']
    by_cases hζ : ζ = 0
    · subst hζ
      rwa [planarWirtingerDeriv_of_hasFDerivAt_wirtingerCLM hderiv_0]
    · rw [planarWirtingerDeriv_of_hasFDerivAt_wirtingerCLM (hderiv_ne hζ)]
      have hw_ne : w ζ⁻¹ ≠ 0 := fun h ↦ inv_ne_zero hζ (w.injective (h.trans hw0.symm))
      exact div_ne_zero (ha_ne ζ⁻¹) (mul_ne_zero (pow_ne_zero 2 hw_ne) (pow_ne_zero 2 hζ))
  have hμ'_lt1 : ∀ ζ, ‖μ' ζ‖ < 1 := by
    intro ζ
    by_cases hζ : ζ = 0
    · simp [μ', hζ]
    · rw [norm_antipodalBeltramiPushforward μ hζ]
      exact hμ_lt1 ζ⁻¹
  have hw'_symm_cd : ContDiff ℝ 1 w'.symm :=
    (c1_homeomorph_symm_of_wirtingerCLM hw'_cd ha'_ne hμ'_lt1 ha'_deriv).1
  exact ⟨a', ha'_cont, ha'_ne, hw'_cd, hw'_symm_cd, ha'_deriv⟩

/-! ### Section 4: Two-step cutoff factorization and uniform estimates -/

/-- Auxiliary inversion lemma for `t ≤ x + C * x ^ α`: if `0 < α ≤ 1`, `0 ≤ C`, `0 ≤ x`, and
`0 < t ≤ x + C * x ^ α`, then `min 1 ((t / (1 + C)) ^ α⁻¹) ≤ x`. -/
theorem min_rpow_le_of_le_add_rpow {α C t x : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hC : 0 ≤ C) (ht : 0 < t) (hx : 0 ≤ x) (hle : t ≤ x + C * x ^ α) :
    min 1 ((t / (1 + C)) ^ α⁻¹) ≤ x := by
  by_cases hx1 : 1 ≤ x
  · exact (min_le_left _ _).trans hx1
  · push Not at hx1
    have hx_le : x ≤ x ^ α := by
      by_cases hx0 : x = 0
      · subst hx0; simp [Real.zero_rpow hα_pos.ne']
      · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
          _ ≤ x ^ α := Real.rpow_le_rpow_of_exponent_ge hx_pos hx1.le hα_le
    have h1C_pos : 0 < 1 + C := by linarith
    have hbound : t ≤ (1 + C) * x ^ α := by nlinarith
    have hdiv : t / (1 + C) ≤ x ^ α := (div_le_iff₀' h1C_pos).2 hbound
    have hpow := Real.rpow_le_rpow (div_nonneg ht.le h1C_pos.le) hdiv (inv_nonneg.2 hα_pos.le)
    rw [← Real.rpow_mul hx, mul_inv_cancel₀ hα_pos.ne', Real.rpow_one] at hpow
    exact (min_le_right _ _).trans hpow

/-- Smooth radial cutoff equal to `0` on `closedBall 0 (1 / 2)` and `1` outside `ball 0 1`. -/
private noncomputable def outerCutoffBump : ContDiffBump (0 : ℂ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def outerCutoff (z : ℂ) : ℝ := 1 - outerCutoffBump z

private theorem contDiff_outerCutoff : ContDiff ℝ ∞ outerCutoff :=
  contDiff_const.sub outerCutoffBump.contDiff

private theorem outerCutoff_nonneg (z : ℂ) : 0 ≤ outerCutoff z :=
  sub_nonneg.2 outerCutoffBump.le_one

private theorem outerCutoff_le_one (z : ℂ) : outerCutoff z ≤ 1 := by
  dsimp only [outerCutoff]
  linarith [outerCutoffBump.nonneg (x := z)]

private theorem outerCutoff_eq_zero_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    outerCutoff z = 0 := by
  have h1 : outerCutoffBump z = 1 :=
    outerCutoffBump.one_of_mem_closedBall (by simpa [outerCutoffBump, mem_closedBall] using hz)
  simp [outerCutoff, h1]

private theorem outerCutoff_eq_one_of_one_le {z : ℂ} (hz : 1 ≤ ‖z‖) :
    outerCutoff z = 1 := by
  have h0 : outerCutoffBump z = 0 :=
    outerCutoffBump.zero_of_le_dist (by simpa [outerCutoffBump, dist_zero_right] using hz)
  simp [outerCutoff, h0]

/-- A continuous global `k`-Beltrami coefficient satisfies `‖μ z‖ ≤ k` everywhere. -/
theorem norm_le_of_continuous_isGlobalBeltramiCoeff {k : ℝ} {μ : ℂ → ℂ}
    (hcont : Continuous μ) (hμ : IsGlobalBeltramiCoeff k μ) (z : ℂ) : ‖μ z‖ ≤ k := by
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {x : ℂ | k < ‖μ x‖} := isOpen_lt continuous_const hcont.norm
  have hpos : 0 < volume {x : ℂ | k < ‖μ x‖} := hopen.measure_pos volume ⟨z, hlt⟩
  have hzero : volume {x : ℂ | k < ‖μ x‖} = 0 := by
    have hsub : {x : ℂ | k < ‖μ x‖} ⊆ {x : ℂ | ¬ ‖μ x‖ ≤ k} := fun _ hx ↦ not_le.2 hx
    exact measure_mono_null hsub (ae_iff.1 hμ.ae_norm_le)
  exact hpos.ne' hzero

/-- For `μ` vanishing at `0`, `antipodalBeltramiPushforward` is an involution. -/
theorem antipodalBeltramiPushforward_antipodal {μ : ℂ → ℂ} (h0 : μ 0 = 0) (z : ℂ) :
    antipodalBeltramiPushforward (antipodalBeltramiPushforward μ) z = μ z := by
  by_cases hz : z = 0
  · subst hz; simp [antipodalBeltramiPushforward_zero, h0]
  · have hinv : z⁻¹ ≠ 0 := inv_ne_zero hz
    rw [antipodalBeltramiPushforward_of_ne_zero _ hz,
      antipodalBeltramiPushforward_of_ne_zero _ hinv, inv_inv]
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
    have hcz2 : conj (z ^ 2) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hz2
    have h1 : (z⁻¹) ^ 2 / conj ((z⁻¹) ^ 2) * (z ^ 2 / conj (z ^ 2)) = 1 := by
      rw [inv_pow, map_inv₀]
      field_simp [hz2, hcz2]
    rw [mul_assoc, h1, mul_one]

/-- Uniform bound and uniform equicontinuity on `closedBall 0 S` for `invertHomeomorphAtZero G hG0`
over all homeomorphisms `G` fixing `0` with uniform displacement and bi-Hölder bounds. -/
theorem invertHomeomorphAtZero_bound_and_equicont {α B C₁ C₂ S : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hB : 0 < B) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    (∃ M > 0, ∀ (G : ℂ ≃ₜ ℂ) (hG0 : G 0 = 0),
      (∀ ζ, ‖G ζ - ζ‖ ≤ B) →
      (∀ ζ₁ ζ₂, ‖G ζ₁ - G ζ₂‖ ≤ ‖ζ₁ - ζ₂‖ + C₁ * ‖ζ₁ - ζ₂‖ ^ α) →
      (∀ ζ₁ ζ₂, ‖ζ₁ - ζ₂‖ ≤ ‖G ζ₁ - G ζ₂‖ + C₂ * ‖G ζ₁ - G ζ₂‖ ^ α) →
      ∀ z ∈ closedBall (0 : ℂ) S, ‖invertHomeomorphAtZero G hG0 z‖ ≤ M) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ (G : ℂ ≃ₜ ℂ) (hG0 : G 0 = 0),
      (∀ ζ, ‖G ζ - ζ‖ ≤ B) →
      (∀ ζ₁ ζ₂, ‖G ζ₁ - G ζ₂‖ ≤ ‖ζ₁ - ζ₂‖ + C₁ * ‖ζ₁ - ζ₂‖ ^ α) →
      (∀ ζ₁ ζ₂, ‖ζ₁ - ζ₂‖ ≤ ‖G ζ₁ - G ζ₂‖ + C₂ * ‖G ζ₁ - G ζ₂‖ ^ α) →
      ∀ z₁ ∈ closedBall (0 : ℂ) S, ∀ z₂ ∈ closedBall (0 : ℂ) S,
        ‖z₁ - z₂‖ < δ →
        ‖invertHomeomorphAtZero G hG0 z₁ - invertHomeomorphAtZero G hG0 z₂‖ < ε) := by
  let S₁ : ℝ := max S 1
  have hS₁_pos : 0 < S₁ := lt_max_of_lt_right one_pos
  have hS_le : S ≤ S₁ := le_max_left S 1
  let g_lo : ℝ := min 1 ((S₁⁻¹ / (1 + C₂)) ^ α⁻¹)
  have hg_lo_pos : 0 < g_lo := by
    refine lt_min one_pos (Real.rpow_pos_of_pos ?_ _)
    have : 0 < 1 + C₂ := by linarith
    positivity
  have hG_lower : ∀ (G : ℂ ≃ₜ ℂ) (hG0 : G 0 = 0),
      (∀ ζ₁ ζ₂, ‖ζ₁ - ζ₂‖ ≤ ‖G ζ₁ - G ζ₂‖ + C₂ * ‖G ζ₁ - G ζ₂‖ ^ α) →
      ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) S → z ≠ 0 → g_lo ≤ ‖G z⁻¹‖ := by
    intro G hG0 hlo z hz hz0
    have hz_le : ‖z‖ ≤ S₁ := (by simpa [mem_closedBall, dist_zero_right] using hz : ‖z‖ ≤ S).trans
      hS_le
    have hinv_ge : S₁⁻¹ ≤ ‖z⁻¹‖ := by
      rw [norm_inv]
      exact (inv_le_inv₀ hS₁_pos (norm_pos_iff.2 hz0)).2 hz_le
    have h1 := hlo z⁻¹ 0
    simp only [sub_zero, hG0] at h1
    exact min_rpow_le_of_le_add_rpow hα_pos hα_le hC₂.le (inv_pos.2 hS₁_pos) (norm_nonneg _)
      (hinv_ge.trans h1)
  refine ⟨⟨g_lo⁻¹, inv_pos.2 hg_lo_pos, ?_⟩, ?_⟩
  · intro G hG0 _ _ hlo z hz
    by_cases hz0 : z = 0
    · subst hz0; simp [inv_nonneg.2 hg_lo_pos.le]
    · rw [invertHomeomorphAtZero_of_ne_zero G hG0 hz0, norm_inv]
      exact (inv_le_inv₀ (hg_lo_pos.trans_le (hG_lower G hG0 hlo hz hz0)) hg_lo_pos).2
        (hG_lower G hG0 hlo hz hz0)
  · intro ε hε
    let r : ℝ := (B + 4 / ε)⁻¹ / 2
    have hB4_pos : 0 < B + 4 / ε := by positivity
    have hr_pos : 0 < r := by positivity
    have h2r : 2 * r = (B + 4 / ε)⁻¹ := by dsimp only [r]; ring
    let η : ℝ := ε * g_lo ^ 2 / 3
    have hη_pos : 0 < η := by positivity
    let δ₁ : ℝ := min (r ^ 2 * η) (r ^ 2 * ((η / C₁) ^ α⁻¹))
    have hδ₁_pos : 0 < δ₁ := by
      refine lt_min (by positivity) ?_
      have : 0 < (η / C₁) ^ α⁻¹ := Real.rpow_pos_of_pos (div_pos hη_pos hC₁) _
      positivity
    refine ⟨min r δ₁, lt_min hr_pos hδ₁_pos, fun G hG0 hdisp hup hlo z₁ hz₁ z₂ hz₂ hdiff ↦ ?_⟩
    have hsmall : ∀ z : ℂ, ‖z‖ ≤ 2 * r → ‖invertHomeomorphAtZero G hG0 z‖ ≤ ε / 4 := by
      intro z hz
      by_cases hz0 : z = 0
      · subst hz0; simp; linarith
      · rw [invertHomeomorphAtZero_of_ne_zero G hG0 hz0, norm_inv]
        have hinv_ge : B + 4 / ε ≤ ‖z⁻¹‖ := by
          rw [norm_inv]
          have h1 : (2 * r)⁻¹ ≤ ‖z‖⁻¹ := (inv_le_inv₀ (by positivity) (norm_pos_iff.2 hz0)).2 hz
          rwa [h2r, inv_inv] at h1
        have hGz_ge : 4 / ε ≤ ‖G z⁻¹‖ := by
          have htri : ‖z⁻¹‖ - ‖G z⁻¹‖ ≤ ‖G z⁻¹ - z⁻¹‖ := by
            have := norm_sub_norm_le z⁻¹ (G z⁻¹)
            rwa [norm_sub_rev] at this
          linarith [hdisp z⁻¹]
        have h4_pos : 0 < 4 / ε := by positivity
        have hle := (inv_le_inv₀ (h4_pos.trans_le hGz_ge) h4_pos).2 hGz_ge
        simpa [inv_div] using hle
    by_cases hnear : ‖z₁‖ < r ∨ ‖z₂‖ < r
    · have h1 : ‖z₁‖ ≤ 2 * r := by
        rcases hnear with hlt | hlt
        · linarith
        · have : ‖z₁‖ - ‖z₂‖ ≤ ‖z₁ - z₂‖ := norm_sub_norm_le z₁ z₂
          linarith [hdiff.trans_le (min_le_left r δ₁)]
      have h2 : ‖z₂‖ ≤ 2 * r := by
        rcases hnear with hlt | hlt
        · have : ‖z₂‖ - ‖z₁‖ ≤ ‖z₁ - z₂‖ := by
            have := norm_sub_norm_le z₂ z₁; rwa [norm_sub_rev] at this
          linarith [hdiff.trans_le (min_le_left r δ₁)]
        · linarith
      calc ‖invertHomeomorphAtZero G hG0 z₁ - invertHomeomorphAtZero G hG0 z₂‖
          ≤ ‖invertHomeomorphAtZero G hG0 z₁‖ + ‖invertHomeomorphAtZero G hG0 z₂‖ :=
            norm_sub_le _ _
        _ ≤ ε / 4 + ε / 4 := add_le_add (hsmall z₁ h1) (hsmall z₂ h2)
        _ < ε := by linarith
    · push Not at hnear
      rcases hnear with ⟨hz₁_ge, hz₂_ge⟩
      have hz₁_ne : z₁ ≠ 0 := norm_pos_iff.1 (hr_pos.trans_le hz₁_ge)
      have hz₂_ne : z₂ ≠ 0 := norm_pos_iff.1 (hr_pos.trans_le hz₂_ge)
      have hG₁_ge : g_lo ≤ ‖G z₁⁻¹‖ := hG_lower G hG0 hlo hz₁ hz₁_ne
      have hG₂_ge : g_lo ≤ ‖G z₂⁻¹‖ := hG_lower G hG0 hlo hz₂ hz₂_ne
      have hG₁_ne : G z₁⁻¹ ≠ 0 := norm_pos_iff.1 (hg_lo_pos.trans_le hG₁_ge)
      have hG₂_ne : G z₂⁻¹ ≠ 0 := norm_pos_iff.1 (hg_lo_pos.trans_le hG₂_ge)
      have hd_inv : ‖z₁⁻¹ - z₂⁻¹‖ = ‖z₁ - z₂‖ / (‖z₁‖ * ‖z₂‖) := by
        have heq : z₁⁻¹ - z₂⁻¹ = (z₂ - z₁) / (z₁ * z₂) := by field_simp [hz₁_ne, hz₂_ne]
        rw [heq, norm_div, norm_mul, norm_sub_rev]
      have hd_lt : ‖z₁⁻¹ - z₂⁻¹‖ < δ₁ / r ^ 2 := by
        rw [hd_inv]
        have hprod : r ^ 2 ≤ ‖z₁‖ * ‖z₂‖ := by
          rw [sq]; exact mul_le_mul hz₁_ge hz₂_ge hr_pos.le (norm_nonneg _)
        have hlt1 : ‖z₁ - z₂‖ < δ₁ := hdiff.trans_le (min_le_right r δ₁)
        calc ‖z₁ - z₂‖ / (‖z₁‖ * ‖z₂‖)
            ≤ ‖z₁ - z₂‖ / r ^ 2 :=
              div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hr_pos) hprod
          _ < δ₁ / r ^ 2 := div_lt_div_of_pos_right hlt1 (sq_pos_of_pos hr_pos)
      have hd_lt_η : ‖z₁⁻¹ - z₂⁻¹‖ < η := by
        have h1 : δ₁ / r ^ 2 ≤ η := by
          rw [div_le_iff₀ (sq_pos_of_pos hr_pos), mul_comm]
          exact min_le_left _ _
        exact hd_lt.trans_le h1
      have hd_pow_le : C₁ * ‖z₁⁻¹ - z₂⁻¹‖ ^ α ≤ η := by
        have h1 : δ₁ / r ^ 2 ≤ (η / C₁) ^ α⁻¹ := by
          rw [div_le_iff₀ (sq_pos_of_pos hr_pos), mul_comm]
          exact min_le_right _ _
        have h2 := Real.rpow_le_rpow (norm_nonneg _) (hd_lt.le.trans h1) hα_pos.le
        rw [← Real.rpow_mul (div_pos hη_pos hC₁).le, inv_mul_cancel₀ hα_pos.ne',
          Real.rpow_one] at h2
        exact (le_div_iff₀' hC₁).1 h2
      have hG_diff : ‖G z₁⁻¹ - G z₂⁻¹‖ ≤ 2 * η := by
        linarith [hup z₁⁻¹ z₂⁻¹]
      rw [invertHomeomorphAtZero_of_ne_zero G hG0 hz₁_ne,
        invertHomeomorphAtZero_of_ne_zero G hG0 hz₂_ne]
      have hsub_eq : (G z₁⁻¹)⁻¹ - (G z₂⁻¹)⁻¹ = (G z₂⁻¹ - G z₁⁻¹) / (G z₁⁻¹ * G z₂⁻¹) := by
        field_simp [hG₁_ne, hG₂_ne]
      rw [hsub_eq, norm_div, norm_mul, norm_sub_rev]
      have hprod_ge : g_lo ^ 2 ≤ ‖G z₁⁻¹‖ * ‖G z₂⁻¹‖ := by
        rw [sq]; exact mul_le_mul hG₁_ge hG₂_ge hg_lo_pos.le (norm_nonneg _)
      calc ‖G z₁⁻¹ - G z₂⁻¹‖ / (‖G z₁⁻¹‖ * ‖G z₂⁻¹‖)
          ≤ (2 * η) / g_lo ^ 2 :=
            div_le_div₀ (by positivity) hG_diff (sq_pos_of_pos hg_lo_pos) hprod_ge
        _ = 2 / 3 * ε := by simp only [η]; field_simp [hg_lo_pos.ne']
        _ < ε := by linarith

/-- Exact two-step factorization of a smooth compactly supported normalized Beltrami map
`w^μ = normalize(F_in) ∘ H_out`, where `H_out = invert(F_out - F_out 0)` has `μ̃_out` supported in
`closedBall 0 2` and `F_in` has continuous Beltrami coefficient `λ` supported in a fixed ball
`closedBall 0 R_in(k, p)` with `‖λ η‖ ≤ ‖μ (H_out.symm η)‖` everywhere. -/
theorem exists_cutoff_factorization {p : ℝ≥0} (hp2 : (2 : ℝ≥0) < p)
    [Fact (1 ≤ (p : ℝ≥0∞))] {k : ℝ} (hk : IsBeltramiCoeff k)
    (hcontr : k * ‖TauCeti.beurlingLp (F := ℂ) (p : ℝ≥0∞)
      (one_lt_coe_of_two_lt hp2) ENNReal.coe_ne_top‖ < 1) :
    ∃ (C_up2 C_lo2 M_2 R_in : ℝ) (_ : 0 < C_up2) (_ : 0 < C_lo2) (_ : 0 < M_2)
      (hR_in : 0 < R_in),
      ∀ {μ : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R) (hμ : IsGlobalBeltramiCoeff k μ)
        (_ : ContDiff ℝ ∞ μ) (hsupp : support μ ⊆ closedBall 0 R),
        ∃ (μ_tilde : ℂ → ℂ) (hμt : IsGlobalBeltramiCoeff k μ_tilde)
          (hsupp_t : support μ_tilde ⊆ closedBall 0 2)
          (lam : ℂ → ℂ) (hlam : IsGlobalBeltramiCoeff k lam)
          (hsupp_lam : support lam ⊆ closedBall 0 R_in),
          let F_out := principalBeltramiHomeomorph hp2 (by norm_num : (0 : ℝ) ≤ 2)
            hμt hsupp_t hcontr
          let G_out : ℂ ≃ₜ ℂ := F_out.trans (Homeomorph.addRight (-F_out 0))
          let H_out := invertHomeomorphAtZero G_out (by simp [G_out])
          let F_in := principalBeltramiHomeomorph hp2 hR_in.le hlam hsupp_lam hcontr
          Continuous lam ∧
          (∀ ζ, ‖μ_tilde ζ‖ ≤ if ζ = 0 then 0 else ‖μ ζ⁻¹‖) ∧
          (∀ η, ‖lam η‖ ≤ ‖μ (H_out.symm η)‖) ∧
          (∀ ζ, ‖F_out ζ - ζ‖ ≤ M_2) ∧
          (∀ ζ₁ ζ₂, ‖F_out ζ₁ - F_out ζ₂‖ ≤
            ‖ζ₁ - ζ₂‖ + C_up2 * ‖ζ₁ - ζ₂‖ ^ (1 - 2 / (p : ℝ))) ∧
          (∀ ζ₁ ζ₂, ‖ζ₁ - ζ₂‖ ≤
            ‖F_out ζ₁ - F_out ζ₂‖ + C_lo2 * ‖F_out ζ₁ - F_out ζ₂‖ ^ (1 - 2 / (p : ℝ))) ∧
          ((1 + C_up2)⁻¹ ≤ ‖H_out 1‖ ∧ ‖H_out 1‖ ≤ R_in) ∧
          (∀ z, normalizedBeltramiHomeomorph hp2 hR hμ hsupp hcontr z =
            (F_in (H_out z) - F_in 0) / (F_in (H_out 1) - F_in 0)) ∧
          (∀ u, (normalizedBeltramiHomeomorph hp2 hR hμ hsupp hcontr).symm u =
            H_out.symm (F_in.symm (F_in 0 + (F_in (H_out 1) - F_in 0) * u))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (zero_lt_two.trans hp2)
  have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  let α : ℝ := 1 - 2 / (p : ℝ)
  have hα_pos : 0 < α := by
    simp only [α]
    have : 2 / (p : ℝ) < 1 := (div_lt_one hp_pos).2 hp_gt2
    linarith
  have hα_le : α ≤ 1 := by
    simp only [α]
    have : 0 ≤ 2 / (p : ℝ) := by positivity
    linarith
  obtain ⟨C_up2, hCup2, C_lo2, hClo2, M_2, hM2, hbi2⟩ :=
    exists_biHolder_principalBeltramiMap hp2 hk (by norm_num : (0 : ℝ) ≤ 2) hcontr
  let g1 : ℝ := min 1 ((1 / (1 + C_lo2)) ^ α⁻¹)
  have hg1_pos : 0 < g1 := by
    refine lt_min one_pos (Real.rpow_pos_of_pos ?_ _)
    have : 0 < 1 + C_lo2 := by linarith
    positivity
  let R_in : ℝ := g1⁻¹
  have hR_in_pos : 0 < R_in := inv_pos.2 hg1_pos
  refine ⟨C_up2, C_lo2, M_2, R_in, hCup2, hClo2, hM2, hR_in_pos, ?_⟩
  intro μ R hR hμ hμ_sm hsupp
  have hμ_le_k : ∀ z, ‖μ z‖ ≤ k := norm_le_of_continuous_isGlobalBeltramiCoeff hμ_sm.continuous hμ
  -- Step 1: Outer cutoff `μ_out` and its antipodal pushforward `μ_tilde`.
  let μ_out : ℂ → ℂ := fun z ↦ ((outerCutoff z : ℝ) : ℂ) * μ z
  have hμ_out_zero : μ_out 0 = 0 := by
    simp [μ_out, outerCutoff_eq_zero_of_norm_le (z := (0 : ℂ)) (by norm_num)]
  have hμ_out_sm : ContDiff ℝ ∞ μ_out :=
    (Complex.ofRealCLM.contDiff.comp contDiff_outerCutoff).mul hμ_sm
  let μ_tilde : ℂ → ℂ := antipodalBeltramiPushforward μ_out
  have hμt_norm : ∀ ζ, ‖μ_tilde ζ‖ ≤ if ζ = 0 then 0 else ‖μ ζ⁻¹‖ := by
    intro ζ
    by_cases hζ : ζ = 0
    · simp [μ_tilde, hζ]
    · simp only [hζ, ↓reduceIte]
      rw [norm_antipodalBeltramiPushforward μ_out hζ]
      simp only [μ_out, norm_mul, Complex.norm_real, Real.norm_of_nonneg (outerCutoff_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (outerCutoff_le_one _)
  have hμt_sm : ContDiff ℝ ∞ μ_tilde := by
    rw [contDiff_iff_contDiffAt]
    intro ζ
    by_cases hζ : ζ = 0
    · subst hζ
      have hr₀ : 0 < (R + 1)⁻¹ := inv_pos.2 (by linarith)
      have hev : μ_tilde =ᶠ[𝓝 0] fun _ ↦ (0 : ℂ) := by
        filter_upwards [Metric.ball_mem_nhds 0 hr₀] with x hx
        by_cases hx0 : x = 0
        · simp [μ_tilde, hx0]
        · have hx_lt : ‖x‖ < (R + 1)⁻¹ := by simpa [mem_ball, dist_zero_right] using hx
          have hinv_gt : R < ‖x⁻¹‖ := by
            rw [norm_inv]
            have h1 : R + 1 < ‖x‖⁻¹ :=
              (lt_inv_comm₀ (by linarith : (0 : ℝ) < R + 1) (norm_pos_iff.2 hx0)).2 hx_lt
            linarith
          have hμ0 : μ x⁻¹ = 0 := notMem_support.1 fun hmem ↦ by
            have hle : ‖x⁻¹‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hsupp hmem
            linarith
          simp [μ_tilde, antipodalBeltramiPushforward_of_ne_zero _ hx0, μ_out, hμ0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hev : μ_tilde =ᶠ[𝓝 ζ] fun x ↦ μ_out x⁻¹ * (x ^ 2 * (conj (x ^ 2))⁻¹) := by
        filter_upwards [isOpen_ne.mem_nhds hζ] with x hx
        dsimp only [μ_tilde]
        rw [antipodalBeltramiPushforward_of_ne_zero μ_out hx, div_eq_mul_inv]
      have hinv : ContDiffAt ℝ ∞ (fun x : ℂ ↦ x⁻¹) ζ := contDiffAt_inv (𝕜 := ℝ) hζ
      have h1 : ContDiffAt ℝ ∞ (fun x ↦ μ_out x⁻¹) ζ := hμ_out_sm.contDiffAt.comp ζ hinv
      have hsq : ContDiffAt ℝ ∞ (fun x : ℂ ↦ x ^ 2) ζ := contDiffAt_id.pow 2
      have hcsq : ContDiffAt ℝ ∞ (fun x : ℂ ↦ conj (x ^ 2)) ζ :=
        Complex.conjCLE.contDiff.contDiffAt.comp ζ hsq
      have hcsq_ne : conj (ζ ^ 2) ≠ 0 :=
        (map_ne_zero (starRingEnd ℂ)).2 (pow_ne_zero 2 hζ)
      have hcinv : ContDiffAt ℝ ∞ (fun x : ℂ ↦ (conj (x ^ 2))⁻¹) ζ :=
        (contDiffAt_inv (𝕜 := ℝ) hcsq_ne).comp ζ hcsq
      exact (h1.mul (hsq.mul hcinv)).congr_of_eventuallyEq hev
  have hμt : IsGlobalBeltramiCoeff k μ_tilde := by
    rw [isGlobalBeltramiCoeff_iff]
    refine ⟨hk, hμt_sm.continuous.aestronglyMeasurable, Eventually.of_forall fun ζ ↦ ?_⟩
    have h1 := hμt_norm ζ
    by_cases hζ : ζ = 0
    · subst hζ; simp only [↓reduceIte] at h1; exact h1.trans hk.nonneg
    · simp only [hζ, ↓reduceIte] at h1; exact h1.trans (hμ_le_k ζ⁻¹)
  have hsupp_t : support μ_tilde ⊆ closedBall 0 2 := by
    intro ζ hζ
    simp only [mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
    have hinv_le : ‖ζ⁻¹‖ ≤ 1 / 2 := by
      rw [norm_inv]
      exact (inv_le_comm₀ (by linarith) (by norm_num)).2 (by linarith)
    have h0 : μ_tilde ζ = 0 := by
      simp [μ_tilde, antipodalBeltramiPushforward_of_ne_zero _ hζ0, μ_out,
        outerCutoff_eq_zero_of_norm_le hinv_le]
    exact hζ h0
  -- Step 2: Outer map `F_out`, shifted `G_out`, inverted `H_out`, and its `C¹` derivative.
  let F_out := principalBeltramiHomeomorph hp2 (by norm_num : (0 : ℝ) ≤ 2) hμt hsupp_t hcontr
  have hF_out_bi := hbi2 hμt hsupp_t
  have hF_out_disp : ∀ ζ, ‖F_out ζ - ζ‖ ≤ M_2 := fun ζ ↦ by
    simpa [F_out, principalBeltramiHomeomorph_apply] using hF_out_bi.1 ζ
  have hF_out_up : ∀ ζ₁ ζ₂, ‖F_out ζ₁ - F_out ζ₂‖ ≤
      ‖ζ₁ - ζ₂‖ + C_up2 * ‖ζ₁ - ζ₂‖ ^ (1 - 2 / (p : ℝ)) := fun ζ₁ ζ₂ ↦ by
    simpa [F_out, principalBeltramiHomeomorph_apply] using hF_out_bi.2.1 ζ₁ ζ₂
  have hF_out_lo : ∀ ζ₁ ζ₂, ‖ζ₁ - ζ₂‖ ≤
      ‖F_out ζ₁ - F_out ζ₂‖ + C_lo2 * ‖F_out ζ₁ - F_out ζ₂‖ ^ (1 - 2 / (p : ℝ)) := fun ζ₁ ζ₂ ↦ by
    simpa [F_out, principalBeltramiHomeomorph_apply] using hF_out_bi.2.2 ζ₁ ζ₂
  let G_out : ℂ ≃ₜ ℂ := F_out.trans (Homeomorph.addRight (-F_out 0))
  have hG_out0 : G_out 0 = 0 := by simp [G_out]
  have hG_out_eq : ∀ ζ, G_out ζ = F_out ζ - F_out 0 := fun ζ ↦ by simp [G_out, sub_eq_add_neg]
  let H_out := invertHomeomorphAtZero G_out hG_out0
  obtain ⟨e_out, s_out, he_out_eq, _, _, he_out_cd, _, he_out_deriv, _⟩ :=
    smooth_principalBeltramiMap_exists_homeomorph hp2 (by norm_num : (0 : ℝ) ≤ 2)
      hμt hμt_sm hsupp_t hcontr
  have hF_out_e : F_out = e_out := by
    ext ζ; exact (he_out_eq ζ).symm
  have hG_out_cd : ContDiff ℝ 1 G_out := by
    have heq : (G_out : ℂ → ℂ) = fun ζ ↦ e_out ζ - F_out 0 := by
      ext ζ; rw [hG_out_eq, hF_out_e]
    rw [heq]
    exact he_out_cd.sub contDiff_const
  have hG_out_deriv : ∀ ζ, HasFDerivAt G_out
      (wirtingerCLM (Complex.exp (s_out ζ)) (μ_tilde ζ * Complex.exp (s_out ζ))) ζ := by
    intro ζ
    have heq : (G_out : ℂ → ℂ) = fun x ↦ e_out x - F_out 0 := by
      ext x; rw [hG_out_eq, hF_out_e]
    rw [heq]
    exact (he_out_deriv ζ).sub_const (F_out 0)
  have hμt_lt1 : ∀ ζ, ‖μ_tilde ζ‖ < 1 := fun ζ ↦
    (norm_le_of_continuous_isGlobalBeltramiCoeff hμt_sm.continuous hμt ζ).trans_lt hk.lt_one
  obtain ⟨a_out, ha_out_cont, ha_out_ne, hH_out_cd, hH_out_symm_cd, hH_out_deriv⟩ :=
    invertHomeomorphAtZero_c1 hG_out0 (by norm_num : (0 : ℝ) ≤ 2) hG_out_cd
      (fun ζ ↦ Complex.exp_ne_zero _) hμt_lt1 hsupp_t hG_out_deriv
  have hH_out_deriv' : ∀ z, HasFDerivAt H_out (wirtingerCLM (a_out z) (μ_out z * a_out z)) z := by
    intro z
    have h := hH_out_deriv z
    rwa [antipodalBeltramiPushforward_antipodal hμ_out_zero z] at h
  -- Step 3: Bounds on `H_out '' closedBall 0 1` and `H_out 1`.
  have hH_out_ball : ∀ z ∈ closedBall (0 : ℂ) 1, ‖H_out z‖ ≤ R_in := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; simp [H_out, hR_in_pos.le]
    · have hz_le : ‖z‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hz
      have hinv_ge : 1 ≤ ‖z⁻¹‖ := by
        rw [norm_inv]; exact (one_le_inv₀ (norm_pos_iff.2 hz0)).2 hz_le
      have hlo := hF_out_lo z⁻¹ 0
      rw [sub_zero, ← hG_out_eq z⁻¹] at hlo
      have hg : g1 ≤ ‖G_out z⁻¹‖ :=
        min_rpow_le_of_le_add_rpow hα_pos hα_le hClo2.le one_pos (norm_nonneg _)
          (hinv_ge.trans hlo)
      rw [invertHomeomorphAtZero_of_ne_zero G_out hG_out0 hz0, norm_inv]
      exact (inv_le_inv₀ (hg1_pos.trans_le hg) hg1_pos).2 hg
  have hH_out_1_lo : (1 + C_up2)⁻¹ ≤ ‖H_out 1‖ := by
    rw [invertHomeomorphAtZero_of_ne_zero G_out hG_out0 one_ne_zero, inv_one, norm_inv]
    have hup := hF_out_up 1 0
    rw [sub_zero, norm_one, Real.one_rpow, mul_one, ← hG_out_eq 1] at hup
    have hG1_ne : G_out 1 ≠ 0 := fun h ↦ one_ne_zero (G_out.injective (h.trans hG_out0.symm))
    exact (inv_le_inv₀ (by linarith) (norm_pos_iff.2 hG1_ne)).2 hup
  have hH_out_1_hi : ‖H_out 1‖ ≤ R_in :=
    hH_out_ball 1 (by simp [mem_closedBall])
  -- Step 4: Inner Beltrami coefficient `lam` for `w_in = w ∘ H_out.symm`.
  let w := normalizedBeltramiHomeomorph hp2 hR hμ hsupp hcontr
  obtain ⟨a_w, _, _, hw_cd, _, hw_deriv, _⟩ :=
    smooth_normalizedBeltramiHomeomorph_c1 hp2 hR hμ hμ_sm hsupp hcontr
  let w_in : ℂ ≃ₜ ℂ := H_out.symm.trans w
  have hw_in_cd : ContDiff ℝ 1 w_in := hw_cd.comp hH_out_symm_cd
  let lam : ℂ → ℂ := fun η ↦
    let z := H_out.symm η
    (((1 - outerCutoff z) / (1 - outerCutoff z * ‖μ z‖ ^ 2) : ℝ) : ℂ) *
      μ z * (a_out z / conj (a_out z))
  have hdenom_pos : ∀ z, 0 < 1 - outerCutoff z * ‖μ z‖ ^ 2 := by
    intro z
    have h1 : outerCutoff z * ‖μ z‖ ^ 2 ≤ 1 * k ^ 2 := by
      have hsq : ‖μ z‖ ^ 2 ≤ k ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (μ z), hk.nonneg]) (hμ_le_k z)
      exact mul_le_mul (outerCutoff_le_one z) hsq (sq_nonneg _) zero_le_one
    have hk2 : k ^ 2 < 1 := by nlinarith [hk.nonneg, hk.lt_one]
    linarith
  have hlam_cont : Continuous lam := by
    have h1 : Continuous (fun η ↦ (1 - outerCutoff (H_out.symm η)) /
        (1 - outerCutoff (H_out.symm η) * ‖μ (H_out.symm η)‖ ^ 2)) :=
      (continuous_const.sub (contDiff_outerCutoff.continuous.comp H_out.symm.continuous)).div
        (continuous_const.sub ((contDiff_outerCutoff.continuous.comp H_out.symm.continuous).mul
          ((hμ_sm.continuous.comp H_out.symm.continuous).norm.pow 2)))
        (fun η ↦ (hdenom_pos (H_out.symm η)).ne')
    have h2 : Continuous (fun η ↦ a_out (H_out.symm η) / conj (a_out (H_out.symm η))) :=
      (ha_out_cont.comp H_out.symm.continuous).div
        (Complex.conjCLE.continuous.comp (ha_out_cont.comp H_out.symm.continuous))
        (fun η ↦ (map_ne_zero (starRingEnd ℂ)).2 (ha_out_ne (H_out.symm η)))
    exact ((Complex.continuous_ofReal.comp h1).mul
      (hμ_sm.continuous.comp H_out.symm.continuous)).mul h2
  have hlam_norm : ∀ η, ‖lam η‖ ≤ ‖μ (H_out.symm η)‖ := by
    intro η
    set z := H_out.symm η
    have hd_pos : 0 < 1 - outerCutoff z * ‖μ z‖ ^ 2 := hdenom_pos z
    have hnum_nn : 0 ≤ 1 - outerCutoff z := sub_nonneg.2 (outerCutoff_le_one z)
    have hfrac_le : (1 - outerCutoff z) / (1 - outerCutoff z * ‖μ z‖ ^ 2) ≤ 1 := by
      rw [div_le_one hd_pos]
      have hsq : ‖μ z‖ ^ 2 ≤ 1 := by
        have hlt : ‖μ z‖ < 1 := (hμ_le_k z).trans_lt hk.lt_one
        nlinarith [norm_nonneg (μ z)]
      nlinarith [outerCutoff_nonneg z]
    have ha_div : ‖a_out z / conj (a_out z)‖ = 1 := by
      rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (ha_out_ne z))]
    change ‖(((1 - outerCutoff z) / (1 - outerCutoff z * ‖μ z‖ ^ 2) : ℝ) : ℂ) * μ z *
      (a_out z / conj (a_out z))‖ ≤ ‖μ z‖
    simp only [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg hnum_nn hd_pos.le), ha_div, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) hfrac_le
  have hlam : IsGlobalBeltramiCoeff k lam := by
    rw [isGlobalBeltramiCoeff_iff]
    exact ⟨hk, hlam_cont.aestronglyMeasurable,
      Eventually.of_forall fun η ↦ (hlam_norm η).trans (hμ_le_k (H_out.symm η))⟩
  have hsupp_lam : support lam ⊆ closedBall 0 R_in := by
    intro η hη
    have hnot1 : outerCutoff (H_out.symm η) ≠ 1 := by
      intro heq
      apply hη
      simp [lam, heq]
    have hlt1 : ‖H_out.symm η‖ < 1 := by
      by_contra hge
      push Not at hge
      exact hnot1 (outerCutoff_eq_one_of_one_le hge)
    have hmem : H_out.symm η ∈ closedBall (0 : ℂ) 1 := by
      simpa [mem_closedBall, dist_zero_right] using hlt1.le
    have hle := hH_out_ball (H_out.symm η) hmem
    rw [H_out.apply_symm_apply] at hle
    simpa [mem_closedBall, dist_zero_right] using hle
  -- Step 5: Compute the Beltrami equation of `w_in` everywhere.
  have hμ_out_lt1 : ∀ z, ‖μ_out z‖ < 1 := fun z ↦ by
    have h1 : ‖μ_out z‖ ≤ ‖μ z‖ := by
      simp only [μ_out, norm_mul, Complex.norm_real, Real.norm_of_nonneg (outerCutoff_nonneg z)]
      exact mul_le_of_le_one_left (norm_nonneg _) (outerCutoff_le_one z)
    exact h1.trans_lt ((hμ_le_k z).trans_lt hk.lt_one)
  have hH_symm_deriv :=
    (c1_homeomorph_symm_of_wirtingerCLM hH_out_cd ha_out_ne hμ_out_lt1 hH_out_deriv').2
  have hw_in_bel : ∀ η, planarWirtingerDerivBar w_in η = lam η * planarWirtingerDeriv w_in η := by
    intro η
    set z := H_out.symm η
    let J : ℂ := (((1 - ‖μ_out z‖ ^ 2) * ‖a_out z‖ ^ 2 : ℝ) : ℂ)
    have hJ_pos : 0 < (1 - ‖μ_out z‖ ^ 2) * ‖a_out z‖ ^ 2 := by
      have h1 : 0 < 1 - ‖μ_out z‖ ^ 2 := by nlinarith [hμ_out_lt1 z, norm_nonneg (μ_out z)]
      have h2 : 0 < ‖a_out z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (ha_out_ne z))
      positivity
    have hJ_ne : J ≠ 0 := Complex.ofReal_ne_zero.2 hJ_pos.ne'
    have hd_inv : HasFDerivAt H_out.symm
        (wirtingerCLM (conj (a_out z) / J) (-(μ_out z * a_out z) / J)) η := by
      simpa [z, J, wirtingerCLE_symm_toContinuousLinearMap] using hH_symm_deriv η
    have hcomp : HasFDerivAt w_in
        ((wirtingerCLM (a_w z) (μ z * a_w z)).comp
          (wirtingerCLM (conj (a_out z) / J) (-(μ_out z * a_out z) / J))) η := by
      have hc : HasFDerivAt (w ∘ H_out.symm)
          ((wirtingerCLM (a_w z) (μ z * a_w z)).comp
            (wirtingerCLM (conj (a_out z) / J) (-(μ_out z * a_out z) / J))) η :=
        (hw_deriv z).comp η hd_inv
      exact hc
    rw [wirtingerCLM_comp] at hcomp
    rw [planarWirtingerDeriv_of_hasFDerivAt_wirtingerCLM hcomp,
      planarWirtingerDerivBar_of_hasFDerivAt_wirtingerCLM hcomp]
    have hconj_J : conj J = J := Complex.conj_ofReal _
    have hmul_conj : μ z * conj (μ z) = ((‖μ z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 : a_w z * (conj (a_out z) / J) + μ z * a_w z * conj (-(μ_out z * a_out z) / J) =
        (a_w z * conj (a_out z) / J) * (((1 - outerCutoff z * ‖μ z‖ ^ 2 : ℝ) : ℂ)) := by
      simp only [map_div₀, map_neg, map_mul, hconj_J, μ_out, Complex.conj_ofReal]
      push_cast
      have hcalc : μ z * a_w z * -((outerCutoff z : ℂ) * conj (μ z) * conj (a_out z)) / J =
          -(a_w z * conj (a_out z) / J) * ((outerCutoff z : ℂ) * (μ z * conj (μ z))) := by
        field_simp [hJ_ne]
      have hnorm_c : μ z * conj (μ z) = (‖μ z‖ : ℂ) ^ 2 := by
        simpa [Complex.ofReal_pow] using hmul_conj
      calc a_w z * (conj (a_out z) / J) +
            μ z * a_w z * (-((outerCutoff z : ℂ) * conj (μ z) * conj (a_out z)) / J)
          = a_w z * (conj (a_out z) / J) +
            μ z * a_w z * -((outerCutoff z : ℂ) * conj (μ z) * conj (a_out z)) / J := by ring
        _ = a_w z * (conj (a_out z) / J) +
            -(a_w z * conj (a_out z) / J) * ((outerCutoff z : ℂ) * (‖μ z‖ : ℂ) ^ 2) := by
            rw [hcalc, hnorm_c]
        _ = a_w z * conj (a_out z) / J * (1 - (outerCutoff z : ℂ) * (‖μ z‖ : ℂ) ^ 2) := by ring
    have h2 : a_w z * (-(μ_out z * a_out z) / J) +
        μ z * a_w z * conj (conj (a_out z) / J) =
        (a_w z * a_out z / J) * (((1 - outerCutoff z : ℝ) : ℂ) * μ z) := by
      simp only [map_div₀, Complex.conj_conj, hconj_J, μ_out]
      push_cast
      ring
    rw [h1, h2]
    have hd_ne : ((1 - outerCutoff z * ‖μ z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (hdenom_pos z).ne'
    have hca_ne : conj (a_out z) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 (ha_out_ne z)
    have hlam_eq : lam η =
        (((1 - outerCutoff z : ℝ) : ℂ) / ((1 - outerCutoff z * ‖μ z‖ ^ 2 : ℝ) : ℂ)) *
        μ z * (a_out z / conj (a_out z)) := by
      simp only [lam, z, Complex.ofReal_div]
    rw [hlam_eq]
    field_simp [hJ_ne, hd_ne, hca_ne]
  -- Step 6: Stoïlow factorization `w_in ∘ F_in.symm` is entire injective affine!
  let F_in := principalBeltramiHomeomorph hp2 hR_in_pos.le hlam hsupp_lam hcontr
  have hhol_on := stoilow_local_differentiableOn_comp_symm hp2 hR_in_pos.le hlam hsupp_lam hcontr
    (Ω := ⊤) (f := w_in) hw_in_cd.continuous.continuousOn
    (isACLOn_of_contDiffOn hw_in_cd.contDiffOn)
    (((hw_in_cd.continuous_fderiv one_ne_zero).norm.pow 2).locallyIntegrable.locallyIntegrableOn _)
    (Eventually.of_forall fun η ↦ hw_in_cd.differentiable one_ne_zero η)
    (Eventually.of_forall hw_in_bel)
  have hhol : Differentiable ℂ (w_in ∘ F_in.symm) := by
    rw [← differentiableOn_univ]
    have hsurj : (F_in : ℂ → ℂ) '' ((⊤ : TopologicalSpace.Opens ℂ) : Set ℂ) = univ := by
      simp [TopologicalSpace.Opens.coe_top]
    rwa [hsurj] at hhol_on
  obtain ⟨α_c, β_c, _, haff⟩ :=
    hhol.exists_eq_mul_add_of_injective (w_in.injective.comp F_in.symm.injective)
  have hH0 : H_out.symm 0 = 0 := by
    have : H_out 0 = 0 := invertHomeomorphAtZero_zero G_out hG_out0
    exact H_out.injective (by rw [H_out.apply_symm_apply, this])
  have hw0 : w 0 = 0 := normalizeHomeomorphZeroOne_zero _
  have hw1 : w 1 = 1 := normalizeHomeomorphZeroOne_one _
  have h0_eq : α_c * F_in 0 + β_c = 0 := by
    have h := (haff (F_in 0)).symm
    simpa [Function.comp_apply, w_in, hH0, hw0] using h
  have h1_eq : α_c * F_in (H_out 1) + β_c = 1 := by
    have h := (haff (F_in (H_out 1))).symm
    simpa [Function.comp_apply, w_in, hw1] using h
  have hD_ne : F_in (H_out 1) - F_in 0 ≠ 0 := by
    intro h0
    have h1 : H_out 1 = 0 := F_in.injective (sub_eq_zero.1 h0)
    have h2 : (1 : ℂ) = 0 :=
      H_out.injective (h1.trans (invertHomeomorphAtZero_zero G_out hG_out0).symm)
    exact one_ne_zero h2
  have hα_eq : α_c = (F_in (H_out 1) - F_in 0)⁻¹ := by
    have hsub : α_c * (F_in (H_out 1) - F_in 0) = 1 := by linear_combination h1_eq - h0_eq
    exact eq_inv_of_mul_eq_one_left hsub
  have hβ_eq : β_c = -α_c * F_in 0 := by linear_combination h0_eq
  have hfwd : ∀ z, w z = (F_in (H_out z) - F_in 0) / (F_in (H_out 1) - F_in 0) := by
    intro z
    have h := haff (F_in (H_out z))
    simp only [Function.comp_apply, F_in.symm_apply_apply, w_in, Homeomorph.trans_apply,
      H_out.symm_apply_apply] at h
    rw [h, hβ_eq, hα_eq]
    field_simp [hD_ne]
    ring
  have hinv : ∀ u, w.symm u = H_out.symm (F_in.symm (F_in 0 + (F_in (H_out 1) - F_in 0) * u)) := by
    intro u
    apply w.injective
    rw [w.apply_symm_apply, hfwd, H_out.apply_symm_apply, F_in.apply_symm_apply]
    field_simp [hD_ne]
    ring
  exact ⟨μ_tilde, hμt, hsupp_t, lam, hlam, hsupp_lam, hlam_cont, hμt_norm, hlam_norm,
    hF_out_disp, hF_out_up, hF_out_lo, ⟨hH_out_1_lo, hH_out_1_hi⟩, hfwd, hinv⟩

/-- **Uniform bounds and equicontinuity** for all `(0, 1)`-normalized smooth compactly supported
`k`-Beltrami diffeomorphisms `w` and their inverses `w.symm` on `closedBall 0 S`, with bounds and
moduli depending ONLY on `(k, S)` (independent of the support radius `R` of `μ`). -/
theorem exists_uniform_bounds_equicontinuous_smoothBeltrami {k : ℝ} (hk : IsBeltramiCoeff k)
    {S : ℝ} (hS : 0 ≤ S) :
    (∃ M > 0, ∀ (μ : ℂ → ℂ) (w : ℂ ≃ₜ ℂ) (a : ℂ → ℂ),
      IsGlobalBeltramiCoeff k μ → ContDiff ℝ ∞ μ → (∃ R ≥ 0, support μ ⊆ closedBall 0 R) →
      ContDiff ℝ 1 w → (∀ z, a z ≠ 0) →
      (∀ z, HasFDerivAt w (wirtingerCLM (a z) (μ z * a z)) z) → w 0 = 0 → w 1 = 1 →
      ∀ z ∈ closedBall (0 : ℂ) S, ‖w z‖ ≤ M ∧ ‖w.symm z‖ ≤ M) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ (μ : ℂ → ℂ) (w : ℂ ≃ₜ ℂ) (a : ℂ → ℂ),
      IsGlobalBeltramiCoeff k μ → ContDiff ℝ ∞ μ → (∃ R ≥ 0, support μ ⊆ closedBall 0 R) →
      ContDiff ℝ 1 w → (∀ z, a z ≠ 0) →
      (∀ z, HasFDerivAt w (wirtingerCLM (a z) (μ z * a z)) z) → w 0 = 0 → w 1 = 1 →
      ∀ z₁ ∈ closedBall (0 : ℂ) S, ∀ z₂ ∈ closedBall (0 : ℂ) S, ‖z₁ - z₂‖ < δ →
        ‖w z₁ - w z₂‖ < ε ∧ ‖w.symm z₁ - w.symm z₂‖ < ε) := by
  obtain ⟨p, hp2, _, hcontr_all⟩ := exists_beurlingLp_exponent_mul_norm_lt_one hk
  have : Fact (1 ≤ (p : ℝ≥0∞)) := fact_one_le_of_two_lt hp2
  have hcontr := hcontr_all
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (zero_lt_two.trans hp2)
  have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  let α : ℝ := 1 - 2 / (p : ℝ)
  have hα_pos : 0 < α := by
    simp only [α]; have : 2 / (p : ℝ) < 1 := (div_lt_one hp_pos).2 hp_gt2; linarith
  have hα_le : α ≤ 1 := by
    simp only [α]
    have : 0 ≤ 2 / (p : ℝ) := by positivity
    linarith
  obtain ⟨C_up2, C_lo2, M_2, R_in, hCup2, hClo2, hM2, hR_in, hfac⟩ :=
    exists_cutoff_factorization (p := p) hp2 hk hcontr
  obtain ⟨C_up_in, hCup_in, C_lo_in, hClo_in, _, _, hbi_in⟩ :=
    exists_biHolder_principalBeltramiMap (p := p) hp2 hk hR_in.le hcontr
  -- Uniform denominator bounds `0 < D_lo ≤ ‖F_in (H_out 1) - F_in 0‖ ≤ D_up`.
  let D_up : ℝ := R_in + C_up_in * R_in ^ α
  have hD_up_pos : 0 < D_up := by positivity
  let D_lo : ℝ := min 1 (((1 + C_up2)⁻¹ / (1 + C_lo_in)) ^ α⁻¹)
  have hD_lo_pos : 0 < D_lo := by
    refine lt_min one_pos (Real.rpow_pos_of_pos ?_ _)
    have h1 : 0 < 1 + C_up2 := by linarith
    have h2 : 0 < 1 + C_lo_in := by linarith
    positivity
  -- Apply `invertHomeomorphAtZero_bound_and_equicont` to `G_out` on `closedBall 0 S`,
  -- and to `G_out.symm` on `closedBall 0 R_η`.
  obtain ⟨⟨M_H, hMH_pos, hMH⟩, hH_eqc⟩ :=
    invertHomeomorphAtZero_bound_and_equicont (S := S) hα_pos hα_le (by positivity : 0 < 2 * M_2)
      hCup2 hClo2
  let R_η : ℝ := D_up * S + C_lo_in * (D_up * S) ^ α
  have hR_η_nn : 0 ≤ R_η := by
    have : 0 ≤ D_up * S := mul_nonneg hD_up_pos.le hS
    positivity
  obtain ⟨⟨M_Hi, hMHi_pos, hMHi⟩, hHi_eqc⟩ :=
    invertHomeomorphAtZero_bound_and_equicont (S := R_η) hα_pos hα_le (by positivity : 0 < 2 * M_2)
      hClo2 hCup2
  let M_fwd : ℝ := (M_H + C_up_in * M_H ^ α) / D_lo
  have hM_fwd_pos : 0 < M_fwd := by positivity
  -- Helper extracting the factorization and denominator bounds for any `w`.
  have hsetup : ∀ (μ : ℂ → ℂ) (w : ℂ ≃ₜ ℂ) (a : ℂ → ℂ),
      IsGlobalBeltramiCoeff k μ → ContDiff ℝ ∞ μ → (∃ R ≥ 0, support μ ⊆ closedBall 0 R) →
      ContDiff ℝ 1 w → (∀ z, a z ≠ 0) →
      (∀ z, HasFDerivAt w (wirtingerCLM (a z) (μ z * a z)) z) → w 0 = 0 → w 1 = 1 →
      ∃ (G_out F_in : ℂ ≃ₜ ℂ) (hG0 : G_out 0 = 0),
        let H_out := invertHomeomorphAtZero G_out hG0
        (∀ ζ, ‖G_out ζ - ζ‖ ≤ 2 * M_2) ∧
        (∀ ζ₁ ζ₂, ‖G_out ζ₁ - G_out ζ₂‖ ≤ ‖ζ₁ - ζ₂‖ + C_up2 * ‖ζ₁ - ζ₂‖ ^ α) ∧
        (∀ ζ₁ ζ₂, ‖ζ₁ - ζ₂‖ ≤ ‖G_out ζ₁ - G_out ζ₂‖ + C_lo2 * ‖G_out ζ₁ - G_out ζ₂‖ ^ α) ∧
        (∀ η₁ η₂, ‖F_in η₁ - F_in η₂‖ ≤ ‖η₁ - η₂‖ + C_up_in * ‖η₁ - η₂‖ ^ α) ∧
        (∀ η₁ η₂, ‖η₁ - η₂‖ ≤ ‖F_in η₁ - F_in η₂‖ + C_lo_in * ‖F_in η₁ - F_in η₂‖ ^ α) ∧
        D_lo ≤ ‖F_in (H_out 1) - F_in 0‖ ∧ ‖F_in (H_out 1) - F_in 0‖ ≤ D_up ∧
        (∀ z, w z = (F_in (H_out z) - F_in 0) / (F_in (H_out 1) - F_in 0)) ∧
        (∀ u, w.symm u = H_out.symm (F_in.symm (F_in 0 + (F_in (H_out 1) - F_in 0) * u))) := by
    intro μ w a hμ hμ_sm ⟨R, hR, hsupp⟩ hw_cd ha hw_deriv hw0 hw1
    obtain ⟨μ_tilde, hμt, hsupp_t, lam, hlam, hsupp_lam, _, _, _,
      hF_disp, hF_up, hF_lo, ⟨hH1_lo, hH1_hi⟩, hfwd, hinv⟩ := hfac hR hμ hμ_sm hsupp
    -- Identify `w = normalizedBeltramiHomeomorph hp2 hR hμ hsupp hcontr` by `C¹` uniqueness.
    let w₀ := normalizedBeltramiHomeomorph (p := p) hp2 hR hμ hsupp hcontr
    obtain ⟨a₀, _, ha₀, hw₀_cd, _, hw₀_deriv, _⟩ :=
      smooth_normalizedBeltramiHomeomorph_c1 (p := p) hp2 hR hμ hμ_sm hsupp hcontr
    have hμ_lt1 : ∀ z, ‖μ z‖ < 1 := fun z ↦
      (norm_le_of_continuous_isGlobalBeltramiCoeff hμ_sm.continuous hμ z).trans_lt hk.lt_one
    have hw_eq : w = w₀ :=
      c1_beltrami_eq_of_zero_one hw₀_cd ha₀ hμ_lt1 hw_deriv hw₀_deriv hw0 hw1
        (normalizeHomeomorphZeroOne_zero _) (normalizeHomeomorphZeroOne_one _)
    let F_out := principalBeltramiHomeomorph (p := p) hp2 (by norm_num : (0 : ℝ) ≤ 2)
      hμt hsupp_t hcontr
    let G_out : ℂ ≃ₜ ℂ := F_out.trans (Homeomorph.addRight (-F_out 0))
    have hG0 : G_out 0 = 0 := by simp [G_out]
    let H_out := invertHomeomorphAtZero G_out hG0
    let F_in := principalBeltramiHomeomorph (p := p) hp2 hR_in.le hlam hsupp_lam hcontr
    have hFin_bi := hbi_in hlam hsupp_lam
    have hFin_up : ∀ η₁ η₂, ‖F_in η₁ - F_in η₂‖ ≤ ‖η₁ - η₂‖ + C_up_in * ‖η₁ - η₂‖ ^ α :=
      fun η₁ η₂ ↦ by simpa [F_in, principalBeltramiHomeomorph_apply] using hFin_bi.2.1 η₁ η₂
    have hFin_lo : ∀ η₁ η₂, ‖η₁ - η₂‖ ≤ ‖F_in η₁ - F_in η₂‖ + C_lo_in * ‖F_in η₁ - F_in η₂‖ ^ α :=
      fun η₁ η₂ ↦ by simpa [F_in, principalBeltramiHomeomorph_apply] using hFin_bi.2.2 η₁ η₂
    have hG_disp : ∀ ζ, ‖G_out ζ - ζ‖ ≤ 2 * M_2 := fun ζ ↦ by
      have heq : G_out ζ - ζ = (F_out ζ - ζ) - (F_out 0 - 0) := by
        simp [G_out, sub_eq_add_neg]; ring
      rw [heq]
      linarith [norm_sub_le (F_out ζ - ζ) (F_out 0 - 0), hF_disp ζ, hF_disp 0]
    have hG_sub : ∀ ζ₁ ζ₂, G_out ζ₁ - G_out ζ₂ = F_out ζ₁ - F_out ζ₂ := fun ζ₁ ζ₂ ↦ by
      simp [G_out, sub_eq_add_neg]
    have hD_le : ‖F_in (H_out 1) - F_in 0‖ ≤ D_up := by
      have h1 := hFin_up (H_out 1) 0
      rw [sub_zero] at h1
      have hpow : ‖H_out 1‖ ^ α ≤ R_in ^ α := Real.rpow_le_rpow (norm_nonneg _) hH1_hi hα_pos.le
      nlinarith
    have hD_ge : D_lo ≤ ‖F_in (H_out 1) - F_in 0‖ := by
      have h1 := hFin_lo (H_out 1) 0
      rw [sub_zero] at h1
      exact min_rpow_le_of_le_add_rpow hα_pos hα_le hClo_in.le
        (inv_pos.2 (by linarith)) (norm_nonneg _) (hH1_lo.trans h1)
    refine ⟨G_out, F_in, hG0, hG_disp, fun ζ₁ ζ₂ ↦ ?_, fun ζ₁ ζ₂ ↦ ?_, hFin_up, hFin_lo,
      hD_ge, hD_le, fun z ↦ by rw [hw_eq]; exact hfwd z, fun u ↦ by rw [hw_eq]; exact hinv u⟩
    · rw [hG_sub]; exact hF_up ζ₁ ζ₂
    · rw [hG_sub]; exact hF_lo ζ₁ ζ₂
  -- Helper showing `H_out.symm = invertHomeomorphAtZero G_out.symm ...` satisfies the dual bounds.
  have hG_symm_eq : ∀ (G : ℂ ≃ₜ ℂ) (hG0 : G 0 = 0),
      let hG0' : G.symm 0 = 0 := G.injective (by rw [G.apply_symm_apply, hG0])
      (invertHomeomorphAtZero G hG0).symm = invertHomeomorphAtZero G.symm hG0' := by
    intro G hG0; ext η; rfl
  refine ⟨⟨max M_fwd M_Hi, lt_max_of_lt_left hM_fwd_pos, ?_⟩, ?_⟩
  · intro μ w a hμ hμ_sm hsupp hw_cd ha hw_deriv hw0 hw1 z hz
    obtain ⟨G_out, F_in, hG0, hG_disp, hG_up, hG_lo, hFin_up, hFin_lo,
      hD_ge, hD_le, hfwd, hinv⟩ := hsetup μ w a hμ hμ_sm hsupp hw_cd ha hw_deriv hw0 hw1
    let H_out := invertHomeomorphAtZero G_out hG0
    have hHz_le : ‖H_out z‖ ≤ M_H := hMH G_out hG0 hG_disp hG_up hG_lo z hz
    have hwf : ‖w z‖ ≤ M_fwd := by
      rw [hfwd z, norm_div]
      have hnum : ‖F_in (H_out z) - F_in 0‖ ≤ M_H + C_up_in * M_H ^ α := by
        have h1 := hFin_up (H_out z) 0
        rw [sub_zero] at h1
        have hpow := Real.rpow_le_rpow (norm_nonneg _) hHz_le hα_pos.le
        nlinarith
      exact div_le_div₀ (by positivity) hnum hD_lo_pos hD_ge
    have hwi : ‖w.symm z‖ ≤ M_Hi := by
      rw [hinv z, hG_symm_eq G_out hG0]
      set η := F_in.symm (F_in 0 + (F_in (H_out 1) - F_in 0) * z)
      have hη_mem : η ∈ closedBall (0 : ℂ) R_η := by
        simp only [mem_closedBall, dist_zero_right]
        have h1 := hFin_lo η 0
        rw [sub_zero, F_in.apply_symm_apply, add_sub_cancel_left] at h1
        have hz_le : ‖z‖ ≤ S := by simpa [mem_closedBall, dist_zero_right] using hz
        have hmul_le : ‖(F_in (H_out 1) - F_in 0) * z‖ ≤ D_up * S := by
          rw [norm_mul]; exact mul_le_mul hD_le hz_le (norm_nonneg _) hD_up_pos.le
        have hpow := Real.rpow_le_rpow (norm_nonneg _) hmul_le hα_pos.le
        nlinarith
      have hG0' : G_out.symm 0 = 0 := G_out.injective (by rw [G_out.apply_symm_apply, hG0])
      refine hMHi G_out.symm hG0' (fun u ↦ ?_) (fun u₁ u₂ ↦ ?_) (fun u₁ u₂ ↦ ?_) η hη_mem
      · simpa [norm_sub_rev] using hG_disp (G_out.symm u)
      · simpa using hG_lo (G_out.symm u₁) (G_out.symm u₂)
      · simpa using hG_up (G_out.symm u₁) (G_out.symm u₂)
    exact ⟨hwf.trans (le_max_left _ _), hwi.trans (le_max_right _ _)⟩
  · intro ε hε
    -- Forward modulus: choose `ε_H > 0` so `(ε_H + C_up_in * ε_H ^ α) / D_lo < ε`.
    let ε_H : ℝ := min (ε * D_lo / 3) ((ε * D_lo / (3 * C_up_in)) ^ α⁻¹)
    have hε_H_pos : 0 < ε_H :=
      lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
    obtain ⟨δ_fwd, hδ_fwd_pos, hδ_fwd⟩ := hH_eqc ε_H hε_H_pos
    -- Inverse modulus: get `δ_η` from `hHi_eqc ε`, then choose `δ_inv > 0` for `η(u)`.
    obtain ⟨δ_η, hδ_η_pos, hδ_η⟩ := hHi_eqc ε hε
    let δ_inv : ℝ := min (δ_η / (3 * D_up)) (((δ_η / (3 * C_lo_in)) ^ α⁻¹) / D_up)
    have hδ_inv_pos : 0 < δ_inv := by
      refine lt_min (by positivity) ?_
      have : 0 < (δ_η / (3 * C_lo_in)) ^ α⁻¹ := Real.rpow_pos_of_pos (by positivity) _
      positivity
    refine ⟨min δ_fwd δ_inv, lt_min hδ_fwd_pos hδ_inv_pos,
      fun μ w a hμ hμ_sm hsupp hw_cd ha hw_deriv hw0 hw1 z₁ hz₁ z₂ hz₂ hdiff ↦ ?_⟩
    obtain ⟨G_out, F_in, hG0, hG_disp, hG_up, hG_lo, hFin_up, hFin_lo,
      hD_ge, hD_le, hfwd, hinv⟩ := hsetup μ w a hμ hμ_sm hsupp hw_cd ha hw_deriv hw0 hw1
    let H_out := invertHomeomorphAtZero G_out hG0
    refine ⟨?_, ?_⟩
    · -- Forward equicontinuity.
      have hH_lt : ‖H_out z₁ - H_out z₂‖ < ε_H :=
        hδ_fwd G_out hG0 hG_disp hG_up hG_lo z₁ hz₁ z₂ hz₂
          (hdiff.trans_le (min_le_left δ_fwd δ_inv))
      have h1 : ‖H_out z₁ - H_out z₂‖ ≤ ε * D_lo / 3 :=
        hH_lt.le.trans (min_le_left _ _)
      have h2 : C_up_in * ‖H_out z₁ - H_out z₂‖ ^ α ≤ ε * D_lo / 3 := by
        have hle := Real.rpow_le_rpow (norm_nonneg _)
          (hH_lt.le.trans (min_le_right _ _)) hα_pos.le
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one] at hle
        have := mul_le_mul_of_nonneg_left hle hCup_in.le
        calc C_up_in * ‖H_out z₁ - H_out z₂‖ ^ α
            ≤ C_up_in * (ε * D_lo / (3 * C_up_in)) := this
          _ = ε * D_lo / 3 := by field_simp [hCup_in.ne']
      rw [hfwd z₁, hfwd z₂, ← sub_div, sub_sub_sub_cancel_right, norm_div]
      calc ‖F_in (H_out z₁) - F_in (H_out z₂)‖ / ‖F_in (H_out 1) - F_in 0‖
          ≤ (‖H_out z₁ - H_out z₂‖ + C_up_in * ‖H_out z₁ - H_out z₂‖ ^ α) / D_lo :=
            div_le_div₀ (by positivity) (hFin_up (H_out z₁) (H_out z₂)) hD_lo_pos hD_ge
        _ ≤ (2 / 3 * (ε * D_lo)) / D_lo := by gcongr; linarith
        _ = 2 / 3 * ε := by field_simp [hD_lo_pos.ne']
        _ < ε := by linarith
    · -- Inverse equicontinuity.
      rw [hinv z₁, hinv z₂, hG_symm_eq G_out hG0]
      set η₁ := F_in.symm (F_in 0 + (F_in (H_out 1) - F_in 0) * z₁)
      set η₂ := F_in.symm (F_in 0 + (F_in (H_out 1) - F_in 0) * z₂)
      have hη_mem : ∀ z ∈ closedBall (0 : ℂ) S,
          F_in.symm (F_in 0 + (F_in (H_out 1) - F_in 0) * z) ∈ closedBall (0 : ℂ) R_η := by
        intro z hz
        simp only [mem_closedBall, dist_zero_right]
        have h1 := hFin_lo (F_in.symm (F_in 0 + (F_in (H_out 1) - F_in 0) * z)) 0
        rw [sub_zero, F_in.apply_symm_apply, add_sub_cancel_left] at h1
        have hz_le : ‖z‖ ≤ S := by simpa [mem_closedBall, dist_zero_right] using hz
        have hmul_le : ‖(F_in (H_out 1) - F_in 0) * z‖ ≤ D_up * S := by
          rw [norm_mul]; exact mul_le_mul hD_le hz_le (norm_nonneg _) hD_up_pos.le
        have hpow := Real.rpow_le_rpow (norm_nonneg _) hmul_le hα_pos.le
        nlinarith
      have hη_diff : ‖η₁ - η₂‖ < δ_η := by
        have h1 := hFin_lo η₁ η₂
        rw [F_in.apply_symm_apply, F_in.apply_symm_apply] at h1
        have hsub : (F_in 0 + (F_in (H_out 1) - F_in 0) * z₁) -
            (F_in 0 + (F_in (H_out 1) - F_in 0) * z₂) =
            (F_in (H_out 1) - F_in 0) * (z₁ - z₂) := by ring
        rw [hsub, norm_mul] at h1
        have hlt_inv : ‖z₁ - z₂‖ < δ_inv := hdiff.trans_le (min_le_right δ_fwd δ_inv)
        have hDz_le1 : ‖F_in (H_out 1) - F_in 0‖ * ‖z₁ - z₂‖ ≤ δ_η / 3 := by
          have hle1 : ‖z₁ - z₂‖ ≤ δ_η / (3 * D_up) := hlt_inv.le.trans (min_le_left _ _)
          calc ‖F_in (H_out 1) - F_in 0‖ * ‖z₁ - z₂‖
              ≤ D_up * (δ_η / (3 * D_up)) :=
                mul_le_mul hD_le hle1 (norm_nonneg _) hD_up_pos.le
            _ = δ_η / 3 := by field_simp [hD_up_pos.ne']
        have hDz_le2 : C_lo_in * (‖F_in (H_out 1) - F_in 0‖ * ‖z₁ - z₂‖) ^ α ≤ δ_η / 3 := by
          have hle2 : ‖z₁ - z₂‖ ≤ ((δ_η / (3 * C_lo_in)) ^ α⁻¹) / D_up :=
            hlt_inv.le.trans (min_le_right _ _)
          have hprod : ‖F_in (H_out 1) - F_in 0‖ * ‖z₁ - z₂‖ ≤ (δ_η / (3 * C_lo_in)) ^ α⁻¹ := by
            calc ‖F_in (H_out 1) - F_in 0‖ * ‖z₁ - z₂‖
                ≤ D_up * (((δ_η / (3 * C_lo_in)) ^ α⁻¹) / D_up) :=
                  mul_le_mul hD_le hle2 (norm_nonneg _) hD_up_pos.le
              _ = (δ_η / (3 * C_lo_in)) ^ α⁻¹ := by field_simp [hD_up_pos.ne']
          have hpow := Real.rpow_le_rpow (by positivity) hprod hα_pos.le
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one] at hpow
          calc C_lo_in * (‖F_in (H_out 1) - F_in 0‖ * ‖z₁ - z₂‖) ^ α
              ≤ C_lo_in * (δ_η / (3 * C_lo_in)) := mul_le_mul_of_nonneg_left hpow hClo_in.le
            _ = δ_η / 3 := by field_simp [hClo_in.ne']
        linarith
      have hG0' : G_out.symm 0 = 0 := G_out.injective (by rw [G_out.apply_symm_apply, hG0])
      refine hδ_η G_out.symm hG0' (fun u ↦ ?_) (fun u₁ u₂ ↦ ?_) (fun u₁ u₂ ↦ ?_)
        η₁ (hη_mem z₁ hz₁) η₂ (hη_mem z₂ hz₂) hη_diff
      · simpa [norm_sub_rev] using hG_disp (G_out.symm u)
      · simpa using hG_lo (G_out.symm u₁) (G_out.symm u₂)
      · simpa using hG_up (G_out.symm u₁) (G_out.symm u₂)

end Complex.AhlforsBers

