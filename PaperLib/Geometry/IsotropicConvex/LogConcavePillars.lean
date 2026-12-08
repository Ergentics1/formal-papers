module

public import PaperLib.Geometry.IsotropicConvex.MeanNorm
public import PaperLib.Geometry.IsotropicConvex.SteinKernel
public import TauCeti.Probability.Concentration.Poincare.Constant

import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic
import TauCeti.Probability.Concentration.Poincare.Linear

/-!
# Quadratic-Form Variance Bounds, Third-Moment Bound, KLS, Banach–Mazur, and Flatness

Coordinate-free, proved under standard Lean axioms theory building on
`PaperLib.Geometry.IsotropicConvex.SteinKernel` and
`PaperLib.Geometry.IsotropicConvex.MeanNorm` for isotropic log-concave probability
measures and convex bodies on finite-dimensional real inner product spaces:

1. **Quadratic-form variance bounds and universal third-moment bound**:
   under `MeasureTheory.HasAnisotropicThinShellBound E 8`, every probabilistically isotropic
   log-concave probability measure $\mu$ satisfies
   $\mathrm{Var}_\mu(\langle A X, X\rangle) \le 8\,\|A\|_{\mathrm{HS}}^2$ for symmetric positive
   semidefinite $A \succeq 0$ (`HasAnisotropicThinShellBound.variance_inner_self_le_of_posSemidef`),
   $\mathrm{Var}_\mu(\langle A X, X\rangle) \le 16\,\|A\|_{\mathrm{HS}}^2$ for arbitrary symmetric
   $A$ (`HasAnisotropicThinShellBound.variance_inner_self_le_of_isSymmetric`), and consequently
   $\kappa_n \le 4$ (`HasAnisotropicThinShellBound.thirdMomentParam_le_four`).
2. **Poincaré and Kannan–Lovász–Simonovits (KLS) constants**:
   `MeasureTheory.klsConstantSq` built directly on `MeasureTheory.Measure.poincareConstant`, the
   Gaussian evaluation `MeasureTheory.poincareConstant_stdGaussian`, and Klartag's
   Lichnerowicz–KLS bridge predicate `MeasureTheory.HasKlartagKLSFromKappa`.
3. **Affine Banach–Mazur distance and Khinchine flatness**:
   `PaperLib.IsotropicConvex.affineBanachMazurDist` (with reflexivity
   `PaperLib.IsotropicConvex.affineBanachMazurDist_self` and lower bound
   `PaperLib.IsotropicConvex.one_le_affineBanachMazurDist`), `ConvexBody.latticeWidth`,
   `ConvexBody.flatnessConstant`, and the canonical (under standard Lean axioms) external-pillar
   interfaces `ConvexBody.HasBizeulKlartagBanachMazurBound` and
   `ConvexBody.HasBLPSFlatnessFromMMStar`, accompanied by unconditional 1D witnesses.

## Main declarations

- `MeasureTheory.HasAnisotropicThinShellBound.variance_inner_self_le_of_posSemidef`,
  `MeasureTheory.HasAnisotropicThinShellBound.variance_inner_self_le_of_isSymmetric`,
  `MeasureTheory.HasAnisotropicThinShellBound.thirdMomentParam_le_four`.
- `MeasureTheory.poincareConstant_stdGaussian`,
  `MeasureTheory.klsConstantSq`, `MeasureTheory.le_klsConstantSq`,
  `MeasureTheory.HasKlartagKLSFromKappa`.
- `PaperLib.IsotropicConvex.affineBanachMazurDist`,
  `PaperLib.IsotropicConvex.affineBanachMazurDist_self`,
  `PaperLib.IsotropicConvex.one_le_affineBanachMazurDist`,
  `ConvexBody.latticeWidth`, `ConvexBody.flatnessConstant`.
- `ConvexBody.HasBizeulKlartagBanachMazurBound`,
  `ConvexBody.HasBLPSFlatnessFromMMStar`.
- Witness: `ConvexBody.latticeWidth_Icc_finOne`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

/-! ### 1. Quadratic-Form Variance Bounds and Dimension-Free Bound on $\kappa_n$ -/

namespace MeasureTheory

section QuadraticVariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma memLp_two_inner_self_of_isLogConcave {μ : Measure E} (hlc : IsLogConcaveMeasure μ)
    (A : E →ₗ[ℝ] E) : MemLp (fun x : E ↦ ⟪A x, x⟫) 2 μ := by
  let Ac : E →L[ℝ] E := A.toContinuousLinearMap
  have hcont : Continuous (fun x : E ↦ ⟪A x, x⟫) := Ac.continuous.inner continuous_id
  rw [← integrable_norm_rpow_iff hcont.aestronglyMeasurable two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine ((hlc.integrable_norm_pow 4).const_mul (‖Ac‖ ^ 2)).mono'
    (hcont.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
  have hle : |⟪A x, x⟫| ≤ ‖Ac‖ * ‖x‖ ^ 2 := by
    calc |⟪A x, x⟫| ≤ ‖Ac x‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖Ac‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (Ac.le_opNorm x) (norm_nonneg x)
      _ = ‖Ac‖ * ‖x‖ ^ 2 := by ring
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
  linarith [sq_abs ⟪A x, x⟫]

/-- **Positive-semidefinite quadratic-form variance bound**: under
`HasAnisotropicThinShellBound E 8`, for every probabilistically isotropic log-concave probability
measure $\mu$ on $E$ and every symmetric positive-semidefinite endomorphism $A \succeq 0$,
$\mathrm{Var}_\mu(\langle A X, X\rangle) \le 8\,\|A\|_{\mathrm{HS}}^2$. -/
theorem HasAnisotropicThinShellBound.variance_inner_self_le_of_posSemidef
    (hTS : HasAnisotropicThinShellBound E 8) {μ : Measure E}
    (hlc : IsLogConcaveMeasure μ) (hiso : IsProbIsotropicMeasure μ)
    {A : E →ₗ[ℝ] E} (hAsym : A.IsSymmetric) (hApos : ∀ x, 0 ≤ ⟪A x, x⟫) :
    variance (fun x ↦ ⟪A x, x⟫) μ ≤ 8 * A.hsNormSq := by
  have := hlc.isProbabilityMeasure
  set d := Module.finrank ℝ E with hd_def
  have hposDef_case : ∀ (B : E →ₗ[ℝ] E), B.IsSymmetric → (∀ x, x ≠ 0 → 0 < ⟪B x, x⟫) →
      variance (fun x ↦ ⟪B x, x⟫) μ ≤ 8 * B.hsNormSq := by
    intro B hBsym hBpd
    let bB : OrthonormalBasis (Fin d) ℝ E := hBsym.eigenvectorBasis rfl
    let μB : Fin d → ℝ := fun i ↦ Real.sqrt (hBsym.eigenvalues rfl i)
    have hμB_pos (i : Fin d) : 0 < μB i := by
      refine Real.sqrt_pos.mpr ?_
      have hb_ne : (bB i : E) ≠ 0 := fun h0 ↦ by
        have := bB.orthonormal.1 i; simp [h0] at this
      have h1 := hBpd (bB i) hb_ne
      rw [hBsym.apply_eigenvectorBasis rfl i, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, bB.orthonormal.1 i, one_pow, mul_one] at h1
      exact h1
    let S : E ≃ₗ[ℝ] E := bB.toBasis.equiv
      (bB.toBasis.unitsSMul fun i ↦ Units.mk0 (μB i) (hμB_pos i).ne') (Equiv.refl _)
    have hSb (i : Fin d) : S (bB i) = μB i • bB i := by
      change (bB.toBasis.equiv _ (Equiv.refl _)) (bB.toBasis i) = _
      rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.unitsSMul_apply]
      simp [Units.smul_def]
    have hS_sym : S.toLinearMap.IsSymmetric := fun x y ↦ by
      rw [← bB.sum_repr' x, ← bB.sum_repr' y, map_sum, map_sum, sum_inner]
      simp_rw [inner_sum, sum_inner]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_smul, LinearEquiv.coe_toLinearMap, hSb, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      by_cases hij : i = j
      · subst hij; ring
      · rw [bB.orthonormal.2 (Ne.symm hij)]; ring
    have hS_sq : S.toLinearMap ∘ₗ S.toLinearMap = B := by
      apply bB.toBasis.ext; intro i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, OrthonormalBasis.coe_toBasis,
        hSb, map_smul, smul_smul]
      rw [hBsym.apply_eigenvectorBasis rfl i]
      congr 1
      exact Real.mul_self_sqrt (le_of_lt (Real.sqrt_pos.mp (hμB_pos i)))
    have hquad_eq : (fun x : E ↦ ⟪B x, x⟫) = (fun y : E ↦ ‖y‖ ^ 2) ∘ S := by
      ext x
      simp only [Function.comp_apply, ← real_inner_self_eq_norm_sq]
      change ⟪B x, x⟫ = ⟪S.toLinearMap x, S.toLinearMap x⟫
      rw [← hS_sym (S.toLinearMap x) x, ← LinearMap.comp_apply, hS_sq]
    have hlcS : IsLogConcaveMeasure (μ.map S) := hlc.map_linearEquiv S
    have hcentS : IsCenteredMeasure (μ.map S) := hiso.isCenteredMeasure.map_linearMap S.toLinearMap
    have hcovS : measureCovarianceOp (μ.map S) = B := by
      change measureCovarianceOp (μ.map S.toLinearMap) = B
      rw [measureCovarianceOp_map_linearMap hiso.memLp_two_id S.toLinearMap,
        hiso.measureCovarianceOp_eq_id, LinearMap.id_comp, hS_sym.adjoint_eq, hS_sq]
    have hmeasS : AEMeasurable (S : E → E) μ :=
      S.toContinuousLinearEquiv.continuous.measurable.aemeasurable
    rw [hquad_eq, ← variance_map (X := fun y : E ↦ ‖y‖ ^ 2)
      (continuous_norm.pow 2).measurable.aemeasurable hmeasS, ← hcovS]
    exact hTS (μ.map S) hlcS hcentS
  have hmemA := memLp_two_inner_self_of_isLogConcave hlc A
  have hmemN : MemLp (fun x : E ↦ ‖x‖ ^ 2) 2 μ := by
    simpa [real_inner_self_eq_norm_sq] using memLp_two_inner_self_of_isLogConcave hlc LinearMap.id
  have hstep : ∀ ε : ℝ, 0 < ε →
      variance (fun x : E ↦ ⟪A x, x⟫ + ε * ‖x‖ ^ 2) μ ≤ 8 * (A + ε • LinearMap.id).hsNormSq := by
    intro ε hε
    let B : E →ₗ[ℝ] E := A + ε • LinearMap.id
    have hBsym : B.IsSymmetric := fun x y ↦ by
      simp only [B, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_left,
        inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hAsym x y]
    have hBpd : ∀ x : E, x ≠ 0 → 0 < ⟪B x, x⟫ := fun x hx ↦ by
      simp only [B, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_left,
        inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      linarith [hApos x, mul_pos hε (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))]
    have hfn : (fun x : E ↦ ⟪A x, x⟫ + ε * ‖x‖ ^ 2) = fun x ↦ ⟪B x, x⟫ := by
      ext x; simp [B, inner_add_left, inner_smul_left]
    rw [hfn]
    exact hposDef_case B hBsym hBpd
  let φ : ℝ → ℝ := fun ε ↦
    variance (fun x : E ↦ ⟪A x, x⟫) μ +
      2 * ε * covariance (fun x : E ↦ ⟪A x, x⟫) (fun x : E ↦ ‖x‖ ^ 2) μ +
      ε ^ 2 * variance (fun x : E ↦ ‖x‖ ^ 2) μ
  let ψ : ℝ → ℝ := fun ε ↦
    8 * LinearMap.trace ℝ E (A ∘ₗ A) + 16 * ε * LinearMap.trace ℝ E A + 8 * ε ^ 2 * (d : ℝ)
  have hφ_eq (ε : ℝ) : variance (fun x : E ↦ ⟪A x, x⟫ + ε * ‖x‖ ^ 2) μ = φ ε := by
    have hadd := variance_add hmemA (hmemN.const_mul ε)
    have hcov : covariance (fun x : E ↦ ⟪A x, x⟫) (fun x : E ↦ ε * ‖x‖ ^ 2) μ =
        ε * covariance (fun x : E ↦ ⟪A x, x⟫) (fun x : E ↦ ‖x‖ ^ 2) μ :=
      covariance_const_mul_right ε
    have hv : variance (fun x : E ↦ ε * ‖x‖ ^ 2) μ = ε ^ 2 * variance (fun x : E ↦ ‖x‖ ^ 2) μ :=
      variance_const_mul ε _ _
    change variance ((fun x : E ↦ ⟪A x, x⟫) + (fun x : E ↦ ε * ‖x‖ ^ 2)) μ = φ ε
    rw [hadd, hcov, hv]
    dsimp [φ]; ring
  have hψ_eq (ε : ℝ) : 8 * (A + ε • LinearMap.id).hsNormSq = ψ ε := by
    have hBsym : (A + ε • LinearMap.id).IsSymmetric := fun x y ↦ by
      simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hAsym x y]
    rw [LinearMap.hsNormSq_of_isSymmetric hBsym]
    have hexp : (A + ε • LinearMap.id) ∘ₗ (A + ε • LinearMap.id) =
        (A ∘ₗ A + (2 * ε) • A) + (ε ^ 2) • (LinearMap.id : E →ₗ[ℝ] E) := by
      ext x; simp [LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul]
      module
    rw [hexp, map_add, map_add, map_smul, map_smul, LinearMap.trace_id, ← hd_def]
    simp only [smul_eq_mul, ψ]; ring
  have htend_φ : Tendsto φ (𝓝[>] 0) (𝓝 (variance (fun x : E ↦ ⟪A x, x⟫) μ)) := by
    have hc : Continuous φ := by unfold φ; fun_prop
    have h0 : φ 0 = variance (fun x : E ↦ ⟪A x, x⟫) μ := by simp [φ]
    rw [← h0]
    exact (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have htend_ψ : Tendsto ψ (𝓝[>] 0) (𝓝 (8 * A.hsNormSq)) := by
    have hc : Continuous ψ := by unfold ψ; fun_prop
    rw [LinearMap.hsNormSq_of_isSymmetric hAsym]
    have h0 : ψ 0 = 8 * LinearMap.trace ℝ E (A ∘ₗ A) := by simp [ψ]
    rw [← h0]
    exact (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto htend_φ htend_ψ ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← hφ_eq ε, ← hψ_eq ε]
  exact hstep ε hε

/-- **General symmetric quadratic-form variance bound**: under
`HasAnisotropicThinShellBound E 8`, for every probabilistically isotropic log-concave probability
measure $\mu$ on $E$ and every symmetric endomorphism $A$,
$\mathrm{Var}_\mu(\langle A X, X\rangle) \le 16\,\|A\|_{\mathrm{HS}}^2$. -/
theorem HasAnisotropicThinShellBound.variance_inner_self_le_of_isSymmetric
    (hTS : HasAnisotropicThinShellBound E 8) {μ : Measure E}
    (hlc : IsLogConcaveMeasure μ) (hiso : IsProbIsotropicMeasure μ)
    {A : E →ₗ[ℝ] E} (hAsym : A.IsSymmetric) :
    variance (fun x ↦ ⟪A x, x⟫) μ ≤ 16 * A.hsNormSq := by
  have := hlc.isProbabilityMeasure
  set d := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ E := hAsym.eigenvectorBasis rfl
  let lam : Fin d → ℝ := hAsym.eigenvalues rfl
  let Apos : E →ₗ[ℝ] E :=
    { toFun := fun x ↦ ∑ i, (max (lam i) 0 * ⟪b i, x⟫) • b i
      map_add' := fun x y ↦ by
        simp_rw [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp_rw [inner_smul_right, RingHom.id_apply,
          show ∀ i, max (lam i) 0 * (c * ⟪b i, x⟫) = c * (max (lam i) 0 * ⟪b i, x⟫)
            from fun _ ↦ by ring, mul_smul, ← Finset.smul_sum] }
  let Aneg : E →ₗ[ℝ] E :=
    { toFun := fun x ↦ ∑ i, (max (-lam i) 0 * ⟪b i, x⟫) • b i
      map_add' := fun x y ↦ by
        simp_rw [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp_rw [inner_smul_right, RingHom.id_apply,
          show ∀ i, max (-lam i) 0 * (c * ⟪b i, x⟫) = c * (max (-lam i) 0 * ⟪b i, x⟫)
            from fun _ ↦ by ring, mul_smul, ← Finset.smul_sum] }
  have hApos_b (i : Fin d) : Apos (b i) = max (lam i) 0 • b i := by
    change (∑ j, (max (lam j) 0 * ⟪b j, b i⟫) • b j) = _
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    · intro j _ hji; simp [b.orthonormal.2 hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hAneg_b (i : Fin d) : Aneg (b i) = max (-lam i) 0 • b i := by
    change (∑ j, (max (-lam j) 0 * ⟪b j, b i⟫) • b j) = _
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    · intro j _ hji; simp [b.orthonormal.2 hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hAb (i : Fin d) : A (b i) = lam i • b i := by
    simp [b, lam]
  have hsplit : A = Apos - Aneg := by
    apply b.toBasis.ext; intro i
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.sub_apply, hApos_b, hAneg_b, ← sub_smul, hAb]
    congr 1
    rcases le_total 0 (lam i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hdiag (w : Fin d → ℝ) (L : E →ₗ[ℝ] E) (hLb : ∀ i, L (b i) = w i • b i) :
      L.IsSymmetric ∧ ((∀ i, 0 ≤ w i) → ∀ x, 0 ≤ ⟪L x, x⟫) ∧
        L.hsNormSq = ∑ i, (w i) ^ 2 := by
    refine ⟨fun x y ↦ ?_, fun hw x ↦ ?_, ?_⟩
    · rw [← b.sum_repr' x, ← b.sum_repr' y, map_sum, map_sum, sum_inner]
      simp_rw [inner_sum, sum_inner]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_smul, hLb, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      by_cases hij : i = j
      · subst hij; ring
      · rw [b.orthonormal.2 (Ne.symm hij)]; ring
    · rw [← b.sum_repr' x, map_sum, sum_inner]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [map_smul, hLb, smul_smul, inner_smul_left, RCLike.conj_to_real]
      simp_rw [inner_sum, real_inner_smul_right]
      rw [Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
        nlinarith [sq_nonneg ⟪b i, x⟫, hw i]
      · intro j _ hji; simp [b.orthonormal.2 (Ne.symm hji)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [L.hsNormSq_eq_sum_sq_basis b]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hLb i, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, sq_abs]
  obtain ⟨hpos_sym, hpos_nn, hpos_hs⟩ := hdiag _ Apos hApos_b
  obtain ⟨hneg_sym, hneg_nn, hneg_hs⟩ := hdiag _ Aneg hAneg_b
  obtain ⟨_, _, hA_hs⟩ := hdiag lam A hAb
  have hv_pos := hTS.variance_inner_self_le_of_posSemidef hlc hiso hpos_sym
    (hpos_nn fun _ ↦ le_max_right _ _)
  have hv_neg := hTS.variance_inner_self_le_of_posSemidef hlc hiso hneg_sym
    (hneg_nn fun _ ↦ le_max_right _ _)
  have hvar_sub : variance (fun x : E ↦ ⟪A x, x⟫) μ ≤
      2 * variance (fun x : E ↦ ⟪Apos x, x⟫) μ + 2 * variance (fun x : E ↦ ⟪Aneg x, x⟫) μ := by
    have hfn : (fun x : E ↦ ⟪A x, x⟫) =
        (fun x : E ↦ ⟪Apos x, x⟫) - (fun x : E ↦ ⟪Aneg x, x⟫) := by
      ext x; rw [hsplit]; simp [sub_eq_add_neg, inner_add_left]
    have hsum_nn : 0 ≤ variance ((fun x : E ↦ ⟪Apos x, x⟫) + (fun x : E ↦ ⟪Aneg x, x⟫)) μ :=
      variance_nonneg _ _
    have hm1 := memLp_two_inner_self_of_isLogConcave hlc Apos
    have hm2 := memLp_two_inner_self_of_isLogConcave hlc Aneg
    have hv1 := variance_add hm1 hm2
    have hv2 := variance_sub hm1 hm2
    rw [hfn]
    linarith
  have hhs_sum : Apos.hsNormSq + Aneg.hsNormSq = A.hsNormSq := by
    rw [hpos_hs, hneg_hs, hA_hs, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases le_total 0 (lam i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  linarith

end QuadraticVariance

/-- **Dimension-free bound on the third-moment parameter**: under
`HasAnisotropicThinShellBound (EuclideanSpace ℝ (Fin n)) 8`, one has `thirdMomentParam n ≤ 4`
(equivalently $\kappa_n^2 \le 16$). -/
theorem HasAnisotropicThinShellBound.thirdMomentParam_le_four {n : ℕ}
    (hTS : HasAnisotropicThinShellBound (EuclideanSpace ℝ (Fin n)) 8) :
    thirdMomentParam n ≤ 4 := by
  rw [thirdMomentParam_def]
  refine iSup₂_le fun μ hlc ↦ iSup_le fun hiso ↦ iSup₂_le fun θ hθ ↦ ?_
  have := hlc.isProbabilityMeasure
  let B := thirdMomentMatrix μ θ
  have hBsym : B.IsSymmetric := thirdMomentMatrix_isSymmetric μ θ
  have hident := hsNormSq_thirdMomentMatrix_eq_integral (hlc.memLp_id_nat 3) θ
  have hmean_θ : ∫ x, ⟪x, θ⟫ ∂μ = 0 := hiso.isCenteredMeasure.integral_inner θ
  have hmem_θ : MemLp (fun x ↦ ⟪x, θ⟫) 2 μ := by
    simpa [real_inner_comm] using (hlc.memLp_id_nat 2).const_inner θ
  have hmem_B := memLp_two_inner_self_of_isLogConcave hlc B
  have hcov_eq : B.hsNormSq = covariance (fun x ↦ ⟪x, θ⟫) (fun x ↦ ⟪B x, x⟫) μ := by
    rw [covariance_eq_sub hmem_θ hmem_B, hmean_θ, zero_mul, sub_zero]
    exact hident
  have hvar_θ : variance (fun x ↦ ⟪x, θ⟫) μ = 1 := by
    rw [variance_eq_sub hmem_θ, hmean_θ]
    simpa [Pi.mul_apply, sq, hθ] using hiso.2.2 θ
  have hvar_B : variance (fun x ↦ ⟪B x, x⟫) μ ≤ 16 * B.hsNormSq :=
    hTS.variance_inner_self_le_of_isSymmetric hlc hiso hBsym
  have hcs_cov : (covariance (fun x ↦ ⟪x, θ⟫) (fun x ↦ ⟪B x, x⟫) μ) ^ 2 ≤
      variance (fun x ↦ ⟪x, θ⟫) μ * variance (fun x ↦ ⟪B x, x⟫) μ := by
    set C_uv := covariance (fun x ↦ ⟪x, θ⟫) (fun x ↦ ⟪B x, x⟫) μ
    have hq := variance_nonneg (fun x ↦ (-C_uv) * ⟪x, θ⟫ + ⟪B x, x⟫) μ
    have hexp : variance (fun x ↦ (-C_uv) * ⟪x, θ⟫ + ⟪B x, x⟫) μ =
        C_uv ^ 2 * variance (fun x ↦ ⟪x, θ⟫) μ - 2 * C_uv ^ 2 +
          variance (fun x ↦ ⟪B x, x⟫) μ := by
      change variance ((fun x ↦ (-C_uv) * ⟪x, θ⟫) + (fun x ↦ ⟪B x, x⟫)) μ = _
      rw [variance_add (hmem_θ.const_mul (-C_uv)) hmem_B, variance_const_mul,
        covariance_const_mul_left]
      dsimp [C_uv]; ring
    rw [hexp, hvar_θ] at hq
    rw [hvar_θ, one_mul]
    linarith
  rw [← hcov_eq, hvar_θ, one_mul] at hcs_cov
  have hnn := B.hsNormSq_nonneg
  have h16 : B.hsNormSq ≤ 16 := by nlinarith
  have hle4 : Real.sqrt B.hsNormSq ≤ 4 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; exact h16⟩
  exact (ENNReal.ofReal_le_ofReal hle4).trans_eq (by norm_num)

/-! ### 2. Poincaré Constant, KLS Constant $\Psi_n^2$, and Klartag's KLS Bound -/

/-- On any nontrivial finite-dimensional real inner product space, the optimal Poincaré constant of
`stdGaussian E` is $1$. -/
@[simp, grind =]
theorem poincareConstant_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] : (stdGaussian E).poincareConstant = 1 := by
  refine le_antisymm ?_ ?_
  · exact ((TauCeti.Probability.poincareInequality_stdGaussian E).poincareConstant_le).trans_eq
      ENNReal.coe_one
  · exact Measure.le_poincareConstant fun C hC ↦ by
      exact_mod_cast (TauCeti.Probability.poincareInequality_stdGaussian_iff E).mp hC

/-- The **Kannan–Lovász–Simonovits (KLS) constant** $\Psi_n^2 \in [0, \infty]$: the supremum of
`μ.poincareConstant` over all probabilistically isotropic log-concave probability measures $\mu$ on
`EuclideanSpace ℝ (Fin n)`. -/
def klsConstantSq (n : ℕ) : ℝ≥0∞ :=
  ⨆ (μ : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsLogConcaveMeasure μ)
    (_ : IsProbIsotropicMeasure μ), μ.poincareConstant

/-- Definitional unfolding of `MeasureTheory.klsConstantSq`. -/
theorem klsConstantSq_def (n : ℕ) :
    klsConstantSq n =
      ⨆ (μ : Measure (EuclideanSpace ℝ (Fin n))) (_ : IsLogConcaveMeasure μ)
        (_ : IsProbIsotropicMeasure μ), μ.poincareConstant := rfl

/-- Any probabilistically isotropic log-concave probability measure bounds `klsConstantSq n` from
below. -/
theorem le_klsConstantSq {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hlc : IsLogConcaveMeasure μ) (hiso : IsProbIsotropicMeasure μ) :
    μ.poincareConstant ≤ klsConstantSq n :=
  le_iSup_of_le μ (le_iSup_of_le hlc (le_iSup_of_le hiso le_rfl))

/-- For every positive dimension $n > 0$, `1 ≤ klsConstantSq n` (witnessed by `stdGaussian`). -/
theorem one_le_klsConstantSq {n : ℕ} (hn : 0 < n) : 1 ≤ klsConstantSq n := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  calc (1 : ℝ≥0∞)
      = (stdGaussian (EuclideanSpace ℝ (Fin n))).poincareConstant :=
        (poincareConstant_stdGaussian _).symm
    _ ≤ klsConstantSq n :=
        le_klsConstantSq (isLogConcaveMeasure_stdGaussian _) (isProbIsotropicMeasure_stdGaussian _)

/-- **Klartag's Lichnerowicz–KLS bound from the third-moment parameter**: there exists a universal
constant $C > 0$ such that for every dimension $n \ge 2$ and every $\kappa \ge 1$ with
`thirdMomentParam n ≤ ENNReal.ofReal κ`,
$\Psi_n^2 \le C \sqrt{\kappa^2 \log n}$ (yielding $\Psi_n \le C' (\log n)^{1/4}$ once
`thirdMomentParam n ≤ 4`). -/
def HasKlartagKLSFromKappa : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ κ : ℝ, 1 ≤ κ →
    thirdMomentParam n ≤ ENNReal.ofReal κ →
    klsConstantSq n ≤ ENNReal.ofReal (C * Real.sqrt (κ ^ 2 * Real.log n))

/-- Definitional unfolding of `MeasureTheory.HasKlartagKLSFromKappa`. -/
theorem hasKlartagKLSFromKappa_def :
    HasKlartagKLSFromKappa ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ κ : ℝ, 1 ≤ κ →
        thirdMomentParam n ≤ ENNReal.ofReal κ →
        klsConstantSq n ≤ ENNReal.ofReal (C * Real.sqrt (κ ^ 2 * Real.log n)) := Iff.rfl

end MeasureTheory

/-! ### 3. Affine Banach–Mazur Distance and Khinchine Flatness -/

namespace PaperLib.IsotropicConvex

section BanachMazurGeneral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **affine Banach–Mazur distance** $d_{\mathrm{BM}}(K, L) \in [1, \infty]$ between two convex
bodies $K, L \subseteq E$:
$$d_{\mathrm{BM}}(K, L) = \inf\{\lambda \ge 1 \mid \exists T \in \mathrm{GL}(E),\ x, y \in E,\
  x + T(K) \subseteq y + L \subseteq \lambda \cdot (x + T(K))\}.$$ -/
def affineBanachMazurDist (K L : ConvexBody E) : ℝ≥0∞ :=
  ⨅ (lam : ℝ) (_ : 1 ≤ lam) (T : E ≃ₗ[ℝ] E) (x : E) (y : E)
    (_ : x +ᵥ ((T : E → E) '' (K : Set E)) ⊆ y +ᵥ (L : Set E))
    (_ : y +ᵥ (L : Set E) ⊆ lam • (x +ᵥ ((T : E → E) '' (K : Set E)))),
    ENNReal.ofReal lam

/-- Definitional unfolding of `PaperLib.IsotropicConvex.affineBanachMazurDist`. -/
theorem affineBanachMazurDist_def (K L : ConvexBody E) :
    affineBanachMazurDist K L =
      ⨅ (lam : ℝ) (_ : 1 ≤ lam) (T : E ≃ₗ[ℝ] E) (x : E) (y : E)
        (_ : x +ᵥ ((T : E → E) '' (K : Set E)) ⊆ y +ᵥ (L : Set E))
        (_ : y +ᵥ (L : Set E) ⊆ lam • (x +ᵥ ((T : E → E) '' (K : Set E)))),
        ENNReal.ofReal lam := rfl

/-- The affine Banach–Mazur distance is always at least $1$. -/
theorem one_le_affineBanachMazurDist (K L : ConvexBody E) :
    1 ≤ affineBanachMazurDist K L := by
  rw [affineBanachMazurDist_def]
  refine le_iInf₂ fun lam hlam ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦
    le_iInf fun _ ↦ le_iInf fun _ ↦ ?_
  simpa using ENNReal.ofReal_le_ofReal hlam

/-- Reflexivity of the affine Banach–Mazur distance: `affineBanachMazurDist K K = 1`. -/
@[simp, grind =]
theorem affineBanachMazurDist_self (K : ConvexBody E) :
    affineBanachMazurDist K K = 1 := by
  refine le_antisymm ?_ (one_le_affineBanachMazurDist K K)
  rw [affineBanachMazurDist_def]
  have himg : ((LinearEquiv.refl ℝ E : E ≃ₗ[ℝ] E) : E → E) '' (K : Set E) = (K : Set E) := by
    ext x; simp
  have h1 : (0 : E) +ᵥ (((LinearEquiv.refl ℝ E : E ≃ₗ[ℝ] E) : E → E) '' (K : Set E)) ⊆
      (0 : E) +ᵥ (K : Set E) := by rw [himg]
  have h2 : (0 : E) +ᵥ (K : Set E) ⊆
      (1 : ℝ) • ((0 : E) +ᵥ (((LinearEquiv.refl ℝ E : E ≃ₗ[ℝ] E) : E → E) '' (K : Set E))) := by
    rw [himg, one_smul]
  exact (iInf_le_of_le (1 : ℝ) (iInf_le_of_le le_rfl (iInf_le_of_le (LinearEquiv.refl ℝ E)
    (iInf_le_of_le (0 : E) (iInf_le_of_le (0 : E)
      (iInf_le_of_le h1 (iInf_le_of_le h2 le_rfl))))))).trans_eq ENNReal.ofReal_one

end BanachMazurGeneral

end PaperLib.IsotropicConvex

namespace ConvexBody

/-- The **lattice width** of a subset $K \subseteq \mathbb{R}^n$:
$$\mathrm{width}_{\mathbb{Z}^n}(K) = \inf_{z \in \mathbb{Z}^n \setminus \{0\}}
  \left(\sup_{x \in K} \langle x, z\rangle - \inf_{x \in K} \langle x, z\rangle\right).$$ -/
def latticeWidth {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {w : ℝ | ∃ z : Fin n → ℤ, z ≠ 0 ∧
    w = sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦
          ⟪x, WithLp.toLp 2 fun i ↦ (z i : ℝ)⟫) '' K) -
        sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦
          ⟪x, WithLp.toLp 2 fun i ↦ (z i : ℝ)⟫) '' K)}

/-- Definitional unfolding of `ConvexBody.latticeWidth`. -/
theorem latticeWidth_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    latticeWidth K =
      sInf {w : ℝ | ∃ z : Fin n → ℤ, z ≠ 0 ∧
        w = sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦
              ⟪x, WithLp.toLp 2 fun i ↦ (z i : ℝ)⟫) '' K) -
            sInf ((fun x : EuclideanSpace ℝ (Fin n) ↦
              ⟪x, WithLp.toLp 2 fun i ↦ (z i : ℝ)⟫) '' K)} := rfl

/-- Explicit 1D witness: for $a \le b$, the segment $\{x \in \mathbb{R}^1 \mid a \le x_0 \le b\}$
has lattice width $b - a$. -/
theorem latticeWidth_Icc_finOne {a b : ℝ} (hab : a ≤ b) :
    latticeWidth {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} = b - a := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | a ≤ x 0 ∧ x 0 ≤ b}
  have himg (z : Fin 1 → ℤ) :
      (fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪x, WithLp.toLp 2 fun i ↦ (z i : ℝ)⟫) '' S =
        (fun t : ℝ ↦ (z 0 : ℝ) * t) '' Icc a b := by
    ext r; constructor
    · rintro ⟨x, ⟨hxa, hxb⟩, rfl⟩
      refine ⟨x 0, ⟨hxa, hxb⟩, ?_⟩
      simp [PiLp.inner_apply]
    · rintro ⟨t, ⟨hta, htb⟩, rfl⟩
      refine ⟨WithLp.toLp 2 fun _ ↦ t, ⟨hta, htb⟩, ?_⟩
      simp [PiLp.inner_apply]
  have hval (z : Fin 1 → ℤ) :
      sSup ((fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪x, WithLp.toLp 2 fun i ↦ (z i : ℝ)⟫) '' S) -
        sInf ((fun x : EuclideanSpace ℝ (Fin 1) ↦ ⟪x, WithLp.toLp 2 fun i ↦ (z i : ℝ)⟫) '' S) =
      |(z 0 : ℝ)| * (b - a) := by
    rw [himg z]
    rcases lt_trichotomy (z 0) 0 with hz | hz | hz
    · have hzr : (z 0 : ℝ) < 0 := Int.cast_lt_zero.mpr hz
      have hset : (fun t : ℝ ↦ (z 0 : ℝ) * t) '' Icc a b = Icc ((z 0 : ℝ) * b) ((z 0 : ℝ) * a) := by
        ext r; constructor
        · rintro ⟨t, ⟨hta, htb⟩, rfl⟩; exact ⟨by nlinarith, by nlinarith⟩
        · rintro ⟨h1, h2⟩
          refine ⟨r / (z 0 : ℝ), ⟨?_, ?_⟩, mul_div_cancel₀ r hzr.ne⟩
          · rw [le_div_iff_of_neg hzr]; linarith
          · rw [div_le_iff_of_neg hzr]; linarith
      rw [hset, csSup_Icc (by nlinarith), csInf_Icc (by nlinarith), abs_of_neg hzr]; ring
    · have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
      simp [hz, hne.image_const]
    · have hzr : 0 < (z 0 : ℝ) := Int.cast_pos.mpr hz
      have hset : (fun t : ℝ ↦ (z 0 : ℝ) * t) '' Icc a b = Icc ((z 0 : ℝ) * a) ((z 0 : ℝ) * b) := by
        ext r; constructor
        · rintro ⟨t, ⟨hta, htb⟩, rfl⟩; exact ⟨by nlinarith, by nlinarith⟩
        · rintro ⟨h1, h2⟩
          refine ⟨r / (z 0 : ℝ), ⟨?_, ?_⟩, mul_div_cancel₀ r hzr.ne'⟩
          · rw [le_div_iff₀ hzr]; linarith
          · rw [div_le_iff₀ hzr]; linarith
      rw [hset, csSup_Icc (by nlinarith), csInf_Icc (by nlinarith), abs_of_pos hzr]; ring
  rw [latticeWidth_def]
  apply le_antisymm
  · refine csInf_le ⟨0, fun w ⟨z, _, hw⟩ ↦ ?_⟩ ⟨fun _ ↦ 1, fun h ↦ by
      have := congr_fun h 0; simp at this, ?_⟩
    · rw [hw, hval z]; exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hab)
    · rw [hval]; simp
  · refine le_csInf ⟨b - a, fun _ ↦ 1, fun h ↦ by have := congr_fun h 0; simp at this, by
      rw [hval]; simp⟩ fun w ⟨z, hz, hw⟩ ↦ ?_
    have hz0 : z 0 ≠ 0 := fun h0 ↦ hz (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0)
    have h1 : (1 : ℝ) ≤ |(z 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
    rw [hw, hval z]
    nlinarith

/-- The **Khinchine flatness constant** $\mathrm{Flt}(n) \in [0, \infty]$: the supremum of
`ENNReal.ofReal (latticeWidth K)` over all lattice-point-free ($K \cap \mathbb{Z}^n = \varnothing$)
convex bodies $K \subseteq \mathbb{R}^n$ with nonempty interior. -/
def flatnessConstant (n : ℕ) : ℝ≥0∞ :=
  ⨆ (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (_ : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (_ : ∀ z : Fin n → ℤ, (WithLp.toLp 2 fun i ↦ (z i : ℝ)) ∉ (K : Set _)),
    ENNReal.ofReal (latticeWidth (K : Set (EuclideanSpace ℝ (Fin n))))

/-- Definitional unfolding of `ConvexBody.flatnessConstant`. -/
theorem flatnessConstant_def (n : ℕ) :
    flatnessConstant n =
      ⨆ (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
        (_ : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
        (_ : ∀ z : Fin n → ℤ, (WithLp.toLp 2 fun i ↦ (z i : ℝ)) ∉ (K : Set _)),
        ENNReal.ofReal (latticeWidth (K : Set (EuclideanSpace ℝ (Fin n)))) := rfl

/-! ### 4. Canonical standard Lean axioms Convex-Geometry Pillar Interfaces -/

/-- **Bizeul–Klartag Banach–Mazur distance bound in isotropic position**: there exists a universal
constant $C > 0$ such that for every dimension $n \ge 2$ and all probabilistically isotropic convex
bodies $K, L \subseteq \mathbb{R}^n$,
$$d_{\mathrm{BM}}(K, L) \le C \bigl(n \max\{M(K), M(L)\} + \max\{M^*(K), M^*(L)\}\bigr)^2.$$ -/
def HasBizeulKlartagBanachMazurBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
    ∀ K L : ConvexBody (EuclideanSpace ℝ (Fin n)),
      Convex.IsProbIsotropic (K : Set (EuclideanSpace ℝ (Fin n))) →
      Convex.IsProbIsotropic (L : Set (EuclideanSpace ℝ (Fin n))) →
        PaperLib.IsotropicConvex.affineBanachMazurDist K L ≤
          ENNReal.ofReal (C * ((n : ℝ) * max K.meanNorm L.meanNorm +
            max K.meanRadius L.meanRadius) ^ 2)

/-- Definitional unfolding of `ConvexBody.HasBizeulKlartagBanachMazurBound`. -/
theorem hasBizeulKlartagBanachMazurBound_def :
    HasBizeulKlartagBanachMazurBound ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
        ∀ K L : ConvexBody (EuclideanSpace ℝ (Fin n)),
          Convex.IsProbIsotropic (K : Set (EuclideanSpace ℝ (Fin n))) →
          Convex.IsProbIsotropic (L : Set (EuclideanSpace ℝ (Fin n))) →
            PaperLib.IsotropicConvex.affineBanachMazurDist K L ≤
              ENNReal.ofReal (C * ((n : ℝ) * max K.meanNorm L.meanNorm +
                max K.meanRadius L.meanRadius) ^ 2) := Iff.rfl

/-- **Banaszczyk–Litvak–Pajor–Szarek flatness bound from affine $MM^*$**: there exists a universal
constant $C > 0$ such that for every dimension $n \ge 2$ and $B > 0$, whenever every convex body in
$\mathbb{R}^n$ with nonempty interior admits an invertible affine image containing $0$ in its
interior with $\ell(\widetilde{K}) \le B$, one has $\mathrm{Flt}(n) \le C n B$. -/
def HasBLPSFlatnessFromMMStar : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ B : ℝ, 0 < B →
    (∀ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
      (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty →
      ∃ K' : ConvexBody (EuclideanSpace ℝ (Fin n)),
        (∃ e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
          (K' : Set (EuclideanSpace ℝ (Fin n))) = e '' (K : Set (EuclideanSpace ℝ (Fin n)))) ∧
        (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K' : Set (EuclideanSpace ℝ (Fin n))) ∧
        K'.mmStarProduct ≤ B) →
    flatnessConstant n ≤ ENNReal.ofReal (C * (n : ℝ) * B)

/-- Definitional unfolding of `ConvexBody.HasBLPSFlatnessFromMMStar`. -/
theorem hasBLPSFlatnessFromMMStar_def :
    HasBLPSFlatnessFromMMStar ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ B : ℝ, 0 < B →
        (∀ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
          (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty →
          ∃ K' : ConvexBody (EuclideanSpace ℝ (Fin n)),
            (∃ e : EuclideanSpace ℝ (Fin n) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
              (K' : Set (EuclideanSpace ℝ (Fin n))) = e '' (K : Set (EuclideanSpace ℝ (Fin n)))) ∧
            (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K' : Set (EuclideanSpace ℝ (Fin n))) ∧
            K'.mmStarProduct ≤ B) →
        flatnessConstant n ≤ ENNReal.ofReal (C * (n : ℝ) * B) := Iff.rfl

end ConvexBody
