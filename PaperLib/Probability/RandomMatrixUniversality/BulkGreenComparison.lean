module

public import PaperLib.Probability.RandomMatrixUniversality.BulkPoissonLimit
public import PaperLib.Probability.RandomMatrixUniversality.DivisibleWigner

import PaperLib.Probability.RandomMatrixUniversality.BulkLocalLaw
import PaperLib.Probability.RandomMatrixUniversality.BulkGreenDeriv
import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleLaw
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bulk Green-Function Comparison along the Divisible Wigner Interpolation

This module proves the bulk Green-function comparison theorem comparing any complex Hermitian
asymptotic Wigner ensemble `H_N` with subexponential entry tails to its Gaussian-divisible
partner `divisibleWigner (H N) (P N)` at microscopic bulk spectral parameters
`z_r = E + (x_r + i η) / (N ρ_sc(E))`.

The proof integrates the coordinate-wise derivative from `BulkGreenDeriv` along
`u ∈ [0, √(divisibleTime N)]` (`divisibleTime N = N^{-3/4}`):
* Diagonal coordinates (`p.1 = p.2`) are handled by exact Gaussian integration by parts plus the
  uniform bulk local semicircle law (`BulkLocalLaw`).
* Off-diagonal coordinates (`p.1 ≠ p.2`) cancel exact variance terms (`α' α E[X²] + u σ² = 0`)
  and are bounded via the local-bound first-order Stein lemma (`BulkPerturbation`) conditioned on
  the remaining coordinates.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open PaperLib.Probability.RandomMatrixUniversality
open scoped BigOperators ENNReal Matrix NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Section 1: Subexponential tail, moment, and derivative helpers -/

section Helpers

/-- Any stretched exponential `a * exp(-c N^b)` (`a, c, b > 0`) beats any polynomial `N^(-D)`
for all sufficiently large `N`. -/
private lemma exists_rpow_exp_neg_le_rpow_neg {a c b D : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hb : 0 < b) (_hD : 0 < D) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      a * Real.exp (-(c * (N : ℝ) ^ b)) ≤ (N : ℝ) ^ (-D) := by
  let m : ℕ := Nat.ceil (D / b) + 1
  have hm_ge : D / b + 1 ≤ (m : ℝ) := by
    have h1 := Nat.le_ceil (D / b)
    exact_mod_cast (by linarith : D / b + 1 ≤ (Nat.ceil (D / b) : ℝ) + 1)
  have hmb : D + b ≤ (m : ℝ) * b := by
    have h1 := mul_le_mul_of_nonneg_right hm_ge hb.le
    rw [add_mul, div_mul_cancel₀ _ hb.ne', one_mul] at h1
    exact h1
  set C : ℝ := a * (Nat.factorial m : ℝ) / c ^ m
  have hC_pos : 0 < C := by positivity
  let N₀ : ℕ := max 1 (Nat.ceil (C ^ (b⁻¹)) + 1)
  refine ⟨N₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast le_trans (le_max_left 1 _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hC_le_Nb : C ≤ (N : ℝ) ^ b := by
    have h1 : C ^ (b⁻¹) ≤ (N : ℝ) := by
      have h2 : (Nat.ceil (C ^ (b⁻¹)) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hN)
      exact (Nat.le_ceil _).trans h2
    have h2 := Real.rpow_le_rpow (by positivity) h1 hb.le
    rwa [← Real.rpow_mul hC_pos.le, inv_mul_cancel₀ hb.ne', Real.rpow_one] at h2
  have hx_nn : 0 ≤ c * (N : ℝ) ^ b := by positivity
  have hexp_ge : (c * (N : ℝ) ^ b) ^ m / (Nat.factorial m : ℝ) ≤
      Real.exp (c * (N : ℝ) ^ b) :=
    (Finset.single_le_sum (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans
      (Real.sum_le_exp_of_nonneg hx_nn (m + 1))
  have hexp_pos : 0 < Real.exp (c * (N : ℝ) ^ b) := Real.exp_pos _
  have hpow_eq : (c * (N : ℝ) ^ b) ^ m = c ^ m * (N : ℝ) ^ ((m : ℝ) * b) := by
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ b) m, ← Real.rpow_mul hN_pos.le, mul_comm b (m : ℝ)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
  calc a = C * (c ^ m / (Nat.factorial m : ℝ)) := by
        dsimp only [C]; field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), hc.ne']
    _ ≤ (N : ℝ) ^ b * (c ^ m / (Nat.factorial m : ℝ)) := by gcongr
    _ = (N : ℝ) ^ (-D) * ((N : ℝ) ^ (D + b) * (c ^ m / (Nat.factorial m : ℝ))) := by
        rw [← mul_assoc, ← Real.rpow_add hN_pos]; ring_nf
    _ ≤ (N : ℝ) ^ (-D) * ((N : ℝ) ^ ((m : ℝ) * b) * (c ^ m / (Nat.factorial m : ℝ))) := by
        gcongr
    _ = (N : ℝ) ^ (-D) * ((c * (N : ℝ) ^ b) ^ m / (Nat.factorial m : ℝ)) := by
        rw [hpow_eq]; ring
    _ ≤ (N : ℝ) ^ (-D) * Real.exp (c * (N : ℝ) ^ b) := by gcongr

/-- Transfer `HasSubexpTail` from complex entries of `H` to real coordinates `hermCoord (H ·) p`. -/
private lemma hasSubexpTail_real_hermCoord {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P] {ϑ B : ℝ}
    (hT : ∀ i j : Fin N, HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) P ϑ B)
    (p : Fin N × Fin N) :
    HasSubexpTail (fun ω ↦ ((Real.sqrt N * hermCoord (H ω) p : ℝ) : ℂ)) P ϑ B := by
  by_cases hle : p.1 ≤ p.2
  · obtain ⟨hϑ, hB, htail⟩ := (hasSubexpTail_def _ _ _ _).mp (hT p.1 p.2)
    refine (hasSubexpTail_def _ _ _ _).mpr
      ⟨hϑ, hB, fun t ht ↦ (measureReal_mono ?_).trans (htail t ht)⟩
    intro ω hω
    change t ≤ ‖((Real.sqrt N * hermCoord (H ω) p : ℝ) : ℂ)‖ at hω
    change t ≤ ‖((Real.sqrt N : ℝ) : ℂ) * H ω p.1 p.2‖
    refine hω.trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, hermCoord_def, hle, ↓reduceIte, norm_mul,
      abs_of_nonneg (Real.sqrt_nonneg N)]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (Real.sqrt_nonneg N)
  · obtain ⟨hϑ, hB, htail⟩ := (hasSubexpTail_def _ _ _ _).mp (hT p.2 p.1)
    refine (hasSubexpTail_def _ _ _ _).mpr
      ⟨hϑ, hB, fun t ht ↦ (measureReal_mono ?_).trans (htail t ht)⟩
    intro ω hω
    change t ≤ ‖((Real.sqrt N * hermCoord (H ω) p : ℝ) : ℂ)‖ at hω
    change t ≤ ‖((Real.sqrt N : ℝ) : ℂ) * H ω p.2 p.1‖
    refine hω.trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs, hermCoord_def, hle, ↓reduceIte, norm_mul,
      abs_of_nonneg (Real.sqrt_nonneg N)]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (Real.sqrt_nonneg N)

/-- Subexponential tail of the scaled Gaussian coordinate `√N * (gueScale N p * g p)`. -/
private lemma hasSubexpTail_real_gueCoord {N : ℕ} (hN : 0 < N) (p : Fin N × Fin N) :
    HasSubexpTail (fun g : Fin N × Fin N → ℝ ↦ ((Real.sqrt N * (gueScale N p * g p) : ℝ) : ℂ))
      (gaussianMatrixMeasure N) 1 (4 * Real.exp (1 / 2)) := by
  have h := hasSubexpTail_real_hermCoord (fun i j ↦ hasSubexpTail_gaussianEnsemble_two N hN i j) p
  have hfun : (fun g : Fin N × Fin N → ℝ ↦
        ((Real.sqrt N * hermCoord (gaussianEnsemble 2 N g) p : ℝ) : ℂ)) =
      fun g ↦ ((Real.sqrt N * (gueScale N p * g p) : ℝ) : ℂ) := by
    ext g; rw [hermCoord_gaussianEnsemble_two]
  rwa [hfun] at h

/-- `L^m` membership for a real variable `X` whose `√N`-rescaling has `HasSubexpTail`. -/
private lemma memLp_of_hasSubexpTail_sqrt_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N)
    {X : Ω → ℝ} (hX_meas : Measurable X) {ϑ B : ℝ}
    (hT : HasSubexpTail (fun ω ↦ ((Real.sqrt N * X ω : ℝ) : ℂ)) P ϑ B) (m : ℕ) :
    MemLp X m P := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hC : MemLp (fun ω ↦ ((Real.sqrt N * X ω : ℝ) : ℂ)) m P :=
    hT.memLp_of_nat (Complex.measurable_ofReal.comp (measurable_const.mul hX_meas)).aemeasurable m
  refine (hC.norm.const_mul (Real.sqrt N)⁻¹).mono' hX_meas.aestronglyMeasurable
    (ae_of_all P fun ω ↦ ?_)
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq_pos,
    inv_mul_cancel_left₀ hsq_pos.ne']

/-- Quantitative `m`-th absolute moment bound `∫ |X|^m ≤ B Γ(m/ϑ + 1) * N^(-m/2)`. -/
private lemma integral_abs_pow_le_of_hasSubexpTail_sqrt_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N)
    {X : Ω → ℝ} (hX_meas : Measurable X) {ϑ B : ℝ}
    (hT : HasSubexpTail (fun ω ↦ ((Real.sqrt N * X ω : ℝ) : ℂ)) P ϑ B) (m : ℕ) :
    ∫ ω, |X ω| ^ m ∂P ≤ (B * Real.Gamma ((m : ℝ) / ϑ + 1)) * (N : ℝ) ^ (-(m : ℝ) / 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hmom := hT.integral_norm_pow_le
    (Complex.measurable_ofReal.comp (measurable_const.mul hX_meas)).aemeasurable m
  have hnorm_eq : (fun ω ↦ ‖((Real.sqrt N * X ω : ℝ) : ℂ)‖ ^ m) =
      fun ω ↦ (Real.sqrt N) ^ m * |X ω| ^ m := by
    ext ω
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hsq_pos, mul_pow]
  rw [hnorm_eq, integral_const_mul] at hmom
  have hpow_pos : 0 < (Real.sqrt N) ^ m := pow_pos hsq_pos m
  have hpow_eq : ((Real.sqrt N) ^ m)⁻¹ = (N : ℝ) ^ (-(m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 2)) m,
      ← Real.rpow_mul hN_pos.le, ← Real.rpow_neg hN_pos.le]
    congr 1; ring
  calc ∫ ω, |X ω| ^ m ∂P
      = ((Real.sqrt N) ^ m)⁻¹ * ((Real.sqrt N) ^ m * ∫ ω, |X ω| ^ m ∂P) := by
        rw [inv_mul_cancel_left₀ hpow_pos.ne']
    _ ≤ ((Real.sqrt N) ^ m)⁻¹ * (B * Real.Gamma ((m : ℝ) / ϑ + 1)) :=
        mul_le_mul_of_nonneg_left hmom (inv_nonneg.mpr hpow_pos.le)
    _ = (B * Real.Gamma ((m : ℝ) / ϑ + 1)) * (N : ℝ) ^ (-(m : ℝ) / 2) := by
        rw [hpow_eq, mul_comm]

/-- Tail bound `P.real {t < |X|} ≤ B * exp(-(√N * t)^ϑ)` for `t ≥ 0`. -/
private lemma measureReal_lt_abs_le_of_hasSubexpTail_sqrt_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : ℕ}
    {X : Ω → ℝ} {ϑ B : ℝ}
    (hT : HasSubexpTail (fun ω ↦ ((Real.sqrt N * X ω : ℝ) : ℂ)) P ϑ B)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |X ω|} ≤ B * Real.exp (-((Real.sqrt N * t) ^ ϑ)) := by
  have h1 := ((hasSubexpTail_def _ _ _ _).mp hT).2.2 (Real.sqrt N * t)
    (mul_nonneg (Real.sqrt_nonneg N) ht)
  refine (measureReal_mono ?_).trans h1
  intro ω hω
  change Real.sqrt N * t ≤ ‖((Real.sqrt N * X ω : ℝ) : ℂ)‖
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg N)]
  exact mul_le_mul_of_nonneg_left hω.le (Real.sqrt_nonneg N)

/-- Every real coordinate `hermCoord (H ·) p` of an asymptotic Wigner matrix has zero mean. -/
private lemma integral_hermCoord_eq_zero {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P] {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (p : Fin N × Fin N) :
    ∫ ω, hermCoord (H ω) p ∂P = 0 := by
  obtain ⟨_, _, _, _, _, _, hmem, hmean, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  simp_rw [hermCoord_def]
  split_ifs
  · have h1 := Complex.reCLM.integral_comp_comm ((hmem p.1 p.2).integrable one_le_two)
    simpa [hmean p.1 p.2] using h1
  · have h1 := Complex.imCLM.integral_comp_comm ((hmem p.2 p.1).integrable one_le_two)
    simpa [hmean p.2 p.1] using h1

/-- Exact off-diagonal variance cancellation `α'_p * α_p * E[X_p²] = - u * σ_p²`. -/
private lemma deriv_interpCoeff_mul_self_mul_hermCoord_sq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hC : IsComplexHermitianEnsemble H P)
    {u : ℝ} (hu : u ^ 2 ≤ c₁ / 2) {p : Fin N × Fin N} (hp : p.1 ≠ p.2) :
    deriv (fun s ↦ interpCoeff H P s p.1 p.2) u * interpCoeff H P u p.1 p.2 *
        (∫ ω, hermCoord (H ω) p ^ 2 ∂P) =
      -(u * gueScale N p ^ 2) := by
  have hH : ∀ ω, (H ω).IsHermitian :=
    ((isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW).2.2.2.1
  rw [gueScale_sq, ite_eq_right hp]
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · have hX : (fun ω ↦ hermCoord (H ω) p ^ 2) = fun ω ↦ (H ω p.1 p.2).re ^ 2 := by
      ext ω; simp [hermCoord_def, hlt.le]
    rw [hX, integral_re_sq_eq_half_norm_sq hW hC hlt]
    have hder := deriv_interpCoeff_mul_self_mul_var hN hW hu hp
    have hmul : deriv (fun s ↦ interpCoeff H P s p.1 p.2) u * interpCoeff H P u p.1 p.2 *
          ((∫ ω, ‖H ω p.1 p.2‖ ^ 2 ∂P) / 2) =
        (deriv (fun s ↦ interpCoeff H P s p.1 p.2) u * interpCoeff H P u p.1 p.2 *
          ∫ ω, ‖H ω p.1 p.2‖ ^ 2 ∂P) / 2 := by ring
    rw [hmul, hder]; ring
  · have hX : (fun ω ↦ hermCoord (H ω) p ^ 2) = fun ω ↦ (H ω p.2 p.1).im ^ 2 := by
      ext ω; simp [hermCoord_def, not_le.mpr hgt]
    have hsym : (fun s ↦ interpCoeff H P s p.1 p.2) = fun s ↦ interpCoeff H P s p.2 p.1 :=
      funext fun s ↦ interpCoeff_symm hH P s p.1 p.2
    rw [hX, hsym, interpCoeff_symm hH P u p.1 p.2, integral_im_sq_eq_half_norm_sq hW hC hgt]
    have hder := deriv_interpCoeff_mul_self_mul_var hN hW hu hp.symm
    have hmul : deriv (fun s ↦ interpCoeff H P s p.2 p.1) u * interpCoeff H P u p.2 p.1 *
          ((∫ ω, ‖H ω p.2 p.1‖ ^ 2 ∂P) / 2) =
        (deriv (fun s ↦ interpCoeff H P s p.2 p.1) u * interpCoeff H P u p.2 p.1 *
          ∫ ω, ‖H ω p.2 p.1‖ ^ 2 ∂P) / 2 := by ring
    rw [hmul, hder]; ring

/-- Smoothness (`ContDiff ℝ 3`) of `s ↦ prodImStieltjes z (A + s • B)`. -/
private lemma contDiff_three_prodImStieltjes_add_smul {N k : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {z : Fin k → ℂ} (hz : ∀ r, 0 < (z r).im) :
    ContDiff ℝ 3 (fun s : ℝ ↦ prodImStieltjes z (A + s • B)) := by
  have hfinset : ∀ s : Finset (Fin k),
      ContDiff ℝ 3 (fun t : ℝ ↦ ∏ r ∈ s, (Matrix.perturbedResolventTrace A B (z r) t).im) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | @insert a s' ha ih =>
      have hfun : (fun t : ℝ ↦ ∏ r ∈ insert a s',
            (Matrix.perturbedResolventTrace A B (z r) t).im) =
          fun t ↦ (Matrix.perturbedResolventTrace A B (z a) t).im *
            ∏ r ∈ s', (Matrix.perturbedResolventTrace A B (z r) t).im :=
        funext fun t ↦ Finset.prod_insert ha
      rw [hfun]
      exact ((Matrix.contDiff_perturbedResolventTrace_im hA hB (hz a).ne').of_le
        (WithTop.coe_le_coe.mpr le_top)).mul ih
  simpa only [prodImStieltjes_add_smul] using hfinset Finset.univ

/-- `iteratedDeriv m (fun t ↦ f (a + t)) x = iteratedDeriv m f (a + x)` for all `m : ℕ`. -/
private lemma iteratedDeriv_comp_const_add (m : ℕ) (f : ℝ → ℝ) (a x : ℝ) :
    iteratedDeriv m (fun t ↦ f (a + t)) x = iteratedDeriv m f (a + x) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv m (fun t ↦ f (a + t)) = fun t ↦ iteratedDeriv m f (a + t) :=
      funext ih
    rw [hfun, deriv_comp_const_add]

end Helpers

/-! ### Section 2: Diagonal and off-diagonal coordinate derivative bounds -/

section CoordinateBounds

/-- **Diagonal coordinate bound** (`p.1 = p.2`): combines exact Gaussian IBP with local and
global `2`-nd derivative bounds split on `E_bad`. -/
private lemma abs_diag_coord_term_le {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    {u : ℝ} (hu_nn : 0 ≤ u) {p : Fin N × Fin N} (hp : p.1 = p.2)
    {z : Fin k → ℂ} (hz : ∀ r, 0 < (z r).im)
    {c_η C_inv Λ : ℝ} (hc_η : 0 < c_η) (hNη : ∀ r, c_η ≤ (N : ℝ) * (z r).im)
    (hC_inv : 1 ≤ C_inv) (hinv : ∀ r, ((z r).im)⁻¹ ≤ C_inv) (hΛ : 1 ≤ Λ)
    {E_bad : Set (Ω × (Fin N × Fin N → ℝ))} (hE_meas : MeasurableSet E_bad)
    (hgood : ∀ ωg, ωg ∉ E_bad → ∀ r a b, ‖(interpWigner H P u ωg - z r • 1)⁻¹ a b‖ ≤ Λ) :
    |∫ ωg, ((if p.1 = p.2 then 0 else deriv (fun s ↦ interpCoeff H P s p.1 p.2) u) *
        hermCoord (H ωg.1) p + gueScale N p * ωg.2 p) *
        deriv (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
          (interpCoeff H P u p.1 p.2 * hermCoord (H ωg.1) p + u * gueScale N p * ωg.2 p)
        ∂(P.prod (gaussianMatrixMeasure N))| ≤
      (u / (N : ℝ)) *
        ((k : ℝ) ^ 2 * (max (2 * Λ) (6 * (4 * Λ) ^ 3 / c_η)) ^ k +
         (k : ℝ) ^ 2 * (6 * C_inv ^ 4) ^ k *
           (P.prod (gaussianMatrixMeasure N)).real E_bad) := by
  obtain ⟨_, _, _, hH, hmeasH, _, _, _, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  set μ := P.prod (gaussianMatrixMeasure N)
  have hμ_prob : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure P _
  simp_rw [ite_eq_left hp, zero_mul, zero_add]
  rw [integral_gaussian_coord_term_eq hW u p hz, gueScale_sq, ite_eq_left hp,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ u * (1 / (N : ℝ))),
    show u * (1 / (N : ℝ)) = u / (N : ℝ) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set L₂ : ℝ := (k : ℝ) ^ 2 * (max (2 * Λ) (6 * (4 * Λ) ^ 3 / c_η)) ^ k
  set G₂ : ℝ := (k : ℝ) ^ 2 * (6 * C_inv ^ 4) ^ k
  have hL₂_nn : 0 ≤ L₂ := by
    have : 0 ≤ max (2 * Λ) (6 * (4 * Λ) ^ 3 / c_η) :=
      le_trans (by linarith) (le_max_left _ _)
    positivity
  have hG₂_nn : 0 ≤ G₂ := by positivity
  let g₂ : (Fin N × Fin N → ℝ) × ℝ → ℝ := fun q ↦
    iteratedDeriv 2 (fun s ↦ prodImStieltjes z (hermMat q.1 + s • hermBasis p)) q.2
  let F : Ω × (Fin N × Fin N → ℝ) → ℝ := fun ωg ↦
    g₂ (restCoords H P u p ωg,
      interpCoeff H P u p.1 p.2 * hermCoord (H ωg.1) p + u * gueScale N p * ωg.2 p)
  have hF_meas : Measurable F := by
    have hc2 : Continuous g₂ := continuous_iteratedDeriv_prodImStieltjes (isHermitian_hermBasis p)
      (fun r ↦ (hz r).ne') 2
    have harg : Measurable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦
        (restCoords H P u p ωg,
          interpCoeff H P u p.1 p.2 * hermCoord (H ωg.1) p + u * gueScale N p * ωg.2 p)) :=
      (measurable_restCoords hmeasH P u p).prodMk
        ((measurable_const.mul ((measurable_hermCoord hmeasH p).comp measurable_fst)).add
          (measurable_const.mul ((measurable_pi_apply p).comp measurable_snd)))
    exact hc2.measurable.comp harg
  have hF_glob : ∀ ωg, |F ωg| ≤ G₂ := fun ωg ↦ by
    have h2 := abs_iteratedDeriv_prod_perturbedResolventTrace_im_global_le
      (isHermitian_hermMat (restCoords H P u p ωg)) (isHermitian_hermBasis p)
      (l2_opNorm_hermBasis_le_one p) hz hC_inv hinv (m := 2) (by norm_num)
      (interpCoeff H P u p.1 p.2 * hermCoord (H ωg.1) p + u * gueScale N p * ωg.2 p)
    simpa [F, g₂, prodImStieltjes_add_smul, G₂] using h2
  have hF_loc : ∀ ωg, ωg ∉ E_bad → |F ωg| ≤ L₂ := fun ωg hωg ↦ by
    set s₀ := interpCoeff H P u p.1 p.2 * hermCoord (H ωg.1) p + u * gueScale N p * ωg.2 p
    have hshift : F ωg = iteratedDeriv 2
        (fun t : ℝ ↦ prodImStieltjes z (interpWigner H P u ωg + t • hermBasis p)) 0 := by
      have hfun : (fun t : ℝ ↦ prodImStieltjes z (interpWigner H P u ωg + t • hermBasis p)) =
          fun t ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + (s₀ + t) • hermBasis p) := by
        ext t
        rw [interpWigner_eq_hermMat_restCoords_add hH P u p ωg]
        dsimp only [s₀]; simp only [add_smul, add_assoc]
      dsimp only [F, g₂]
      rw [hfun, iteratedDeriv_comp_const_add 2
        (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p)) s₀ 0,
        add_zero]
    rw [hshift]
    have h2 := abs_iteratedDeriv_prod_perturbedResolventTrace_im_local_le hN
      (isHermitian_interpWigner hH P u ωg) (isHermitian_hermBasis p)
      (sum_sum_norm_hermBasis_le_two p) hz hΛ hc_η hNη (hgood ωg hωg) (x := 0) (by simp)
      (m := 2) (by norm_num)
    simpa [prodImStieltjes_add_smul, L₂] using h2
  have hF_int : Integrable F μ :=
    (integrable_const G₂).mono' hF_meas.aestronglyMeasurable
      (ae_of_all μ fun ωg ↦ by simpa [Real.norm_eq_abs] using hF_glob ωg)
  have hmaj_int : Integrable (fun ωg ↦ L₂ + E_bad.indicator (fun _ ↦ G₂) ωg) μ :=
    (integrable_const L₂).add ((integrable_const G₂).indicator hE_meas)
  calc |∫ ωg, F ωg ∂μ|
      ≤ ∫ ωg, |F ωg| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ωg, (L₂ + E_bad.indicator (fun _ ↦ G₂) ωg) ∂μ := by
        refine integral_mono hF_int.abs hmaj_int fun ωg ↦ ?_
        by_cases hmem : ωg ∈ E_bad
        · simp only [Set.indicator_of_mem hmem]
          linarith [hF_glob ωg]
        · simp only [Set.indicator_of_notMem hmem, add_zero]
          exact hF_loc ωg hmem
    _ = L₂ + G₂ * μ.real E_bad := by
        rw [integral_add (integrable_const L₂) ((integrable_const G₂).indicator hE_meas),
          integral_const, probReal_univ, one_smul, integral_indicator_const _ hE_meas,
          smul_eq_mul, mul_comm]

/-- **Off-diagonal coordinate bound** (`p.1 ≠ p.2`): uses exact variance cancellation,
independence of `X_p` from `(restCoords, g_p)`, and the local/global first-order Stein lemma. -/
private lemma abs_offDiag_coord_term_le {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ϑ B : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hC : IsComplexHermitianEnsemble H P)
    (hT : ∀ i j : Fin N, HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) P ϑ B)
    {u : ℝ} (hu_nn : 0 ≤ u) (hu_le1 : u ≤ 1) (hu_sq : u ^ 2 ≤ c₁ / 2)
    {p : Fin N × Fin N} (hp : p.1 ≠ p.2)
    {z : Fin k → ℂ} (hz : ∀ r, 0 < (z r).im)
    {c_η C_inv Λ : ℝ} (hc_η : 0 < c_η) (hNη : ∀ r, c_η ≤ (N : ℝ) * (z r).im)
    (hC_inv : 1 ≤ C_inv) (hinv : ∀ r, ((z r).im)⁻¹ ≤ C_inv) (hΛ : 1 ≤ Λ)
    {E_bad : Set (Ω × (Fin N × Fin N → ℝ))} (_hE_meas : MeasurableSet E_bad)
    (hgood : ∀ ωg, ωg ∉ E_bad → ∀ r a b, ‖(interpWigner H P u ωg - z r • 1)⁻¹ a b‖ ≤ Λ)
    {τ_X τ_G : ℝ} (_hτX_nn : 0 ≤ τ_X) (_hτG_nn : 0 ≤ τ_G)
    (hτX : P.real {ω | 1 / (16 * Λ) < |hermCoord (H ω) p|} ≤ τ_X)
    (hτG : (gaussianMatrixMeasure N).real {g | 1 / (16 * Λ) < |gueScale N p * g p|} ≤ τ_G) :
    |∫ ωg, ((if p.1 = p.2 then 0 else deriv (fun s ↦ interpCoeff H P s p.1 p.2) u) *
        hermCoord (H ωg.1) p + gueScale N p * ωg.2 p) *
        deriv (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
          (interpCoeff H P u p.1 p.2 * hermCoord (H ωg.1) p + u * gueScale N p * ωg.2 p)
        ∂(P.prod (gaussianMatrixMeasure N))| ≤
      ((2 / c₁) * u) * (N : ℝ) ^ (-(3 : ℝ) / 2) *
        ((k : ℝ) ^ 3 * (max (4 * Λ) (6 * (8 * Λ) ^ 3 / c_η)) ^ k *
            ((1 / 2) * (B * Real.Gamma (3 / ϑ + 1)) +
             (B * Real.Gamma (2 / ϑ + 1)) * (B * Real.Gamma (1 / ϑ + 1))) +
         (k : ℝ) ^ 3 * (6 * C_inv ^ 4) ^ k *
            ((1 / 2) * Real.sqrt (B * Real.Gamma (6 / ϑ + 1)) +
             (B * Real.Gamma (2 / ϑ + 1)) * Real.sqrt (B * Real.Gamma (2 / ϑ + 1))) *
            Real.sqrt τ_X +
         2 * ((k : ℝ) ^ 3 * (6 * C_inv ^ 4) ^ k) *
            ((1 / 2) * (B * Real.Gamma (3 / ϑ + 1)) +
             (B * Real.Gamma (2 / ϑ + 1)) * (B * Real.Gamma (1 / ϑ + 1))) *
            ((P.prod (gaussianMatrixMeasure N)).real E_bad + τ_X + τ_G)) := by
  obtain ⟨hc₁, _, _, hH, hmeasH, _, _, _, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  set μ := P.prod (gaussianMatrixMeasure N)
  have hμ_prob : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure P _
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  set α := interpCoeff H P u p.1 p.2
  set α' := deriv (fun s ↦ interpCoeff H P s p.1 p.2) u
  set σ := gueScale N p
  have hα_nn : 0 ≤ α := interpCoeff_nonneg H P u p.1 p.2
  have hα_le1 : α ≤ 1 := interpCoeff_le_one H P u p.1 p.2
  have hα_abs_le1 : |α| ≤ 1 := by rwa [abs_of_nonneg hα_nn]
  have hα_sq_le1 : α ^ 2 ≤ 1 := pow_le_one₀ hα_nn hα_le1
  let X : Ω → ℝ := fun ω ↦ hermCoord (H ω) p
  have hX_meas : Measurable X := measurable_hermCoord hmeasH p
  have hXT : HasSubexpTail (fun ω ↦ ((Real.sqrt N * X ω : ℝ) : ℂ)) P ϑ B :=
    hasSubexpTail_real_hermCoord hT p
  obtain ⟨hϑ_pos, hB_pos, _⟩ := (hasSubexpTail_def _ _ _ _).mp hXT
  have hX0 : ∫ ω, X ω ∂P = 0 := integral_hermCoord_eq_zero hW p
  have hX_lp : ∀ m : ℕ, MemLp X m P := memLp_of_hasSubexpTail_sqrt_mul hN hX_meas hXT
  have hX_mom : ∀ m : ℕ, ∫ ω, |X ω| ^ m ∂P ≤
      (B * Real.Gamma ((m : ℝ) / ϑ + 1)) * (N : ℝ) ^ (-(m : ℝ) / 2) :=
    integral_abs_pow_le_of_hasSubexpTail_sqrt_mul hN hX_meas hXT
  have hX1_int : Integrable (fun ω ↦ |X ω|) P := by
    have h1 : MemLp X 1 P := by simpa using hX_lp 1
    simpa only [Real.norm_eq_abs] using (h1.integrable le_rfl).norm
  have hX_int_abs : ∫ ω, |X ω| ∂P ≤ (B * Real.Gamma (1 / ϑ + 1)) * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
    simpa using hX_mom 1
  have hX_int_sq : ∫ ω, X ω ^ 2 ∂P ≤ (B * Real.Gamma (2 / ϑ + 1)) * (N : ℝ) ^ (-(2 : ℝ) / 2) := by
    simpa [sq_abs] using hX_mom 2
  have hX_int_cube :
      ∫ ω, |X ω| ^ 3 ∂P ≤ (B * Real.Gamma (3 / ϑ + 1)) * (N : ℝ) ^ (-(3 : ℝ) / 2) := by
    simpa using hX_mom 3
  have hX_int_six :
      ∫ ω, |X ω| ^ 6 ∂P ≤ (B * Real.Gamma (6 / ϑ + 1)) * (N : ℝ) ^ (-(6 : ℝ) / 2) := by
    simpa using hX_mom 6
  have hvar_nn : 0 ≤ ∫ ω, X ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  let W : Ω × (Fin N × Fin N → ℝ) → (Fin N × Fin N → ℝ) × ℝ :=
    fun ωg ↦ (restCoords H P u p ωg, ωg.2 p)
  have hW_meas : Measurable W :=
    (measurable_restCoords hmeasH P u p).prodMk ((measurable_pi_apply p).comp measurable_snd)
  have hW_prob : IsProbabilityMeasure (μ.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW_meas.aemeasurable).mpr inferInstance
  have hPX_prob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance
  let h : (Fin N × Fin N → ℝ) × ℝ → ℝ → ℝ := fun w t ↦
    deriv (fun s ↦ prodImStieltjes z (hermMat w.1 + s • hermBasis p)) (u * σ * w.2 + t)
  set G₁ : ℝ := (k : ℝ) * (6 * C_inv ^ 4) ^ k
  set G₂ : ℝ := (k : ℝ) ^ 2 * (6 * C_inv ^ 4) ^ k
  set G₃ : ℝ := (k : ℝ) ^ 3 * (6 * C_inv ^ 4) ^ k
  set L₃ : ℝ := (k : ℝ) ^ 3 * (max (4 * Λ) (6 * (8 * Λ) ^ 3 / c_η)) ^ k
  have hG₁_nn : 0 ≤ G₁ := by positivity
  have hG₂_nn : 0 ≤ G₂ := by positivity
  have hG₃_nn : 0 ≤ G₃ := by positivity
  have hL₃_nn : 0 ≤ L₃ := by
    have : 0 ≤ max (4 * Λ) (6 * (8 * Λ) ^ 3 / c_η) :=
      le_trans (by linarith) (le_max_left _ _)
    positivity
  have hh_cd : ∀ w, ContDiff ℝ 2 (h w) := fun w ↦ by
    have hcd3 := contDiff_three_prodImStieltjes_add_smul (isHermitian_hermMat w.1)
      (isHermitian_hermBasis p) hz
    have hcd2 : ContDiff ℝ 2
        (deriv (fun s : ℝ ↦ prodImStieltjes z (hermMat w.1 + s • hermBasis p))) :=
      ((contDiff_succ_iff_deriv (n := 2)).mp hcd3).2.2
    exact hcd2.comp (contDiff_const.add contDiff_id)
  have hh_deriv : ∀ w t, deriv (h w) t =
      iteratedDeriv 2 (fun s ↦ prodImStieltjes z (hermMat w.1 + s • hermBasis p))
        (u * σ * w.2 + t) := fun w t ↦ by
    have h1 := iteratedDeriv_comp_const_add 1
      (deriv (fun s ↦ prodImStieltjes z (hermMat w.1 + s • hermBasis p))) (u * σ * w.2) t
    simpa only [h, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_zero] using h1
  have hh_deriv2 : ∀ w t, iteratedDeriv 2 (h w) t =
      iteratedDeriv 3 (fun s ↦ prodImStieltjes z (hermMat w.1 + s • hermBasis p))
        (u * σ * w.2 + t) := fun w t ↦ by
    have h1 := iteratedDeriv_comp_const_add 2
      (deriv (fun s ↦ prodImStieltjes z (hermMat w.1 + s • hermBasis p))) (u * σ * w.2) t
    simpa only [h, iteratedDeriv_succ, iteratedDeriv_zero] using h1
  have hbd1 : ∀ w t, |h w t| ≤ G₁ := fun w t ↦ by
    have h1 := abs_iteratedDeriv_prod_perturbedResolventTrace_im_global_le
      (isHermitian_hermMat w.1) (isHermitian_hermBasis p) (l2_opNorm_hermBasis_le_one p)
      hz hC_inv hinv (m := 1) (by norm_num) (u * σ * w.2 + t)
    simpa [h, prodImStieltjes_add_smul, iteratedDeriv_one, G₁] using h1
  have hbd2 : ∀ w t, |deriv (h w) t| ≤ G₂ := fun w t ↦ by
    rw [hh_deriv]
    have h2 := abs_iteratedDeriv_prod_perturbedResolventTrace_im_global_le
      (isHermitian_hermMat w.1) (isHermitian_hermBasis p) (l2_opNorm_hermBasis_le_one p)
      hz hC_inv hinv (m := 2) (by norm_num) (u * σ * w.2 + t)
    simpa [prodImStieltjes_add_smul, G₂] using h2
  have hbd3 : ∀ w t, |iteratedDeriv 2 (h w) t| ≤ G₃ := fun w t ↦ by
    rw [hh_deriv2]
    have h3 := abs_iteratedDeriv_prod_perturbedResolventTrace_im_global_le
      (isHermitian_hermMat w.1) (isHermitian_hermBasis p) (l2_opNorm_hermBasis_le_one p)
      hz hC_inv hinv (m := 3) (by norm_num) (u * σ * w.2 + t)
    simpa [prodImStieltjes_add_smul, G₃] using h3
  -- Push forward `(W, X ∘ fst)` to `(μ.map W).prod (P.map X)`.
  let Ψ₁ : ((Fin N × Fin N → ℝ) × ℝ) × ℝ → ℝ := fun q ↦ q.2 * h q.1 (α * q.2)
  let Ψ₂ : ((Fin N × Fin N → ℝ) × ℝ) × ℝ → ℝ := fun q ↦ deriv (h q.1) (α * q.2)
  have hΨ₁_cont : Continuous Ψ₁ := by
    have hc1 : Continuous (fun q : (Fin N × Fin N → ℝ) × ℝ ↦
        deriv (fun s ↦ prodImStieltjes z (hermMat q.1 + s • hermBasis p)) q.2) := by
      simpa only [iteratedDeriv_one] using
        continuous_iteratedDeriv_prodImStieltjes (isHermitian_hermBasis p) (fun r ↦ (hz r).ne') 1
    have harg : Continuous (fun q : ((Fin N × Fin N → ℝ) × ℝ) × ℝ ↦
        (q.1.1, u * σ * q.1.2 + α * q.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_const.mul (continuous_snd.comp continuous_fst)).add
          (continuous_const.mul continuous_snd))
    exact continuous_snd.mul (hc1.comp harg)
  have hΨ₂_cont : Continuous Ψ₂ := by
    have hc2 := continuous_iteratedDeriv_prodImStieltjes (isHermitian_hermBasis p)
      (fun r ↦ (hz r).ne') 2
    have harg : Continuous (fun q : ((Fin N × Fin N → ℝ) × ℝ) × ℝ ↦
        (q.1.1, u * σ * q.1.2 + α * q.2)) :=
      (continuous_fst.comp continuous_fst).prodMk
        ((continuous_const.mul (continuous_snd.comp continuous_fst)).add
          (continuous_const.mul continuous_snd))
    have heq : Ψ₂ = fun q ↦ iteratedDeriv 2
        (fun s ↦ prodImStieltjes z (hermMat q.1.1 + s • hermBasis p)) (u * σ * q.1.2 + α * q.2) :=
      funext fun q ↦ hh_deriv q.1 (α * q.2)
    rw [heq]
    exact hc2.comp harg
  have hmap_pair : μ.map (fun ωg ↦ (W ωg, X ωg.1)) = (μ.map W).prod (P.map X) := by
    have hind : IndepFun (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ X ωg.1) W μ :=
      indepFun_coord_fst_rest_snd hW hC u p
    have hX_fst : Measurable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ X ωg.1) :=
      hX_meas.comp measurable_fst
    have hmapX : μ.map (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ X ωg.1) = P.map X := by
      change (P.prod (gaussianMatrixMeasure N)).map (X ∘ Prod.fst) = P.map X
      rw [← Measure.map_map hX_meas measurable_fst, Measure.map_fst_prod]
      simp
    rw [hind.symm.map_prod_eq_prod_map_map hW_meas.aemeasurable hX_fst.aemeasurable, hmapX]
  have hΨ₁_int : Integrable Ψ₁ ((μ.map W).prod (P.map X)) := by
    have habs_int : Integrable (fun x : ℝ ↦ |x|) (P.map X) :=
      (integrable_map_measure continuous_abs.aestronglyMeasurable hX_meas.aemeasurable).mpr hX1_int
    refine ((habs_int.const_mul G₁).comp_snd (μ.map W)).mono'
      hΨ₁_cont.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hbd1 _ _) (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hΨ₂_int : Integrable Ψ₂ ((μ.map W).prod (P.map X)) := by
    refine (integrable_const G₂).mono' hΨ₂_cont.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    simpa [Real.norm_eq_abs] using hbd2 _ _
  -- Split the coordinate integral into `α' * (E[X h(α X)] - α E[X²] E[h'(α X)])`.
  have hterm1_int : Integrable (fun ωg ↦ (α' * X ωg.1) *
      deriv (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
        (α * X ωg.1 + u * σ * ωg.2 p)) μ := by
    have hmeas1 : Measurable (fun ωg ↦ (α' * X ωg.1) *
        deriv (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
          (α * X ωg.1 + u * σ * ωg.2 p)) := by
      have heq : (fun ωg ↦ (α' * X ωg.1) *
          deriv (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
            (α * X ωg.1 + u * σ * ωg.2 p)) = fun ωg ↦ α' * Ψ₁ (W ωg, X ωg.1) := by
        ext ωg; dsimp only [Ψ₁, h, W]; rw [add_comm (α * X ωg.1)]; ring
      rw [heq]
      exact measurable_const.mul (hΨ₁_cont.measurable.comp
        (hW_meas.prodMk (hX_meas.comp measurable_fst)))
    refine ((hX1_int.const_mul (|α'| * G₁)).comp_fst (gaussianMatrixMeasure N)).mono'
      hmeas1.aestronglyMeasurable (ae_of_all μ fun ωg ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |deriv (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
        (α * X ωg.1 + u * σ * ωg.2 p)| ≤ G₁ := by
      rw [add_comm]; exact hbd1 (W ωg) (α * X ωg.1)
    calc |α'| * |X ωg.1| *
            |deriv (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
              (α * X ωg.1 + u * σ * ωg.2 p)|
        ≤ |α'| * |X ωg.1| * G₁ := by gcongr
      _ = |α'| * G₁ * |X ωg.1| := by ring
  have hterm2_int : Integrable (fun ωg ↦ (σ * ωg.2 p) *
      deriv (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
        (α * X ωg.1 + u * σ * ωg.2 p)) μ := by
    have hG1 : Integrable (fun g : Fin N × Fin N → ℝ ↦ |g p|) (gaussianMatrixMeasure N) := by
      simpa only [Real.norm_eq_abs] using
        (((hasLaw_eval_gaussianMatrixMeasure N p).memLp (memLp_id_gaussianReal 1)).integrable
          le_rfl).norm
    have hc1 : Continuous (fun q : (Fin N × Fin N → ℝ) × ℝ ↦
        deriv (fun s ↦ prodImStieltjes z (hermMat q.1 + s • hermBasis p)) q.2) := by
      simpa only [iteratedDeriv_one] using
        continuous_iteratedDeriv_prodImStieltjes (isHermitian_hermBasis p) (fun r ↦ (hz r).ne') 1
    have hmeas2 : Measurable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ (σ * ωg.2 p) *
        deriv (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
          (α * X ωg.1 + u * σ * ωg.2 p)) :=
      (measurable_const.mul ((measurable_pi_apply p).comp measurable_snd)).mul
        (hc1.measurable.comp ((measurable_restCoords hmeasH P u p).prodMk
          ((measurable_const.mul (hX_meas.comp measurable_fst)).add
            (measurable_const.mul ((measurable_pi_apply p).comp measurable_snd)))))
    refine ((hG1.const_mul (|σ| * G₁)).comp_snd P).mono' hmeas2.aestronglyMeasurable
      (ae_of_all μ fun ωg ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |deriv (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
        (α * X ωg.1 + u * σ * ωg.2 p)| ≤ G₁ := by
      rw [add_comm]; exact hbd1 (W ωg) (α * X ωg.1)
    calc |σ| * |ωg.2 p| *
            |deriv (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
              (α * X ωg.1 + u * σ * ωg.2 p)|
        ≤ |σ| * |ωg.2 p| * G₁ := by gcongr
      _ = |σ| * G₁ * |ωg.2 p| := by ring
  have hcancel : u * σ ^ 2 = -(α' * α * ∫ ω, X ω ^ 2 ∂P) := by
    have h1 := deriv_interpCoeff_mul_self_mul_hermCoord_sq hN hW hC hu_sq hp
    linarith
  have hWX_meas : Measurable (fun ωg : Ω × (Fin N × Fin N → ℝ) ↦ (W ωg, X ωg.1)) :=
    hW_meas.prodMk (hX_meas.comp measurable_fst)
  have hFub1 : ∫ ωg, (α' * X ωg.1) *
        deriv (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
          (α * X ωg.1 + u * σ * ωg.2 p) ∂μ =
      α' * ∫ w, (∫ ω, X ω * h w (α * X ω) ∂P) ∂(μ.map W) := by
    have hrew : (fun ωg ↦ (α' * X ωg.1) *
        deriv (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
          (α * X ωg.1 + u * σ * ωg.2 p)) = fun ωg ↦ α' * Ψ₁ (W ωg, X ωg.1) := by
      ext ωg; dsimp only [Ψ₁, h, W]; rw [add_comm (α * X ωg.1)]; ring
    rw [hrew, integral_const_mul]
    congr 1
    have hpull : ∫ q, Ψ₁ q ∂((μ.map W).prod (P.map X)) = ∫ ωg, Ψ₁ (W ωg, X ωg.1) ∂μ := by
      rw [← hmap_pair, integral_map hWX_meas.aemeasurable hΨ₁_cont.aestronglyMeasurable]
    rw [← hpull, integral_prod Ψ₁ hΨ₁_int]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    exact integral_map hX_meas.aemeasurable
      (hΨ₁_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hFub2 : ∫ ωg, iteratedDeriv 2
        (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
        (α * X ωg.1 + u * σ * ωg.2 p) ∂μ =
      ∫ w, (∫ ω, deriv (h w) (α * X ω) ∂P) ∂(μ.map W) := by
    have hrew : (fun ωg ↦ iteratedDeriv 2
        (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
        (α * X ωg.1 + u * σ * ωg.2 p)) = fun ωg ↦ Ψ₂ (W ωg, X ωg.1) := by
      ext ωg; dsimp only [Ψ₂, W]; rw [hh_deriv, add_comm (α * X ωg.1)]
    rw [hrew]
    have hpull : ∫ q, Ψ₂ q ∂((μ.map W).prod (P.map X)) = ∫ ωg, Ψ₂ (W ωg, X ωg.1) ∂μ := by
      rw [← hmap_pair, integral_map hWX_meas.aemeasurable hΨ₂_cont.aestronglyMeasurable]
    rw [← hpull, integral_prod Ψ₂ hΨ₂_int]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    exact integral_map hX_meas.aemeasurable
      (hΨ₂_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hout1_int : Integrable (fun w ↦ ∫ ω, X ω * h w (α * X ω) ∂P) (μ.map W) :=
    hΨ₁_int.integral_prod_left.congr (ae_of_all _ fun w ↦
      integral_map hX_meas.aemeasurable
        (hΨ₁_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  have hout2_int : Integrable (fun w ↦ ∫ ω, deriv (h w) (α * X ω) ∂P) (μ.map W) :=
    hΨ₂_int.integral_prod_left.congr (ae_of_all _ fun w ↦
      integral_map hX_meas.aemeasurable
        (hΨ₂_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  let Δ : (Fin N × Fin N → ℝ) × ℝ → ℝ := fun w ↦
    (∫ ω, X ω * h w (α * X ω) ∂P) - α * (∫ ω, X ω ^ 2 ∂P) * ∫ ω, deriv (h w) (α * X ω) ∂P
  have hΔ_int : Integrable Δ (μ.map W) :=
    hout1_int.sub (hout2_int.const_mul (α * ∫ ω, X ω ^ 2 ∂P))
  have hsplit_eq : ∫ ωg, ((if p.1 = p.2 then 0 else α') * X ωg.1 + σ * ωg.2 p) *
        deriv (fun s ↦ prodImStieltjes z (hermMat (restCoords H P u p ωg) + s • hermBasis p))
          (α * X ωg.1 + u * σ * ωg.2 p) ∂μ =
      α' * ∫ w, Δ w ∂(μ.map W) := by
    simp only [ite_eq_right hp, add_mul]
    rw [integral_add hterm1_int hterm2_int, integral_gaussian_coord_term_eq hW u p hz,
      hFub1, hFub2, hcancel]
    have hrhs : ∫ w, Δ w ∂(μ.map W) =
        (∫ w, (∫ ω, X ω * h w (α * X ω) ∂P) ∂(μ.map W)) -
        (α * ∫ ω, X ω ^ 2 ∂P) * ∫ w, (∫ ω, deriv (h w) (α * X ω) ∂P) ∂(μ.map W) := by
      dsimp only [Δ]
      rw [integral_sub hout1_int (hout2_int.const_mul _), integral_const_mul]
    rw [hrhs]; ring
  rw [hsplit_eq, abs_mul]
  let GoodW : Set ((Fin N × Fin N → ℝ) × ℝ) :=
    {w | ∀ r : Fin k, ∀ a b : Fin N, ‖(hermMat w.1 - z r • 1)⁻¹ a b‖ ≤ 2 * Λ} ∩
    {w | |u * σ * w.2| ≤ 1 / (16 * Λ)}
  have hGoodW_closed : IsClosed GoodW := by
    refine IsClosed.inter ?_ ?_
    · have heq : {w : (Fin N × Fin N → ℝ) × ℝ |
          ∀ r : Fin k, ∀ a b : Fin N, ‖(hermMat w.1 - z r • 1)⁻¹ a b‖ ≤ 2 * Λ} =
          ⋂ r : Fin k, ⋂ a : Fin N, ⋂ b : Fin N,
            {w : (Fin N × Fin N → ℝ) × ℝ | ‖(hermMat w.1 - z r • 1)⁻¹ a b‖ ≤ 2 * Λ} := by
        ext w; simp
      rw [heq]
      refine isClosed_iInter fun r ↦ isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ ?_
      have hc := continuous_inv_sub_smul_one_of_isHermitian (N := N) continuous_hermMat
        isHermitian_hermMat (hz r).ne'
      have hcont : Continuous (fun w : (Fin N × Fin N → ℝ) × ℝ ↦
          ‖(hermMat w.1 - z r • 1)⁻¹ a b‖) :=
        continuous_norm.comp (((continuous_apply b).comp (continuous_apply a)).comp
          (hc.comp continuous_fst))
      exact isClosed_le hcont continuous_const
    · exact isClosed_le (continuous_abs.comp (continuous_const.mul continuous_snd)) continuous_const
  have hGoodW_meas : MeasurableSet GoodW := hGoodW_closed.measurableSet
  set R_loc : ℝ := 1 / (16 * Λ)
  set M_mom : ℝ := (1 / 2) * (B * Real.Gamma (3 / ϑ + 1)) +
    (B * Real.Gamma (2 / ϑ + 1)) * (B * Real.Gamma (1 / ϑ + 1))
  set M_tail : ℝ := (1 / 2) * Real.sqrt (B * Real.Gamma (6 / ϑ + 1)) +
    (B * Real.Gamma (2 / ϑ + 1)) * Real.sqrt (B * Real.Gamma (2 / ϑ + 1))
  have hmom_bd : (1 / 2) * (∫ ω, |X ω| ^ 3 ∂P) + (∫ ω, X ω ^ 2 ∂P) * (∫ ω, |X ω| ∂P) ≤
      (N : ℝ) ^ (-(3 : ℝ) / 2) * M_mom := by
    have hprod : (∫ ω, X ω ^ 2 ∂P) * (∫ ω, |X ω| ∂P) ≤
        ((B * Real.Gamma (2 / ϑ + 1)) * (B * Real.Gamma (1 / ϑ + 1))) *
          (N : ℝ) ^ (-(3 : ℝ) / 2) := by
      have h1 := mul_le_mul hX_int_sq hX_int_abs (integral_nonneg fun _ ↦ abs_nonneg _)
        (by have := Real.Gamma_pos_of_pos (by positivity : 0 < (2 : ℝ) / ϑ + 1); positivity)
      have hrp : (N : ℝ) ^ (-(2 : ℝ) / 2) * (N : ℝ) ^ (-(1 : ℝ) / 2) =
          (N : ℝ) ^ (-(3 : ℝ) / 2) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      exact h1.trans_eq (by rw [← hrp]; ring)
    dsimp only [M_mom]
    linarith [hX_int_cube, hprod]
  have htail_bd : (1 / 2) * (∫ ω, Set.indicator {ω | R_loc < |α * X ω|} (fun ω ↦ |X ω| ^ 3) ω ∂P) +
      (∫ ω, X ω ^ 2 ∂P) *
        (∫ ω, Set.indicator {ω | R_loc < |α * X ω|} (fun ω ↦ |X ω|) ω ∂P) ≤
      (N : ℝ) ^ (-(3 : ℝ) / 2) * M_tail * Real.sqrt τ_X := by
    have hS_meas : MeasurableSet {ω : Ω | R_loc < |α * X ω|} :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (measurable_const.mul hX_meas))
    have hS_le : P.real {ω | R_loc < |α * X ω|} ≤ τ_X := by
      refine (measureReal_mono ?_).trans hτX
      intro ω hω
      change R_loc < |X ω|
      have h1 : |α * X ω| ≤ |X ω| := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right hα_abs_le1 (abs_nonneg _)).trans_eq (one_mul _)
      exact lt_of_lt_of_le hω h1
    have hcs3 := integral_indicator_abs_pow_le_of_memLp (p := 3) (hX_lp 6) hS_meas
    have hcs1 : ∫ ω, Set.indicator {ω | R_loc < |α * X ω|} (fun ω ↦ |X ω|) ω ∂P ≤
        Real.sqrt (∫ ω, |X ω| ^ 2 ∂P) * Real.sqrt (P.real {ω | R_loc < |α * X ω|}) := by
      simpa using integral_indicator_abs_pow_le_of_memLp (p := 1) (hX_lp 2) hS_meas
    have hsqrt6 : Real.sqrt (∫ ω, |X ω| ^ 6 ∂P) ≤
        Real.sqrt (B * Real.Gamma (6 / ϑ + 1)) * (N : ℝ) ^ (-(3 : ℝ) / 2) := by
      have h1 := Real.sqrt_le_sqrt hX_int_six
      rw [Real.sqrt_mul (by
        have := Real.Gamma_pos_of_pos (by positivity : 0 < (6 : ℝ) / ϑ + 1); positivity)] at h1
      have h2 : Real.sqrt ((N : ℝ) ^ (-(6 : ℝ) / 2)) = (N : ℝ) ^ (-(3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
      rwa [h2] at h1
    have hsqrt2 : Real.sqrt (∫ ω, |X ω| ^ 2 ∂P) ≤
        Real.sqrt (B * Real.Gamma (2 / ϑ + 1)) * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
      have h1 := Real.sqrt_le_sqrt (by simpa [sq_abs] using hX_int_sq :
        ∫ ω, |X ω| ^ 2 ∂P ≤ (B * Real.Gamma (2 / ϑ + 1)) * (N : ℝ) ^ (-(2 : ℝ) / 2))
      rw [Real.sqrt_mul (by
        have := Real.Gamma_pos_of_pos (by positivity : 0 < (2 : ℝ) / ϑ + 1); positivity)] at h1
      have h2 : Real.sqrt ((N : ℝ) ^ (-(2 : ℝ) / 2)) = (N : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
      rwa [h2] at h1
    have hsqrtτ : Real.sqrt (P.real {ω | R_loc < |α * X ω|}) ≤ Real.sqrt τ_X :=
      Real.sqrt_le_sqrt hS_le
    have ht1 : ∫ ω, Set.indicator {ω | R_loc < |α * X ω|} (fun ω ↦ |X ω| ^ 3) ω ∂P ≤
        Real.sqrt (B * Real.Gamma (6 / ϑ + 1)) * (N : ℝ) ^ (-(3 : ℝ) / 2) * Real.sqrt τ_X :=
      hcs3.trans (mul_le_mul hsqrt6 hsqrtτ (Real.sqrt_nonneg _) (by positivity))
    have ht2 : (∫ ω, X ω ^ 2 ∂P) *
        (∫ ω, Set.indicator {ω | R_loc < |α * X ω|} (fun ω ↦ |X ω|) ω ∂P) ≤
        (B * Real.Gamma (2 / ϑ + 1)) * Real.sqrt (B * Real.Gamma (2 / ϑ + 1)) *
          (N : ℝ) ^ (-(3 : ℝ) / 2) * Real.sqrt τ_X := by
      have h1 : ∫ ω, Set.indicator {ω | R_loc < |α * X ω|} (fun ω ↦ |X ω|) ω ∂P ≤
          Real.sqrt (B * Real.Gamma (2 / ϑ + 1)) * (N : ℝ) ^ (-(1 : ℝ) / 2) * Real.sqrt τ_X :=
        hcs1.trans (mul_le_mul hsqrt2 hsqrtτ (Real.sqrt_nonneg _) (by positivity))
      have h2 := mul_le_mul hX_int_sq h1
        (integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω)
        (by have := Real.Gamma_pos_of_pos (by positivity : 0 < (2 : ℝ) / ϑ + 1); positivity)
      have hrp : (N : ℝ) ^ (-(2 : ℝ) / 2) * (N : ℝ) ^ (-(1 : ℝ) / 2) =
          (N : ℝ) ^ (-(3 : ℝ) / 2) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      exact h2.trans_eq (by rw [← hrp]; ring)
    dsimp only [M_tail]
    linarith [ht1, ht2]
  set B_good : ℝ := (N : ℝ) ^ (-(3 : ℝ) / 2) * (L₃ * M_mom + G₃ * M_tail * Real.sqrt τ_X)
  set B_bad : ℝ := 2 * G₃ * (N : ℝ) ^ (-(3 : ℝ) / 2) * M_mom
  have hM_mom_nn : 0 ≤ M_mom := by
    have h1 := Real.Gamma_pos_of_pos (by positivity : 0 < (3 : ℝ) / ϑ + 1)
    have h2 := Real.Gamma_pos_of_pos (by positivity : 0 < (2 : ℝ) / ϑ + 1)
    have h3 := Real.Gamma_pos_of_pos (by positivity : 0 < (1 : ℝ) / ϑ + 1)
    positivity
  have hM_tail_nn : 0 ≤ M_tail := by
    have h2 := Real.Gamma_pos_of_pos (by positivity : 0 < (2 : ℝ) / ϑ + 1)
    positivity
  have hB_good_nn : 0 ≤ B_good := by positivity
  have hB_bad_nn : 0 ≤ B_bad := by positivity
  have hΔ_good : ∀ w ∈ GoodW, |Δ w| ≤ B_good := fun w hw ↦ by
    have hloc3 : ∀ t : ℝ, |t| ≤ R_loc → |iteratedDeriv 2 (h w) t| ≤ L₃ := fun t ht ↦ by
      rw [hh_deriv2]
      have hsum_abs : |u * σ * w.2 + t| * (2 * Λ) ≤ 1 / 4 := by
        have h1 : |u * σ * w.2 + t| ≤ 1 / (8 * Λ) := by
          have hadd := abs_add_le (u * σ * w.2) t
          have h2 : |u * σ * w.2| ≤ 1 / (16 * Λ) := hw.2
          have h3 : |t| ≤ 1 / (16 * Λ) := ht
          have h16 : 1 / (16 * Λ) + 1 / (16 * Λ) = 1 / (8 * Λ) := by ring
          linarith
        exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by
          field_simp [hΛ_pos.ne']; ring)
      have h3 := abs_iteratedDeriv_prod_perturbedResolventTrace_im_local_le hN
        (isHermitian_hermMat w.1) (isHermitian_hermBasis p) (sum_sum_norm_hermBasis_le_two p)
        hz (by linarith : (1 : ℝ) ≤ 2 * Λ) hc_η hNη hw.1 hsum_abs (m := 3) (by norm_num)
      have hmax : max (2 * (2 * Λ)) (6 * (4 * (2 * Λ)) ^ 3 / c_η) =
          max (4 * Λ) (6 * (8 * Λ) ^ 3 / c_η) := by congr 1 <;> ring
      simpa [prodImStieltjes_add_smul, hmax, L₃] using h3
    have hst := abs_integral_mul_sub_var_mul_integral_deriv_local_le hX_meas (hX_lp 3) hX0
      (hh_cd w) hL₃_nn hG₃_nn hloc3 (hbd3 w) α
    refine hst.trans ?_
    have h1 : α ^ 2 * L₃ *
        ((1 / 2) * (∫ ω, |X ω| ^ 3 ∂P) + (∫ ω, X ω ^ 2 ∂P) * (∫ ω, |X ω| ∂P)) ≤
        L₃ * ((N : ℝ) ^ (-(3 : ℝ) / 2) * M_mom) :=
      mul_le_mul (mul_le_of_le_one_left hL₃_nn hα_sq_le1) hmom_bd
        (add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3))
          (mul_nonneg hvar_nn (integral_nonneg fun _ ↦ abs_nonneg _))) hL₃_nn
    have h2 : α ^ 2 * G₃ *
        ((1 / 2) * (∫ ω, Set.indicator {ω | R_loc < |α * X ω|} (fun ω ↦ |X ω| ^ 3) ω ∂P) +
         (∫ ω, X ω ^ 2 ∂P) *
           (∫ ω, Set.indicator {ω | R_loc < |α * X ω|} (fun ω ↦ |X ω|) ω ∂P)) ≤
        G₃ * ((N : ℝ) ^ (-(3 : ℝ) / 2) * M_tail * Real.sqrt τ_X) :=
      mul_le_mul (mul_le_of_le_one_left hG₃_nn hα_sq_le1) htail_bd
        (add_nonneg
          (mul_nonneg (by norm_num) (integral_nonneg fun ω ↦
            Set.indicator_nonneg (fun _ _ ↦ pow_nonneg (abs_nonneg _) 3) ω))
          (mul_nonneg hvar_nn
            (integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω))) hG₃_nn
    dsimp only [B_good]
    exact (add_le_add h1 h2).trans_eq (by ring)
  have hΔ_bad : ∀ w, |Δ w| ≤ B_bad := fun w ↦ by
    have hst := abs_integral_mul_sub_var_mul_integral_deriv_global_le hX_meas (hX_lp 3) hX0
      (hh_cd w) hG₃_nn (hbd3 w) α
    refine hst.trans ?_
    have hαG : 2 * α ^ 2 * G₃ ≤ 2 * G₃ := by
      rw [mul_assoc, mul_comm (α ^ 2), ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) hα_sq_le1
    have h1 := mul_le_mul hαG hmom_bd
      (add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3))
        (mul_nonneg hvar_nn (integral_nonneg fun _ ↦ abs_nonneg _))) (by positivity)
    calc _ ≤ 2 * G₃ * ((N : ℝ) ^ (-(3 : ℝ) / 2) * M_mom) := h1
      _ = B_bad := by dsimp only [B_bad]; ring
  -- Probability bound for `GoodWᶜ` under `μ.map W`.
  have hGoodW_compl : (μ.map W).real GoodWᶜ ≤ μ.real E_bad + τ_X + τ_G := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hW_meas.aemeasurable hGoodW_meas.compl,
      ← measureReal_def]
    have hsub : W ⁻¹' GoodWᶜ ⊆
        (E_bad ∪ {ωg : Ω × (Fin N × Fin N → ℝ) | R_loc < |X ωg.1|}) ∪
          {ωg : Ω × (Fin N × Fin N → ℝ) | R_loc < |σ * ωg.2 p|} := by
      intro ωg hωg
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      obtain ⟨⟨hnotE, hX_le⟩, hG_le⟩ := hnot
      have hX_le' : |X ωg.1| ≤ R_loc := not_lt.mp hX_le
      have hG_le' : |σ * ωg.2 p| ≤ R_loc := not_lt.mp hG_le
      apply hωg
      refine ⟨?_, ?_⟩
      · intro r a b
        set s₀ := -(α * X ωg.1 + u * σ * ωg.2 p)
        have hmat : hermMat (restCoords H P u p ωg) =
            interpWigner H P u ωg + s₀ • hermBasis p := by
          rw [interpWigner_eq_hermMat_restCoords_add hH P u p ωg]
          dsimp only [s₀]; rw [neg_smul, add_neg_cancel_right]
        have hs₀ : |s₀| * Λ ≤ 1 / 4 := by
          have h1 : |α * X ωg.1| ≤ R_loc := by
            rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hα_abs_le1 (abs_nonneg _)).trans
              (by simpa using hX_le')
          have h2 : |u * σ * ωg.2 p| ≤ R_loc := by
            rw [mul_assoc, abs_mul, abs_of_nonneg hu_nn]
            exact (mul_le_mul_of_nonneg_right hu_le1 (abs_nonneg _)).trans (by simpa using hG_le')
          have h3 : |s₀| ≤ 1 / (8 * Λ) := by
            dsimp only [s₀, R_loc] at h1 h2 ⊢; rw [abs_neg]
            have h16 : 1 / (16 * Λ) + 1 / (16 * Λ) = 1 / (8 * Λ) := by ring
            linarith [abs_add_le (α * X ωg.1) (u * σ * ωg.2 p)]
          calc |s₀| * Λ ≤ (1 / (8 * Λ)) * Λ := mul_le_mul_of_nonneg_right h3 hΛ_pos.le
            _ = 1 / 8 := by field_simp [hΛ_pos.ne']
            _ ≤ 1 / 4 := by norm_num
        have hpert := Matrix.norm_perturbedResolvent_apply_le_two_mul
          (isHermitian_interpWigner hH P u ωg) (isHermitian_hermBasis p) (hz r)
          (sum_sum_norm_hermBasis_le_two p) hΛ_pos.le (hgood ωg hnotE r) hs₀ a b
        change ‖(hermMat (restCoords H P u p ωg) - z r • 1)⁻¹ a b‖ ≤ 2 * Λ
        simpa [Matrix.perturbedResolvent_def, hmat] using hpert
      · change |u * σ * ωg.2 p| ≤ R_loc
        rw [mul_assoc, abs_mul, abs_of_nonneg hu_nn]
        exact (mul_le_mul_of_nonneg_right hu_le1 (abs_nonneg _)).trans (by simpa using hG_le')
    have hμX : μ.real {ωg : Ω × (Fin N × Fin N → ℝ) | R_loc < |X ωg.1|} =
        P.real {ω | R_loc < |X ω|} := by
      have heq : {ωg : Ω × (Fin N × Fin N → ℝ) | R_loc < |X ωg.1|} =
          {ω | R_loc < |X ω|} ×ˢ Set.univ := by ext ωg; simp
      rw [heq, measureReal_def, Measure.prod_prod, measure_univ, mul_one, measureReal_def]
    have hμG : μ.real {ωg : Ω × (Fin N × Fin N → ℝ) | R_loc < |σ * ωg.2 p|} =
        (gaussianMatrixMeasure N).real {g | R_loc < |σ * g p|} := by
      have heq : {ωg : Ω × (Fin N × Fin N → ℝ) | R_loc < |σ * ωg.2 p|} =
          Set.univ ×ˢ {g | R_loc < |σ * g p|} := by ext ωg; simp
      rw [heq, measureReal_def, Measure.prod_prod, measure_univ, one_mul, measureReal_def]
    calc μ.real (W ⁻¹' GoodWᶜ)
        ≤ μ.real ((E_bad ∪ {ωg | R_loc < |X ωg.1|}) ∪ {ωg | R_loc < |σ * ωg.2 p|}) :=
          measureReal_mono hsub
      _ ≤ μ.real (E_bad ∪ {ωg | R_loc < |X ωg.1|}) + μ.real {ωg | R_loc < |σ * ωg.2 p|} :=
          measureReal_union_le _ _
      _ ≤ μ.real E_bad + μ.real {ωg | R_loc < |X ωg.1|} + μ.real {ωg | R_loc < |σ * ωg.2 p|} := by
          linarith [measureReal_union_le (μ := μ) E_bad {ωg | R_loc < |X ωg.1|}]
      _ ≤ μ.real E_bad + τ_X + τ_G := by rw [hμX, hμG]; linarith
  -- Integrate the good/bad pointwise bound over `μ.map W`.
  have hint_Δ : |∫ w, Δ w ∂(μ.map W)| ≤ B_good + B_bad * (μ.real E_bad + τ_X + τ_G) := by
    have hmaj_int : Integrable (fun w ↦ B_good + GoodWᶜ.indicator (fun _ ↦ B_bad) w) (μ.map W) :=
      (integrable_const B_good).add ((integrable_const B_bad).indicator hGoodW_meas.compl)
    calc |∫ w, Δ w ∂(μ.map W)|
        ≤ ∫ w, |Δ w| ∂(μ.map W) := abs_integral_le_integral_abs
      _ ≤ ∫ w, (B_good + GoodWᶜ.indicator (fun _ ↦ B_bad) w) ∂(μ.map W) := by
          refine integral_mono hΔ_int.abs hmaj_int fun w ↦ ?_
          by_cases hw : w ∈ GoodW
          · simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hw), add_zero]
            exact hΔ_good w hw
          · simp only [Set.indicator_of_mem (Set.mem_compl hw)]
            linarith [hΔ_bad w]
      _ = B_good + B_bad * (μ.map W).real GoodWᶜ := by
          rw [integral_add (integrable_const B_good)
                ((integrable_const B_bad).indicator hGoodW_meas.compl),
            integral_const, probReal_univ, one_smul,
            integral_indicator_const _ hGoodW_meas.compl, smul_eq_mul, mul_comm]
      _ ≤ B_good + B_bad * (μ.real E_bad + τ_X + τ_G) := by gcongr
  have hα'_le : |α'| ≤ (2 / c₁) * u := by
    simpa [abs_of_nonneg hu_nn] using abs_deriv_interpCoeff_le hN hW hu_sq hp
  calc |α'| * |∫ w, Δ w ∂(μ.map W)|
      ≤ ((2 / c₁) * u) * (B_good + B_bad * (μ.real E_bad + τ_X + τ_G)) :=
        mul_le_mul hα'_le hint_Δ (abs_nonneg _) (by positivity)
    _ = ((2 / c₁) * u) * (N : ℝ) ^ (-(3 : ℝ) / 2) *
          (L₃ * M_mom + G₃ * M_tail * Real.sqrt τ_X +
           2 * G₃ * M_mom * (μ.real E_bad + τ_X + τ_G)) := by
        dsimp only [B_good, B_bad]; ring

end CoordinateBounds

/-! ### Section 3: Main bulk Green-function comparison theorem -/

section MainComparison

private lemma hasDerivWithinAt_interpWigner_bound {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {c₁ c₂ c₃ ϑ B u U c_η C_inv c_Λ δ₀ D C_L C_G : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hC : IsComplexHermitianEnsemble H P)
    (hT : ∀ i j : Fin N, HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) P ϑ B)
    (hc₁ : 0 < c₁) (hϑ_pos : 0 < ϑ) (hB_pos : 0 < B)
    (hu_nn : 0 ≤ u) (hu_leU : u ≤ U) (hU_le1 : U ≤ 1) (hu_sq_c1 : u ^ 2 < c₁ / 2)
    {z : Fin k → ℂ} (hz : ∀ r, 0 < (z r).im) (hc_η_pos : 0 < c_η)
    (hNη : ∀ r, c_η ≤ (N : ℝ) * (z r).im) (hC_inv_ge1 : 1 ≤ C_inv)
    (hinv_bd : ∀ r, ((z r).im)⁻¹ ≤ C_inv) (hc_Λ_pos : 0 < c_Λ) (hδ₀_pos : 0 < δ₀)
    (hΛ_ge1 : 1 ≤ c_Λ * (N : ℝ) ^ δ₀) (h3δk : 3 * δ₀ * (k : ℝ) ≤ 1 / 8)
    (h4kD : 4 * (k : ℝ) - D ≤ 1 / 8) (hD_nn : 0 ≤ D)
    (hC_L_eq : C_L = max (4 * c_Λ) (6 * (8 * c_Λ) ^ 3 / c_η))
    (hC_G_nn : 0 ≤ C_G) (hC_G_eq : 6 * C_inv ^ 4 = C_G * (N : ℝ) ^ 4)
    {E_bad : Set (Ω × (Fin N × Fin N → ℝ))} (hE_meas : MeasurableSet E_bad)
    (hE_prob : (P.prod (gaussianMatrixMeasure N)).real E_bad ≤ (N : ℝ) ^ (-D))
    (hgood_Λ : ∀ ωg, ωg ∉ E_bad → ∀ r a b,
      ‖(interpWigner H P u ωg - z r • 1)⁻¹ a b‖ ≤ c_Λ * (N : ℝ) ^ δ₀)
    (hτX_all : ∀ p : Fin N × Fin N,
      P.real {ω | 1 / (16 * (c_Λ * (N : ℝ) ^ δ₀)) < |hermCoord (H ω) p|} ≤
        (N : ℝ) ^ (-(2 * D)))
    (hτG_all : ∀ p : Fin N × Fin N,
      (gaussianMatrixMeasure N).real
        {g | 1 / (16 * (c_Λ * (N : ℝ) ^ δ₀)) < |gueScale N p * g p|} ≤
        (N : ℝ) ^ (-(2 * D))) :
    ∃ d : ℝ,
      HasDerivWithinAt
        (fun s ↦ ∫ ωg, prodImStieltjes z (interpWigner H P s ωg)
          ∂(P.prod (gaussianMatrixMeasure N)))
        d (Set.Icc 0 U) u ∧
      ‖d‖ ≤
        ((k : ℝ) ^ 2 * C_L ^ k + (k : ℝ) ^ 2 * C_G ^ k +
          (2 / c₁) * ((k : ℝ) ^ 3 * C_L ^ k *
            ((1 / 2) * (B * Real.Gamma (3 / ϑ + 1)) +
              (B * Real.Gamma (2 / ϑ + 1)) * (B * Real.Gamma (1 / ϑ + 1))) +
            (k : ℝ) ^ 3 * C_G ^ k *
              ((1 / 2) * Real.sqrt (B * Real.Gamma (6 / ϑ + 1)) +
                (B * Real.Gamma (2 / ϑ + 1)) * Real.sqrt (B * Real.Gamma (2 / ϑ + 1))) +
            6 * (k : ℝ) ^ 3 * C_G ^ k *
              ((1 / 2) * (B * Real.Gamma (3 / ϑ + 1)) +
                (B * Real.Gamma (2 / ϑ + 1)) * (B * Real.Gamma (1 / ϑ + 1))))) *
        U * (N : ℝ) ^ ((3 : ℝ) / 4 - 1 / 8) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hu_le1 : u ≤ 1 := hu_leU.trans hU_le1
  have hU_nn : 0 ≤ U := hu_nn.trans hu_leU
  set μ := P.prod (gaussianMatrixMeasure N)
  set Λ : ℝ := c_Λ * (N : ℝ) ^ δ₀
  set τ : ℝ := (N : ℝ) ^ (-(2 * D))
  set M_mom : ℝ := (1 / 2) * (B * Real.Gamma (3 / ϑ + 1)) +
    (B * Real.Gamma (2 / ϑ + 1)) * (B * Real.Gamma (1 / ϑ + 1))
  set M_tail : ℝ := (1 / 2) * Real.sqrt (B * Real.Gamma (6 / ϑ + 1)) +
    (B * Real.Gamma (2 / ϑ + 1)) * Real.sqrt (B * Real.Gamma (2 / ϑ + 1))
  have hM_mom_nn : 0 ≤ M_mom := by
    have := Real.Gamma_pos_of_pos (by positivity : 0 < (3 : ℝ) / ϑ + 1)
    have := Real.Gamma_pos_of_pos (by positivity : 0 < (2 : ℝ) / ϑ + 1)
    have := Real.Gamma_pos_of_pos (by positivity : 0 < (1 : ℝ) / ϑ + 1); positivity
  have hM_tail_nn : 0 ≤ M_tail := by
    have := Real.Gamma_pos_of_pos (by positivity : 0 < (2 : ℝ) / ϑ + 1); positivity
  have hC_L_pos : 0 < C_L := by rw [hC_L_eq]; exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hτ_nn : 0 ≤ τ := Real.rpow_nonneg hN_pos.le _
  have hsqrt_τ : Real.sqrt τ = (N : ℝ) ^ (-D) := by
    dsimp only [τ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
  have hτ_le_ND : τ ≤ (N : ℝ) ^ (-D) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hder := hasDerivAt_integral_prodImStieltjes_interpWigner hN hW hu_sq_c1 hz
  refine ⟨_, hder.hasDerivWithinAt, ?_⟩
  rw [Real.norm_eq_abs]
  have hmax_le : max (4 * Λ) (6 * (8 * Λ) ^ 3 / c_η) ≤ C_L * (N : ℝ) ^ (3 * δ₀) := by
    have hN3 : (N : ℝ) ^ δ₀ ≤ (N : ℝ) ^ (3 * δ₀) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hpow3 : Λ ^ 3 = c_Λ ^ 3 * (N : ℝ) ^ (3 * δ₀) := by
      dsimp only [Λ]
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ δ₀) 3, ← Real.rpow_mul hN_pos.le]
      congr 2; push_cast; ring
    rw [hC_L_eq]; refine max_le ?_ ?_
    · exact (mul_le_mul (le_max_left _ _) hN3 (by positivity) (by
        exact le_trans (by positivity) (le_max_left _ _))).trans_eq' (by dsimp only [Λ]; ring)
    · exact (mul_le_mul (le_max_right _ _) le_rfl (by positivity) (by
        exact le_trans (by positivity) (le_max_left _ _))).trans_eq'
        (by rw [mul_pow 8 Λ, hpow3]; ring)
  have hpow_le : (max (4 * Λ) (6 * (8 * Λ) ^ 3 / c_η)) ^ k ≤ C_L ^ k * (N : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 := pow_le_pow_left₀ (le_trans (by positivity) (le_max_left _ _)) hmax_le k
    rw [mul_pow C_L, ← Real.rpow_natCast ((N : ℝ) ^ (3 * δ₀)) k, ← Real.rpow_mul hN_pos.le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1 h3δk) (by positivity))
  have hL3_le : (k : ℝ) ^ 3 * (max (4 * Λ) (6 * (8 * Λ) ^ 3 / c_η)) ^ k ≤
      (k : ℝ) ^ 3 * C_L ^ k * (N : ℝ) ^ (1 / 8 : ℝ) :=
    (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq (by ring)
  have hL2_le : (k : ℝ) ^ 2 * (max (2 * Λ) (6 * (4 * Λ) ^ 3 / c_η)) ^ k ≤
      (k : ℝ) ^ 2 * C_L ^ k * (N : ℝ) ^ (1 / 8 : ℝ) := by
    have hm : max (2 * Λ) (6 * (4 * Λ) ^ 3 / c_η) ≤ max (4 * Λ) (6 * (8 * Λ) ^ 3 / c_η) :=
      max_le_max (by linarith) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by norm_num))
        hc_η_pos.le)
    have h2 := (pow_le_pow_left₀ (le_trans (by positivity) (le_max_left _ _)) hm k).trans hpow_le
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
  have hG_pow : (6 * C_inv ^ 4) ^ k = C_G ^ k * (N : ℝ) ^ (4 * (k : ℝ)) := by
    rw [hC_G_eq, mul_pow, ← pow_mul, ← Real.rpow_natCast (N : ℝ) (4 * k)]; push_cast; rfl
  have hND_prod : (N : ℝ) ^ (4 * (k : ℝ)) * (N : ℝ) ^ (-D) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hN_pos]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  set B_diag : ℝ := (U / (N : ℝ)) *
    ((k : ℝ) ^ 2 * C_L ^ k + (k : ℝ) ^ 2 * C_G ^ k) * (N : ℝ) ^ (1 / 8 : ℝ)
  set B_off : ℝ := ((2 / c₁) * U) * (N : ℝ) ^ (-(3 : ℝ) / 2) *
    ((k : ℝ) ^ 3 * C_L ^ k * M_mom + (k : ℝ) ^ 3 * C_G ^ k * M_tail +
     6 * (k : ℝ) ^ 3 * C_G ^ k * M_mom) * (N : ℝ) ^ (1 / 8 : ℝ)
  have hB_off_nn : 0 ≤ B_off := by positivity
  have hterm_le : ∀ p : Fin N × Fin N,
      |∫ ωg, ((if p.1 = p.2 then 0 else deriv (fun s ↦ interpCoeff H P s p.1 p.2) u) *
          hermCoord (H ωg.1) p + gueScale N p * ωg.2 p) *
          deriv (fun s ↦ prodImStieltjes z
            (hermMat (restCoords H P u p ωg) + s • hermBasis p))
            (interpCoeff H P u p.1 p.2 * hermCoord (H ωg.1) p +
              u * gueScale N p * ωg.2 p) ∂μ| ≤
        if p.1 = p.2 then B_diag else B_off := by
    intro p
    by_cases hp : p.1 = p.2
    · conv_rhs => rw [ite_eq_left hp]
      refine (abs_diag_coord_term_le hN hW hu_nn hp hz hc_η_pos hNη hC_inv_ge1 hinv_bd hΛ_ge1
        hE_meas hgood_Λ).trans ?_
      have hG2_tail : (k : ℝ) ^ 2 * (6 * C_inv ^ 4) ^ k * μ.real E_bad ≤
          (k : ℝ) ^ 2 * C_G ^ k * (N : ℝ) ^ (1 / 8 : ℝ) := by
        rw [hG_pow]
        have h1 : (k : ℝ) ^ 2 * (C_G ^ k * (N : ℝ) ^ (4 * (k : ℝ))) * μ.real E_bad ≤
            (k : ℝ) ^ 2 * (C_G ^ k * (N : ℝ) ^ (4 * (k : ℝ))) * (N : ℝ) ^ (-D) := by gcongr
        refine h1.trans ?_
        rw [show (k : ℝ) ^ 2 * (C_G ^ k * (N : ℝ) ^ (4 * (k : ℝ))) * (N : ℝ) ^ (-D) =
          (k : ℝ) ^ 2 * C_G ^ k * ((N : ℝ) ^ (4 * (k : ℝ)) * (N : ℝ) ^ (-D)) by ring]; gcongr
      have huN : u / (N : ℝ) ≤ U / (N : ℝ) := div_le_div_of_nonneg_right hu_leU hN_pos.le
      have hsum_bd : (k : ℝ) ^ 2 * (max (2 * Λ) (6 * (4 * Λ) ^ 3 / c_η)) ^ k +
          (k : ℝ) ^ 2 * (6 * C_inv ^ 4) ^ k * μ.real E_bad ≤
          ((k : ℝ) ^ 2 * C_L ^ k + (k : ℝ) ^ 2 * C_G ^ k) * (N : ℝ) ^ (1 / 8 : ℝ) := by linarith
      have hnn : 0 ≤ max (2 * Λ) (6 * (4 * Λ) ^ 3 / c_η) :=
        le_trans (by positivity) (le_max_left _ _)
      exact (mul_le_mul huN hsum_bd (by positivity) (by positivity)).trans_eq (by
        dsimp only [B_diag]; ring)
    · conv_rhs => rw [ite_eq_right hp]
      refine (abs_offDiag_coord_term_le hN hW hC hT hu_nn hu_le1 hu_sq_c1.le hp hz hc_η_pos hNη
        hC_inv_ge1 hinv_bd hΛ_ge1 hE_meas hgood_Λ hτ_nn hτ_nn (hτX_all p) (hτG_all p)).trans ?_
      have h1 : (k : ℝ) ^ 3 * (max (4 * Λ) (6 * (8 * Λ) ^ 3 / c_η)) ^ k * M_mom ≤
          (k : ℝ) ^ 3 * C_L ^ k * M_mom * (N : ℝ) ^ (1 / 8 : ℝ) :=
        (mul_le_mul_of_nonneg_right hL3_le hM_mom_nn).trans_eq (by ring)
      have h2 : (k : ℝ) ^ 3 * (6 * C_inv ^ 4) ^ k * M_tail * Real.sqrt τ ≤
          (k : ℝ) ^ 3 * C_G ^ k * M_tail * (N : ℝ) ^ (1 / 8 : ℝ) := by
        rw [hG_pow, hsqrt_τ, show (k : ℝ) ^ 3 * (C_G ^ k * (N : ℝ) ^ (4 * (k : ℝ))) * M_tail *
          (N : ℝ) ^ (-D) = (k : ℝ) ^ 3 * C_G ^ k * M_tail *
          ((N : ℝ) ^ (4 * (k : ℝ)) * (N : ℝ) ^ (-D)) by ring]; gcongr
      have h3 : 2 * ((k : ℝ) ^ 3 * (6 * C_inv ^ 4) ^ k) * M_mom * (μ.real E_bad + τ + τ) ≤
          6 * (k : ℝ) ^ 3 * C_G ^ k * M_mom * (N : ℝ) ^ (1 / 8 : ℝ) := by
        have hsum3 : μ.real E_bad + τ + τ ≤ 3 * (N : ℝ) ^ (-D) := by linarith
        rw [hG_pow]
        have h3a : 2 * ((k : ℝ) ^ 3 * (C_G ^ k * (N : ℝ) ^ (4 * (k : ℝ)))) * M_mom *
            (μ.real E_bad + τ + τ) ≤ 2 * ((k : ℝ) ^ 3 * (C_G ^ k * (N : ℝ) ^ (4 * (k : ℝ)))) *
            M_mom * (3 * (N : ℝ) ^ (-D)) := by gcongr
        refine h3a.trans ?_
        rw [show 2 * ((k : ℝ) ^ 3 * (C_G ^ k * (N : ℝ) ^ (4 * (k : ℝ)))) * M_mom *
          (3 * (N : ℝ) ^ (-D)) = 6 * (k : ℝ) ^ 3 * C_G ^ k * M_mom *
          ((N : ℝ) ^ (4 * (k : ℝ)) * (N : ℝ) ^ (-D)) by ring]; gcongr
      have hinner : (k : ℝ) ^ 3 * (max (4 * Λ) (6 * (8 * Λ) ^ 3 / c_η)) ^ k * M_mom +
          (k : ℝ) ^ 3 * (6 * C_inv ^ 4) ^ k * M_tail * Real.sqrt τ +
          2 * ((k : ℝ) ^ 3 * (6 * C_inv ^ 4) ^ k) * M_mom * (μ.real E_bad + τ + τ) ≤
          ((k : ℝ) ^ 3 * C_L ^ k * M_mom + (k : ℝ) ^ 3 * C_G ^ k * M_tail +
            6 * (k : ℝ) ^ 3 * C_G ^ k * M_mom) * (N : ℝ) ^ (1 / 8 : ℝ) := by linarith
      have hpre : ((2 / c₁) * u) * (N : ℝ) ^ (-(3 : ℝ) / 2) ≤
          ((2 / c₁) * U) * (N : ℝ) ^ (-(3 : ℝ) / 2) := by gcongr
      have hnn : 0 ≤ max (4 * Λ) (6 * (8 * Λ) ^ 3 / c_η) :=
        le_trans (by positivity) (le_max_left _ _)
      exact (mul_le_mul hpre hinner (by positivity) (by positivity)).trans_eq (by
        dsimp only [B_off]; ring)
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun p _ ↦ hterm_le p).trans ?_
  have hsum_split : (∑ p : Fin N × Fin N, if p.1 = p.2 then B_diag else B_off) ≤
      (N : ℝ) * B_diag + (N : ℝ) ^ 2 * B_off := by
    refine (Finset.sum_le_sum fun p _ ↦ ?_ : _ ≤ ∑ p : Fin N × Fin N,
      ((if p.1 = p.2 then B_diag else 0) + B_off)).trans ?_
    · split_ifs; exacts [le_add_of_nonneg_right hB_off_nn, by rw [zero_add]]
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, ← sq, Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, le_refl]
  refine hsum_split.trans ?_
  have hdiag_simp : (N : ℝ) * B_diag =
      U * ((k : ℝ) ^ 2 * C_L ^ k + (k : ℝ) ^ 2 * C_G ^ k) * (N : ℝ) ^ (1 / 8 : ℝ) := by
    dsimp only [B_diag]; field_simp [hN_pos.ne']
  have hoff_simp : (N : ℝ) ^ 2 * B_off =
      (2 / c₁) * U * ((k : ℝ) ^ 3 * C_L ^ k * M_mom + (k : ℝ) ^ 3 * C_G ^ k * M_tail +
        6 * (k : ℝ) ^ 3 * C_G ^ k * M_mom) * (N : ℝ) ^ ((3 : ℝ) / 4 - 1 / 8) := by
    dsimp only [B_off]
    have hrp : (N : ℝ) ^ 2 * (N : ℝ) ^ (-(3 : ℝ) / 2) * (N : ℝ) ^ (1 / 8 : ℝ) =
        (N : ℝ) ^ ((3 : ℝ) / 4 - 1 / 8) := by
      rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      congr 1; norm_num
    rw [← hrp]; ring
  have hrp1 : (N : ℝ) ^ (1 / 8 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4 - 1 / 8) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  rw [hdiag_simp, hoff_simp]
  have h1 : U * ((k : ℝ) ^ 2 * C_L ^ k + (k : ℝ) ^ 2 * C_G ^ k) * (N : ℝ) ^ (1 / 8 : ℝ) ≤
      U * ((k : ℝ) ^ 2 * C_L ^ k + (k : ℝ) ^ 2 * C_G ^ k) * (N : ℝ) ^ ((3 : ℝ) / 4 - 1 / 8) := by
    gcongr
  dsimp only [M_mom, M_tail] at h1 ⊢; linarith

public section

/-- **Bulk Green-function comparison** between any complex Hermitian asymptotic Wigner ensemble
`H_N` with subexponential entry tails and its Gaussian-divisible partner
`divisibleWigner (H N) (P N)` at microscopic bulk spectral parameters
`bulkScaledZ E (n + 1) (x r) η`. -/
theorem bulk_green_comparison_divisibleWigner
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ ϑ B : ℝ}
    (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hC : ∀ N, 0 < N → IsComplexHermitianEnsemble (H N) (P N))
    (hT : ∀ N, 0 < N → ∀ i j : Fin N,
      HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B)
    {E : ℝ} (hE : E ∈ Set.Ioo (-2 : ℝ) 2)
    (k : ℕ) (hk : 1 ≤ k) {R η : ℝ} (_hR : 0 < R) (hη : 0 < η) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x : Fin k → ℝ, (∀ r, |x r| ≤ R) →
      |(∫ ω, ∏ r : Fin k, (resolventTransform ((H (n + 1) ω).spectralMeasure
          ((hW (n + 1) (Nat.succ_pos n)).isHermitian ω) : Measure ℝ)
          (bulkScaledZ E (n + 1) (x r) η)).im ∂(P (n + 1))) -
       (∫ ωg, ∏ r : Fin k, (resolventTransform
          ((divisibleWigner (H (n + 1)) (P (n + 1)) ωg).spectralMeasure
            (isHermitian_divisibleWigner (hW (n + 1) (Nat.succ_pos n)).isHermitian
              (P (n + 1)) ωg) : Measure ℝ)
          (bulkScaledZ E (n + 1) (x r) η)).im
          ∂((P (n + 1)).prod (gaussianMatrixMeasure (n + 1))))| ≤ ε := by
  -- Extract ensemble parameters and positivity constants.
  obtain ⟨hc₁, hc₁₂, hc₃, _, _, _, _, _, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def (H 1) (P 1) c₁ c₂ c₃).mp (hW 1 zero_lt_one)
  have hT1 := hT 1 zero_lt_one 0 0
  obtain ⟨hϑ_pos, hB_pos, _⟩ := (hasSubexpTail_def _ _ _ _).mp hT1
  set ρ : ℝ := stdSemicircleDensity E
  have hρ_pos : 0 < ρ := stdSemicircleDensity_pos_iff.mpr hE
  set κ : ℝ := (2 - |E|) / 2
  have hκ_pos : 0 < κ := by
    have : |E| < 2 := abs_lt.mpr ⟨hE.1, hE.2⟩; dsimp only [κ]; linarith
  set c_η : ℝ := η / ρ
  have hc_η_pos : 0 < c_η := div_pos hη hρ_pos
  -- Uniform local-law parameters for `interpWigner`.
  set ϑ' : ℝ := min ϑ 1 / 2
  set B' : ℝ := max (B + 4 * Real.exp (1 / 2)) (Real.exp (4 ^ ϑ'))
  have hϑ'_pos : 0 < ϑ' := by positivity
  have hB'_pos : 0 < B' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set δ₀ : ℝ := 1 / (24 * ((k : ℝ) + 1))
  set δ : ℝ := δ₀ / 4
  set D : ℝ := 4 * (k : ℝ) + 10
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_le : δ₀ ≤ 1 / 48 := by
    have hk1 : (2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
    dsimp only [δ₀]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hδ₀_lt1 : δ₀ < 1 := by linarith
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < δ₀ / 2 := by dsimp only [δ]; linarith
  have hD_pos : 0 < D := by positivity
  -- Uniform local semicircle law threshold `N_ll`.
  obtain ⟨N_ll, hN_ll_pos, hLL⟩ := bulk_entrywise_local_semicircle_law_uniform
    hc₁ (by linarith : c₁ ≤ c₂ + 1) (by linarith : 0 ≤ c₃ + 1) hϑ'_pos hB'_pos hE
    hδ₀_pos hδ₀_lt1 hδ_pos hδ_lt hD_pos
  -- Tail thresholds for `X_p` and `g_p` beating `N^(-2D)`.
  set c_Λ : ℝ := max 1 (2 * ρ / η)
  have hc_Λ_pos : 0 < c_Λ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc_Λ_ge1 : 1 ≤ c_Λ := le_max_left _ _
  have hc_X_pos : 0 < (1 / (16 * c_Λ)) ^ ϑ := by positivity
  have hc_G_pos : 0 < 1 / (16 * c_Λ) := by positivity
  have hb_G_pos : 0 < 1 / 2 - δ₀ := by linarith
  have hb_X_pos : 0 < (1 / 2 - δ₀) * ϑ := mul_pos hb_G_pos hϑ_pos
  obtain ⟨N_X, _, hN_X⟩ := exists_rpow_exp_neg_le_rpow_neg hB_pos hc_X_pos hb_X_pos
    (by positivity : 0 < 2 * D)
  obtain ⟨N_G, _, hN_G⟩ := exists_rpow_exp_neg_le_rpow_neg
    (by positivity : 0 < 4 * Real.exp (1 / 2)) hc_G_pos hb_G_pos (by positivity : 0 < 2 * D)
  -- Explicit size constant `K_main` controlling the MVT bound `K_main * N^(-1/8)`.
  set M_mom : ℝ := (1 / 2) * (B * Real.Gamma (3 / ϑ + 1)) +
    (B * Real.Gamma (2 / ϑ + 1)) * (B * Real.Gamma (1 / ϑ + 1))
  set M_tail : ℝ := (1 / 2) * Real.sqrt (B * Real.Gamma (6 / ϑ + 1)) +
    (B * Real.Gamma (2 / ϑ + 1)) * Real.sqrt (B * Real.Gamma (2 / ϑ + 1))
  have hM_mom_nn : 0 ≤ M_mom := by
    have h1 := Real.Gamma_pos_of_pos (by positivity : 0 < (3 : ℝ) / ϑ + 1)
    have h2 := Real.Gamma_pos_of_pos (by positivity : 0 < (2 : ℝ) / ϑ + 1)
    have h3 := Real.Gamma_pos_of_pos (by positivity : 0 < (1 : ℝ) / ϑ + 1)
    positivity
  have hM_tail_nn : 0 ≤ M_tail := by
    have h2 := Real.Gamma_pos_of_pos (by positivity : 0 < (2 : ℝ) / ϑ + 1); positivity
  set C_L : ℝ := max (4 * c_Λ) (6 * (8 * c_Λ) ^ 3 / c_η)
  have hC_L_pos : 0 < C_L := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set C_G : ℝ := 6 * ((k : ℝ) * max 1 (ρ / η)) ^ 4
  have hC_G_nn : 0 ≤ C_G := by positivity
  set K_main : ℝ :=
    (k : ℝ) ^ 2 * C_L ^ k + (k : ℝ) ^ 2 * C_G ^ k +
    (2 / c₁) * ((k : ℝ) ^ 3 * C_L ^ k * M_mom +
      (k : ℝ) ^ 3 * C_G ^ k * M_tail + 6 * (k : ℝ) ^ 3 * C_G ^ k * M_mom)
  have hK_nn : 0 ≤ K_main := by positivity
  -- Thresholds for geometric/asymptotic conditions on `N = n + 1`.
  let N_t : ℕ := Nat.ceil ((2 / min (c₁ / 2) 1) ^ ((4 : ℝ) / 3)) + 1
  let N_re : ℕ := Nat.ceil (R / (ρ * κ)) + 1
  let N_im : ℕ := Nat.ceil ((η / ρ) ^ (δ₀⁻¹)) + 1
  let N_eps : ℕ := Nat.ceil (((K_main + 1) / ε) ^ (8 : ℝ)) + 1
  let N₀ : ℕ := max (max (max N_ll N_X) (max N_G N_t)) (max (max N_re N_im) N_eps)
  refine ⟨N₀, fun n hn x hx ↦ ?_⟩
  set N : ℕ := n + 1
  have hN_pos_nat : 0 < N := Nat.succ_pos n
  have hN_ge : N₀ ≤ N := le_trans hn (Nat.le_succ n)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos_nat
  have hN_ll : N_ll ≤ N := by omega
  have hN_X_ge : N_X ≤ N := by omega
  have hN_G_ge : N_G ≤ N := by omega
  have hN_t_ge : N_t ≤ N := by omega
  have hN_re_ge : N_re ≤ N := by omega
  have hN_im_ge : N_im ≤ N := by omega
  have hN_eps_ge : N_eps ≤ N := by omega
  -- Check `divisibleTime N < min (c₁ / 2) 1`.
  have hdt_lt : divisibleTime N < min (c₁ / 2) 1 := by
    have hm_pos : 0 < min (c₁ / 2) 1 := lt_min (by positivity) zero_lt_one
    have h1 : (2 / min (c₁ / 2) 1) ^ ((4 : ℝ) / 3) < (N : ℝ) := by
      have hceil := Nat.le_ceil ((2 / min (c₁ / 2) 1) ^ ((4 : ℝ) / 3))
      have hlt : (Nat.ceil ((2 / min (c₁ / 2) 1) ^ ((4 : ℝ) / 3)) : ℝ) < (N : ℝ) := by
        exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _) hN_t_ge
      exact lt_of_le_of_lt hceil hlt
    have h2 : 2 / min (c₁ / 2) 1 < (N : ℝ) ^ ((3 : ℝ) / 4) := by
      have hr := Real.rpow_lt_rpow (by positivity) h1 (by norm_num : (0 : ℝ) < 3 / 4)
      rwa [← Real.rpow_mul (by positivity), show (4 / 3 : ℝ) * (3 / 4) = 1 by norm_num,
        Real.rpow_one] at hr
    rw [divisibleTime_def, show -(3 : ℝ) / 4 = -((3 : ℝ) / 4) by ring,
      Real.rpow_neg hN_pos.le, ← one_div]
    rw [div_lt_iff₀ hm_pos] at h2
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
    linarith
  set U : ℝ := Real.sqrt (divisibleTime N)
  have hU_nn : 0 ≤ U := Real.sqrt_nonneg _
  have hU_sq : U ^ 2 = divisibleTime N := Real.sq_sqrt (divisibleTime_pos hN_pos_nat).le
  have hU_le1 : U ≤ 1 := by
    exact (Real.sqrt_le_sqrt (divisibleTime_le_one hN_pos_nat)).trans_eq Real.sqrt_one
  -- Spectral parameters `z r = bulkScaledZ E N (x r) η`.
  let z : Fin k → ℂ := fun r ↦ bulkScaledZ E N (x r) η
  have hz : ∀ r, 0 < (z r).im := fun r ↦ by
    simp only [z, bulkScaledZ_im]; exact div_pos hη (mul_pos hN_pos hρ_pos)
  have hNη : ∀ r, c_η ≤ (N : ℝ) * (z r).im := fun r ↦ by
    simp only [z, bulkScaledZ_im, c_η, ρ]
    field_simp [hN_pos.ne', hρ_pos.ne']; exact le_rfl
  set C_inv : ℝ := (k : ℝ) * max 1 (ρ / η) * (N : ℝ)
  have hC_inv_ge1 : 1 ≤ C_inv := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 : (1 : ℝ) ≤ (k : ℝ) * max 1 (ρ / η) := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ (k : ℝ) * max 1 (ρ / η) := mul_le_mul hk1 (le_max_left _ _) zero_le_one (by positivity)
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ ((k : ℝ) * max 1 (ρ / η)) * (N : ℝ) := mul_le_mul h1 hN1 zero_le_one (by positivity)
  have hinv_bd : ∀ r, ((z r).im)⁻¹ ≤ C_inv := fun r ↦ by
    simp only [z, bulkScaledZ_im, inv_div]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    calc (N : ℝ) * ρ / η = 1 * (ρ / η) * (N : ℝ) := by ring
      _ ≤ (k : ℝ) * max 1 (ρ / η) * (N : ℝ) := by
        gcongr
        exact le_max_right _ _
  have hNδ₀_ge : η / ρ ≤ (N : ℝ) ^ δ₀ := by
    have h1 : (η / ρ) ^ (δ₀⁻¹) ≤ (N : ℝ) := by
      have hceil := Nat.le_ceil ((η / ρ) ^ (δ₀⁻¹))
      have hle : (Nat.ceil ((η / ρ) ^ (δ₀⁻¹)) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) hN_im_ge
      exact hceil.trans hle
    have h2 := Real.rpow_le_rpow (by positivity) h1 hδ₀_pos.le
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hδ₀_pos.ne', Real.rpow_one] at h2
  have hre_bd : ∀ r, |(z r).re - E| ≤ κ := fun r ↦ by
    simp only [z, bulkScaledZ_re, add_sub_cancel_left, abs_div]
    rw [show stdSemicircleDensity E = ρ from rfl, abs_of_pos (mul_pos hN_pos hρ_pos)]
    have h1 : R / (ρ * κ) ≤ (N : ℝ) := by
      have hceil := Nat.le_ceil (R / (ρ * κ))
      have hle : (Nat.ceil (R / (ρ * κ)) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) hN_re_ge
      exact hceil.trans hle
    rw [div_le_iff₀ (mul_pos hN_pos hρ_pos)]
    have h2 := (div_le_iff₀ (mul_pos hρ_pos hκ_pos)).mp h1
    calc |x r| ≤ R := hx r
      _ ≤ (N : ℝ) * (ρ * κ) := h2
      _ = κ * ((N : ℝ) * ρ) := by ring
  set Λ : ℝ := c_Λ * (N : ℝ) ^ δ₀
  have hΛ_ge1 : 1 ≤ Λ := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ δ₀ := Real.one_le_rpow hN1 hδ₀_pos.le
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ c_Λ * (N : ℝ) ^ δ₀ := mul_le_mul hc_Λ_ge1 h1 zero_le_one (by positivity)
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ_ge1
  -- Set up the interpolating function `φ(u)` and relate endpoints `φ(0)` and `φ(U)`.
  set μ := (P N).prod (gaussianMatrixMeasure N)
  have hμ_prob : IsProbabilityMeasure μ := Measure.prod.instIsProbabilityMeasure (P N) _
  let φ : ℝ → ℝ := fun u ↦ ∫ ωg, prodImStieltjes z (interpWigner (H N) (P N) u ωg) ∂μ
  have _ : NeZero N := ⟨hN_pos_nat.ne'⟩
  have hφ0 : φ 0 = ∫ ω, ∏ r : Fin k, (resolventTransform ((H N ω).spectralMeasure
      ((hW N hN_pos_nat).isHermitian ω) : Measure ℝ) (z r)).im ∂(P N) := by
    dsimp only [φ]
    have hfun : (fun ωg : Ω N × (Fin N × Fin N → ℝ) ↦
          prodImStieltjes z (interpWigner (H N) (P N) 0 ωg)) =
        fun ωg ↦ ∏ r : Fin k, (resolventTransform ((H N ωg.1).spectralMeasure
          ((hW N hN_pos_nat).isHermitian ωg.1) : Measure ℝ) (z r)).im := by
      ext ωg
      rw [interpWigner_zero, prodImStieltjes_eq_resolventTransform
        ((hW N hN_pos_nat).isHermitian ωg.1) (fun r ↦ (hz r).ne')]
    rw [hfun, integral_prod]
    · refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      change (∫ _ : Fin N × Fin N → ℝ, ∏ r : Fin k, (resolventTransform ((H N ω).spectralMeasure
        ((hW N hN_pos_nat).isHermitian ω) : Measure ℝ) (z r)).im
        ∂(gaussianMatrixMeasure N)) = _
      rw [integral_const, probReal_univ, one_smul]
    · have hmeas0 : Measurable (fun ω ↦ ∏ r : Fin k, (resolventTransform ((H N ω).spectralMeasure
          ((hW N hN_pos_nat).isHermitian ω) : Measure ℝ) (z r)).im) := by
        have heq : (fun ω ↦ ∏ r : Fin k, (resolventTransform ((H N ω).spectralMeasure
              ((hW N hN_pos_nat).isHermitian ω) : Measure ℝ) (z r)).im) =
            fun ω ↦ prodImStieltjes z (H N ω) := by
          ext ω; exact (prodImStieltjes_eq_resolventTransform
            ((hW N hN_pos_nat).isHermitian ω) (fun r ↦ (hz r).ne')).symm
        rw [heq]
        have hc := continuous_iteratedDeriv_prodImStieltjes (N := N) (B := 0)
          Matrix.isHermitian_zero (fun r ↦ (hz r).ne') 0
        have hcont : Continuous (fun c : Fin N × Fin N → ℝ ↦ prodImStieltjes z (hermMat c)) := by
          simpa [Function.comp_def] using hc.comp (continuous_id.prodMk continuous_const :
            Continuous (fun c : Fin N × Fin N → ℝ ↦ (c, (0 : ℝ))))
        have hHmeas := ((isAsymptoticWignerMatrix_def (H N) (P N) c₁ c₂ c₃).mp
          (hW N hN_pos_nat)).2.2.2.2.1
        have hcm : Measurable (fun ω ↦ hermCoord (H N ω)) :=
          measurable_pi_iff.mpr fun q ↦ measurable_hermCoord hHmeas q
        have hcomp : (fun ω ↦ prodImStieltjes z (H N ω)) =
            (fun c ↦ prodImStieltjes z (hermMat c)) ∘ (fun ω ↦ hermCoord (H N ω)) :=
          funext fun ω ↦ by
            simp [hermMat_hermCoord ((hW N hN_pos_nat).isHermitian ω)]
        rw [hcomp]; exact hcont.measurable.comp hcm
      have hbd0 : ∀ ω, |∏ r : Fin k, (resolventTransform ((H N ω).spectralMeasure
          ((hW N hN_pos_nat).isHermitian ω) : Measure ℝ) (z r)).im| ≤ (6 * C_inv ^ 4) ^ k :=
        fun ω ↦ by
          rw [← prodImStieltjes_eq_resolventTransform ((hW N hN_pos_nat).isHermitian ω)
            (fun r ↦ (hz r).ne')]
          have h0 := abs_iteratedDeriv_prod_perturbedResolventTrace_im_global_le
            ((hW N hN_pos_nat).isHermitian ω) Matrix.isHermitian_zero
            (by rw [norm_zero]; exact zero_le_one) hz hC_inv_ge1 hinv_bd (m := 0) (by norm_num) 0
          simpa [prodImStieltjes_def, Matrix.perturbedResolventTrace_def,
            Matrix.perturbedResolvent_def] using h0
      exact ((integrable_const ((6 * C_inv ^ 4) ^ k)).mono' hmeas0.aestronglyMeasurable
        (ae_of_all (P N) fun ω ↦ by rw [Real.norm_eq_abs]; exact hbd0 ω)).comp_fst
        (gaussianMatrixMeasure N)
  have hφU : φ U = ∫ ωg, ∏ r : Fin k,
      (resolventTransform ((divisibleWigner (H N) (P N) ωg).spectralMeasure
        (isHermitian_divisibleWigner (hW N hN_pos_nat).isHermitian (P N) ωg) : Measure ℝ)
        (z r)).im ∂μ := by
    dsimp only [φ]
    refine integral_congr_ae (ae_of_all μ fun ωg ↦ ?_)
    dsimp only
    rw [show interpWigner (H N) (P N) U ωg = divisibleWigner (H N) (P N) ωg from
      (divisibleWigner_def (H N) (P N) ωg).symm]
    exact prodImStieltjes_eq_resolventTransform
      (isHermitian_divisibleWigner (hW N hN_pos_nat).isHermitian (P N) ωg) (fun r ↦ (hz r).ne')
  rw [← hφ0, ← hφU, abs_sub_comm]
  set M_deriv : ℝ := K_main * U * (N : ℝ) ^ ((3 : ℝ) / 4 - 1 / 8)
  have hderiv_bound : ∀ u ∈ Set.Icc 0 U,
      ∃ d : ℝ, HasDerivWithinAt φ d (Set.Icc 0 U) u ∧ ‖d‖ ≤ M_deriv := by
    intro u hu
    have hu_nn : 0 ≤ u := hu.1
    have hu_leU : u ≤ U := hu.2
    have hu_sq_lt : u ^ 2 < min (c₁ / 2) 1 := by
      calc u ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hu_nn hu_leU 2
        _ = divisibleTime N := hU_sq
        _ < min (c₁ / 2) 1 := hdt_lt
    have hu_sq_c1 : u ^ 2 < c₁ / 2 := lt_of_lt_of_le hu_sq_lt (min_le_left _ _)
    -- Invoke uniform local semicircle law for `interpWigner (H N) (P N) u`.
    have hWu := isAsymptoticWignerMatrix_interpWigner hN_pos_nat (hW N hN_pos_nat) hu_sq_lt.le
    have hTu : ∀ i j : Fin N,
        HasSubexpTail (fun ωg ↦ ((Real.sqrt N : ℝ) : ℂ) * interpWigner (H N) (P N) u ωg i j)
          μ ϑ' B' :=
      fun i j ↦ hasSubexpTail_interpWigner hN_pos_nat (hT N hN_pos_nat)
        (by rw [abs_of_nonneg hu_nn]; exact hu_leU.trans hU_le1) i j
    obtain ⟨E_bad, hE_meas, hE_prob, hE_good⟩ := hLL hN_ll hWu hTu
    have hgood_Λ : ∀ ωg, ωg ∉ E_bad → ∀ r a b,
        ‖(interpWigner (H N) (P N) u ωg - z r • 1)⁻¹ a b‖ ≤ Λ := by
      intro ωg hωg r a b
      set η₀ : ℝ := (N : ℝ) ^ (-(1 : ℝ) + δ₀)
      set z₀ : ℂ := ⟨(z r).re, η₀⟩
      have hη₀_pos : 0 < η₀ := Real.rpow_pos_of_pos hN_pos _
      have hz₀_mem : z₀ ∈ bulkDomain E N δ₀ := by
        rw [mem_bulkDomain]
        refine ⟨hre_bd r, le_rfl, ?_⟩
        have h1 : η₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
        linarith
      have hbound2 : ∀ a' b' : Fin N, ‖(interpWigner (H N) (P N) u ωg - z₀ • 1)⁻¹ a' b'‖ ≤ 2 := by
        intro a' b'
        have hdiff := (hE_good ωg hωg).2 z₀ hz₀_mem a' b'
        have hm_le : ‖if a' = b' then resolventTransform (semicircleReal 0 1) z₀ else 0‖ ≤ 1 := by
          split_ifs
          · exact norm_resolventTransform_semicircleReal_zero_one_le_one
              (by simpa [z₀] using hη₀_pos)
          · simp
        have herr_le : (N : ℝ) ^ δ / Real.sqrt ((N : ℝ) * z₀.im) ≤ 1 := by
          have hsq_eq : Real.sqrt ((N : ℝ) * z₀.im) = (N : ℝ) ^ (δ₀ / 2) := by
            change Real.sqrt ((N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + δ₀)) = (N : ℝ) ^ (δ₀ / 2)
            rw [show (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) + δ₀) = (N : ℝ) ^ δ₀ by
              rw [← Real.rpow_one_add' hN_pos.le (by linarith)]; ring_nf,
              Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]
            congr 1; ring
          rw [hsq_eq, ← Real.rpow_sub hN_pos]
          exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
        have htri : ‖(interpWigner (H N) (P N) u ωg - z₀ • 1)⁻¹ a' b'‖ ≤
            ‖(interpWigner (H N) (P N) u ωg - z₀ • 1)⁻¹ a' b' -
              (if a' = b' then resolventTransform (semicircleReal 0 1) z₀ else 0)‖ +
            ‖if a' = b' then resolventTransform (semicircleReal 0 1) z₀ else 0‖ :=
          norm_le_norm_sub_add _ _
        linarith
      have hzim_le : (z r).im ≤ η₀ := by
        simp only [z, bulkScaledZ_im, η₀]
        have h1 : η / ((N : ℝ) * ρ) = (η / ρ) * (N : ℝ) ^ (-(1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
        rw [h1, show (N : ℝ) ^ (-(1 : ℝ) + δ₀) = (N : ℝ) ^ δ₀ * (N : ℝ) ^ (-(1 : ℝ)) by
          rw [← Real.rpow_add hN_pos, add_comm]]
        exact mul_le_mul_of_nonneg_right hNδ₀_ge (Real.rpow_nonneg hN_pos.le _)
      have hHerm := isHermitian_interpWigner ((hW N hN_pos_nat).isHermitian) (P N) u ωg
      have hup := hHerm.norm_inv_sub_smul_one_le_of_upper_complex
        (hz r) hzim_le (by norm_num) hbound2 a b
      refine hup.trans ?_
      have hratio : η₀ / (z r).im * 2 = (2 * ρ / η) * (N : ℝ) ^ δ₀ := by
        simp only [z, bulkScaledZ_im, η₀, ρ]
        have h1 : (N : ℝ) ^ (-(1 : ℝ) + δ₀) = (N : ℝ)⁻¹ * (N : ℝ) ^ δ₀ := by
          rw [Real.rpow_add hN_pos, Real.rpow_neg_one]
        rw [h1]
        field_simp [hN_pos.ne', hρ_pos.ne', hη.ne']
      rw [hratio]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN_pos.le _)
    -- Tail bounds `τ_X = τ_G = N^(-2D)` for all coordinates `p`.
    set τ : ℝ := (N : ℝ) ^ (-(2 * D))
    have harg_eq : Real.sqrt N * (1 / (16 * Λ)) = (1 / (16 * c_Λ)) * (N : ℝ) ^ (1 / 2 - δ₀) := by
      dsimp only [Λ]
      rw [Real.sqrt_eq_rpow, Real.rpow_sub hN_pos]
      have hpos : (N : ℝ) ^ δ₀ ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
      field_simp [hc_Λ_pos.ne', hpos]
    have hτX_all : ∀ p : Fin N × Fin N,
        (P N).real {ω | 1 / (16 * Λ) < |hermCoord (H N ω) p|} ≤ τ := fun p ↦ by
      have h1 := measureReal_lt_abs_le_of_hasSubexpTail_sqrt_mul
        (hasSubexpTail_real_hermCoord (hT N hN_pos_nat) p) (by positivity : 0 ≤ 1 / (16 * Λ))
      rw [harg_eq, Real.mul_rpow (by positivity) (Real.rpow_nonneg hN_pos.le _),
        ← Real.rpow_mul hN_pos.le] at h1
      exact h1.trans (hN_X N hN_X_ge)
    have hτG_all : ∀ p : Fin N × Fin N,
        (gaussianMatrixMeasure N).real {g | 1 / (16 * Λ) < |gueScale N p * g p|} ≤ τ := fun p ↦ by
      have h1 := measureReal_lt_abs_le_of_hasSubexpTail_sqrt_mul
        (hasSubexpTail_real_gueCoord hN_pos_nat p) (by positivity : 0 ≤ 1 / (16 * Λ))
      rw [harg_eq, Real.rpow_one] at h1
      exact h1.trans (hN_G N hN_G_ge)
    have h3δk : 3 * δ₀ * (k : ℝ) ≤ 1 / 8 := by
      dsimp only [δ₀]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [show 3 * (1 / (24 * ((k : ℝ) + 1))) * (k : ℝ) = (k : ℝ) / (8 * ((k : ℝ) + 1)) by
        field_simp [hk1.ne']; ring, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact hasDerivWithinAt_interpWigner_bound hN_pos_nat (hW N hN_pos_nat) (hC N hN_pos_nat)
      (hT N hN_pos_nat) hc₁ hϑ_pos hB_pos hu_nn hu_leU hU_le1 hu_sq_c1 hz hc_η_pos hNη
      hC_inv_ge1 hinv_bd hc_Λ_pos hδ₀_pos hΛ_ge1 h3δk (by dsimp only [D]; linarith) hD_pos.le
      rfl hC_G_nn (by dsimp only [C_inv, C_G]; ring) hE_meas hE_prob hgood_Λ hτX_all hτG_all
  have hdiff_within : DifferentiableOn ℝ φ (Set.Icc 0 U) :=
    fun u hu ↦ (hderiv_bound u hu).choose_spec.1.differentiableWithinAt
  have hnorm_deriv : ∀ u ∈ Set.Icc 0 U, ‖derivWithin φ (Set.Icc 0 U) u‖ ≤ M_deriv := by
    intro u hu
    obtain ⟨d, hd, hle⟩ := hderiv_bound u hu
    rwa [hd.derivWithin (uniqueDiffOn_Icc (Real.sqrt_pos.mpr (divisibleTime_pos hN_pos_nat)) u hu)]
  have hmvt := Convex.norm_image_sub_le_of_norm_derivWithin_le hdiff_within hnorm_deriv
    (convex_Icc 0 U) (Set.left_mem_Icc.mpr hU_nn) (Set.right_mem_Icc.mpr hU_nn)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hU_nn] at hmvt
  refine hmvt.trans ?_
  have hU_prod : M_deriv * U = K_main * (N : ℝ) ^ (-(1 : ℝ) / 8) := by
    dsimp only [M_deriv]
    have hUsq' : U * U = (N : ℝ) ^ (-(3 : ℝ) / 4) := by rw [← sq, hU_sq, divisibleTime_def]
    rw [show K_main * U * (N : ℝ) ^ ((3 : ℝ) / 4 - 1 / 8) * U =
      K_main * ((U * U) * (N : ℝ) ^ ((3 : ℝ) / 4 - 1 / 8)) by ring, hUsq', ← Real.rpow_add hN_pos]
    congr 2; norm_num
  rw [hU_prod]
  have hN_eps_le : (K_main + 1) / ε ≤ (N : ℝ) ^ ((1 : ℝ) / 8) := by
    have h1 : ((K_main + 1) / ε) ^ (8 : ℝ) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (Nat.le_succ _) hN_eps_ge)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rwa [← Real.rpow_mul (by positivity), show (8 : ℝ) * (1 / 8) = 1 by norm_num,
      Real.rpow_one] at h2
  have hdiv := (div_le_iff₀ hε).mp hN_eps_le
  rw [show -(1 : ℝ) / 8 = -((1 : ℝ) / 8) by ring, Real.rpow_neg hN_pos.le, ← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
  linarith

end
end MainComparison
end ProbabilityTheory
end
