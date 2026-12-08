module

public import PaperLib.Probability.RandomMatrixUniversality.StrongLocalLaw

/-!
# Far-Exterior Deterministic Estimates for Generalized Wigner Matrices

Deterministic analytic and pointwise far-exterior resolvent estimates for asymptotically
generalized Wigner matrices at `z = E + i η` (`E ≥ 10`, `η = E N^(-7/12)`):

1. **Far-exterior `m_sc` and base-case resolvent bounds**: upper/lower bounds, `z⁻¹` asymptotics,
   and imaginary-part decay for `resolventTransform (semicircleReal 0 1) z`, together with an
   entrywise eigenvalue bound (`abs_eigenvalues₀_le_of_entry_bound`) and base-case resolvent
   bounds at `E = 2 N²` (`far_base_resolvent_bounds`).
2. **Deterministic contraction, two-step LDI upgrade, and exclusion**: direct far-exterior
   diagonal contraction (`far_diag_contraction`), off-diagonal Schur bound (`far_offDiag_bound`),
   pointwise two-step LDI upgrade (`far_two_step_upgrade`), normalized-trace eigenvalue counting
   (`card_eigenvalues_abs_sub_le_two_mul_im_trace`), and pointwise eigenvalue exclusion on
   `[E - η, E + η]` (`far_no_eigenvalue_Icc`).
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open PaperLib.Probability
open scoped ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Far-exterior `m_sc` estimates and base-case resolvent bounds -/

section FarExteriorAnalytic

variable {N : ℕ}

/-- Far-exterior upper bound `‖m_sc(z)‖ ≤ 2 / z.re` for `10 ≤ z.re` and `0 < z.im`. -/
theorem norm_resolventTransform_le_two_div_re {z : ℂ} (hE : 10 ≤ z.re) (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal 0 1) z‖ ≤ 2 / z.re := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_le : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
  have hm_eq := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  rw [semicircleResidual_def] at hm_eq
  simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at hm_eq
  have hmz : m * z = -(1 + m ^ 2) := by linear_combination hm_eq
  have hE_pos : 0 < z.re := by linarith
  have hz_ge : z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm z)
  have h1 : ‖m‖ * z.re ≤ 2 := by
    calc ‖m‖ * z.re ≤ ‖m‖ * ‖z‖ := mul_le_mul_of_nonneg_left hz_ge (norm_nonneg m)
      _ = ‖m * z‖ := (norm_mul m z).symm
      _ = ‖-(1 + m ^ 2)‖ := by rw [hmz]
      _ = ‖(1 : ℂ) + m ^ 2‖ := norm_neg _
      _ ≤ ‖(1 : ℂ)‖ + ‖m ^ 2‖ := norm_add_le _ _
      _ = 1 + ‖m‖ ^ 2 := by rw [norm_one, norm_pow]
      _ ≤ 2 := by nlinarith [norm_nonneg m]
  exact (le_div_iff₀ hE_pos).mpr h1

/-- Far-exterior lower bound `(2 * z.re)⁻¹ ≤ ‖m_sc(z)‖` for `10 ≤ z.re` and `0 < z.im ≤ z.re`. -/
theorem inv_two_mul_le_norm_resolventTransform {z : ℂ} (hE : 10 ≤ z.re) (hz : 0 < z.im)
    (hη_le : z.im ≤ z.re) :
    (2 * z.re)⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) z‖ := by
  have hz_le : ‖z‖ ≤ (3 / 2 : ℝ) * z.re := by
    have hsq : ‖z‖ ^ 2 ≤ ((3 / 2 : ℝ) * z.re) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by linarith) hsq
  have h1 : 1 + ‖z‖ ≤ 2 * z.re := by linarith
  calc (2 * z.re)⁻¹ ≤ (1 + ‖z‖)⁻¹ := inv_anti₀ (by positivity) h1
    _ ≤ ‖resolventTransform (semicircleReal 0 1) z‖ := norm_resolventTransform_semicircleReal_ge hz

/-- Far-exterior asymptotic `‖m_sc(z) + z⁻¹‖ ≤ 4 / z.re ^ 3` for `10 ≤ z.re`, `0 < z.im`. -/
theorem norm_resolventTransform_add_inv_le {z : ℂ} (hE : 10 ≤ z.re) (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal 0 1) z + z⁻¹‖ ≤ 4 / z.re ^ 3 := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hE_pos : 0 < z.re := by linarith
  have hz_ge : z.re ≤ ‖z‖ := (le_abs_self _).trans (Complex.abs_re_le_norm z)
  have hz_ne : z ≠ 0 := by intro h; rw [h] at hE_pos; simp at hE_pos
  have hm_eq := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  rw [semicircleResidual_def] at hm_eq
  simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at hm_eq
  have hdiff : m + z⁻¹ = -(m ^ 2) / z := by
    field_simp [hz_ne]
    linear_combination hm_eq
  have hm_le : ‖m‖ ≤ 2 / z.re := norm_resolventTransform_le_two_div_re hE hz
  rw [hdiff, norm_div, norm_neg, norm_pow]
  calc ‖m‖ ^ 2 / ‖z‖
      ≤ (2 / z.re) ^ 2 / z.re :=
        div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg m) hm_le 2) hE_pos hz_ge
    _ = 4 / z.re ^ 3 := by ring

/-- Far-exterior imaginary decay `(m_sc z).im ≤ 5 * z.im / z.re ^ 2` for `10 ≤ z.re`, `0 < z.im`. -/
theorem im_resolventTransform_le_five_mul_div_sq {z : ℂ} (hE : 10 ≤ z.re) (hz : 0 < z.im) :
    (resolventTransform (semicircleReal 0 1) z).im ≤ 5 * z.im / z.re ^ 2 := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hE_pos : 0 < z.re := by linarith
  have hm_im : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hm_le : ‖m‖ ≤ 2 / z.re := norm_resolventTransform_le_two_div_re hE hz
  have hz_eq : z = -(m + m⁻¹) := by
    have hm := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
    rw [semicircleResidual_def] at hm
    simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at hm
    refine mul_right_cancel₀ hm_ne ?_
    rw [neg_mul, add_mul, inv_mul_cancel₀ hm_ne]; linear_combination hm
  have him : z.im = m.im * ((Complex.normSq m)⁻¹ - 1) := by
    have h1 := congr_arg Complex.im hz_eq; rw [neg_im, add_im, Complex.inv_im] at h1
    rw [h1]; ring
  have hnsq_pos : 0 < Complex.normSq m := Complex.normSq_pos.mpr hm_ne
  have hnsq_le : Complex.normSq m ≤ 4 / z.re ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    calc ‖m‖ ^ 2 ≤ (2 / z.re) ^ 2 := pow_le_pow_left₀ (norm_nonneg m) hm_le 2
      _ = 4 / z.re ^ 2 := by ring
  have hinv_ge : z.re ^ 2 / 4 ≤ (Complex.normSq m)⁻¹ := by
    have h := inv_anti₀ hnsq_pos hnsq_le
    rwa [inv_div] at h
  have hsub_ge : z.re ^ 2 / 5 ≤ (Complex.normSq m)⁻¹ - 1 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- Entrywise bound `∀ i j, ‖A i j‖ ≤ M` implies every eigenvalue satisfies `|λ_k| ≤ N * M`. -/
theorem abs_eigenvalues₀_le_of_entry_bound {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {M : ℝ} (hM : 0 ≤ M) (hA_bd : ∀ i j : Fin N, ‖A i j‖ ≤ M) (k : Fin (Fintype.card (Fin N))) :
    |hA.eigenvalues₀ k| ≤ (N : ℝ) * M := by
  let k' : Fin N := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))) k
  have hval : hA.eigenvalues₀ k = hA.eigenvalues k' := by
    simp [Matrix.IsHermitian.eigenvalues, k']
  rw [hval]
  let v : EuclideanSpace ℂ (Fin N) := hA.eigenvectorBasis k'
  have hv_norm : ∑ i : Fin N, ‖v.ofLp i‖ ^ 2 = 1 := by
    have h1 : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 k'
    have h2 : ‖v‖ ^ 2 = ∑ i : Fin N, ‖v.ofLp i‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    linarith [show ‖v‖ ^ 2 = 1 by rw [h1]; norm_num]
  have heig : A *ᵥ v.ofLp = (hA.eigenvalues k' : ℂ) • v.ofLp := hA.mulVec_eigenvectorBasis k'
  have hquad : (hA.eigenvalues k' : ℂ) =
      ∑ i : Fin N, star (v.ofLp i) * ∑ j : Fin N, A i j * v.ofLp j := by
    have hdot : ∑ i : Fin N, star (v.ofLp i) * (A *ᵥ v.ofLp) i =
        (hA.eigenvalues k' : ℂ) * ∑ i : Fin N, star (v.ofLp i) * v.ofLp i := by
      simp_rw [heig, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum1 : ∑ i : Fin N, star (v.ofLp i) * v.ofLp i = (1 : ℂ) := by
      have : ∀ i : Fin N, star (v.ofLp i) * v.ofLp i = ((‖v.ofLp i‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      simp_rw [this, ← Complex.ofReal_sum, hv_norm, Complex.ofReal_one]
    rw [hsum1, mul_one] at hdot
    rw [← hdot]
    refine Finset.sum_congr rfl fun i _ ↦ rfl
  have hsum_abs : ∑ i : Fin N, ‖v.ofLp i‖ ≤ Real.sqrt N := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖v.ofLp i‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hv_norm] at hcs
    exact (Real.le_sqrt_of_sq_le hcs)
  have hnorm_eq : |hA.eigenvalues k'| = ‖(hA.eigenvalues k' : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hquad]
  calc ‖∑ i : Fin N, star (v.ofLp i) * ∑ j : Fin N, A i j * v.ofLp j‖
      ≤ ∑ i : Fin N, ‖star (v.ofLp i) * ∑ j : Fin N, A i j * v.ofLp j‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin N, ‖v.ofLp i‖ * ∑ j : Fin N, M * ‖v.ofLp j‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [norm_mul, norm_star]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hA_bd i j) (norm_nonneg _)
    _ = M * (∑ i : Fin N, ‖v.ofLp i‖) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ M * (Real.sqrt N) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hsum_abs 2) hM
    _ = (N : ℝ) * M := by rw [Real.sq_sqrt (Nat.cast_nonneg N)]; ring

/-- Base-case far-exterior resolvent bounds at `E = 2 * N^2`, `η = E * N^(-7/12)`:
if `∀ i j, ‖A i j‖ ≤ N^(-3/8)` and `N ≥ 2048`, then `‖G_{ii} - m_sc‖ ≤ (8 E)⁻¹` and
`‖G_{ij}‖ ≤ (8 E²)⁻¹` (`i ≠ j`). -/
theorem far_base_resolvent_bounds {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hN : 2048 ≤ N) (hA_bd : ∀ i j : Fin N, ‖A i j‖ ≤ (N : ℝ) ^ (-(3 : ℝ) / 8)) :
    let E : ℝ := 2 * (N : ℝ) ^ 2
    let η : ℝ := E * (N : ℝ) ^ (-(7 : ℝ) / 12)
    let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
    (∀ i : Fin N, ‖minorResolvent A ∅ z i i - resolventTransform (semicircleReal 0 1) z‖ ≤
      (8 * E)⁻¹) ∧
    (∀ i j : Fin N, i ≠ j → ‖minorResolvent A ∅ z i j‖ ≤ (8 * E ^ 2)⁻¹) := by
  intro E η z
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge : (2048 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_ge1 : (1 : ℝ) ≤ N := by linarith
  have hE_ge10 : 10 ≤ E := by dsimp only [E]; nlinarith
  have hE_pos : 0 < E := by linarith
  have hη_pos : 0 < η := mul_pos hE_pos (Real.rpow_pos_of_pos hN_pos _)
  have hz_re : z.re = E := by simp [z]
  have hz_im : z.im = η := by simp [z]
  have hz_ge_E : E ≤ ‖z‖ := by
    rw [← hz_re]; exact (le_abs_self _).trans (Complex.abs_re_le_norm z)
  have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz_ge_E; linarith
  have hspec : z ∉ spectrum ℂ A :=
    hA.notMem_spectrum_of_im_ne_zero (show z.im ≠ 0 by rw [hz_im]; exact hη_pos.ne')
  have hN38_nn : 0 ≤ (N : ℝ) ^ (-(3 : ℝ) / 8) := Real.rpow_nonneg hN_pos.le _
  have heig_le (k : Fin N) : |hA.eigenvalues k| ≤ (N : ℝ) ^ 2 := by
    have hk : |hA.eigenvalues k| ≤ (N : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 8) := by
      exact abs_eigenvalues₀_le_of_entry_bound hA hN38_nn hA_bd
        ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm k)
    have hpow : (N : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 8) ≤ (N : ℝ) ^ 2 := by
      calc (N : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 8)
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 8) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((5 : ℝ) / 8) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
        _ ≤ (N : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
        _ = (N : ℝ) ^ 2 := by norm_cast
    exact hk.trans hpow
  -- Entrywise bound `‖G_{ab}‖ ≤ (N²)⁻¹` from spectral expansion
  set G : Matrix (Fin N) (Fin N) ℂ := (A - z • 1)⁻¹
  have hG_eq : minorResolvent A ∅ z = G := minorResolvent_empty hA (by rw [hz_im]; exact hη_pos.ne')
  have hG_entry (a b : Fin N) : ‖G a b‖ ≤ ((N : ℝ) ^ 2)⁻¹ := by
    set U : Matrix (Fin N) (Fin N) ℂ := (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
    have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    have hrow (x : Fin N) : ∑ k : Fin N, ‖U x k‖ ^ 2 = 1 := by
      have h1 := congr_fun (congr_fun hU_mul x) x
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      have hre : ∑ k : Fin N, U x k * star (U x k) = ((∑ k : Fin N, ‖U x k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [show (∑ k : Fin N, U x k * Uᴴ k x) = ∑ k : Fin N, U x k * star (U x k) from rfl,
        hre] at h1
      exact Complex.ofReal_injective h1
    have hinv_le (k : Fin N) : ‖((hA.eigenvalues k : ℂ) - z)⁻¹‖ ≤ ((N : ℝ) ^ 2)⁻¹ := by
      rw [norm_inv]
      refine inv_anti₀ (by positivity) ?_
      have hre : E - hA.eigenvalues k ≤ ‖(hA.eigenvalues k : ℂ) - z‖ := by
        have h1 : |((hA.eigenvalues k : ℂ) - z).re| ≤ ‖(hA.eigenvalues k : ℂ) - z‖ :=
          Complex.abs_re_le_norm _
        have h2 : ((hA.eigenvalues k : ℂ) - z).re = hA.eigenvalues k - E := by simp [hz_re]
        rw [h2, abs_sub_comm] at h1
        exact (le_abs_self _).trans h1
      have h3 : hA.eigenvalues k ≤ (N : ℝ) ^ 2 := (le_abs_self _).trans (heig_le k)
      dsimp only [E] at hre
      linarith
    rw [show G a b = ∑ k : Fin N, U a k * ((hA.eigenvalues k : ℂ) - z)⁻¹ * star (U b k) from
      hA.inv_sub_smul_one_apply hspec a b]
    calc ‖∑ k : Fin N, U a k * ((hA.eigenvalues k : ℂ) - z)⁻¹ * star (U b k)‖
        ≤ ∑ k : Fin N, ‖U a k * ((hA.eigenvalues k : ℂ) - z)⁻¹ * star (U b k)‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin N, ‖U a k‖ * ((N : ℝ) ^ 2)⁻¹ * ‖U b k‖ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_mul, norm_mul, norm_star]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hinv_le k) (norm_nonneg _)) (norm_nonneg _)
      _ = ((N : ℝ) ^ 2)⁻¹ * ∑ k : Fin N, ‖U a k‖ * ‖U b k‖ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ((N : ℝ) ^ 2)⁻¹ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
            (fun k ↦ ‖U a k‖) (fun k ↦ ‖U b k‖)
          rw [hrow a, hrow b, mul_one] at hcs
          have h1 : (∑ k : Fin N, ‖U a k‖ * ‖U b k‖) ^ 2 ≤ 1 ^ 2 := by simpa using hcs
          exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one h1
      _ = ((N : ℝ) ^ 2)⁻¹ := mul_one _
  -- Algebraic resolvent identities `G = -z⁻¹ I + z⁻¹ A G = -z⁻¹ I - z⁻² A + z⁻² A² G`
  have hmul_G : (A - z • (1 : Matrix (Fin N) (Fin N) ℂ)) * G = 1 := by
    have hunit : IsUnit (A - z • (1 : Matrix (Fin N) (Fin N) ℂ)) := by
      have h1 : IsUnit (z • (1 : Matrix (Fin N) (Fin N) ℂ) - A) := by
        simpa [Algebra.algebraMap_eq_smul_one] using (spectrum.notMem_iff.mp hspec)
      simpa [neg_sub] using h1.neg
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hG_id1 : G = -z⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ) + z⁻¹ • (A * G) := by
    have h1 : A * G - z • G = 1 := by simpa [sub_mul, smul_mul_assoc, one_mul] using hmul_G
    have h2 : z • G = A * G - 1 := by
      rw [sub_eq_iff_eq_add] at h1
      rw [eq_sub_iff_add_eq, add_comm, ← h1]
    have h3 : z⁻¹ • (z • G) = z⁻¹ • (A * G - 1) := congr_arg (z⁻¹ • ·) h2
    rw [smul_smul, inv_mul_cancel₀ hz_ne, one_smul, smul_sub] at h3
    calc G = z⁻¹ • (A * G) - z⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ) := h3
      _ = -z⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ) + z⁻¹ • (A * G) := by
          rw [sub_eq_add_neg, add_comm, ← neg_smul]
  have hG_id2 : G = -z⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ) -
      (z ^ 2)⁻¹ • A + (z ^ 2)⁻¹ • (A * (A * G)) := by
    calc G = -z⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ) + z⁻¹ • (A * G) := hG_id1
      _ = -z⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ) +
            z⁻¹ • (A * (-z⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ) + z⁻¹ • (A * G))) :=
          congrArg (fun X ↦ -z⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ) + z⁻¹ • (A * X)) hG_id1
      _ = _ := by
          rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          field_simp [hz_ne]
          ring
  have hAG (a b : Fin N) : ‖(A * G) a b‖ ≤ (N : ℝ) ^ (-(11 : ℝ) / 8) := by
    rw [Matrix.mul_apply]
    calc ‖∑ c : Fin N, A a c * G c b‖
        ≤ ∑ c : Fin N, ‖A a c * G c b‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin N, (N : ℝ) ^ (-(3 : ℝ) / 8) * ((N : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul (hA_bd a c) (hG_entry c b) (norm_nonneg _) hN38_nn
      _ = (N : ℝ) * ((N : ℝ) ^ (-(3 : ℝ) / 8) * ((N : ℝ) ^ 2)⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (N : ℝ) ^ (-(11 : ℝ) / 8) := by
          rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos]
          conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hN_pos]; congr 1; push_cast; ring
  have hAAG (a b : Fin N) : ‖(A * (A * G)) a b‖ ≤ (N : ℝ) ^ (-(3 : ℝ) / 4) := by
    rw [Matrix.mul_apply]
    calc ‖∑ c : Fin N, A a c * (A * G) c b‖
        ≤ ∑ c : Fin N, ‖A a c * (A * G) c b‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin N, (N : ℝ) ^ (-(3 : ℝ) / 8) * (N : ℝ) ^ (-(11 : ℝ) / 8) := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul (hA_bd a c) (hAG c b) (norm_nonneg _) hN38_nn
      _ = (N : ℝ) * ((N : ℝ) ^ (-(3 : ℝ) / 8) * (N : ℝ) ^ (-(11 : ℝ) / 8)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (N : ℝ) ^ (-(3 : ℝ) / 4) := by
          rw [← Real.rpow_add hN_pos]
          conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hN_pos]; congr 1; ring
  have hN38_le : (N : ℝ) ^ (-(3 : ℝ) / 8) ≤ 1 / 16 := by
    have hpow : ((N : ℝ) ^ (-(3 : ℝ) / 8)) ^ 8 ≤ (1 / 16 : ℝ) ^ 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
        show -(3 : ℝ) / 8 * (8 : ℕ) = -3 by push_cast; ring, Real.rpow_neg hN_pos.le,
        Real.rpow_ofNat]
      have h1 : (16 : ℝ) ^ 8 ≤ (2048 : ℝ) ^ 3 := by norm_num
      have h2 : (2048 : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hN_ge 3
      rw [one_div, inv_pow]
      exact inv_anti₀ (by positivity) (h1.trans h2)
    exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by norm_num) hpow
  rw [hG_eq]
  constructor
  · intro i
    have hdiag : G i i + z⁻¹ = z⁻¹ * (A * G) i i := by
      have h1 := congr_fun (congr_fun hG_id1 i) i
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one] at h1
      linear_combination h1
    have h1 : ‖G i i + z⁻¹‖ ≤ (16 * E)⁻¹ := by
      rw [hdiag, norm_mul, norm_inv]
      have hN118_le : (N : ℝ) ^ (-(11 : ℝ) / 8) ≤ 1 / 16 := by
        calc (N : ℝ) ^ (-(11 : ℝ) / 8)
            = (N : ℝ) ^ (-(3 : ℝ) / 8) * (N : ℝ) ^ (-1 : ℝ) := by
              rw [← Real.rpow_add hN_pos]; congr 1; ring
          _ ≤ (1 / 16) * (2048 : ℝ)⁻¹ := by
              rw [Real.rpow_neg_one]
              exact mul_le_mul hN38_le (inv_anti₀ (by norm_num) hN_ge) (by positivity) (by norm_num)
          _ ≤ 1 / 16 := by norm_num
      calc ‖z‖⁻¹ * ‖(A * G) i i‖
          ≤ E⁻¹ * (1 / 16) := mul_le_mul (inv_anti₀ hE_pos hz_ge_E)
            ((hAG i i).trans hN118_le) (norm_nonneg _) (by positivity)
        _ = (16 * E)⁻¹ := by ring
    have h2 : ‖resolventTransform (semicircleReal 0 1) z + z⁻¹‖ ≤ (16 * E)⁻¹ := by
      have hm := norm_resolventTransform_add_inv_le (by rw [hz_re]; exact hE_ge10)
        (by rw [hz_im]; exact hη_pos)
      rw [hz_re] at hm
      have hE2 : 64 ≤ E ^ 2 := by nlinarith
      refine hm.trans ?_
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
      nlinarith
    have hsub : G i i - resolventTransform (semicircleReal 0 1) z =
        (G i i + z⁻¹) - (resolventTransform (semicircleReal 0 1) z + z⁻¹) := by ring
    rw [hsub]
    calc ‖(G i i + z⁻¹) - (resolventTransform (semicircleReal 0 1) z + z⁻¹)‖
        ≤ ‖G i i + z⁻¹‖ + ‖resolventTransform (semicircleReal 0 1) z + z⁻¹‖ := norm_sub_le _ _
      _ ≤ (16 * E)⁻¹ + (16 * E)⁻¹ := add_le_add h1 h2
      _ = (8 * E)⁻¹ := by ring
  · intro i j hij
    have hoff : G i j = -(z ^ 2)⁻¹ * A i j + (z ^ 2)⁻¹ * (A * (A * G)) i j := by
      have h1 := congr_fun (congr_fun hG_id2 i) j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, zero_sub] at h1
      simpa [neg_mul] using h1
    rw [hoff]
    have hinv_z2 : ‖(z ^ 2)⁻¹‖ ≤ (E ^ 2)⁻¹ := by
      rw [norm_inv, norm_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hE_pos.le hz_ge_E 2)
    have hsum_le : (N : ℝ) ^ (-(3 : ℝ) / 8) + (N : ℝ) ^ (-(3 : ℝ) / 4) ≤ 1 / 8 := by
      have h2 : (N : ℝ) ^ (-(3 : ℝ) / 4) ≤ (1 / 16 : ℝ) ^ 2 := by
        calc (N : ℝ) ^ (-(3 : ℝ) / 4)
            = ((N : ℝ) ^ (-(3 : ℝ) / 8)) ^ 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; push_cast; ring
          _ ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ hN38_nn hN38_le 2
      linarith
    calc ‖-(z ^ 2)⁻¹ * A i j + (z ^ 2)⁻¹ * (A * (A * G)) i j‖
        ≤ ‖-(z ^ 2)⁻¹ * A i j‖ + ‖(z ^ 2)⁻¹ * (A * (A * G)) i j‖ := norm_add_le _ _
      _ = ‖(z ^ 2)⁻¹‖ * ‖A i j‖ + ‖(z ^ 2)⁻¹‖ * ‖(A * (A * G)) i j‖ := by
          rw [norm_mul, norm_neg, norm_mul]
      _ = ‖(z ^ 2)⁻¹‖ * (‖A i j‖ + ‖(A * (A * G)) i j‖) := by ring
      _ ≤ (E ^ 2)⁻¹ * (1 / 8) :=
          mul_le_mul hinv_z2 ((add_le_add (hA_bd i j) (hAAG i j)).trans hsum_le)
            (by positivity) (by positivity)
      _ = (8 * E ^ 2)⁻¹ := by ring

end FarExteriorAnalytic

/-! ### Section 2: Far-exterior deterministic contraction, two-step LDI upgrade, and exclusion -/

/-- Far-exterior spectral parameter `z(E) = E + i * E * N^(-7/12)` used in the coarse edge chain. -/
def farSpectralPt (N : ℕ) (E : ℝ) : ℂ :=
  (E : ℂ) + ((E * (N : ℝ) ^ (-(7 : ℝ) / 12) : ℝ) : ℂ) * Complex.I

/-- Definitional expansion of `ProbabilityTheory.farSpectralPt`. -/
theorem farSpectralPt_def (N : ℕ) (E : ℝ) :
    farSpectralPt N E = (E : ℂ) + ((E * (N : ℝ) ^ (-(7 : ℝ) / 12) : ℝ) : ℂ) * Complex.I := by
  unfold farSpectralPt; rfl

section FarExteriorDeterministic

variable {N : ℕ}

private lemma far_m_norm_le {E η : ℝ} (hE : 10 ≤ E) (hη_pos : 0 < η) :
    ‖resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η : ℂ) * Complex.I)‖ ≤ 2 / E := by
  have hz_re : ((E : ℂ) + (η : ℂ) * Complex.I).re = E := by simp
  have hz_im : ((E : ℂ) + (η : ℂ) * Complex.I).im = η := by simp
  have h := norm_resolventTransform_le_two_div_re
    (by rw [hz_re]; exact hE) (by rw [hz_im]; exact hη_pos)
  rwa [hz_re] at h

private lemma far_m_norm_ge {E η : ℝ} (hE : 10 ≤ E) (hη_pos : 0 < η) (hη_le : η ≤ E) :
    (2 * E)⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η : ℂ) * Complex.I)‖ := by
  have hz_re : ((E : ℂ) + (η : ℂ) * Complex.I).re = E := by simp
  have hz_im : ((E : ℂ) + (η : ℂ) * Complex.I).im = η := by simp
  have h := inv_two_mul_le_norm_resolventTransform (by rw [hz_re]; exact hE)
    (by rw [hz_im]; exact hη_pos) (by rw [hz_re, hz_im]; exact hη_le)
  rwa [hz_re] at h

/-- Direct far-exterior diagonal contraction (`E ≥ 10`, `c₃ ≤ N`): no lower variance bound `c₁` is
needed because `‖G_{ii}‖ * ‖m_sc‖ * (1 + c₃ / N) ≤ 12 / E² ≤ 1/2`. -/
theorem far_diag_contraction {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hN : 1 ≤ N) (hc₃_N : c₃ ≤ (N : ℝ))
    {E η : ℝ} (hE : 10 ≤ E) (hη_pos : 0 < η) (hη_le : η ≤ E)
    {E_Υ : ℝ} (_hE_Υ : 0 ≤ E_Υ) (ω : Ω)
    (hco : ∀ i : Fin N,
      ‖minorResolvent (H ω) ∅ ((E : ℂ) + (η : ℂ) * Complex.I) i i -
        resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η : ℂ) * Complex.I)‖ ≤ (4 * E)⁻¹)
    (hΥ : ∀ i : Fin N,
      ‖diagSchurError H P ∅ ((E : ℂ) + (η : ℂ) * Complex.I) i ω‖ ≤ E_Υ) :
    let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
    ∀ i : Fin N,
      ‖minorResolvent (H ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖ ≤
        (12 / E ^ 2) * (E_Υ + 2 * c₃ / ((N : ℝ) * E)) := by
  intro z
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hc₃ : 0 ≤ c₃ := hWd.2.2.1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hE_pos : 0 < E := by linarith
  have hz_im : z.im = η := by simp [z]
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_le : ‖m‖ ≤ 2 / E := far_m_norm_le hE hη_pos
  have hm_ge : (2 * E)⁻¹ ≤ ‖m‖ := far_m_norm_ge hE hη_pos hη_le
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero (by rw [hz_im]; exact hη_pos)
  have hm_inv : m⁻¹ = -z - m := by
    have h := semicircleResidual_at_resolventTransform
      (a := 0) (v := 1) (by rw [hz_im]; exact hη_pos)
    rw [semicircleResidual_def] at h
    simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at h
    refine mul_left_cancel₀ hm_ne ?_
    rw [mul_inv_cancel₀ hm_ne]; linear_combination h
  have hG_hi (i : Fin N) : ‖minorResolvent (H ω) ∅ z i i‖ ≤ 3 / E := by
    have htri := norm_sub_le (minorResolvent (H ω) ∅ z i i - m) (-m)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
    have h1 : (4 * E)⁻¹ ≤ 1 / E := by
      rw [one_div]; exact inv_anti₀ hE_pos (by linarith)
    have h2 : 2 / E + 1 / E = 3 / E := by ring
    linarith [hco i, hm_le]
  have hG_ne (i : Fin N) : minorResolvent (H ω) ∅ z i i ≠ 0 :=
    minorResolvent_self_ne_zero (hW.isHermitian ω) ∅ (by rw [hz_im]; exact hη_pos.ne')
      (Finset.notMem_empty i)
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin N))
    (fun i ↦ ‖minorResolvent (H ω) ∅ z i i - m‖) huniv
  set Λ : ℝ := ‖minorResolvent (H ω) ∅ z i₀ i₀ - m‖
  have hΛ_nn : 0 ≤ Λ := norm_nonneg _
  have hΛ_ge (j : Fin N) : ‖minorResolvent (H ω) ∅ z j j - m‖ ≤ Λ := hi₀ j (Finset.mem_univ j)
  have hschur := inv_minorResolvent_self_eq_selfConsistent hW ∅ (by rw [hz_im]; exact hη_pos.ne')
    (Finset.notMem_empty i₀) ω
  have hdiff_inv : (minorResolvent (H ω) ∅ z i₀ i₀)⁻¹ - m⁻¹ =
      -∑ j : Fin N, (wignerEntryVar H P i₀ j : ℂ) * (minorResolvent (H ω) ∅ z j j - m) -
        ((∑ j : Fin N, wignerEntryVar H P i₀ j - 1 : ℝ) : ℂ) * m +
        diagSchurError H P ∅ z i₀ ω := by
    rw [hschur, hm_inv]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Complex.ofReal_sub,
      Complex.ofReal_sum, Complex.ofReal_one]
    ring
  have hmul_id : minorResolvent (H ω) ∅ z i₀ i₀ - m =
      -(minorResolvent (H ω) ∅ z i₀ i₀ * m) *
        ((minorResolvent (H ω) ∅ z i₀ i₀)⁻¹ - m⁻¹) := by
    field_simp [hG_ne i₀, hm_ne]; ring
  have hrow_diff : |∑ j : Fin N, wignerEntryVar H P i₀ j - 1| ≤ c₃ / (N : ℝ) := by
    simpa only [wignerEntryVar_def] using hWd.2.2.2.2.2.2.2.2.1 i₀
  have hrow_sum : ∑ j : Fin N, wignerEntryVar H P i₀ j ≤ 2 := by
    have h1 : ∑ j : Fin N, wignerEntryVar H P i₀ j - 1 ≤ c₃ / (N : ℝ) :=
      (le_abs_self _).trans hrow_diff
    have h2 : c₃ / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hc₃_N
    linarith
  have hinv_bd : ‖(minorResolvent (H ω) ∅ z i₀ i₀)⁻¹ - m⁻¹‖ ≤
      2 * Λ + (c₃ / (N : ℝ)) * (2 / E) + E_Υ := by
    rw [hdiff_inv]
    have hterm1 : ‖∑ j : Fin N, (wignerEntryVar H P i₀ j : ℂ) *
        (minorResolvent (H ω) ∅ z j j - m)‖ ≤ 2 * Λ := by
      calc ‖∑ j : Fin N, (wignerEntryVar H P i₀ j : ℂ) * (minorResolvent (H ω) ∅ z j j - m)‖
          ≤ ∑ j : Fin N, ‖(wignerEntryVar H P i₀ j : ℂ) * (minorResolvent (H ω) ∅ z j j - m)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j : Fin N, wignerEntryVar H P i₀ j * Λ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wignerEntryVar_nonneg H P i₀ j)]
            exact mul_le_mul_of_nonneg_left (hΛ_ge j) (wignerEntryVar_nonneg H P i₀ j)
        _ = (∑ j : Fin N, wignerEntryVar H P i₀ j) * Λ := (Finset.sum_mul _ _ _).symm
        _ ≤ 2 * Λ := mul_le_mul_of_nonneg_right hrow_sum hΛ_nn
    have hterm2 : ‖((∑ j : Fin N, wignerEntryVar H P i₀ j - 1 : ℝ) : ℂ) * m‖ ≤
        (c₃ / (N : ℝ)) * (2 / E) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hrow_diff hm_le (norm_nonneg m) (by positivity)
    calc ‖-∑ j : Fin N, (wignerEntryVar H P i₀ j : ℂ) * (minorResolvent (H ω) ∅ z j j - m) -
            ((∑ j : Fin N, wignerEntryVar H P i₀ j - 1 : ℝ) : ℂ) * m +
            diagSchurError H P ∅ z i₀ ω‖
        ≤ ‖-∑ j : Fin N, (wignerEntryVar H P i₀ j : ℂ) * (minorResolvent (H ω) ∅ z j j - m) -
            ((∑ j : Fin N, wignerEntryVar H P i₀ j - 1 : ℝ) : ℂ) * m‖ +
            ‖diagSchurError H P ∅ z i₀ ω‖ := norm_add_le _ _
      _ ≤ ‖-∑ j : Fin N, (wignerEntryVar H P i₀ j : ℂ) * (minorResolvent (H ω) ∅ z j j - m)‖ +
            ‖((∑ j : Fin N, wignerEntryVar H P i₀ j - 1 : ℝ) : ℂ) * m‖ + E_Υ :=
            add_le_add (norm_sub_le _ _) (hΥ i₀)
      _ = ‖∑ j : Fin N, (wignerEntryVar H P i₀ j : ℂ) * (minorResolvent (H ω) ∅ z j j - m)‖ +
            ‖((∑ j : Fin N, wignerEntryVar H P i₀ j - 1 : ℝ) : ℂ) * m‖ + E_Υ := by
            rw [norm_neg]
      _ ≤ 2 * Λ + (c₃ / (N : ℝ)) * (2 / E) + E_Υ := by linarith
  have hprod_le : ‖minorResolvent (H ω) ∅ z i₀ i₀ * m‖ ≤ 6 / E ^ 2 := by
    rw [norm_mul]
    calc ‖minorResolvent (H ω) ∅ z i₀ i₀‖ * ‖m‖
        ≤ (3 / E) * (2 / E) := mul_le_mul (hG_hi i₀) hm_le (norm_nonneg m) (by positivity)
      _ = 6 / E ^ 2 := by ring
  have hΛ_ineq : Λ ≤ (6 / E ^ 2) * (2 * Λ + (c₃ / (N : ℝ)) * (2 / E) + E_Υ) := by
    calc Λ = ‖-(minorResolvent (H ω) ∅ z i₀ i₀ * m) *
          ((minorResolvent (H ω) ∅ z i₀ i₀)⁻¹ - m⁻¹)‖ := by rw [← hmul_id]
      _ = ‖minorResolvent (H ω) ∅ z i₀ i₀ * m‖ *
          ‖(minorResolvent (H ω) ∅ z i₀ i₀)⁻¹ - m⁻¹‖ := by rw [norm_mul, norm_neg]
      _ ≤ (6 / E ^ 2) * (2 * Λ + (c₃ / (N : ℝ)) * (2 / E) + E_Υ) :=
          mul_le_mul hprod_le hinv_bd (norm_nonneg _) (by positivity)
  have h12_le : 12 / E ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hΛ_bd : Λ ≤ (12 / E ^ 2) * (E_Υ + 2 * c₃ / ((N : ℝ) * E)) := by
    have h1 : (6 / E ^ 2) * (2 * Λ) ≤ (1 / 2) * Λ := by
      have : (6 / E ^ 2) * (2 * Λ) = (12 / E ^ 2) * Λ := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h12_le hΛ_nn
    have h2 : (c₃ / (N : ℝ)) * (2 / E) = 2 * c₃ / ((N : ℝ) * E) := by ring
    rw [h2, mul_add, mul_add] at hΛ_ineq
    have h3 : (12 / E ^ 2) * (E_Υ + 2 * c₃ / ((N : ℝ) * E)) =
        2 * ((6 / E ^ 2) * (2 * c₃ / ((N : ℝ) * E)) + (6 / E ^ 2) * E_Υ) := by ring
    linarith
  intro i
  exact (hΛ_ge i).trans hΛ_bd

/-- Far-exterior off-diagonal Schur bound with explicit `1 / E²` scaling:
`‖G_{ij}‖ ≤ (12 / E²) * (a + b)` whenever `‖H_{ij}‖ ≤ a` and `‖offDiagBilinear_{ij}‖ ≤ b`. -/
theorem far_offDiag_bound {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    {E η : ℝ} (hE : 10 ≤ E) (hη_pos : 0 < η) (hη_le : η ≤ E)
    {a b : ℝ} (ω : Ω)
    (hdiag : ∀ k : Fin N,
      ‖minorResolvent (H ω) ∅ ((E : ℂ) + (η : ℂ) * Complex.I) k k -
        resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η : ℂ) * Complex.I)‖ ≤ (4 * E)⁻¹)
    (hoff : ∀ p q : Fin N, p ≠ q →
      ‖minorResolvent (H ω) ∅ ((E : ℂ) + (η : ℂ) * Complex.I) p q‖ ≤ (4 * E ^ 2)⁻¹)
    {i j : Fin N} (hij : i ≠ j)
    (hHij : ‖H ω i j‖ ≤ a)
    (hbilin : ‖offDiagBilinear H ∅ ((E : ℂ) + (η : ℂ) * Complex.I) i j ω‖ ≤ b) :
    let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
    ‖minorResolvent (H ω) ∅ z i j‖ ≤ (12 / E ^ 2) * (a + b) := by
  intro z
  have hE_pos : 0 < E := by linarith
  have hz_im : z.im = η := by simp [z]
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_le : ‖m‖ ≤ 2 / E := far_m_norm_le hE hη_pos
  have hm_ge : (2 * E)⁻¹ ≤ ‖m‖ := far_m_norm_ge hE hη_pos hη_le
  have hlo (k : Fin N) : (4 * E)⁻¹ ≤ ‖minorResolvent (H ω) ∅ z k k‖ := by
    have htri := norm_sub_le (minorResolvent (H ω) ∅ z k k - m) (minorResolvent (H ω) ∅ z k k)
    rw [sub_sub_cancel_left, norm_neg] at htri
    have h1 : (2 * E)⁻¹ - (4 * E)⁻¹ = (4 * E)⁻¹ := by field_simp [hE_pos.ne']; ring
    linarith [hdiag k, hm_ge]
  have hhi (k : Fin N) : ‖minorResolvent (H ω) ∅ z k k‖ ≤ 3 / E := by
    have htri := norm_sub_le (minorResolvent (H ω) ∅ z k k - m) (-m)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
    have h1 : (4 * E)⁻¹ ≤ 1 / E := by rw [one_div]; exact inv_anti₀ hE_pos (by linarith)
    have h2 : 2 / E + 1 / E = 3 / E := by ring
    linarith [hdiag k, hm_le]
  have hGjj_i : ‖minorResolvent (H ω) (insert i ∅) z j j‖ ≤ 4 / E := by
    have hup := minorResolvent_rank_one_update (hW.isHermitian ω) ∅
      (by rw [hz_im]; exact hη_pos.ne')
      (Finset.notMem_empty j) (Finset.notMem_empty j) (Finset.notMem_empty i) hij.symm hij.symm
    have hdiff : minorResolvent (H ω) (insert i ∅) z j j =
        minorResolvent (H ω) ∅ z j j -
          minorResolvent (H ω) ∅ z j i * minorResolvent (H ω) ∅ z i j /
            minorResolvent (H ω) ∅ z i i := by linear_combination -hup
    rw [hdiff]
    have hquot : ‖minorResolvent (H ω) ∅ z j i * minorResolvent (H ω) ∅ z i j /
        minorResolvent (H ω) ∅ z i i‖ ≤ 1 / E := by
      rw [norm_div, norm_mul]
      calc ‖minorResolvent (H ω) ∅ z j i‖ * ‖minorResolvent (H ω) ∅ z i j‖ /
            ‖minorResolvent (H ω) ∅ z i i‖
          ≤ ((4 * E ^ 2)⁻¹ * (4 * E ^ 2)⁻¹) / (4 * E)⁻¹ :=
            div_le_div₀ (by positivity)
              (mul_le_mul (hoff j i hij.symm) (hoff i j hij) (norm_nonneg _) (by positivity))
              (by positivity) (hlo i)
        _ = (4 * E ^ 3)⁻¹ := by field_simp [hE_pos.ne']
        _ ≤ 1 / E := by
            have hE2 : 100 ≤ E ^ 2 := by nlinarith
            rw [one_div]; exact inv_anti₀ hE_pos (by nlinarith)
    have htri := norm_sub_le (minorResolvent (H ω) ∅ z j j)
      (minorResolvent (H ω) ∅ z j i * minorResolvent (H ω) ∅ z i j /
        minorResolvent (H ω) ∅ z i i)
    have : 3 / E + 1 / E = 4 / E := by ring
    linarith [hhi j]
  have hsym := minorResolvent_offDiag_symm_eq (hW.isHermitian ω) ∅ (by rw [hz_im]; exact hη_pos.ne')
    (Finset.notMem_empty i) (Finset.notMem_empty j) hij
  have hbi_eq : offDiagBilinear H ∅ z i j ω =
      ∑ a : Fin N, ∑ b : Fin N,
        H ω i a * minorResolvent (H ω) (insert j (insert i ∅)) z a b * H ω b j := by
    rw [offDiagBilinear_def]
  rw [hsym, ← hbi_eq, norm_mul, norm_mul, norm_neg]
  have h1 : ‖minorResolvent (H ω) ∅ z i i‖ * ‖minorResolvent (H ω) (insert i ∅) z j j‖ ≤
      12 / E ^ 2 := by
    calc ‖minorResolvent (H ω) ∅ z i i‖ * ‖minorResolvent (H ω) (insert i ∅) z j j‖
        ≤ (3 / E) * (4 / E) := mul_le_mul (hhi i) hGjj_i (norm_nonneg _) (by positivity)
      _ = 12 / E ^ 2 := by ring
  have h2 : ‖H ω i j - offDiagBilinear H ∅ z i j ω‖ ≤ a + b :=
    (norm_sub_le _ _).trans (add_le_add hHij hbilin)
  exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

/-- Helper: far-exterior `Im tr G^{(T)} / (N² η)` bound from diagonal error `Λ`. -/
theorem far_im_trace_div_le (hN : 1 ≤ N) {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) (hT : T.card ≤ 2) {E η : ℝ} (hE : 10 ≤ E) (hη_pos : 0 < η)
    {Λ : ℝ} (hdiag : ∀ j : Fin N,
      ‖minorResolvent A ∅ ((E : ℂ) + (η : ℂ) * Complex.I) j j -
        resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η : ℂ) * Complex.I)‖ ≤ Λ) :
    let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
    (minorResolvent A T z).trace.im / ((N : ℝ) ^ 2 * η) ≤
      5 / ((N : ℝ) * E ^ 2) + Λ / ((N : ℝ) * η) + 2 / ((N : ℝ) * η) ^ 2 := by
  intro z
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hE_pos : 0 < E := by linarith
  have hz_re : z.re = E := by simp [z]
  have hz_im : z.im = η := by simp [z]
  have htr_diff : (minorResolvent A T z).trace.im ≤ (minorResolvent A ∅ z).trace.im + 2 / η := by
    have h1 := norm_trace_minorResolvent_sub_empty_le hA T (by rw [hz_im]; exact hη_pos)
    rw [hz_im] at h1
    have h2 : (minorResolvent A T z).trace.im - (minorResolvent A ∅ z).trace.im ≤
        ‖(minorResolvent A T z).trace - (minorResolvent A ∅ z).trace‖ := by
      rw [← Complex.sub_im]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have h3 : (T.card : ℝ) / η ≤ 2 / η :=
      div_le_div_of_nonneg_right (by exact_mod_cast hT) hη_pos.le
    linarith
  have hm_im : (resolventTransform (semicircleReal 0 1) z).im ≤ 5 * η / E ^ 2 := by
    have h := im_resolventTransform_le_five_mul_div_sq (by rw [hz_re]; exact hE)
      (by rw [hz_im]; exact hη_pos)
    rwa [hz_re, hz_im] at h
  have htr_empty : (minorResolvent A ∅ z).trace.im ≤ (N : ℝ) * (5 * η / E ^ 2 + Λ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
    calc ∑ j : Fin N, (minorResolvent A ∅ z j j).im
        ≤ ∑ _ : Fin N, (5 * η / E ^ 2 + Λ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hj : (minorResolvent A ∅ z j j).im -
              (resolventTransform (semicircleReal 0 1) z).im ≤ Λ := by
            rw [← Complex.sub_im]
            exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hdiag j)
          linarith
      _ = (N : ℝ) * (5 * η / E ^ 2 + Λ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (minorResolvent A T z).trace.im / ((N : ℝ) ^ 2 * η)
      ≤ ((N : ℝ) * (5 * η / E ^ 2 + Λ) + 2 / η) / ((N : ℝ) ^ 2 * η) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = 5 / ((N : ℝ) * E ^ 2) + Λ / ((N : ℝ) * η) + 2 / ((N : ℝ) * η) ^ 2 := by
        field_simp [hN_pos.ne', hE_pos.ne', hη_pos.ne']

/-- Pointwise two-step far-exterior LDI upgrade at `z = E + i η` (`η = E * N ^ (-7/12)`, `E ≥ 10`):
from the coarse prior `‖G_{ii} - m_sc‖ ≤ (4 E)⁻¹`, `‖G_{ij}‖ ≤ (4 E²)⁻¹` and the three LDI bounds
at exponent `δ = 1/48`, establishes:
1. Lower diagonal bound `(1 / 4) / E ≤ ‖G_{ii}‖`;
2. Tight diagonal bound `‖G_{ii} - m_sc‖ ≤ 36 * N ^ (-1/4) / E² ≤ (8 E)⁻¹`;
3. Tight off-diagonal bound `‖G_{ij}‖ ≤ N ^ (-1/4) / E² ≤ (8 E²)⁻¹`;
4. `fluctGoodSet` diagonal fluctuation bound `‖H_{ii} - diagFluct_i‖ ≤ N ^ (-1/4)`. -/
theorem far_two_step_upgrade {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hN : 2048 ≤ N)
    (hN_c : 2048 * (c₂ + c₃ + 1) ≤ (N : ℝ) ^ ((1 : ℝ) / 24))
    (hN_sm : 600 * (N : ℝ) ^ (-(1 : ℝ) / 32) ≤ 1)
    {E : ℝ} (hE : 10 ≤ E) (ω : Ω)
    (hdiag_co : ∀ i : Fin N,
      ‖minorResolvent (H ω) ∅ (farSpectralPt N E) i i -
        resolventTransform (semicircleReal 0 1)
          (farSpectralPt N E)‖ ≤ (4 * E)⁻¹)
    (hoff_co : ∀ i j : Fin N, i ≠ j →
      ‖minorResolvent (H ω) ∅ (farSpectralPt N E) i j‖ ≤
        (4 * E ^ 2)⁻¹)
    (hH : ∀ i j : Fin N, ‖H ω i j‖ ≤ (N : ℝ) ^ ((1 : ℝ) / 48) / Real.sqrt N)
    (hfl : ∀ i : Fin N,
      ‖diagFluct H P ∅ (farSpectralPt N E) i ω‖ ≤
        (N : ℝ) ^ ((1 : ℝ) / 48) * Real.sqrt
          ((minorResolvent (H ω) (insert i ∅)
            (farSpectralPt N E)).trace.im /
            ((N : ℝ) ^ 2 * (E * (N : ℝ) ^ (-(7 : ℝ) / 12)))))
    (hbi : ∀ i j : Fin N, i ≠ j →
      ‖offDiagBilinear H ∅ (farSpectralPt N E) i j ω‖ ≤
        (N : ℝ) ^ ((1 : ℝ) / 48) * Real.sqrt
          ((minorResolvent (H ω) (insert j (insert i ∅))
            (farSpectralPt N E)).trace.im /
            ((N : ℝ) ^ 2 * (E * (N : ℝ) ^ (-(7 : ℝ) / 12))))) :
    let z : ℂ := farSpectralPt N E
    (∀ i : Fin N, (1 / 4 : ℝ) / E ≤ ‖minorResolvent (H ω) ∅ z i i‖) ∧
    (∀ i : Fin N, ‖minorResolvent (H ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖ ≤
      36 * (N : ℝ) ^ (-(1 : ℝ) / 4) / E ^ 2) ∧
    (∀ i : Fin N, ‖minorResolvent (H ω) ∅ z i i - resolventTransform (semicircleReal 0 1) z‖ ≤
      (8 * E)⁻¹) ∧
    (∀ i j : Fin N, i ≠ j →
      ‖minorResolvent (H ω) ∅ z i j‖ ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) / E ^ 2) ∧
    (∀ i j : Fin N, i ≠ j → ‖minorResolvent (H ω) ∅ z i j‖ ≤ (8 * E ^ 2)⁻¹) ∧
    (∀ i : Fin N, ‖H ω i i - diagFluct H P ∅ z i ω‖ ≤ (N : ℝ) ^ (-(1 : ℝ) / 4)) := by
  intro z
  let η : ℝ := E * (N : ℝ) ^ (-(7 : ℝ) / 12)
  have hz_eq : z = (E : ℂ) + (η : ℂ) * Complex.I := rfl
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hc₂ : 0 ≤ c₂ := le_trans hWd.1.le hWd.2.1
  have hc₃ : 0 ≤ c₃ := hWd.2.2.1
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hE_pos : 0 < E := by linarith
  have hE_ge1 : 1 ≤ E := by linarith
  have hη_pos : 0 < η := mul_pos hE_pos (Real.rpow_pos_of_pos hN_pos _)
  have hη_le : η ≤ E := mul_le_of_le_one_right hE_pos.le
    (Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num))
  have hz_im : z.im = η := by rw [hz_eq]; simp
  have hNη_eq : (N : ℝ) * η = E * (N : ℝ) ^ ((5 : ℝ) / 12) := by
    dsimp only [η]
    rw [← mul_assoc, mul_comm (N : ℝ) E, mul_assoc]
    conv_lhs => rhs; arg 1; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN_pos]; congr 2; ring
  have hc₃_N : c₃ ≤ (N : ℝ) := by
    have h1 : c₃ ≤ (N : ℝ) ^ ((1 : ℝ) / 24) := by linarith
    exact h1.trans
      ((Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num : (1 : ℝ) / 24 ≤ 1)).trans_eq
      (Real.rpow_one _))
  have hH_pow (i j : Fin N) : ‖H ω i j‖ ≤ (N : ℝ) ^ (-(23 : ℝ) / 48) := by
    refine (hH i j).trans_eq ?_
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos]
    congr 1; ring
  -- Basic lower/upper bounds on `G_{ii}`
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_le : ‖m‖ ≤ 2 / E := far_m_norm_le hE hη_pos
  have hm_ge : (2 * E)⁻¹ ≤ ‖m‖ := far_m_norm_ge hE hη_pos hη_le
  have hlo (i : Fin N) : (1 / 4 : ℝ) / E ≤ ‖minorResolvent (H ω) ∅ z i i‖ := by
    have htri := norm_sub_le (minorResolvent (H ω) ∅ z i i - m) (minorResolvent (H ω) ∅ z i i)
    rw [sub_sub_cancel_left, norm_neg] at htri
    have h1 : (2 * E)⁻¹ - (4 * E)⁻¹ = (1 / 4 : ℝ) / E := by field_simp [hE_pos.ne']; ring
    linarith [hdiag_co i, hm_ge]
  have hhi (i : Fin N) : ‖minorResolvent (H ω) ∅ z i i‖ ≤ 3 / E := by
    have htri := norm_sub_le (minorResolvent (H ω) ∅ z i i - m) (-m)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
    have h1 : (4 * E)⁻¹ ≤ 1 / E := by rw [one_div]; exact inv_anti₀ hE_pos (by linarith)
    have h2 : 2 / E + 1 / E = 3 / E := by ring
    linarith [hdiag_co i, hm_le]
  -- Step 1: LDI from coarse prior `Λ₀ = (4 E)⁻¹`
  have hstep1_tr (T : Finset (Fin N)) (hT : T.card ≤ 2) :
      (N : ℝ) ^ ((1 : ℝ) / 48) * Real.sqrt ((minorResolvent (H ω) T z).trace.im /
        ((N : ℝ) ^ 2 * η)) ≤ 3 * (N : ℝ) ^ (-(3 : ℝ) / 16) / E := by
    have htr := far_im_trace_div_le hN1 (hW.isHermitian ω) T hT hE hη_pos hdiag_co
    have hbd : (minorResolvent (H ω) T z).trace.im / ((N : ℝ) ^ 2 * η) ≤
        (3 * (N : ℝ) ^ (-(5 : ℝ) / 24) / E) ^ 2 := by
      have h1 : 5 / ((N : ℝ) * E ^ 2) ≤ 5 / (E ^ 2 * (N : ℝ) ^ ((5 : ℝ) / 12)) := by
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        rw [mul_comm (N : ℝ) (E ^ 2)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN_ge1
          (by norm_num : (5 : ℝ) / 12 ≤ 1)
      have h2 : (4 * E)⁻¹ / ((N : ℝ) * η) ≤ 1 / (E ^ 2 * (N : ℝ) ^ ((5 : ℝ) / 12)) := by
        rw [hNη_eq, div_eq_mul_inv, ← mul_inv]
        have heq : (4 * E * (E * (N : ℝ) ^ ((5 : ℝ) / 12)))⁻¹ =
            (1 / 4 : ℝ) / (E ^ 2 * (N : ℝ) ^ ((5 : ℝ) / 12)) := by
          field_simp [hE_pos.ne', (Real.rpow_pos_of_pos hN_pos _).ne']
        rw [heq]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      have h3 : 2 / ((N : ℝ) * η) ^ 2 ≤ 2 / (E ^ 2 * (N : ℝ) ^ ((5 : ℝ) / 12)) := by
        rw [hNη_eq, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((5 : ℝ) / 12)) 2,
          ← Real.rpow_mul hN_pos.le]
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by push_cast; norm_num)
      have hsq : (3 * (N : ℝ) ^ (-(5 : ℝ) / 24) / E) ^ 2 =
          9 / (E ^ 2 * (N : ℝ) ^ ((5 : ℝ) / 12)) := by
        rw [div_pow, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(5 : ℝ) / 24)) 2,
          ← Real.rpow_mul hN_pos.le, show -(5 : ℝ) / 24 * (2 : ℕ) = -((5 : ℝ) / 12) by
            push_cast; ring, Real.rpow_neg hN_pos.le]
        field_simp [hE_pos.ne', (Real.rpow_pos_of_pos hN_pos _).ne']; ring
      rw [hsq]
      have hsum : 5 / (E ^ 2 * (N : ℝ) ^ ((5 : ℝ) / 12)) +
          1 / (E ^ 2 * (N : ℝ) ^ ((5 : ℝ) / 12)) +
          2 / (E ^ 2 * (N : ℝ) ^ ((5 : ℝ) / 12)) ≤ 9 / (E ^ 2 * (N : ℝ) ^ ((5 : ℝ) / 12)) := by
        rw [← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      exact (htr.trans (add_le_add (add_le_add h1 h2) h3)).trans hsum
    have hsqrt := (Real.sqrt_le_sqrt hbd).trans_eq (Real.sqrt_sq (by positivity))
    calc (N : ℝ) ^ ((1 : ℝ) / 48) * Real.sqrt ((minorResolvent (H ω) T z).trace.im /
            ((N : ℝ) ^ 2 * η))
        ≤ (N : ℝ) ^ ((1 : ℝ) / 48) * (3 * (N : ℝ) ^ (-(5 : ℝ) / 24) / E) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = 3 * (N : ℝ) ^ (-(3 : ℝ) / 16) / E := by
          rw [mul_div_assoc', ← mul_assoc, mul_comm ((N : ℝ) ^ ((1 : ℝ) / 48)) 3, mul_assoc,
            ← Real.rpow_add hN_pos]
          congr 3; ring
  have hoff1 (i j : Fin N) (hij : i ≠ j) :
      ‖minorResolvent (H ω) ∅ z i j‖ ≤ 16 * (N : ℝ) ^ (-(3 : ℝ) / 16) / E ^ 2 := by
    have hbi1 : ‖offDiagBilinear H ∅ z i j ω‖ ≤ 3 * (N : ℝ) ^ (-(3 : ℝ) / 16) / E :=
      (hbi i j hij).trans (hstep1_tr _ ((Finset.card_insert_le _ _).trans (by simp)))
    have hH1 : ‖H ω i j‖ ≤ (N : ℝ) ^ (-(3 : ℝ) / 16) :=
      (hH_pow i j).trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num))
    have hbi1' : ‖offDiagBilinear H ∅ z i j ω‖ ≤ (3 / 10 : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 16) := by
      refine hbi1.trans ?_
      rw [mul_div_assoc, show (3 / 10 : ℝ) * (N : ℝ) ^ (-(3 : ℝ) / 16) =
          3 * ((N : ℝ) ^ (-(3 : ℝ) / 16) / 10) by ring]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) hE) (by norm_num)
    have hbd := far_offDiag_bound hW hE hη_pos hη_le ω hdiag_co hoff_co hij hH1 hbi1'
    refine hbd.trans ?_
    have : 12 / E ^ 2 * ((N : ℝ) ^ (-(3 : ℝ) / 16) + 3 / 10 * (N : ℝ) ^ (-(3 : ℝ) / 16)) ≤
        16 * (N : ℝ) ^ (-(3 : ℝ) / 16) / E ^ 2 := by
      rw [show 12 / E ^ 2 * ((N : ℝ) ^ (-(3 : ℝ) / 16) + 3 / 10 * (N : ℝ) ^ (-(3 : ℝ) / 16)) =
          (156 / 10 : ℝ) * ((N : ℝ) ^ (-(3 : ℝ) / 16) / E ^ 2) by ring,
        show 16 * (N : ℝ) ^ (-(3 : ℝ) / 16) / E ^ 2 =
          16 * ((N : ℝ) ^ (-(3 : ℝ) / 16) / E ^ 2) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact this
  have hdiag1 (i : Fin N) :
      ‖minorResolvent (H ω) ∅ z i i - m‖ ≤ 60 * (N : ℝ) ^ (-(3 : ℝ) / 16) / E ^ 2 := by
    have hΥ1 (j : Fin N) : ‖diagSchurError H P ∅ z j ω‖ ≤ 4 * (N : ℝ) ^ (-(3 : ℝ) / 16) := by
      rw [diagSchurError_def]
      have hH1 : ‖H ω j j‖ ≤ (N : ℝ) ^ (-(3 : ℝ) / 16) :=
        (hH_pow j j).trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num))
      have hfl1 : ‖diagFluct H P ∅ z j ω‖ ≤ (N : ℝ) ^ (-(3 : ℝ) / 16) := by
        have h1 := (hfl j).trans (hstep1_tr _ ((Finset.card_insert_le _ _).trans (by simp)))
        refine h1.trans ?_
        rw [div_le_iff₀ hE_pos, mul_comm _ E]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hrk1 : ‖rankOneError H P ∅ z j ω‖ ≤ 2 * (N : ℝ) ^ (-(3 : ℝ) / 16) := by
        have h1 := norm_rankOneError_le_sq hW hN1 (by rw [hz_im]; exact hη_pos.ne') hE_ge1
          (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) ≤ 3)
          (by positivity : 0 ≤ 16 * (N : ℝ) ^ (-(3 : ℝ) / 16)) ω hlo hhi hoff1 j
        have ht1 : c₂ * 3 / ((N : ℝ) * E) ≤ (N : ℝ) ^ (-(3 : ℝ) / 16) := by
          have hc2 : 3 * c₂ ≤ (N : ℝ) ^ ((1 : ℝ) / 24) := by linarith
          calc c₂ * 3 / ((N : ℝ) * E)
              ≤ (N : ℝ) ^ ((1 : ℝ) / 24) / (N : ℝ) :=
                div_le_div₀ (by positivity) (by linarith) hN_pos
                  (le_mul_of_one_le_right hN_pos.le hE_ge1)
            _ = (N : ℝ) ^ (-(23 : ℝ) / 24) := by
                rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; congr 1; ring
            _ ≤ (N : ℝ) ^ (-(3 : ℝ) / 16) :=
                Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
        have ht2 : c₂ / (1 / 4 : ℝ) * (16 * (N : ℝ) ^ (-(3 : ℝ) / 16)) ^ 2 / E ^ 3 ≤
            (N : ℝ) ^ (-(3 : ℝ) / 16) := by
          have hc2 : 1024 * c₂ ≤ (N : ℝ) ^ ((1 : ℝ) / 24) := by linarith
          have hpow : ((N : ℝ) ^ (-(3 : ℝ) / 16)) ^ 2 = (N : ℝ) ^ (-(3 : ℝ) / 8) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; push_cast; ring
          have hE3 : (1 : ℝ) ≤ E ^ 3 := one_le_pow₀ hE_ge1
          calc c₂ / (1 / 4 : ℝ) * (16 * (N : ℝ) ^ (-(3 : ℝ) / 16)) ^ 2 / E ^ 3
              = (1024 * c₂) * (N : ℝ) ^ (-(3 : ℝ) / 8) / E ^ 3 := by
                rw [mul_pow, hpow]; ring
            _ ≤ (N : ℝ) ^ ((1 : ℝ) / 24) * (N : ℝ) ^ (-(3 : ℝ) / 8) / 1 :=
                div_le_div₀ (by positivity)
                  (mul_le_mul_of_nonneg_right hc2 (by positivity)) zero_lt_one hE3
            _ = (N : ℝ) ^ (-(1 : ℝ) / 3) := by
                rw [div_one, ← Real.rpow_add hN_pos]; congr 1; ring
            _ ≤ (N : ℝ) ^ (-(3 : ℝ) / 16) :=
                Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
        linarith
      calc ‖H ω j j - diagFluct H P ∅ z j ω + rankOneError H P ∅ z j ω‖
          ≤ ‖H ω j j - diagFluct H P ∅ z j ω‖ + ‖rankOneError H P ∅ z j ω‖ := norm_add_le _ _
        _ ≤ ‖H ω j j‖ + ‖diagFluct H P ∅ z j ω‖ + ‖rankOneError H P ∅ z j ω‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ 4 * (N : ℝ) ^ (-(3 : ℝ) / 16) := by linarith
    have hc3_bd : 2 * c₃ / ((N : ℝ) * E) ≤ (N : ℝ) ^ (-(3 : ℝ) / 16) := by
      have hc3 : 2 * c₃ ≤ (N : ℝ) ^ ((1 : ℝ) / 24) := by linarith
      calc 2 * c₃ / ((N : ℝ) * E)
          ≤ (N : ℝ) ^ ((1 : ℝ) / 24) / (N : ℝ) :=
            div_le_div₀ (by positivity) hc3 hN_pos (le_mul_of_one_le_right hN_pos.le hE_ge1)
        _ = (N : ℝ) ^ (-(23 : ℝ) / 24) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; congr 1; ring
        _ ≤ (N : ℝ) ^ (-(3 : ℝ) / 16) :=
            Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have hcon := far_diag_contraction hW hN1 hc₃_N hE hη_pos hη_le (by positivity) ω hdiag_co hΥ1 i
    refine hcon.trans ?_
    have : 12 / E ^ 2 * (4 * (N : ℝ) ^ (-(3 : ℝ) / 16) + 2 * c₃ / ((N : ℝ) * E)) ≤
        12 / E ^ 2 * (5 * (N : ℝ) ^ (-(3 : ℝ) / 16)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [show 12 / E ^ 2 * (5 * (N : ℝ) ^ (-(3 : ℝ) / 16)) =
      60 * (N : ℝ) ^ (-(3 : ℝ) / 16) / E ^ 2 by ring]
  -- Step 2: LDI from `Λ₁ = 60 * N ^ (-3/16) / E²`
  have hstep2_tr (T : Finset (Fin N)) (hT : T.card ≤ 2) :
      (N : ℝ) ^ ((1 : ℝ) / 48) * Real.sqrt ((minorResolvent (H ω) T z).trace.im /
        ((N : ℝ) ^ 2 * η)) ≤ 4 * (N : ℝ) ^ (-(9 : ℝ) / 32) / E := by
    have htr := far_im_trace_div_le hN1 (hW.isHermitian ω) T hT hE hη_pos hdiag1
    have hbd : (minorResolvent (H ω) T z).trace.im / ((N : ℝ) ^ 2 * η) ≤
        (4 * (N : ℝ) ^ (-(29 : ℝ) / 96) / E) ^ 2 := by
      have h1 : 5 / ((N : ℝ) * E ^ 2) ≤ 5 * (N : ℝ) ^ (-(29 : ℝ) / 48) / E ^ 2 := by
        rw [div_eq_mul_inv (5 : ℝ), mul_inv, ← mul_assoc, div_eq_mul_inv _ (E ^ 2)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← Real.rpow_neg_one]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)) (by norm_num)
      have h2 : (60 * (N : ℝ) ^ (-(3 : ℝ) / 16) / E ^ 2) / ((N : ℝ) * η) ≤
          6 * (N : ℝ) ^ (-(29 : ℝ) / 48) / E ^ 2 := by
        rw [hNη_eq]
        have heq : (60 * (N : ℝ) ^ (-(3 : ℝ) / 16) / E ^ 2) /
              (E * (N : ℝ) ^ ((5 : ℝ) / 12)) =
            (60 / E) * ((N : ℝ) ^ (-(29 : ℝ) / 48) / E ^ 2) := by
          have hp : (N : ℝ) ^ (-(3 : ℝ) / 16) / (N : ℝ) ^ ((5 : ℝ) / 12) =
              (N : ℝ) ^ (-(29 : ℝ) / 48) := by
            rw [← Real.rpow_sub hN_pos]; congr 1; ring
          calc (60 * (N : ℝ) ^ (-(3 : ℝ) / 16) / E ^ 2) / (E * (N : ℝ) ^ ((5 : ℝ) / 12))
              = (60 / E) * (((N : ℝ) ^ (-(3 : ℝ) / 16) / (N : ℝ) ^ ((5 : ℝ) / 12)) / E ^ 2) := by
                field_simp [hE_pos.ne', (Real.rpow_pos_of_pos hN_pos _).ne']
            _ = (60 / E) * ((N : ℝ) ^ (-(29 : ℝ) / 48) / E ^ 2) := by rw [hp]
        rw [heq, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hE_pos).mpr (by linarith)) (by positivity)
      have h3 : 2 / ((N : ℝ) * η) ^ 2 ≤ 2 * (N : ℝ) ^ (-(29 : ℝ) / 48) / E ^ 2 := by
        rw [hNη_eq, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((5 : ℝ) / 12)) 2,
          ← Real.rpow_mul hN_pos.le, show ((5 : ℝ) / 12) * (2 : ℕ) = (5 : ℝ) / 6 by
            push_cast; ring]
        rw [div_eq_mul_inv (2 : ℝ), mul_inv, ← mul_assoc, mul_right_comm (2 : ℝ) (E ^ 2)⁻¹,
          ← Real.rpow_neg hN_pos.le, div_eq_mul_inv _ (E ^ 2)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)) (by norm_num)
      have hsq : (4 * (N : ℝ) ^ (-(29 : ℝ) / 96) / E) ^ 2 =
          16 * (N : ℝ) ^ (-(29 : ℝ) / 48) / E ^ 2 := by
        rw [div_pow, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(29 : ℝ) / 96)) 2,
          ← Real.rpow_mul hN_pos.le, show -(29 : ℝ) / 96 * (2 : ℕ) = -(29 : ℝ) / 48 by
            push_cast; ring]
        ring
      rw [hsq]
      have hsum : 5 * (N : ℝ) ^ (-(29 : ℝ) / 48) / E ^ 2 +
          6 * (N : ℝ) ^ (-(29 : ℝ) / 48) / E ^ 2 +
          2 * (N : ℝ) ^ (-(29 : ℝ) / 48) / E ^ 2 ≤
          16 * (N : ℝ) ^ (-(29 : ℝ) / 48) / E ^ 2 := by
        have hnn : 0 ≤ (N : ℝ) ^ (-(29 : ℝ) / 48) / E ^ 2 := by positivity
        rw [show 5 * (N : ℝ) ^ (-(29 : ℝ) / 48) / E ^ 2 +
              6 * (N : ℝ) ^ (-(29 : ℝ) / 48) / E ^ 2 +
              2 * (N : ℝ) ^ (-(29 : ℝ) / 48) / E ^ 2 =
            13 * ((N : ℝ) ^ (-(29 : ℝ) / 48) / E ^ 2) by ring,
          show 16 * (N : ℝ) ^ (-(29 : ℝ) / 48) / E ^ 2 =
            16 * ((N : ℝ) ^ (-(29 : ℝ) / 48) / E ^ 2) by ring]; linarith
      exact (htr.trans (add_le_add (add_le_add h1 h2) h3)).trans hsum
    have hsqrt := (Real.sqrt_le_sqrt hbd).trans_eq (Real.sqrt_sq (by positivity))
    calc (N : ℝ) ^ ((1 : ℝ) / 48) * Real.sqrt ((minorResolvent (H ω) T z).trace.im /
            ((N : ℝ) ^ 2 * η))
        ≤ (N : ℝ) ^ ((1 : ℝ) / 48) * (4 * (N : ℝ) ^ (-(29 : ℝ) / 96) / E) :=
          mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = 4 * (N : ℝ) ^ (-(9 : ℝ) / 32) / E := by
          rw [mul_div_assoc', ← mul_assoc, mul_comm ((N : ℝ) ^ ((1 : ℝ) / 48)) 4, mul_assoc,
            ← Real.rpow_add hN_pos]
          congr 3; ring
  -- Deduce `‖G_{ij}‖ ≤ N^(-1/4) / E²`, `‖H_{ii} - diagFluct_i‖ ≤ N^(-1/4)`, `Λ₂ ≤ 36 N^(-1/4)/E²`
  have hN932_le : 600 * (N : ℝ) ^ (-(9 : ℝ) / 32) ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) := by
    calc 600 * (N : ℝ) ^ (-(9 : ℝ) / 32)
        = (600 * (N : ℝ) ^ (-(1 : ℝ) / 32)) * (N : ℝ) ^ (-(1 : ℝ) / 4) := by
          rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
      _ ≤ 1 * (N : ℝ) ^ (-(1 : ℝ) / 4) := mul_le_mul_of_nonneg_right hN_sm (by positivity)
      _ = (N : ℝ) ^ (-(1 : ℝ) / 4) := one_mul _
  have hH_932 (i j : Fin N) : ‖H ω i j‖ ≤ (N : ℝ) ^ (-(9 : ℝ) / 32) :=
    (hH_pow i j).trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num))
  have hfl2 (i : Fin N) : ‖diagFluct H P ∅ z i ω‖ ≤ (N : ℝ) ^ (-(9 : ℝ) / 32) := by
    refine ((hfl i).trans (hstep2_tr _ ((Finset.card_insert_le _ _).trans (by simp)))).trans ?_
    rw [div_le_iff₀ hE_pos, mul_comm _ E]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hbi2 (i j : Fin N) (hij : i ≠ j) : ‖offDiagBilinear H ∅ z i j ω‖ ≤
      (N : ℝ) ^ (-(9 : ℝ) / 32) := by
    have hc2 : (insert j (insert i (∅ : Finset (Fin N)))).card ≤ 2 :=
      (Finset.card_insert_le _ _).trans (by simp)
    refine ((hbi i j hij).trans (hstep2_tr _ hc2)).trans ?_
    rw [div_le_iff₀ hE_pos, mul_comm _ E]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hoff2 (i j : Fin N) (hij : i ≠ j) :
      ‖minorResolvent (H ω) ∅ z i j‖ ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) / E ^ 2 := by
    have h1 := far_offDiag_bound hW hE hη_pos hη_le ω hdiag_co hoff_co hij
      (hH_932 i j) (hbi2 i j hij)
    refine h1.trans ?_
    have h2 : 24 * (N : ℝ) ^ (-(9 : ℝ) / 32) ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) := by
      have : 0 ≤ (N : ℝ) ^ (-(9 : ℝ) / 32) := by positivity
      linarith
    calc (12 / E ^ 2) * ((N : ℝ) ^ (-(9 : ℝ) / 32) + (N : ℝ) ^ (-(9 : ℝ) / 32))
        = (24 * (N : ℝ) ^ (-(9 : ℝ) / 32)) / E ^ 2 := by ring
      _ ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) / E ^ 2 := div_le_div_of_nonneg_right h2 (by positivity)
  have hfluct_good (i : Fin N) : ‖H ω i i - diagFluct H P ∅ z i ω‖ ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) := by
    calc ‖H ω i i - diagFluct H P ∅ z i ω‖
        ≤ ‖H ω i i‖ + ‖diagFluct H P ∅ z i ω‖ := norm_sub_le _ _
      _ ≤ 2 * (N : ℝ) ^ (-(9 : ℝ) / 32) := by linarith [hH_932 i i, hfl2 i]
      _ ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) := by
          have : 0 ≤ (N : ℝ) ^ (-(9 : ℝ) / 32) := by positivity
          linarith
  have hdiag2 (i : Fin N) :
      ‖minorResolvent (H ω) ∅ z i i - m‖ ≤ 36 * (N : ℝ) ^ (-(1 : ℝ) / 4) / E ^ 2 := by
    have hΥ2 (j : Fin N) : ‖diagSchurError H P ∅ z j ω‖ ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 4) := by
      rw [diagSchurError_def]
      have hrk2 : ‖rankOneError H P ∅ z j ω‖ ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) := by
        have h1 := norm_rankOneError_le_sq hW hN1 (by rw [hz_im]; exact hη_pos.ne') hE_ge1
          (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) ≤ 3)
          (by positivity : 0 ≤ (N : ℝ) ^ (-(1 : ℝ) / 4)) ω hlo hhi hoff2 j
        have ht1 : c₂ * 3 / ((N : ℝ) * E) ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) := by
          have hc2 : 6 * c₂ ≤ (N : ℝ) ^ ((1 : ℝ) / 24) := by linarith
          calc c₂ * 3 / ((N : ℝ) * E)
              = (1 / 2 : ℝ) * ((6 * c₂) / ((N : ℝ) * E)) := by ring
            _ ≤ (1 / 2 : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 24) / (N : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div₀ (by positivity) hc2 hN_pos (le_mul_of_one_le_right hN_pos.le hE_ge1))
                  (by norm_num)
            _ = (1 / 2 : ℝ) * (N : ℝ) ^ (-(23 : ℝ) / 24) := by
                have hd : (N : ℝ) ^ ((1 : ℝ) / 24) / (N : ℝ) = (N : ℝ) ^ (-(23 : ℝ) / 24) := by
                  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; congr 1; ring
                rw [hd]
            _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)) (by norm_num)
        have ht2 : c₂ / (1 / 4 : ℝ) * ((N : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 / E ^ 3 ≤
            (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) := by
          have hc2 : 8 * c₂ ≤ (N : ℝ) ^ ((1 : ℝ) / 24) := by linarith
          have hpow : ((N : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 = (N : ℝ) ^ (-(1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; push_cast; ring
          have hE3 : (1 : ℝ) ≤ E ^ 3 := one_le_pow₀ hE_ge1
          calc c₂ / (1 / 4 : ℝ) * ((N : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 / E ^ 3
              = (1 / 2 : ℝ) * ((8 * c₂) * (N : ℝ) ^ (-(1 : ℝ) / 2) / E ^ 3) := by
                rw [hpow]; ring
            _ ≤ (1 / 2 : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 24) * (N : ℝ) ^ (-(1 : ℝ) / 2) / 1) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc2 (by positivity))
                    zero_lt_one hE3) (by norm_num)
            _ = (1 / 2 : ℝ) * (N : ℝ) ^ (-(11 : ℝ) / 24) := by
                rw [div_one, ← Real.rpow_add hN_pos]; congr 2; ring
            _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)) (by norm_num)
        linarith
      exact ((norm_add_le _ _).trans (add_le_add (hfluct_good j) hrk2)).trans_eq (by ring)
    have hc3_bd : 2 * c₃ / ((N : ℝ) * E) ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) := by
      have hc3 : 2 * c₃ ≤ (N : ℝ) ^ ((1 : ℝ) / 24) := by linarith
      calc 2 * c₃ / ((N : ℝ) * E)
          ≤ (N : ℝ) ^ ((1 : ℝ) / 24) / (N : ℝ) :=
            div_le_div₀ (by positivity) hc3 hN_pos (le_mul_of_one_le_right hN_pos.le hE_ge1)
        _ = (N : ℝ) ^ (-(23 : ℝ) / 24) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; congr 1; ring
        _ ≤ (N : ℝ) ^ (-(1 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have hcon := far_diag_contraction hW hN1 hc₃_N hE hη_pos hη_le (by positivity) ω hdiag_co hΥ2 i
    refine hcon.trans ?_
    have : (12 / E ^ 2) * (2 * (N : ℝ) ^ (-(1 : ℝ) / 4) + 2 * c₃ / ((N : ℝ) * E)) ≤
        (12 / E ^ 2) * (3 * (N : ℝ) ^ (-(1 : ℝ) / 4)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [show (12 / E ^ 2) * (3 * (N : ℝ) ^ (-(1 : ℝ) / 4)) =
      36 * (N : ℝ) ^ (-(1 : ℝ) / 4) / E ^ 2 by ring]
  have hN14_le : (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 / 8 := by
    have h1 : (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ (N : ℝ) ^ (-(1 : ℝ) / 32) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    linarith
  refine ⟨hlo, hdiag2, fun i ↦ ?_, hoff2, fun i j hij ↦ ?_, hfluct_good⟩
  · refine (hdiag2 i).trans ?_
    have h1 : 36 * (N : ℝ) ^ (-(1 : ℝ) / 4) / E ≤ 1 / 8 := by
      have h2 : 36 * (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ 1 := by
        have h3 : (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ (N : ℝ) ^ (-(1 : ℝ) / 32) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
        linarith
      rw [div_le_iff₀ hE_pos]; linarith
    calc 36 * (N : ℝ) ^ (-(1 : ℝ) / 4) / E ^ 2
        = (36 * (N : ℝ) ^ (-(1 : ℝ) / 4) / E) * E⁻¹ := by field_simp [hE_pos.ne']
      _ ≤ (1 / 8) * E⁻¹ := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (8 * E)⁻¹ := by ring
  · refine (hoff2 i j hij).trans ?_
    calc (N : ℝ) ^ (-(1 : ℝ) / 4) / E ^ 2
        ≤ (1 / 8) / E ^ 2 := div_le_div_of_nonneg_right hN14_le (by positivity)
      _ = (8 * E ^ 2)⁻¹ := by ring

/-- Eigenvalue counting upper bound in terms of the normalized resolvent trace for `Fin N`. -/
theorem card_eigenvalues_abs_sub_le_two_mul_im_trace {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    (((Finset.univ.filter fun k : Fin (Fintype.card (Fin N)) ↦
        |hA.eigenvalues₀ k - E| ≤ η).card : ℝ)) ≤
      2 * (N : ℝ) * η *
        ((N : ℂ)⁻¹ * (A - ((E : ℂ) + (η : ℂ) * Complex.I) •
          (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace).im := by
  have hcard := hA.card_eigenvalues_Icc_le_two_mul_im_resolvent E hη
  have hspec : (E : ℂ) + (η : ℂ) * Complex.I ∉ spectrum ℂ A :=
    hA.notMem_spectrum_of_im_ne_zero (by simp [hη.ne'])
  have hres := Matrix.resolventTransform_spectralMeasure A hA hspec
  rw [Fintype.card_fin] at hres
  rw [hres, show (Fintype.card (Fin N) : ℝ) = (N : ℝ) by exact_mod_cast Fintype.card_fin N,
    div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos N))] at hcard
  linarith

/-- Pointwise far-exterior eigenvalue exclusion: given the upgraded resolvent bounds and the
fluctuation-average bound `‖N⁻¹ ∑ (H_{ii} - diagFluct_i)‖ ≤ N ^ (-11/24)`, no eigenvalue of
`H ω` lies in `[E - η, E + η]` (`η = E * N ^ (-7/12)`). -/
theorem far_no_eigenvalue_Icc {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hN : 2048 ≤ N)
    (hN_c : 2048 * (c₂ + c₃ + 1) ≤ (N : ℝ) ^ ((1 : ℝ) / 24))
    (hN_sm : 6000 * (N : ℝ) ^ (-(1 : ℝ) / 24) ≤ 1)
    {E : ℝ} (hE : 10 ≤ E) (ω : Ω)
    (hlo : ∀ i : Fin N,
      (1 / 4 : ℝ) / E ≤
        ‖minorResolvent (H ω) ∅ (farSpectralPt N E) i i‖)
    (hdiag : ∀ i : Fin N,
      ‖minorResolvent (H ω) ∅ (farSpectralPt N E) i i -
        resolventTransform (semicircleReal 0 1)
          (farSpectralPt N E)‖ ≤
        36 * (N : ℝ) ^ (-(1 : ℝ) / 4) / E ^ 2)
    (hoff : ∀ i j : Fin N, i ≠ j →
      ‖minorResolvent (H ω) ∅ (farSpectralPt N E) i j‖ ≤
        (N : ℝ) ^ (-(1 : ℝ) / 4) / E ^ 2)
    (havg : ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
        (H ω i i - diagFluct H P ∅
          (farSpectralPt N E) i ω)‖ ≤
      (N : ℝ) ^ (-(11 : ℝ) / 24)) :
    let η : ℝ := E * (N : ℝ) ^ (-(7 : ℝ) / 12)
    ∀ k : Fin (Fintype.card (Fin N)),
      ((hW.isHermitian ω).eigenvalues₀ k) ∉ Set.Icc (E - η) (E + η) := by
  intro η
  set z : ℂ := farSpectralPt N E
  have hz_eq : z = (E : ℂ) + (η : ℂ) * Complex.I := rfl
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hc₂ : 0 ≤ c₂ := le_trans hWd.1.le hWd.2.1
  have hc₃ : 0 ≤ c₃ := hWd.2.2.1
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hE_pos : 0 < E := by linarith
  have hE_ge1 : 1 ≤ E := by linarith
  have hη_pos : 0 < η := mul_pos hE_pos (Real.rpow_pos_of_pos hN_pos _)
  have hz_re : z.re = E := by rw [hz_eq]; simp
  have hz_im : z.im = η := by rw [hz_eq]; simp
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_le : ‖m‖ ≤ 2 / E := far_m_norm_le hE hη_pos
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero (by rw [hz_im]; exact hη_pos)
  have hm_inv : m⁻¹ = -z - m := by
    have h := semicircleResidual_at_resolventTransform
      (a := 0) (v := 1) (by rw [hz_im]; exact hη_pos)
    rw [semicircleResidual_def] at h
    simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] at h
    refine mul_left_cancel₀ hm_ne ?_
    rw [mul_inv_cancel₀ hm_ne]; linear_combination h
  have hG_ne (i : Fin N) : minorResolvent (H ω) ∅ z i i ≠ 0 :=
    minorResolvent_self_ne_zero (hW.isHermitian ω) ∅ (by rw [hz_im]; exact hη_pos.ne')
      (Finset.notMem_empty i)
  have hhi (i : Fin N) : ‖minorResolvent (H ω) ∅ z i i‖ ≤ 3 / E := by
    have htri := norm_sub_le (minorResolvent (H ω) ∅ z i i - m) (-m)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
    have h1 : 36 * (N : ℝ) ^ (-(1 : ℝ) / 4) / E ^ 2 ≤ 1 / E := by
      have h2 : (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ (N : ℝ) ^ (-(1 : ℝ) / 24) :=
        Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
      have h3 : 36 * (N : ℝ) ^ (-(1 : ℝ) / 4) ≤ E := by linarith
      rw [div_le_div_iff₀ (by positivity) hE_pos]; nlinarith
    have h2 : 2 / E + 1 / E = 3 / E := by ring
    linarith [hdiag i, hm_le]
  -- Exact identity for `vavg := N⁻¹ ∑ (G_{ii} - m)`
  set v : Fin N → ℂ := fun i ↦ minorResolvent (H ω) ∅ z i i - m
  set vavg : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, v i
  have hvi_id (i : Fin N) :
      v i = -m ^ 2 * ((minorResolvent (H ω) ∅ z i i)⁻¹ - m⁻¹) +
        (v i) ^ 2 / minorResolvent (H ω) ∅ z i i := by
    dsimp only [v]; field_simp [hG_ne i, hm_ne]; ring
  have hS_symm (i j : Fin N) : wignerEntryVar H P i j = wignerEntryVar H P j i :=
    wignerEntryVar_symm hW i j
  have hsum_Sv : ∑ i : Fin N, ∑ j : Fin N, (wignerEntryVar H P i j : ℂ) * v j =
      ∑ j : Fin N, v j +
        ∑ j : Fin N, ((∑ i : Fin N, wignerEntryVar H P j i - 1 : ℝ) : ℂ) * v j := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym : ∑ i : Fin N, wignerEntryVar H P i j = ∑ i : Fin N, wignerEntryVar H P j i :=
      Finset.sum_congr rfl fun i _ ↦ hS_symm i j
    rw [hsym, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have h1m2_vavg : (1 - m ^ 2) * vavg =
      m ^ 2 * ((N : ℂ)⁻¹ * ∑ j : Fin N, ((∑ i : Fin N, wignerEntryVar H P j i - 1 : ℝ) : ℂ) * v j) +
      m ^ 3 * ((N : ℂ)⁻¹ * ∑ i : Fin N, ((∑ j : Fin N, wignerEntryVar H P i j - 1 : ℝ) : ℂ)) -
      m ^ 2 * ((N : ℂ)⁻¹ * ∑ i : Fin N, (H ω i i - diagFluct H P ∅ z i ω)) -
      m ^ 2 * ((N : ℂ)⁻¹ * ∑ i : Fin N, rankOneError H P ∅ z i ω) +
      (N : ℂ)⁻¹ * ∑ i : Fin N, (v i) ^ 2 / minorResolvent (H ω) ∅ z i i := by
    have hterm (i : Fin N) :
        (minorResolvent (H ω) ∅ z i i)⁻¹ - m⁻¹ =
          -∑ j : Fin N, (wignerEntryVar H P i j : ℂ) * v j -
            ((∑ j : Fin N, wignerEntryVar H P i j - 1 : ℝ) : ℂ) * m +
            (H ω i i - diagFluct H P ∅ z i ω) + rankOneError H P ∅ z i ω := by
      have hsch := inv_minorResolvent_self_eq_selfConsistent hW ∅ (by rw [hz_im]; exact hη_pos.ne')
        (Finset.notMem_empty i) ω
      rw [hsch, hm_inv, diagSchurError_def]
      simp only [v, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Complex.ofReal_sub,
        Complex.ofReal_sum, Complex.ofReal_one]
      ring
    have hsum_v : ∑ i : Fin N, v i =
        m ^ 2 * (∑ j : Fin N, v j) +
        m ^ 2 * (∑ j : Fin N, ((∑ i : Fin N, wignerEntryVar H P j i - 1 : ℝ) : ℂ) * v j) +
        m ^ 3 * (∑ i : Fin N, ((∑ j : Fin N, wignerEntryVar H P i j - 1 : ℝ) : ℂ)) -
        m ^ 2 * (∑ i : Fin N, (H ω i i - diagFluct H P ∅ z i ω)) -
        m ^ 2 * (∑ i : Fin N, rankOneError H P ∅ z i ω) +
        ∑ i : Fin N, (v i) ^ 2 / minorResolvent (H ω) ∅ z i i := by
      calc ∑ i : Fin N, v i
          = ∑ i : Fin N, (-m ^ 2 * ((minorResolvent (H ω) ∅ z i i)⁻¹ - m⁻¹) +
              (v i) ^ 2 / minorResolvent (H ω) ∅ z i i) := Finset.sum_congr rfl fun i _ ↦ hvi_id i
        _ = -m ^ 2 * ∑ i : Fin N, ((minorResolvent (H ω) ∅ z i i)⁻¹ - m⁻¹) +
              ∑ i : Fin N, (v i) ^ 2 / minorResolvent (H ω) ∅ z i i := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = -m ^ 2 * (-∑ i : Fin N, ∑ j : Fin N, (wignerEntryVar H P i j : ℂ) * v j -
              (∑ i : Fin N, ((∑ j : Fin N, wignerEntryVar H P i j - 1 : ℝ) : ℂ)) * m +
              ∑ i : Fin N, (H ω i i - diagFluct H P ∅ z i ω) +
              ∑ i : Fin N, rankOneError H P ∅ z i ω) +
              ∑ i : Fin N, (v i) ^ 2 / minorResolvent (H ω) ∅ z i i := by
              congr 2
              simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                Finset.sum_neg_distrib,
                ← Finset.sum_mul]
        _ = _ := by rw [hsum_Sv]; ring
    dsimp only [vavg]
    linear_combination (N : ℂ)⁻¹ * hsum_v
  -- Bound each of the 5 RHS terms by multiples of `N ^ (-11/24) / E²`
  have hrow_diff (j : Fin N) : |∑ i : Fin N, wignerEntryVar H P j i - 1| ≤ c₃ / (N : ℝ) := by
    simpa only [wignerEntryVar_def] using hWd.2.2.2.2.2.2.2.2.1 j
  have hN_norm : ‖(N : ℂ)⁻¹‖ = (N : ℝ)⁻¹ := by rw [norm_inv, Complex.norm_natCast]
  have h1 : ‖m ^ 2 * ((N : ℂ)⁻¹ * ∑ j : Fin N,
      ((∑ i : Fin N, wignerEntryVar H P j i - 1 : ℝ) : ℂ) * v j)‖ ≤
      (N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2 := by
    rw [norm_mul, norm_pow, norm_mul, hN_norm]
    have hsum : ‖∑ j : Fin N, ((∑ i : Fin N, wignerEntryVar H P j i - 1 : ℝ) : ℂ) * v j‖ ≤
        (N : ℝ) * ((c₃ / (N : ℝ)) * (36 * (N : ℝ) ^ (-(1 : ℝ) / 4) / E ^ 2)) := by
      calc _ ≤ ∑ j : Fin N, ‖((∑ i : Fin N, wignerEntryVar H P j i - 1 : ℝ) : ℂ) * v j‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _ : Fin N, (c₃ / (N : ℝ)) * (36 * (N : ℝ) ^ (-(1 : ℝ) / 4) / E ^ 2) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hrow_diff j) (hdiag j) (norm_nonneg _) (by positivity)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm2 : ‖m‖ ^ 2 ≤ 4 / E ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hm_le 2).trans_eq (by ring)
    have hc3_bd : 144 * c₃ / ((N : ℝ) * E ^ 2) * (N : ℝ) ^ (-(1 : ℝ) / 4) ≤
        (N : ℝ) ^ (-(11 : ℝ) / 24) := by
      have hc3 : 144 * c₃ ≤ (N : ℝ) ^ ((1 : ℝ) / 24) := by linarith
      have hE2 : (1 : ℝ) ≤ E ^ 2 := one_le_pow₀ hE_ge1
      calc 144 * c₃ / ((N : ℝ) * E ^ 2) * (N : ℝ) ^ (-(1 : ℝ) / 4)
          ≤ (N : ℝ) ^ ((1 : ℝ) / 24) / (N : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right
              (div_le_div₀ (by positivity) hc3 hN_pos (le_mul_of_one_le_right hN_pos.le hE2))
              (by positivity)
        _ = (N : ℝ) ^ (-(29 : ℝ) / 24) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
            congr 1; ring
        _ ≤ (N : ℝ) ^ (-(11 : ℝ) / 24) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    calc ‖m‖ ^ 2 * ((N : ℝ)⁻¹ * ‖∑ j : Fin N,
            ((∑ i : Fin N, wignerEntryVar H P j i - 1 : ℝ) : ℂ) * v j‖)
        ≤ (4 / E ^ 2) * ((N : ℝ)⁻¹ * ((N : ℝ) *
            ((c₃ / (N : ℝ)) * (36 * (N : ℝ) ^ (-(1 : ℝ) / 4) / E ^ 2)))) :=
          mul_le_mul hm2 (mul_le_mul_of_nonneg_left hsum (by positivity))
            (by positivity) (by positivity)
      _ = (144 * c₃ / ((N : ℝ) * E ^ 2) * (N : ℝ) ^ (-(1 : ℝ) / 4)) / E ^ 2 := by
          field_simp [hN_pos.ne', hE_pos.ne']; ring
      _ ≤ (N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2 := div_le_div_of_nonneg_right hc3_bd (by positivity)
  have h2 : ‖m ^ 3 * ((N : ℂ)⁻¹ * ∑ i : Fin N,
      ((∑ j : Fin N, wignerEntryVar H P i j - 1 : ℝ) : ℂ))‖ ≤
      (N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2 := by
    rw [norm_mul, norm_pow, norm_mul, hN_norm]
    have hsum : ‖∑ i : Fin N, ((∑ j : Fin N, wignerEntryVar H P i j - 1 : ℝ) : ℂ)‖ ≤
        (N : ℝ) * (c₃ / (N : ℝ)) := by
      calc _ ≤ ∑ i : Fin N, ‖((∑ j : Fin N, wignerEntryVar H P i j - 1 : ℝ) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _ : Fin N, (c₃ / (N : ℝ)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Complex.norm_real, Real.norm_eq_abs]; exact hrow_diff i
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm3 : ‖m‖ ^ 3 ≤ 8 / E ^ 3 :=
      (pow_le_pow_left₀ (norm_nonneg _) hm_le 3).trans_eq (by ring)
    have hc3_bd : 8 * c₃ / ((N : ℝ) * E) ≤ (N : ℝ) ^ (-(11 : ℝ) / 24) := by
      have hc3 : 8 * c₃ ≤ (N : ℝ) ^ ((1 : ℝ) / 24) := by linarith
      calc 8 * c₃ / ((N : ℝ) * E)
          ≤ (N : ℝ) ^ ((1 : ℝ) / 24) / (N : ℝ) :=
            div_le_div₀ (by positivity) hc3 hN_pos (le_mul_of_one_le_right hN_pos.le hE_ge1)
        _ = (N : ℝ) ^ (-(23 : ℝ) / 24) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; congr 1; ring
        _ ≤ (N : ℝ) ^ (-(11 : ℝ) / 24) := Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    calc ‖m‖ ^ 3 * ((N : ℝ)⁻¹ * ‖∑ i : Fin N,
            ((∑ j : Fin N, wignerEntryVar H P i j - 1 : ℝ) : ℂ)‖)
        ≤ (8 / E ^ 3) * ((N : ℝ)⁻¹ * ((N : ℝ) * (c₃ / (N : ℝ)))) :=
          mul_le_mul hm3 (mul_le_mul_of_nonneg_left hsum (by positivity))
            (by positivity) (by positivity)
      _ = (8 * c₃ / ((N : ℝ) * E)) / E ^ 2 := by field_simp [hN_pos.ne', hE_pos.ne']
      _ ≤ (N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2 := div_le_div_of_nonneg_right hc3_bd (by positivity)
  have h3 : ‖m ^ 2 * ((N : ℂ)⁻¹ * ∑ i : Fin N, (H ω i i - diagFluct H P ∅ z i ω))‖ ≤
      4 * (N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2 := by
    rw [norm_mul, norm_pow]
    have hm2 : ‖m‖ ^ 2 ≤ 4 / E ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hm_le 2).trans_eq (by ring)
    calc ‖m‖ ^ 2 * ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (H ω i i - diagFluct H P ∅ z i ω)‖
        ≤ (4 / E ^ 2) * (N : ℝ) ^ (-(11 : ℝ) / 24) :=
          mul_le_mul hm2 havg (norm_nonneg _) (by positivity)
      _ = 4 * (N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2 := by ring
  have h4 : ‖m ^ 2 * ((N : ℂ)⁻¹ * ∑ i : Fin N, rankOneError H P ∅ z i ω)‖ ≤
      (N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2 := by
    rw [norm_mul, norm_pow, norm_mul, hN_norm]
    have hrk (i : Fin N) : ‖rankOneError H P ∅ z i ω‖ ≤
        (1 / 4 : ℝ) * (N : ℝ) ^ (-(11 : ℝ) / 24) := by
      have hbd := norm_rankOneError_le_sq hW hN1 (by rw [hz_im]; exact hη_pos.ne') hE_ge1
        (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) ≤ 3)
        (by positivity : 0 ≤ (N : ℝ) ^ (-(1 : ℝ) / 4)) ω hlo hhi hoff i
      have ht1 : c₂ * 3 / ((N : ℝ) * E) ≤ (1 / 8 : ℝ) * (N : ℝ) ^ (-(11 : ℝ) / 24) := by
        have hc2 : 24 * c₂ ≤ (N : ℝ) ^ ((1 : ℝ) / 24) := by linarith
        calc c₂ * 3 / ((N : ℝ) * E)
            = (1 / 8 : ℝ) * ((24 * c₂) / ((N : ℝ) * E)) := by ring
          _ ≤ (1 / 8 : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 24) / (N : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (div_le_div₀ (by positivity) hc2 hN_pos (le_mul_of_one_le_right hN_pos.le hE_ge1))
                (by norm_num)
          _ = (1 / 8 : ℝ) * (N : ℝ) ^ (-(23 : ℝ) / 24) := by
              have hdiv : (N : ℝ) ^ ((1 : ℝ) / 24) / (N : ℝ) = (N : ℝ) ^ (-(23 : ℝ) / 24) := by
                rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hN_pos]; congr 1; ring
              rw [hdiv]
          _ ≤ (1 / 8 : ℝ) * (N : ℝ) ^ (-(11 : ℝ) / 24) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)) (by norm_num)
      have ht2 : c₂ / (1 / 4 : ℝ) * ((N : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 / E ^ 3 ≤
          (1 / 8 : ℝ) * (N : ℝ) ^ (-(11 : ℝ) / 24) := by
        have hc2 : 32 * c₂ ≤ (N : ℝ) ^ ((1 : ℝ) / 24) := by linarith
        have hpow : ((N : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 = (N : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; push_cast; ring
        have hE3 : (1 : ℝ) ≤ E ^ 3 := one_le_pow₀ hE_ge1
        calc c₂ / (1 / 4 : ℝ) * ((N : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 / E ^ 3
            = (1 / 8 : ℝ) * ((32 * c₂) * (N : ℝ) ^ (-(1 : ℝ) / 2) / E ^ 3) := by
              rw [hpow]; ring
          _ ≤ (1 / 8 : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 24) * (N : ℝ) ^ (-(1 : ℝ) / 2) / 1) :=
              mul_le_mul_of_nonneg_left
                (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc2 (by positivity))
                  zero_lt_one hE3) (by norm_num)
          _ = (1 / 8 : ℝ) * (N : ℝ) ^ (-(11 : ℝ) / 24) := by
              rw [div_one, ← Real.rpow_add hN_pos]; congr 2; ring
      linarith
    have hsum : ‖∑ i : Fin N, rankOneError H P ∅ z i ω‖ ≤
        (N : ℝ) * ((1 / 4 : ℝ) * (N : ℝ) ^ (-(11 : ℝ) / 24)) :=
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hrk i)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have hm2 : ‖m‖ ^ 2 ≤ 4 / E ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hm_le 2).trans_eq (by ring)
    calc ‖m‖ ^ 2 * ((N : ℝ)⁻¹ * ‖∑ i : Fin N, rankOneError H P ∅ z i ω‖)
        ≤ (4 / E ^ 2) * ((N : ℝ)⁻¹ * ((N : ℝ) * ((1 / 4 : ℝ) * (N : ℝ) ^ (-(11 : ℝ) / 24)))) :=
          mul_le_mul hm2 (mul_le_mul_of_nonneg_left hsum (by positivity))
            (by positivity) (by positivity)
      _ = (N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2 := by field_simp [hN_pos.ne', hE_pos.ne']
  have h5 : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (v i) ^ 2 / minorResolvent (H ω) ∅ z i i‖ ≤
      (N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2 := by
    rw [norm_mul, hN_norm]
    have hpt (i : Fin N) : ‖(v i) ^ 2 / minorResolvent (H ω) ∅ z i i‖ ≤
        (N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2 := by
      rw [norm_div, norm_pow]
      have hpow : ((N : ℝ) ^ (-(1 : ℝ) / 4)) ^ 2 = (N : ℝ) ^ (-(1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; push_cast; ring
      have hsm : 5184 * (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ (N : ℝ) ^ (-(11 : ℝ) / 24) := by
        calc 5184 * (N : ℝ) ^ (-(1 : ℝ) / 2)
            = (5184 * (N : ℝ) ^ (-(1 : ℝ) / 24)) * (N : ℝ) ^ (-(11 : ℝ) / 24) := by
              rw [mul_assoc, ← Real.rpow_add hN_pos]; congr 2; ring
          _ ≤ 1 * (N : ℝ) ^ (-(11 : ℝ) / 24) :=
              mul_le_mul_of_nonneg_right
                (by
                  have hnn : 0 ≤ (N : ℝ) ^ (-(1 : ℝ) / 24) := by positivity
                  linarith)
                (by positivity)
          _ = (N : ℝ) ^ (-(11 : ℝ) / 24) := one_mul _
      calc ‖v i‖ ^ 2 / ‖minorResolvent (H ω) ∅ z i i‖
          ≤ (36 * (N : ℝ) ^ (-(1 : ℝ) / 4) / E ^ 2) ^ 2 / ((1 / 4 : ℝ) / E) :=
            div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) (hdiag i) 2)
              (by positivity) (hlo i)
        _ = (5184 * (N : ℝ) ^ (-(1 : ℝ) / 2)) / E ^ 3 := by
            rw [div_pow, mul_pow, hpow]; field_simp [hE_pos.ne']; ring
        _ ≤ (N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2 :=
            div_le_div₀ (by positivity) hsm (by positivity) (by nlinarith)
    have hsum : ‖∑ i : Fin N, (v i) ^ 2 / minorResolvent (H ω) ∅ z i i‖ ≤
        (N : ℝ) * ((N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2) :=
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hpt i)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, (v i) ^ 2 / minorResolvent (H ω) ∅ z i i‖
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ((N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2 := by field_simp [hN_pos.ne']
  -- Combine with `‖1 - m²‖ ≥ 1/2` to bound `‖vavg‖ ≤ 16 * N ^ (-11/24) / E²`
  have h1m2_ge : (1 / 2 : ℝ) ≤ ‖1 - m ^ 2‖ := by
    have hm2 : ‖m ^ 2‖ ≤ 1 / 2 := by
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) hm_le 2).trans
        ((pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hE) 2).trans (by norm_num))
    have htri := norm_sub_le (1 - m ^ 2) (-m ^ 2)
    rw [sub_neg_eq_add, sub_add_cancel, norm_one, norm_neg] at htri
    linarith
  have hvavg_le : ‖vavg‖ ≤ 16 * (N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2 := by
    have hmul_bd : (1 / 2 : ℝ) * ‖vavg‖ ≤ 8 * (N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2 := by
      calc (1 / 2 : ℝ) * ‖vavg‖
          ≤ ‖1 - m ^ 2‖ * ‖vavg‖ := mul_le_mul_of_nonneg_right h1m2_ge (norm_nonneg _)
        _ = ‖(1 - m ^ 2) * vavg‖ := (norm_mul _ _).symm
        _ ≤ 8 * (N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2 := by
            rw [h1m2_vavg]
            refine (norm_add_le _ _).trans ?_
            refine (add_le_add (norm_sub_le _ _) h5).trans ?_
            refine (add_le_add (add_le_add (norm_sub_le _ _) h4) le_rfl).trans ?_
            refine (add_le_add (add_le_add
              (add_le_add (norm_add_le _ _) h3) le_rfl) le_rfl).trans ?_
            exact (add_le_add (add_le_add
              (add_le_add (add_le_add h1 h2) le_rfl) le_rfl) le_rfl).trans_eq (by ring)
    have h8' : 8 * (N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2 =
        8 * ((N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2) := by ring
    have h16' : 16 * (N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2 =
        16 * ((N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2) := by ring
    rw [h8'] at hmul_bd; rw [h16']; linarith
  -- Apply `card_eigenvalues_Icc_le_two_mul_im_resolvent`
  have htr_im : (((N : ℂ)⁻¹ * (H ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace).im) ≤
      5 * η / E ^ 2 + 16 * (N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2 := by
    have heq : (N : ℂ)⁻¹ * (H ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace - m = vavg := by
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [vavg, v]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
      congr 2
      simp only [Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (congr_fun (congr_fun (minorResolvent_empty (hW.isHermitian ω)
        (by rw [hz_im]; exact hη_pos.ne')) i) i).symm
    have hdiff : ((N : ℂ)⁻¹ * (H ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace).im - m.im ≤
        ‖vavg‖ := by
      rw [← Complex.sub_im, heq]
      exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    have hm_im : m.im ≤ 5 * η / E ^ 2 := by
      have h := im_resolventTransform_le_five_mul_div_sq (by rw [hz_re]; exact hE)
        (by rw [hz_im]; exact hη_pos)
      rwa [hz_re, hz_im] at h
    linarith
  have hcard_lt1 :
      (((Finset.univ : Finset (Fin (Fintype.card (Fin N)))).filter
        (fun k ↦ |(hW.isHermitian ω).eigenvalues₀ k - E| ≤ η)).card : ℝ) < 1 := by
    have hcard := @card_eigenvalues_abs_sub_le_two_mul_im_trace N ⟨by omega⟩
      (H ω) (hW.isHermitian ω) E η hη_pos
    have hNη_eq : (N : ℝ) * η = E * (N : ℝ) ^ ((5 : ℝ) / 12) := by
      dsimp only [η]
      rw [← mul_assoc, mul_comm (N : ℝ) E, mul_assoc]
      conv_lhs => rhs; arg 1; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos]; congr 2; ring
    have hbd1 : 2 * (N : ℝ) * η * (5 * η / E ^ 2) = 10 * (N : ℝ) ^ (-(1 : ℝ) / 6) := by
      rw [mul_assoc 2 (N : ℝ) η, hNη_eq]
      dsimp only [η]
      have hp : (N : ℝ) ^ ((5 : ℝ) / 12) * (N : ℝ) ^ (-(7 : ℝ) / 12) =
          (N : ℝ) ^ (-(1 : ℝ) / 6) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      calc 2 * (E * (N : ℝ) ^ ((5 : ℝ) / 12)) * (5 * (E * (N : ℝ) ^ (-(7 : ℝ) / 12)) / E ^ 2)
          = 10 * ((N : ℝ) ^ ((5 : ℝ) / 12) * (N : ℝ) ^ (-(7 : ℝ) / 12)) := by
            field_simp [hE_pos.ne']; ring
        _ = 10 * (N : ℝ) ^ (-(1 : ℝ) / 6) := by rw [hp]
    have hbd2 : 2 * (N : ℝ) * η * (16 * (N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2) ≤
        32 * (N : ℝ) ^ (-(1 : ℝ) / 24) := by
      rw [mul_assoc 2 (N : ℝ) η, hNη_eq]
      have hp : (N : ℝ) ^ ((5 : ℝ) / 12) * (N : ℝ) ^ (-(11 : ℝ) / 24) =
          (N : ℝ) ^ (-(1 : ℝ) / 24) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      calc 2 * (E * (N : ℝ) ^ ((5 : ℝ) / 12)) * (16 * (N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2)
          = (32 * (N : ℝ) ^ (-(1 : ℝ) / 24)) / E := by
            rw [← hp]; field_simp [hE_pos.ne']; ring
        _ ≤ 32 * (N : ℝ) ^ (-(1 : ℝ) / 24) := div_le_self (by positivity) hE_ge1
    have h16_le : (N : ℝ) ^ (-(1 : ℝ) / 6) ≤ (N : ℝ) ^ (-(1 : ℝ) / 24) :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have hmul_tr : 2 * (N : ℝ) * η *
        ((N : ℂ)⁻¹ * (H ω - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹.trace).im ≤
        2 * (N : ℝ) * η * (5 * η / E ^ 2 + 16 * (N : ℝ) ^ (-(11 : ℝ) / 24) / E ^ 2) :=
      mul_le_mul_of_nonneg_left htr_im (by positivity)
    rw [← hz_eq] at hcard
    rw [mul_add, hbd1] at hmul_tr
    have : 0 < (N : ℝ) ^ (-(1 : ℝ) / 24) := Real.rpow_pos_of_pos hN_pos _
    linarith
  intro k hk
  have hk_abs : |(hW.isHermitian ω).eigenvalues₀ k - E| ≤ η :=
    abs_sub_le_iff.mpr ⟨by linarith [hk.2], by linarith [hk.1]⟩
  have hge1 : (1 : ℝ) ≤ (((Finset.univ : Finset (Fin (Fintype.card (Fin N)))).filter
      (fun j ↦ |(hW.isHermitian ω).eigenvalues₀ j - E| ≤ η)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_abs⟩⟩
  linarith

end FarExteriorDeterministic

end ProbabilityTheory
