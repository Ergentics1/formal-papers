module

public import PaperLib.Probability.RandomMatrix.LocalLawInduction
public import PaperLib.Probability.RandomMatrixUniversality.BGG.OperatorNormTail

/-!
# Spectral Exterior Exclusion: Deterministic Bounds and Coarse Operator-Norm Tail

This module establishes deterministic spectral exclusion ingredients and the coarse bounded-entry
operator-norm tail for independent real symmetric generalized Wigner ensembles on `Measure.pi ν`:

1. **Deterministic spectral bounds, delocalization, and net packing**: lower bound on the
   normalized resolvent trace imaginary part (`im_avg_resolvent_ge_of_eigenvalue`), max-entry
   spectral radius bound (`abs_eigenvalue_le_mul_max_entry`), resolvent eigenvector delocalization
   (`abs_apply_le_of_real_unit_eigenvector`), an explicit `1 / 4`-net of cardinality `≤ 9 ^ N`
   (`exists_quarter_net_subset_closedBall`), and the delocalized `1 / 4`-net spectral radius bound
   (`abs_eigenvalue_le_two_mul_deloc_net`).
2. **Coarse bounded-entry operator-norm tail**: Bernstein concentration for delocalized quadratic
   forms (`measureReal_abs_realSymQuad_ge_le_of_bounded`) and the weak local semicircle law event
   at `η_min = N ^ (-2/3)` (`weak_event_at_neg_two_thirds`) yield `∀ k, |λ_k| ≤ 2 (1 + 8 c₂)` with
   high probability (`coarse_operator_norm_tail_of_bounded`).
-/

open scoped Matrix BigOperators NNReal
open Matrix MeasureTheory ProbabilityTheory Set Complex TauCeti.Probability

namespace ProbabilityTheory

@[expose] public section

/-! ### 1. Deterministic spectral lower bounds, delocalization, and net packing -/

section DeterministicExclusion

/-- Imaginary part of the normalized resolvent trace at `λ_k + i η` is at least `1 / (N η)`. -/
theorem im_avg_resolvent_ge_of_eigenvalue {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (k : Fin (Fintype.card (Fin N))) {η : ℝ} (hη : 0 < η) :
    let z : ℂ := (hA.eigenvalues₀ k : ℂ) + (η : ℂ) * I
    1 / ((N : ℝ) * η) ≤ ((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i).im := by
  intro z
  have hz_im : z.im = η := by simp [z]
  have hz_re : z.re = hA.eigenvalues₀ k := by simp [z]
  have hz_not : z ∉ spectrum ℂ A := hA.notMem_spectrum_of_im_ne_zero (by simpa [hz_im] using hη.ne')
  have htr : ∑ i : Fin N, (A - z • 1)⁻¹ i i = ∑ j : Fin N, ((hA.eigenvalues j : ℂ) - z)⁻¹ := by
    change (A - z • 1)⁻¹.trace = _
    exact hA.trace_inv_sub_smul_one hz_not
  have hcast : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  rw [htr, hcast, Complex.im_ofReal_mul, Complex.im_sum]
  let j0 : Fin N := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))) k
  have hj0 : hA.eigenvalues j0 = hA.eigenvalues₀ k := by
    simp [Matrix.IsHermitian.eigenvalues, j0]
  have hterm_im (j : Fin N) :
      (((hA.eigenvalues j : ℂ) - z)⁻¹).im =
        η / ((hA.eigenvalues j - hA.eigenvalues₀ k) ^ 2 + η ^ 2) := by
    rw [Complex.inv_im, Complex.normSq_apply]
    simp [hz_re, hz_im, sq]
  have hterm_nn (j : Fin N) : 0 ≤ (((hA.eigenvalues j : ℂ) - z)⁻¹).im := by
    rw [hterm_im j]; positivity
  have hsingle : (((hA.eigenvalues j0 : ℂ) - z)⁻¹).im = η⁻¹ := by
    rw [hterm_im j0, hj0, sub_self, zero_pow two_ne_zero, zero_add]
    field_simp [hη.ne']
  have hsum_ge : η⁻¹ ≤ ∑ j : Fin N, (((hA.eigenvalues j : ℂ) - z)⁻¹).im := by
    rw [← hsingle]
    exact Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ j0)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  calc 1 / ((N : ℝ) * η) = (N : ℝ)⁻¹ * η⁻¹ := by field_simp [hN_pos.ne', hη.ne']
    _ ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, (((hA.eigenvalues j : ℂ) - z)⁻¹).im :=
        mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hN_pos.le)

/-- Deterministic Gershgorin / max-entry spectral radius bound: if every entry satisfies
`‖A i j‖ ≤ M`, then every eigenvalue satisfies `|λ_k| ≤ N * M`. -/
theorem abs_eigenvalue_le_mul_max_entry {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {M : ℝ} (hM : 0 ≤ M) (hA_le : ∀ i j : Fin N, ‖A i j‖ ≤ M)
    (k : Fin (Fintype.card (Fin N))) :
    |hA.eigenvalues₀ k| ≤ (N : ℝ) * M := by
  let j0 : Fin N := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))) k
  have hj0 : hA.eigenvalues j0 = hA.eigenvalues₀ k := by
    simp [Matrix.IsHermitian.eigenvalues, j0]
  rw [← hj0]
  have hN : 0 < N := Fin.pos j0
  let v : EuclideanSpace ℂ (Fin N) := hA.eigenvectorBasis j0
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin N ↦ ‖v i‖)
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hv_sq : ∑ i : Fin N, ‖v i‖ ^ 2 = 1 := by
    have h1 := hA.eigenvectorBasis.orthonormal.1 j0
    rw [← EuclideanSpace.norm_sq_eq, h1, one_pow]
  have hi0_pos : 0 < ‖v i0‖ := by
    by_contra hle
    push Not at hle
    have hzero (i : Fin N) : ‖v i‖ = 0 :=
      le_antisymm ((hi0_max i (Finset.mem_univ i)).trans hle) (norm_nonneg _)
    have hsum0 : ∑ i : Fin N, ‖v i‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hzero i, zero_pow two_ne_zero]
    linarith
  have heig_i0 : (A *ᵥ ⇑v) i0 = (hA.eigenvalues j0 : ℂ) * v i0 := by
    simpa [v, Pi.smul_apply, Complex.real_smul] using
      congr_fun (hA.mulVec_eigenvectorBasis j0) i0
  have hmul_le : |hA.eigenvalues j0| * ‖v i0‖ ≤ ((N : ℝ) * M) * ‖v i0‖ := by
    calc |hA.eigenvalues j0| * ‖v i0‖
        = ‖(hA.eigenvalues j0 : ℂ) * v i0‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖∑ j : Fin N, A i0 j * v j‖ := by rw [← heig_i0]; rfl
      _ ≤ ∑ j : Fin N, ‖A i0 j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin N, (M * ‖v i0‖) := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul]
          exact mul_le_mul (hA_le i0 j) (hi0_max j (Finset.mem_univ j)) (norm_nonneg _) hM
      _ = ((N : ℝ) * M) * ‖v i0‖ := by simp [mul_assoc]
  exact le_of_mul_le_mul_right hmul_le hi0_pos

/-- Every eigenvalue of a real symmetric matrix admits a real unit eigenvector. -/
theorem exists_real_unit_eigenvector_of_isReal {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hR : ∀ a b, (A a b).im = 0) (j : Fin N) :
    ∃ v : EuclideanSpace ℝ (Fin N), ‖v‖ = 1 ∧
      ∀ i : Fin N, (A *ᵥ fun a ↦ (v a : ℂ)) i = (hA.eigenvalues j : ℂ) * (v i : ℂ) := by
  let v0 : EuclideanSpace ℂ (Fin N) := hA.eigenvectorBasis j
  let u0 : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ (v0 i).re)
  let w0 : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i ↦ (v0 i).im)
  have huw_norm : ‖u0‖ ^ 2 + ‖w0‖ ^ 2 = 1 := by
    have hv0_norm : ‖v0‖ ^ 2 = 1 := by rw [hA.eigenvectorBasis.orthonormal.1 j, one_pow]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    rw [EuclideanSpace.norm_sq_eq] at hv0_norm
    rw [← hv0_norm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hns : (v0 i).re ^ 2 + (v0 i).im ^ 2 = ‖v0 i‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    simpa [u0, w0, Real.norm_eq_abs, sq_abs] using hns
  have heig (i : Fin N) : (A *ᵥ ⇑v0) i = (hA.eigenvalues j : ℂ) * v0 i := by
    simpa [v0, Pi.smul_apply, Complex.real_smul] using
      congr_fun (hA.mulVec_eigenvectorBasis j) i
  have hmul_re (i : Fin N) :
      (A *ᵥ fun a ↦ (u0 a : ℂ)) i = (hA.eigenvalues j : ℂ) * (u0 i : ℂ) := by
    have hre := congr_arg Complex.re (heig i)
    simp only [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hR, u0] at hre ⊢
    apply Complex.ext
    · simpa [Complex.re_sum, Complex.mul_re, hR] using hre
    · simp [Complex.im_sum, Complex.mul_im, hR]
  have hmul_im (i : Fin N) :
      (A *ᵥ fun a ↦ (w0 a : ℂ)) i = (hA.eigenvalues j : ℂ) * (w0 i : ℂ) := by
    have him := congr_arg Complex.im (heig i)
    simp only [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hR, w0] at him ⊢
    apply Complex.ext
    · simpa [Complex.re_sum, Complex.mul_re, hR] using him
    · simp [Complex.im_sum, Complex.mul_im, hR]
  have hscale (y : EuclideanSpace ℝ (Fin N)) (hy_pos : 0 < ‖y‖)
      (hymul : ∀ i : Fin N, (A *ᵥ fun a ↦ (y a : ℂ)) i = (hA.eigenvalues j : ℂ) * (y i : ℂ)) :
      ∃ v : EuclideanSpace ℝ (Fin N), ‖v‖ = 1 ∧
        ∀ i : Fin N, (A *ᵥ fun a ↦ (v a : ℂ)) i = (hA.eigenvalues j : ℂ) * (v i : ℂ) := by
    refine ⟨‖y‖⁻¹ • y, ?_, fun i ↦ ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hy_pos.le),
        inv_mul_cancel₀ hy_pos.ne']
    · have hvec : (fun a : Fin N ↦ (((‖y‖⁻¹ • y) a : ℝ) : ℂ)) =
          ((‖y‖⁻¹ : ℝ) : ℂ) • (fun a : Fin N ↦ (y a : ℂ)) := by
        ext a; simp [Pi.smul_apply, Complex.ofReal_mul]
      rw [hvec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hymul i]
      simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
      ring
  by_cases hu : 0 < ‖u0‖
  · exact hscale u0 hu hmul_re
  · have hu0 : ‖u0‖ = 0 := le_antisymm (not_lt.mp hu) (norm_nonneg u0)
    have hw_pos : 0 < ‖w0‖ := by
      have hw1 : ‖w0‖ ^ 2 = 1 := by nlinarith
      nlinarith [norm_nonneg w0]
    exact hscale w0 hw_pos hmul_im

/-- **Resolvent eigenvector delocalization**: if `v` is a real unit eigenvector of `A` with
eigenvalue `λ`, then for `z = λ + i η` (`η > 0`), `|v i| ≤ √(η * Im G_{ii}(z))`. -/
theorem abs_apply_le_of_real_unit_eigenvector {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {v : EuclideanSpace ℝ (Fin N)} (hv_norm : ‖v‖ = 1)
    {lam η : ℝ} (hη : 0 < η)
    (heig : ∀ i : Fin N, (A *ᵥ fun a ↦ (v a : ℂ)) i = (lam : ℂ) * (v i : ℂ)) (i : Fin N) :
    let z : ℂ := (lam : ℂ) + (η : ℂ) * I
    |v i| ≤ Real.sqrt (η * ((A - z • 1)⁻¹ i i).im) := by
  intro z
  have hz_im : z.im = η := by simp [z]
  have hunit : IsUnit (A - z • 1) :=
    hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa [hz_im] using hη.ne')
  let vc : Fin N → ℂ := fun a ↦ (v a : ℂ)
  have hsub_mul : (A - z • 1) *ᵥ vc = (-((η : ℂ) * I)) • vc := by
    ext a
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      heig a, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    simp only [vc, z]; ring
  have hinv_mul : vc = (-((η : ℂ) * I)) • ((A - z • 1)⁻¹ *ᵥ vc) := by
    have h1 := congr_arg ((A - z • 1)⁻¹ *ᵥ ·) hsub_mul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
      Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    exact h1
  have hvi_norm : |v i| = η * ‖∑ j : Fin N, (A - z • 1)⁻¹ i j * vc j‖ := by
    have h1 := congr_arg norm (congr_fun hinv_mul i)
    simp only [vc, Complex.norm_real, Real.norm_eq_abs, Pi.smul_apply, norm_smul, norm_neg,
      norm_mul, Complex.norm_I, mul_one, abs_of_pos hη] at h1
    exact h1
  have hcs : ‖∑ j : Fin N, (A - z • 1)⁻¹ i j * vc j‖ ^ 2 ≤
      (∑ j : Fin N, ‖(A - z • 1)⁻¹ i j‖ ^ 2) * (∑ j : Fin N, ‖vc j‖ ^ 2) := by
    calc ‖∑ j : Fin N, (A - z • 1)⁻¹ i j * vc j‖ ^ 2
        ≤ (∑ j : Fin N, ‖(A - z • 1)⁻¹ i j * vc j‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ j : Fin N, ‖(A - z • 1)⁻¹ i j‖ * ‖vc j‖) ^ 2 := by simp_rw [norm_mul]
      _ ≤ (∑ j : Fin N, ‖(A - z • 1)⁻¹ i j‖ ^ 2) * (∑ j : Fin N, ‖vc j‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hvc_sq : ∑ j : Fin N, ‖vc j‖ ^ 2 = 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [vc, Complex.norm_real, Real.norm_eq_abs] using h1
  have hrow_sq : ∑ j : Fin N, ‖(A - z • 1)⁻¹ i j‖ ^ 2 = ((A - z • 1)⁻¹ i i).im / η := by
    have h1 := hA.sum_norm_inv_sub_smul_one_apply_sq (z := z) (by simpa [hz_im] using hη.ne') i
    simpa [hz_im] using h1
  have him_nn : 0 ≤ ((A - z • 1)⁻¹ i i).im :=
    (hA.im_inv_sub_smul_one_apply_self_pos (by simpa [hz_im] using hη) i).le
  rw [hvi_norm]
  rw [← Real.sqrt_sq (mul_nonneg hη.le (norm_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_pow]
  calc η ^ 2 * ‖∑ j : Fin N, (A - z • 1)⁻¹ i j * vc j‖ ^ 2
      ≤ η ^ 2 * (((A - z • 1)⁻¹ i i).im / η * 1) := by
        rw [← hrow_sq, ← hvc_sq]
        exact mul_le_mul_of_nonneg_left hcs (sq_nonneg η)
    _ = η * ((A - z • 1)⁻¹ i i).im := by field_simp [hη.ne']

/-- Explicit `1 / 4`-net of cardinality `≤ 9 ^ N` inside any subset `T` of the closed unit ball
of `EuclideanSpace ℝ (Fin N)`. -/
theorem exists_quarter_net_subset_closedBall {N : ℕ} (hN : 1 ≤ N)
    (T : Set (EuclideanSpace ℝ (Fin N))) (hT : ∀ v ∈ T, ‖v‖ ≤ 1) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin N)),
      S.card ≤ 9 ^ N ∧
      (∀ s ∈ S, s ∈ T) ∧
      ∀ v ∈ T, ∃ s ∈ S, ‖v - s‖ ≤ 1 / 4 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
    refine ⟨0, WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ)), ?_⟩
    intro h
    have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin N) ↦ w ⟨0, hN⟩) h
    simp at h0
  let IsSep (S : Finset (EuclideanSpace ℝ (Fin N))) : Prop :=
    (∀ s ∈ S, s ∈ T) ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (1 / 4 : ℝ) < ‖a - b‖
  have hcard_le (S : Finset (EuclideanSpace ℝ (Fin N))) (hS : IsSep S) : S.card ≤ 9 ^ N := by
    have hsub : (⋃ s ∈ S, Metric.ball s (1 / 8 : ℝ)) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (9 / 8 : ℝ) := by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨s, hs, hxs⟩
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hxs
      have h1 : ‖x‖ ≤ ‖x - s‖ + ‖s‖ := by
        simpa [sub_add_cancel] using norm_add_le (x - s) s
      linarith [hT s (hS.1 s hs)]
    have hdisj : Set.PairwiseDisjoint (S : Set (EuclideanSpace ℝ (Fin N)))
        (fun s ↦ Metric.ball s (1 / 8 : ℝ)) := by
      intro a ha b hb hab
      rw [Function.onFun, Set.disjoint_left]
      intro x hxa hxb
      rw [Metric.mem_ball, dist_eq_norm] at hxa hxb
      have htri : ‖a - b‖ ≤ ‖a - x‖ + ‖x - b‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (a - x) (x - b)
      rw [norm_sub_rev] at hxa
      have hsep := hS.2 a ha b hb hab
      linarith
    have hvol_union : (∑ s ∈ S, volume (Metric.ball s (1 / 8 : ℝ))) ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (9 / 8 : ℝ)) := by
      rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
      exact MeasureTheory.measure_mono hsub
    have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = N := by
      simp [finrank_euclideanSpace]
    have hball_eq (s : EuclideanSpace ℝ (Fin N)) :
        volume (Metric.ball s (1 / 8 : ℝ)) =
          ENNReal.ofReal ((1 / 8 : ℝ) ^ N) *
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
      rw [Measure.addHaar_ball volume s (by norm_num), hrank]
    have hbig_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (9 / 8 : ℝ)) =
        ENNReal.ofReal ((9 / 8 : ℝ) ^ N) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) := by
      rw [Measure.addHaar_ball volume 0 (by norm_num), hrank]
    have hpos : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) ≠ 0 :=
      (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
    have htop : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) ≠ ⊤ :=
      (MeasureTheory.measure_ball_lt_top (μ := volume)).ne
    simp_rw [hball_eq, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hvol_union
    rw [hbig_eq] at hvol_union
    have hcancel := (ENNReal.mul_le_mul_iff_left hpos htop).mp hvol_union
    have hreal : (S.card : ℝ) * (1 / 8 : ℝ) ^ N ≤ (9 / 8 : ℝ) ^ N := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcancel
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
    have hpow : (S.card : ℝ) ≤ (9 : ℝ) ^ N := by
      have hpos8 : (0 : ℝ) < (1 / 8 : ℝ) ^ N := by positivity
      have h9 : (9 / 8 : ℝ) ^ N = (9 : ℝ) ^ N * (1 / 8 : ℝ) ^ N := by
        rw [← mul_pow]; congr 1; ring
      rw [h9] at hreal
      exact le_of_mul_le_mul_right hreal hpos8
    exact_mod_cast hpow
  classical
  let P (k : ℕ) : Prop := ∃ S : Finset (EuclideanSpace ℝ (Fin N)), S.card = k ∧ IsSep S
  have hP0 : P 0 := ⟨∅, rfl, ⟨by simp, by simp⟩⟩
  let k_max : ℕ := Nat.findGreatest P (9 ^ N)
  have hPmax : P k_max := Nat.findGreatest_spec (Nat.zero_le (9 ^ N)) hP0
  obtain ⟨S, hScard, hSsep⟩ := hPmax
  refine ⟨S, hScard ▸ Nat.findGreatest_le (9 ^ N), hSsep.1, fun v hv ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hv_not : v ∉ S := fun hvS ↦ by
    have := hnot v hvS
    simp at this
    linarith
  let S' : Finset (EuclideanSpace ℝ (Fin N)) := insert v S
  have hS'_sep : IsSep S' := by
    refine ⟨fun s hs ↦ ?_, fun a ha b hb hab ↦ ?_⟩
    · rcases Finset.mem_insert.mp hs with rfl | hsS
      · exact hv
      · exact hSsep.1 s hsS
    · rcases Finset.mem_insert.mp ha with rfl | haS <;>
        rcases Finset.mem_insert.mp hb with rfl | hbS
      · exact absurd rfl hab
      · exact hnot b hbS
      · rw [norm_sub_rev]; exact hnot a haS
      · exact hSsep.2 a haS b hbS hab
  have hS'_card : S'.card = k_max + 1 := by
    rw [Finset.card_insert_of_notMem hv_not, hScard]
  have hle9 : k_max + 1 ≤ 9 ^ N := hS'_card ▸ hcard_le S' hS'_sep
  have hgt : k_max + 1 ≤ k_max := Nat.le_findGreatest hle9 ⟨S', hS'_card, hS'_sep⟩
  omega

/-- **Delocalized `1 / 4`-net spectral radius bound**: if the maximal-modulus eigenvalue `λ_max`
satisfies `Im G_{ii}(λ_max + i η) ≤ 2` for all `i`, and `S` is a `1 / 4`-net of
`{v | ‖v‖ ≤ 1 ∧ ∀ i, |v i| ≤ √(2 η)}` on which `|realSymQuad A s| ≤ t`, then `∀ k, |λ_k| ≤ 2 t`. -/
theorem abs_eigenvalue_le_two_mul_deloc_net {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (hR : ∀ a b, (A a b).im = 0)
    {η t : ℝ} (hη : 0 < η)
    {S : Finset (EuclideanSpace ℝ (Fin N))}
    (hS_ball : ∀ s ∈ S, ‖s‖ ≤ 1)
    (hS_net : ∀ v : EuclideanSpace ℝ (Fin N), ‖v‖ ≤ 1 →
      (∀ i : Fin N, |v i| ≤ Real.sqrt (2 * η)) → ∃ s ∈ S, ‖v - s‖ ≤ 1 / 4)
    (hS_bound : ∀ s ∈ S, |realSymQuad A s| ≤ t)
    (hG_im : ∀ j : Fin N, ∀ i : Fin N,
      ((A - ((hA.eigenvalues j : ℂ) + (η : ℂ) * I) • 1)⁻¹ i i).im ≤ 2) :
    ∀ k : Fin (Fintype.card (Fin N)), |hA.eigenvalues₀ k| ≤ 2 * t := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let M : ℝ := Finset.univ.sup' hne fun j : Fin N ↦ |hA.eigenvalues j|
  obtain ⟨j0, _, hj0_eq⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin N ↦ |hA.eigenvalues j|)
  have hM_ge (j : Fin N) : |hA.eigenvalues j| ≤ M :=
    Finset.le_sup' (fun j : Fin N ↦ |hA.eigenvalues j|) (Finset.mem_univ j)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM_ge ⟨0, hN⟩)
  obtain ⟨v, hv_norm, hv_eig⟩ := exists_real_unit_eigenvector_of_isReal hA hR j0
  have hv_deloc (i : Fin N) : |v i| ≤ Real.sqrt (2 * η) := by
    have h1 := abs_apply_le_of_real_unit_eigenvector hA hv_norm hη hv_eig i
    refine h1.trans (Real.sqrt_le_sqrt ?_)
    have := hG_im j0 i
    nlinarith
  obtain ⟨s, hsS, hvs⟩ := hS_net v hv_norm.le hv_deloc
  have hAv_norm (y : EuclideanSpace ℝ (Fin N)) :
      Real.sqrt (∑ i : Fin N, ‖(A *ᵥ fun a ↦ (y a : ℂ)) i‖ ^ 2) ≤ M * ‖y‖ := by
    let vc : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 (fun a : Fin N ↦ (y a : ℂ))
    let b := hA.eigenvectorBasis
    have hvc_norm : ‖vc‖ ^ 2 = ‖y‖ ^ 2 := by
      simp [vc, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, Complex.norm_real]
    have hAv_eq : WithLp.toLp 2 (A *ᵥ fun a ↦ (y a : ℂ)) =
        ∑ j : Fin N, ((hA.eigenvalues j : ℂ) * b.repr vc j) • b j := by
      have hsum : vc = ∑ j : Fin N, b.repr vc j • b j := (b.sum_repr vc).symm
      have hmul_b (j : Fin N) : A *ᵥ ⇑(b j) = ((hA.eigenvalues j : ℂ)) • ⇑(b j) := by
        ext a
        simpa [b, Pi.smul_apply, Complex.real_smul] using
          congr_fun (hA.mulVec_eigenvectorBasis j) a
      ext i
      have hmul : (A *ᵥ ⇑vc) i =
          (∑ j : Fin N, ((hA.eigenvalues j : ℂ) * b.repr vc j) • ⇑(b j)) i := by
        have hlin : A *ᵥ ⇑vc = ∑ j : Fin N, b.repr vc j • (A *ᵥ ⇑(b j)) := by
          conv_lhs => rw [hsum]
          have hcoe : ⇑(∑ j : Fin N, b.repr vc j • b j) =
              ∑ j : Fin N, b.repr vc j • ⇑(b j) := by ext a; simp
          rw [hcoe, Matrix.mulVec_sum]
          exact Finset.sum_congr rfl fun j _ ↦ Matrix.mulVec_smul A (b.repr vc j) ⇑(b j)
        rw [hlin]; simp_rw [hmul_b, smul_smul, mul_comm]
      simpa [vc] using hmul
    have hsq : ∑ i : Fin N, ‖(A *ᵥ fun a ↦ (y a : ℂ)) i‖ ^ 2 ≤ (M * ‖y‖) ^ 2 := by
      have h1 : ∑ i : Fin N, ‖(A *ᵥ fun a ↦ (y a : ℂ)) i‖ ^ 2 =
          ‖∑ j : Fin N, ((hA.eigenvalues j : ℂ) * b.repr vc j) • b j‖ ^ 2 := by
        rw [← hAv_eq, EuclideanSpace.norm_sq_eq]
      rw [h1, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
      have hcoeff (j : Fin N) :
          b.repr (∑ r : Fin N, ((hA.eigenvalues r : ℂ) * b.repr vc r) • b r) j =
            (hA.eigenvalues j : ℂ) * b.repr vc j := by
        simp [map_sum, map_smul, b.repr_self, Pi.single_apply]
      simp_rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hrepr_sq : ∑ j : Fin N, ‖b.repr vc j‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map vc, hvc_norm]
      calc ∑ j : Fin N, |hA.eigenvalues j| ^ 2 * ‖b.repr vc j‖ ^ 2
          ≤ ∑ j : Fin N, M ^ 2 * ‖b.repr vc j‖ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) (hM_ge j) 2) (sq_nonneg _)
        _ = M ^ 2 * ∑ j : Fin N, ‖b.repr vc j‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = M ^ 2 * ‖y‖ ^ 2 := by rw [hrepr_sq]
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hM_nn (norm_nonneg y), hsq⟩
  have hbilin (x y : EuclideanSpace ℝ (Fin N)) :
      |∑ i : Fin N, ∑ j : Fin N, x i * (A i j).re * y j| ≤ M * ‖x‖ * ‖y‖ := by
    have hrew : ∑ i : Fin N, ∑ j : Fin N, x i * (A i j).re * y j =
        ∑ i : Fin N, x i * ((A *ᵥ fun j ↦ (y j : ℂ)) i).re := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin N ↦ |x i|) (fun i : Fin N ↦ ‖(A *ᵥ fun j ↦ (y j : ℂ)) i‖)
    have habs : |∑ i : Fin N, x i * ((A *ᵥ fun j ↦ (y j : ℂ)) i).re| ≤
        ∑ i : Fin N, |x i| * ‖(A *ᵥ fun j ↦ (y j : ℂ)) i‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
    have hxsq : ∑ i : Fin N, |x i| ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    have hsq_le : (∑ i : Fin N, |x i| * ‖(A *ᵥ fun j ↦ (y j : ℂ)) i‖) ^ 2 ≤
        (M * ‖x‖ * ‖y‖) ^ 2 := by
      have hAy := hAv_norm y
      have hAy_sq : ∑ i : Fin N, ‖(A *ᵥ fun j ↦ (y j : ℂ)) i‖ ^ 2 ≤ (M * ‖y‖) ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hAy 2
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at this
      calc (∑ i : Fin N, |x i| * ‖(A *ᵥ fun j ↦ (y j : ℂ)) i‖) ^ 2
          ≤ (∑ i : Fin N, |x i| ^ 2) * (∑ i : Fin N, ‖(A *ᵥ fun j ↦ (y j : ℂ)) i‖ ^ 2) := hcs
        _ ≤ ‖x‖ ^ 2 * (M * ‖y‖) ^ 2 := by
            rw [hxsq]; exact mul_le_mul_of_nonneg_left hAy_sq (sq_nonneg _)
        _ = (M * ‖x‖ * ‖y‖) ^ 2 := by ring
    have hle_prod : ∑ i : Fin N, |x i| * ‖(A *ᵥ fun j ↦ (y j : ℂ)) i‖ ≤ M * ‖x‖ * ‖y‖ :=
      le_of_sq_le_sq hsq_le (by positivity)
    exact habs.trans hle_prod
  have hdiff : |realSymQuad A v - realSymQuad A s| ≤ M / 2 := by
    have hsym (i j : Fin N) : (A i j).re = (A j i).re := by
      have h1 := congr_arg Complex.re (congr_fun (congr_fun hA.eq j) i)
      simpa [Matrix.conjTranspose_apply] using h1
    have hident : realSymQuad A v - realSymQuad A s =
        (∑ i : Fin N, ∑ j : Fin N, (v - s) i * (A i j).re * v j) +
        (∑ i : Fin N, ∑ j : Fin N, s i * (A i j).re * (v - s) j) := by
      simp only [realSymQuad_def, PiLp.sub_apply]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hident]
    have h1 := hbilin (v - s) v
    have h2 := hbilin s (v - s)
    have hs1 : ‖s‖ ≤ 1 := hS_ball s hsS
    have h1' : M * ‖v - s‖ * ‖v‖ ≤ M / 4 := by rw [hv_norm, mul_one]; nlinarith
    have h2' : M * ‖s‖ * ‖v - s‖ ≤ M / 4 := by
      calc M * ‖s‖ * ‖v - s‖ ≤ M * 1 * (1 / 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs1 hM_nn) hvs (norm_nonneg _) (by positivity)
        _ = M / 4 := by ring
    exact (abs_add_le _ _).trans (by linarith)
  have hquad_v : realSymQuad A v = hA.eigenvalues j0 := by
    have h1 : ∑ i : Fin N, (v i : ℂ) * (A *ᵥ fun a ↦ (v a : ℂ)) i = (hA.eigenvalues j0 : ℂ) := by
      simp_rw [hv_eig]
      have hsq : ∑ i : Fin N, (v i : ℂ) * ((hA.eigenvalues j0 : ℂ) * (v i : ℂ)) =
          (hA.eigenvalues j0 : ℂ) * ((∑ i : Fin N, v i ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [sq]; ring
      have hvsq : ∑ i : Fin N, v i ^ 2 = 1 := by
        have h := congr_arg (· ^ 2) hv_norm
        rw [EuclideanSpace.norm_sq_eq] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      rw [hsq, hvsq, Complex.ofReal_one, mul_one]
    have hre := congr_arg Complex.re h1
    simp only [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_zero, Finset.mul_sum] at hre
    rw [realSymQuad_def, ← hre]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hM_le : M ≤ t + M / 2 := by
    have htri := abs_sub_abs_le_abs_sub (realSymQuad A v) (realSymQuad A s)
    rw [hquad_v] at htri hdiff
    have hM_def : M = |hA.eigenvalues j0| := hj0_eq
    linarith [hS_bound s hsS, hdiff, htri, hM_def]
  intro k
  let j : Fin N := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))) k
  have hkj : hA.eigenvalues₀ k = hA.eigenvalues j := by
    simp [Matrix.IsHermitian.eigenvalues, j]
  rw [hkj]
  linarith [hM_ge j]

end DeterministicExclusion

/-! ### 2. Coarse operator-norm tail for bounded-entry ensembles -/

section BoundedOperatorNorm

/-- Elementary quadratic exponential upper bound `exp y ≤ 1 + y + y ^ 2` for `|y| ≤ 1`. -/
theorem exp_le_one_add_add_sq_of_abs_le_one {y : ℝ} (hy : |y| ≤ 1) :
    Real.exp y ≤ 1 + y + y ^ 2 := by
  have hb := Real.exp_bound hy (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.succ_eq_add_one, Nat.reduceAdd,
    Nat.factorial_two, Nat.cast_ofNat] at hb
  have h1 := (le_abs_self _).trans hb
  rw [sq_abs] at h1
  nlinarith [sq_nonneg y]

private lemma realSymQuad_symMatrixOfUpper_eq_sum {N : ℕ} (hN : 1 ≤ N)
    (s : EuclideanSpace ℝ (Fin N)) (x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :
    realSymQuad (symMatrixOfUpper x) s =
      ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
        (if e.1.1 = e.1.2 then s e.1.1 ^ 2 else 2 * s e.1.1 * s e.1.2) * x e := by
  rw [realSymQuad_def]
  have hsym_re (i j : Fin N) : (symMatrixOfUpper x i j).re = x (upperIdx i j) := by
    simp [symMatrixOfUpper_apply_eq_upperIdx]
  simp_rw [hsym_re]
  have hsplit : ∑ i : Fin N, ∑ j : Fin N, s i * x (upperIdx i j) * s j =
      (∑ i : Fin N, s i ^ 2 * x (upperIdx i i)) +
      (∑ i : Fin N, ∑ j : Fin N, if i < j then s i * x (upperIdx i j) * s j else 0) +
      (∑ i : Fin N, ∑ j : Fin N, if j < i then s i * x (upperIdx i j) * s j else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag_i : s i ^ 2 * x (upperIdx i i) =
        ∑ j : Fin N, if i = j then s i * x (upperIdx i j) * s j else 0 := by
      simp [sq]; ring
    rw [hdiag_i, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, ne_of_lt hij, not_lt.mpr hij.le]
    · simp
    · simp [hji, ne_of_gt hji, not_lt.mpr hji.le]
  have hgt_eq : (∑ i : Fin N, ∑ j : Fin N, if j < i then s i * x (upperIdx i j) * s j else 0) =
      (∑ i : Fin N, ∑ j : Fin N, if i < j then s i * x (upperIdx i j) * s j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · rw [upperIdx_comm j i]; ring
    · rfl
  rw [hsplit, hgt_eq]
  have hcomb : (∑ i : Fin N, s i ^ 2 * x (upperIdx i i)) +
      (∑ i : Fin N, ∑ j : Fin N, if i < j then s i * x (upperIdx i j) * s j else 0) +
      (∑ i : Fin N, ∑ j : Fin N, if i < j then s i * x (upperIdx i j) * s j else 0) =
      ∑ p : Fin N × Fin N, if p.1 ≤ p.2 then
        (if p.1 = p.2 then s p.1 ^ 2 else 2 * s p.1 * s p.2) * x (upperIdx p.1 p.2)
      else 0 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag_i : s i ^ 2 * x (upperIdx i i) =
        ∑ j : Fin N, if i = j then s i ^ 2 * x (upperIdx i j) else 0 := by simp
    rw [hdiag_i, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.le, ne_of_lt hij]; ring
    · simp
    · simp [not_le.mpr hji, ne_of_gt hji, not_lt.mpr hji.le]
  rw [hcomb, ← Finset.sum_filter]
  symm
  refine Finset.sum_nbij' (fun e : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ e.1)
    (fun p : Fin N × Fin N ↦
      if hp : p.1 ≤ p.2 then ⟨p, hp⟩ else ⟨(⟨0, hN⟩, ⟨0, hN⟩), le_rfl⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro e _; simp [e.2]
  · intro _ _; exact Finset.mem_univ _
  · intro e _; simp [e.2]
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; simp [hp]
  · intro e _
    have hup : upperIdx e.1.1 e.1.2 = e := by ext <;> simp [upperIdx_def, e.2]
    simp [hup]

private lemma sum_upperCoeff_sq_le_two {N : ℕ} (hN : 1 ≤ N)
    {s : EuclideanSpace ℝ (Fin N)} (hs : ‖s‖ ≤ 1) :
    ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
      (if e.1.1 = e.1.2 then s e.1.1 ^ 2 else 2 * s e.1.1 * s e.1.2) ^ 2 ≤ 2 := by
  have hprod_sq : (∑ i : Fin N, s i ^ 2) ^ 2 = ∑ i : Fin N, ∑ j : Fin N, s i ^ 2 * s j ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  have hlhs : ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
      (if e.1.1 = e.1.2 then s e.1.1 ^ 2 else 2 * s e.1.1 * s e.1.2) ^ 2 =
      ∑ p : Fin N × Fin N, if p.1 ≤ p.2 then
        (if p.1 = p.2 then s p.1 ^ 4 else 4 * s p.1 ^ 2 * s p.2 ^ 2) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun e : {ij : Fin N × Fin N // ij.1 ≤ ij.2} ↦ e.1)
      (fun p : Fin N × Fin N ↦
        if hp : p.1 ≤ p.2 then ⟨p, hp⟩ else ⟨(⟨0, hN⟩, ⟨0, hN⟩), le_rfl⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro e _; simp [e.2]
    · intro _ _; exact Finset.mem_univ _
    · intro e _; simp [e.2]
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; simp [hp]
    · intro e _; split_ifs <;> ring
  have hgt_sq : (∑ i : Fin N, ∑ j : Fin N, if j < i then 2 * s i ^ 2 * s j ^ 2 else 0) =
      (∑ i : Fin N, ∑ j : Fin N, if i < j then 2 * s i ^ 2 * s j ^ 2 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hrhs : 2 * (∑ i : Fin N, s i ^ 2) ^ 2 =
      ∑ p : Fin N × Fin N, if p.1 ≤ p.2 then
        (if p.1 = p.2 then 2 * s p.1 ^ 4 else 4 * s p.1 ^ 2 * s p.2 ^ 2) else 0 := by
    rw [hprod_sq, Finset.mul_sum]; simp_rw [Finset.mul_sum]
    have h3 : (∑ i : Fin N, ∑ j : Fin N, 2 * (s i ^ 2 * s j ^ 2)) =
        (∑ i : Fin N, ∑ j : Fin N, if i = j then 2 * s i ^ 4 else 0) +
        (∑ i : Fin N, ∑ j : Fin N, if i < j then 2 * s i ^ 2 * s j ^ 2 else 0) +
        (∑ i : Fin N, ∑ j : Fin N, if j < i then 2 * s i ^ 2 * s j ^ 2 else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, ne_of_lt hij, not_lt.mpr hij.le]; ring
      · simp; ring
      · simp [hji, ne_of_gt hji, not_lt.mpr hji.le]; ring
    rw [h3, hgt_sq, Fintype.sum_prod_type]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.le, ne_of_lt hij]; ring
    · simp
    · simp [not_le.mpr hji, ne_of_gt hji, not_lt.mpr hji.le]
  have hsub : ∑ e : {ij : Fin N × Fin N // ij.1 ≤ ij.2},
      (if e.1.1 = e.1.2 then s e.1.1 ^ 2 else 2 * s e.1.1 * s e.1.2) ^ 2 ≤
      2 * (∑ i : Fin N, s i ^ 2) ^ 2 := by
    rw [hlhs, hrhs]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    split_ifs
    · nlinarith [sq_nonneg (s p.1 ^ 2)]
    · exact le_rfl
    · exact le_rfl
  have hs_sq : ∑ i : Fin N, s i ^ 2 ≤ 1 := by
    have h1 : ‖s‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg s]
    simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using h1
  have hs_sq_nn : 0 ≤ ∑ i : Fin N, s i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

/-- **Bernstein tail for a delocalized quadratic form**: if each independent coordinate `ν e` has
mean `0`, variance `≤ c₂ / N`, and a.e. bound `|r| ≤ M_R`, and `s` satisfies `‖s‖ ≤ 1`,
`∀ i, |s i| ≤ D_inf`, and `(N / c₂) * D_inf ^ 2 * M_R ≤ 1`, then
`P(|realSymQuad (symMatrixOfUpper x) s| ≥ 1 + 8 c₂) ≤ 2 exp(-4 N)`. -/
theorem measureReal_abs_realSymQuad_ge_le_of_bounded {N : ℕ} (hN : 1 ≤ N)
    (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ) [∀ e, IsProbabilityMeasure (ν e)]
    {c₂ M_R D_inf : ℝ} (hc₂ : 0 < c₂) (hD : 0 ≤ D_inf)
    (hmean : ∀ e, ∫ r, r ∂(ν e) = 0)
    (hvar : ∀ e, ∫ r, r ^ 2 ∂(ν e) ≤ c₂ / (N : ℝ))
    (hbd : ∀ e, ∀ᵐ r ∂(ν e), |r| ≤ M_R)
    {s : EuclideanSpace ℝ (Fin N)} (hs_norm : ‖s‖ ≤ 1) (hs_inf : ∀ i : Fin N, |s i| ≤ D_inf)
    (hstep : ((N : ℝ) / c₂) * D_inf ^ 2 * M_R ≤ 1) :
    (Measure.pi ν).real {x | 1 + 8 * c₂ ≤ |realSymQuad (symMatrixOfUpper x) s|} ≤
      2 * Real.exp (-(4 * (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let c : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ := fun e ↦
    if e.1.1 = e.1.2 then s e.1.1 ^ 2 else 2 * s e.1.1 * s e.1.2
  have hc_le (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) : |c e| ≤ 2 * D_inf ^ 2 := by
    dsimp only [c]; split_ifs
    · rw [abs_pow]
      calc |s e.1.1| ^ 2 ≤ D_inf ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hs_inf _) 2
        _ ≤ 2 * D_inf ^ 2 := by nlinarith [sq_nonneg D_inf]
    · rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
      have h1 := mul_le_mul (hs_inf e.1.1) (hs_inf e.1.2) (abs_nonneg _) hD
      nlinarith
  have hcsq_le : ∑ e, c e ^ 2 ≤ 2 := sum_upperCoeff_sq_le_two hN hs_norm
  set t : ℝ := (N : ℝ) / (2 * c₂)
  have ht_pos : 0 < t := by positivity
  have hmgf_one (σ : ℝ) (hσ : |σ| = 1) (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
      Integrable (fun r : ℝ ↦ Real.exp (t * (σ * c e * r))) (ν e) ∧
      mgf (fun r : ℝ ↦ σ * c e * r) (ν e) t ≤
        Real.exp (t ^ 2 * c e ^ 2 * (c₂ / (N : ℝ))) := by
    have hae_le1 : ∀ᵐ r ∂(ν e), |t * (σ * c e * r)| ≤ 1 := by
      filter_upwards [hbd e] with r hr
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos ht_pos, hσ, one_mul]
      calc t * (|c e| * |r|) ≤ t * ((2 * D_inf ^ 2) * M_R) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (hc_le e) hr (abs_nonneg r) (by positivity)) ht_pos.le
        _ = ((N : ℝ) / c₂) * D_inf ^ 2 * M_R := by dsimp only [t]; field_simp [hc₂.ne']
        _ ≤ 1 := hstep
    have hae_exp : ∀ᵐ r ∂(ν e),
        Real.exp (t * (σ * c e * r)) ≤
          1 + t * (σ * c e * r) + (t * (σ * c e * r)) ^ 2 := by
      filter_upwards [hae_le1] with r hr
      exact exp_le_one_add_add_sq_of_abs_le_one hr
    have hint_exp : Integrable (fun r : ℝ ↦ Real.exp (t * (σ * c e * r))) (ν e) := by
      refine (integrable_const (Real.exp 1)).mono'
        (by fun_prop) ?_
      filter_upwards [hae_le1] with r hr
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans hr)
    have hint_r : Integrable (fun r : ℝ ↦ r) (ν e) :=
      (integrable_const M_R).mono' (by fun_prop) (by filter_upwards [hbd e] with r hr; simpa)
    have hint_r2 : Integrable (fun r : ℝ ↦ r ^ 2) (ν e) :=
      (integrable_const (M_R ^ 2)).mono' (by fun_prop) (by
        filter_upwards [hbd e] with r hr
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg r) hr 2)
    have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
    have hpoly_eq (r : ℝ) :
        1 + t * (σ * c e * r) + (t * (σ * c e * r)) ^ 2 =
          1 + (t * σ * c e) * r + (t ^ 2 * c e ^ 2) * r ^ 2 := by
      have h1 : (t * (σ * c e * r)) ^ 2 = σ ^ 2 * (t ^ 2 * c e ^ 2 * r ^ 2) := by ring
      rw [h1, hσ2, one_mul]; ring
    have hint_rhs : Integrable
        (fun r : ℝ ↦ 1 + t * (σ * c e * r) + (t * (σ * c e * r)) ^ 2) (ν e) := by
      simp_rw [hpoly_eq]
      exact ((integrable_const 1).add (hint_r.const_mul _)).add (hint_r2.const_mul _)
    refine ⟨hint_exp, ?_⟩
    rw [mgf]
    calc ∫ r, Real.exp (t * (σ * c e * r)) ∂(ν e)
        ≤ ∫ r, (1 + t * (σ * c e * r) + (t * (σ * c e * r)) ^ 2) ∂(ν e) :=
          integral_mono_ae hint_exp hint_rhs hae_exp
      _ = 1 + (t * σ * c e) * (∫ r, r ∂(ν e)) + (t ^ 2 * c e ^ 2) * (∫ r, r ^ 2 ∂(ν e)) := by
          simp_rw [hpoly_eq]
          have h12 : Integrable (fun r : ℝ ↦ 1 + t * σ * c e * r) (ν e) :=
            (integrable_const 1).add (hint_r.const_mul _)
          rw [integral_add h12 (hint_r2.const_mul _),
            integral_add (integrable_const 1) (hint_r.const_mul _),
            integral_const, integral_const_mul, integral_const_mul]
          simp
      _ ≤ 1 + t ^ 2 * c e ^ 2 * (c₂ / (N : ℝ)) := by
          rw [hmean e, mul_zero, add_zero]
          linarith [mul_le_mul_of_nonneg_left (hvar e) (by positivity : 0 ≤ t ^ 2 * c e ^ 2)]
      _ ≤ Real.exp (t ^ 2 * c e ^ 2 * (c₂ / (N : ℝ))) := by
          rw [add_comm]; exact Real.add_one_le_exp _
  have htail (σ : ℝ) (hσ : |σ| = 1) :
      (Measure.pi ν).real {x | 1 + 8 * c₂ ≤ σ * ∑ e, c e * x e} ≤
        Real.exp (-(4 * (N : ℝ))) := by
    let X : {ij : Fin N × Fin N // ij.1 ≤ ij.2} →
        ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) → ℝ :=
      fun e x ↦ σ * c e * x e
    have hindep : iIndepFun X (Measure.pi ν) :=
      (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
        (fun e r ↦ σ * c e * r) (fun e ↦ measurable_const.mul measurable_id)
    have hX_meas (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) : Measurable (X e) :=
      measurable_const.mul (measurable_pi_apply e)
    have hX_int (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
        Integrable (fun x ↦ Real.exp (t * X e x)) (Measure.pi ν) := by
      have hmp := measurePreserving_eval ν e
      exact hmp.integrable_comp_of_integrable (hmgf_one σ hσ e).1
    have hsum_eq : (∑ e, X e) = fun x ↦ σ * ∑ e, c e * x e := by
      ext x; simp [X, Finset.mul_sum, mul_assoc]
    have hsum_int : Integrable (fun x ↦ Real.exp (t * (∑ e, X e) x)) (Measure.pi ν) :=
      hindep.integrable_exp_mul_sum hX_meas fun e _ ↦ hX_int e
    have hchern := measure_ge_le_exp_mul_mgf (μ := Measure.pi ν) (X := ∑ e, X e) (t := t)
      (1 + 8 * c₂) ht_pos.le hsum_int
    rw [hindep.mgf_sum hX_meas Finset.univ] at hchern
    have hmgf_eval (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
        mgf (X e) (Measure.pi ν) t = mgf (fun r : ℝ ↦ σ * c e * r) (ν e) t := by
      rw [mgf, mgf]
      have hmap := (integral_map (μ := Measure.pi ν)
        (φ := fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦ x e)
        (measurable_pi_apply e).aemeasurable
        (f := fun r : ℝ ↦ Real.exp (t * (σ * c e * r))) (by fun_prop)).symm
      simpa [X, (measurePreserving_eval ν e).map_eq] using hmap
    have hprod_le : ∏ e, mgf (X e) (Measure.pi ν) t ≤ Real.exp ((N : ℝ) / (2 * c₂)) := by
      calc ∏ e, mgf (X e) (Measure.pi ν) t
          ≤ ∏ e, Real.exp (t ^ 2 * c e ^ 2 * (c₂ / (N : ℝ))) := by
            gcongr with e _
            · exact fun _ _ ↦ mgf_nonneg
            · rw [hmgf_eval e]; exact (hmgf_one σ hσ e).2
        _ = Real.exp (∑ e, t ^ 2 * c e ^ 2 * (c₂ / (N : ℝ))) := (Real.exp_sum _ _).symm
        _ = Real.exp (t ^ 2 * (c₂ / (N : ℝ)) * ∑ e, c e ^ 2) := by
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ by ring
        _ ≤ Real.exp (t ^ 2 * (c₂ / (N : ℝ)) * 2) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcsq_le (by positivity))
        _ = Real.exp ((N : ℝ) / (2 * c₂)) := by
            congr 1; dsimp only [t]; field_simp [hc₂.ne', hN_pos.ne']
    rw [hsum_eq] at hchern
    calc (Measure.pi ν).real {x | 1 + 8 * c₂ ≤ σ * ∑ e, c e * x e}
        ≤ Real.exp (-t * (1 + 8 * c₂)) * ∏ e, mgf (X e) (Measure.pi ν) t := hchern
      _ ≤ Real.exp (-t * (1 + 8 * c₂)) * Real.exp ((N : ℝ) / (2 * c₂)) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ = Real.exp (-(4 * (N : ℝ))) := by
          rw [← Real.exp_add]; congr 1; dsimp only [t]; field_simp [hc₂.ne']; ring
  have hset : {x | 1 + 8 * c₂ ≤ |realSymQuad (symMatrixOfUpper x) s|} =
      {x | 1 + 8 * c₂ ≤ (1 : ℝ) * ∑ e, c e * x e} ∪
      {x | 1 + 8 * c₂ ≤ (-1 : ℝ) * ∑ e, c e * x e} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, realSymQuad_symMatrixOfUpper_eq_sum hN s x,
      one_mul, neg_mul, le_abs, c]
  rw [hset]
  have h1 := measureReal_union_le (μ := Measure.pi ν)
    {x | 1 + 8 * c₂ ≤ (1 : ℝ) * ∑ e, c e * x e}
    {x | 1 + 8 * c₂ ≤ (-1 : ℝ) * ∑ e, c e * x e}
  have hp := htail 1 (by norm_num)
  have hn := htail (-1) (by norm_num)
  linarith

/-- Shared high-probability weak local semicircle law event at `η_min = N ^ (-2/3)` for ensembles
satisfying `N * K ≤ N ^ (1 / 80)`. -/
theorem weak_event_at_neg_two_thirds {c₁ c₂ c₃ : ℝ} (D_w : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
      ∀ (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
        [∀ e, IsProbabilityMeasure (ν e)] {K : ℝ≥0},
        (∀ e, HasSubgaussianMGF id K (ν e)) →
        (∀ e, ∫ r, r ∂(ν e) = 0) →
        (∀ i j : Fin N, i ≠ j → c₁ / (N : ℝ) ≤ ∫ r, r ^ 2 ∂(ν (upperIdx i j))) →
        (∀ i j : Fin N, ∫ r, r ^ 2 ∂(ν (upperIdx i j)) ≤ c₂ / (N : ℝ)) →
        (∀ i : Fin N,
          |∑ j : Fin N, (∫ r, r ^ 2 ∂(ν (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ)) →
        (N : ℝ) * (K : ℝ) ≤ (N : ℝ) ^ (1 / 80 : ℝ) →
        let K' : ℝ≥0 := max K ⟨(N : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg N)⟩
        let L : ℝ := (N : ℝ) ^ (1 / 80 : ℝ)
        let η_min : ℝ := (N : ℝ) ^ (-(2 / 3 : ℝ))
        let Ω_weak := weakLocalLawEvent N ν K' (localLawEtaMax c₁ c₂) η_min L
        MeasurableSet Ω_weak ∧
        (Measure.pi ν).real Ω_weakᶜ ≤ (N : ℝ) ^ (-D_w) ∧
        1 ≤ (N : ℝ) * (L * (K' : ℝ)) ∧
        (N : ℝ) * (L * (K' : ℝ)) ≤ (N : ℝ) ^ (1 / 40 : ℝ) ∧
        4 * (L * (K' : ℝ)) ≤ η_min ∧
        12800 * c₂ * (L * (K' : ℝ)) ≤ η_min ∧
        (∀ x ∈ Ω_weak, ∀ z : ℂ, |z.re| ≤ 2 * (N : ℝ) → z.im = η_min →
          ∀ i : Fin N,
            ‖(symMatrixOfUpper x - z • 1)⁻¹ i i -
              resolventTransform (semicircleReal 0 1) z‖ ≤ 1 / 1000) := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  set η_max : ℝ := localLawEtaMax c₁ c₂
  set Λ₀ : ℝ := localLawLambdaCap c₁ c₂
  have hηmax_ge : 4000 ≤ η_max := le_max_left _ _
  have hηmax_pos : 0 < η_max := by linarith
  have hΛ₀_pos : 0 < Λ₀ := by
    dsimp only [Λ₀]; rw [localLawLambdaCap_def]
    refine lt_min (by norm_num) (by positivity)
  have hCU_nn : 0 ≤ localLawDiagConst c₁ c₂ c₃ := by
    rw [localLawDiagConst_def, localLawErrorConst_def]; positivity
  have hCR_pos : 0 < localLawResConst c₁ c₂ c₃ := by
    rw [localLawResConst_def, localLawErrorConst_def]; positivity
  obtain ⟨N_prob, hN_prob⟩ := PaperLib.Probability.exists_nat_exp_neg_rpow_le
    (σ := 1 / 80) (by norm_num) (c := 64) (by norm_num)
    (show 0 ≤ 48 * (η_max + 2) by positivity) (13 + D_w)
  obtain ⟨N_Bη, hN_Bη⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 37 / 120) (by norm_num)
    (max 4 (12800 * c₂))
  obtain ⟨N_U, hN_U⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 17 / 120) (by norm_num)
    (4 * localLawDiagConst c₁ c₂ c₃ / Λ₀)
  obtain ⟨N_R, hN_R⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 17 / 120) (by norm_num)
    (400 * localLawResConst c₁ c₂ c₃ / Λ₀ ^ 2)
  obtain ⟨N_cap, hN_cap⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 11 / 3) (by norm_num)
    (8 / Λ₀)
  obtain ⟨N_rad, hN_rad⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 41 / 12) (by norm_num)
    (4 * Real.sqrt (Real.sqrt η_max / localLawResConst c₁ c₂ c₃))
  obtain ⟨N_L, hN_L⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 1 / 80) (by norm_num)
    (64 : ℝ)
  let N_alg : ℕ := max 3 (max (⌈2 * c₃ / c₁ + 4⌉₊ + 1) (⌈c₃⌉₊ + 1))
  refine ⟨max N_alg (max N_prob (max N_Bη (max N_U (max N_R (max N_cap (max N_rad N_L)))))),
    fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN_ge : 2 * c₃ / c₁ + 4 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * c₃ / c₁ + 4⌉₊ ≤ N))
  have hc₃_le : c₃ ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈c₃⌉₊ ≤ N))
  intro ν _ K hν hmean hS_lo hS_le hrow hNK K' L η_min Ω_weak
  have hη_pos : 0 < η_min := Real.rpow_pos_of_pos hN_pos _
  have hη_le1 : η_min ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by norm_num)
  have hη_le : η_min ≤ η_max := hη_le1.trans (by linarith)
  have hL_ge64 : 64 ≤ L := hN_L N (by omega)
  have hL_ge1 : 1 ≤ L := by linarith
  have hK'_pos : 0 < (K' : ℝ) := lt_of_lt_of_le (inv_pos.mpr hN_pos) (le_max_right _ _)
  have hν' : ∀ e, HasSubgaussianMGF id K' (ν e) :=
    fun e ↦ PaperLib.Probability.hasSubgaussianMGF_of_le (hν e) (le_max_left _ _)
  have hNK'_ge1 : 1 ≤ (N : ℝ) * (K' : ℝ) := by
    have h1 : (N : ℝ)⁻¹ ≤ (K' : ℝ) := le_max_right _ _
    calc (1 : ℝ) = (N : ℝ) * (N : ℝ)⁻¹ := (mul_inv_cancel₀ hN_pos.ne').symm
      _ ≤ (N : ℝ) * (K' : ℝ) := mul_le_mul_of_nonneg_left h1 hN_pos.le
  have hNK'_le : (N : ℝ) * (K' : ℝ) ≤ (N : ℝ) ^ (1 / 80 : ℝ) := by
    have h1 : (K' : ℝ) = max (K : ℝ) (N : ℝ)⁻¹ := rfl
    rw [h1, mul_max_of_nonneg _ _ hN_pos.le, mul_inv_cancel₀ hN_pos.ne']
    exact max_le hNK (Real.one_le_rpow hN_ge1 (by norm_num))
  have hNB_ge : 1 ≤ (N : ℝ) * (L * (K' : ℝ)) := by
    rw [mul_left_comm]; exact one_le_mul_of_one_le_of_one_le hL_ge1 hNK'_ge1
  have hNB_le : (N : ℝ) * (L * (K' : ℝ)) ≤ (N : ℝ) ^ (1 / 40 : ℝ) := by
    rw [mul_left_comm]
    calc L * ((N : ℝ) * (K' : ℝ)) ≤ (N : ℝ) ^ (1 / 80 : ℝ) * (N : ℝ) ^ (1 / 80 : ℝ) :=
          mul_le_mul_of_nonneg_left hNK'_le (by positivity)
      _ = (N : ℝ) ^ (1 / 40 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  have hB_le : L * (K' : ℝ) ≤ (N : ℝ) ^ (-(39 / 40 : ℝ)) := by
    rw [show (-(39 / 40 : ℝ)) = 1 / 40 - 1 by norm_num, Real.rpow_sub hN_pos, Real.rpow_one,
      le_div_iff₀' hN_pos]
    exact hNB_le
  have hBη_all : max 4 (12800 * c₂) * (L * (K' : ℝ)) ≤ η_min := by
    calc max 4 (12800 * c₂) * (L * (K' : ℝ))
        ≤ (N : ℝ) ^ (37 / 120 : ℝ) * (N : ℝ) ^ (-(39 / 40 : ℝ)) :=
          mul_le_mul (hN_Bη N (by omega)) hB_le (by positivity) (by positivity)
      _ = η_min := by rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  have hBη : 4 * (L * (K' : ℝ)) ≤ η_min :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans hBη_all
  have hBη_ext : 12800 * c₂ * (L * (K' : ℝ)) ≤ η_min :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hBη_all
  have hprob : (Measure.pi ν).real Ω_weakᶜ ≤ (N : ℝ) ^ (-D_w) := by
    have h1 := measureReal_weakLocalLawEvent_compl_le hN2 ν hK'_pos hν' (η_max := η_max) hη_pos
      (by linarith) hL_ge64
    have h2 := hN_prob N (by omega)
    have hsplit : (N : ℝ) ^ (13 + D_w) = (N : ℝ) ^ (13 : ℕ) * (N : ℝ) ^ D_w := by
      rw [Real.rpow_add hN_pos, Real.rpow_ofNat]
    rw [hsplit] at h2
    have hprod_le : 48 * (η_max + 2) * (N : ℝ) ^ 13 * Real.exp (-(L / 64)) ≤ (N : ℝ) ^ (-D_w) := by
      rw [Real.rpow_neg hN_pos.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
      have hrew : (48 * (η_max + 2) * (N : ℝ) ^ 13 * Real.exp (-(L / 64))) * (N : ℝ) ^ D_w =
          48 * (η_max + 2) * ((N : ℝ) ^ 13 * (N : ℝ) ^ D_w) * Real.exp (-(L / 64)) := by ring
      rw [hrew]; exact h2
    exact h1.trans hprod_le
  have hsqrtNη : Real.sqrt ((N : ℝ) * η_min) = (N : ℝ) ^ (1 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (N : ℝ) * η_min = (N : ℝ) ^ (1 / 3 : ℝ) by
      dsimp only [η_min]; rw [← Real.rpow_one_add' hN_pos.le (by norm_num)]; congr 1; norm_num,
      ← Real.rpow_mul hN_pos.le]
    congr 1; norm_num
  have hrat : (N : ℝ) * (L * (K' : ℝ)) / Real.sqrt ((N : ℝ) * η_min) ≤
      (N : ℝ) ^ (-(17 / 120 : ℝ)) := by
    rw [hsqrtNη, show (-(17 / 120 : ℝ)) = 1 / 40 - 1 / 6 by norm_num, Real.rpow_sub hN_pos]
    exact div_le_div_of_nonneg_right hNB_le (Real.rpow_pos_of_pos hN_pos _).le
  have hU_small : localLawDiagConst c₁ c₂ c₃ * ((N : ℝ) * (L * (K' : ℝ))) /
      Real.sqrt ((N : ℝ) * η_min) ≤ Λ₀ / 4 := by
    rw [mul_div_assoc]
    have h1 := hN_U N (by omega)
    calc localLawDiagConst c₁ c₂ c₃ * ((N : ℝ) * (L * (K' : ℝ)) / Real.sqrt ((N : ℝ) * η_min))
        ≤ localLawDiagConst c₁ c₂ c₃ * (N : ℝ) ^ (-(17 / 120 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrat hCU_nn
      _ ≤ Λ₀ / 4 := by
          rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv,
            div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
          rw [div_le_iff₀ hΛ₀_pos] at h1
          linarith
  have hR_small : 5 * weakLocalLawRadius c₁ c₂ c₃ N (L * (K' : ℝ)) η_min ≤ Λ₀ / 4 := by
    rw [weakLocalLawRadius_def]
    have h1 := hN_R N (by omega)
    have hsq : localLawResConst c₁ c₂ c₃ * ((N : ℝ) * (L * (K' : ℝ))) /
        Real.sqrt ((N : ℝ) * η_min) ≤ (Λ₀ / 20) ^ 2 := by
      rw [mul_div_assoc]
      calc localLawResConst c₁ c₂ c₃ * ((N : ℝ) * (L * (K' : ℝ)) / Real.sqrt ((N : ℝ) * η_min))
          ≤ localLawResConst c₁ c₂ c₃ * (N : ℝ) ^ (-(17 / 120 : ℝ)) :=
            mul_le_mul_of_nonneg_left hrat hCR_pos.le
        _ ≤ (Λ₀ / 20) ^ 2 := by
            rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv,
              div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
            rw [div_le_iff₀ (sq_pos_of_pos hΛ₀_pos)] at h1
            linarith [show (Λ₀ / 20) ^ 2 * (N : ℝ) ^ (17 / 120 : ℝ) * 400 =
              Λ₀ ^ 2 * (N : ℝ) ^ (17 / 120 : ℝ) by ring]
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity)] at hrt
    linarith
  have hN5η2 : (N : ℝ) ^ 5 * η_min ^ 2 = (N : ℝ) ^ (11 / 3 : ℝ) := by
    dsimp only [η_min]
    rw [← Real.rpow_natCast (N : ℝ) 5, ← Real.rpow_natCast ((N : ℝ) ^ (-(2 / 3 : ℝ))) 2,
      ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
    congr 1; norm_num
  have hΔ_cap : 4 / ((N : ℝ) ^ 5 * η_min ^ 2) ≤ Λ₀ / 2 := by
    rw [hN5η2, div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
    have h1 := (div_le_iff₀ hΛ₀_pos).mp (hN_cap N (by omega))
    linarith
  have hΔ_rad : 4 / ((N : ℝ) ^ 5 * η_min ^ 2) ≤
      weakLocalLawRadius c₁ c₂ c₃ N (L * (K' : ℝ)) η_max := by
    rw [weakLocalLawRadius_def, hN5η2]
    have hrad_ge : Real.sqrt (localLawResConst c₁ c₂ c₃ / Real.sqrt η_max) *
        (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        Real.sqrt (localLawResConst c₁ c₂ c₃ * ((N : ℝ) * (L * (K' : ℝ))) /
          Real.sqrt ((N : ℝ) * η_max)) := by
      have h1 : (N : ℝ) ^ (-(1 / 4 : ℝ)) = Real.sqrt ((Real.sqrt (N : ℝ))⁻¹) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_neg hN_pos.le,
          ← Real.rpow_mul hN_pos.le]
        congr 1; norm_num
      rw [h1, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [Real.sqrt_mul hN_pos.le]
      calc localLawResConst c₁ c₂ c₃ / Real.sqrt η_max * (Real.sqrt (N : ℝ))⁻¹
          = localLawResConst c₁ c₂ c₃ * 1 / (Real.sqrt (N : ℝ) * Real.sqrt η_max) := by ring
        _ ≤ localLawResConst c₁ c₂ c₃ * ((N : ℝ) * (L * (K' : ℝ))) /
              (Real.sqrt (N : ℝ) * Real.sqrt η_max) := by
            gcongr
    refine le_trans ?_ hrad_ge
    rw [Real.rpow_neg hN_pos.le, div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
    have hinv_eq : (N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (11 / 3 : ℝ) = (N : ℝ) ^ (41 / 12 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    have hrad_pos : 0 < Real.sqrt (localLawResConst c₁ c₂ c₃ / Real.sqrt η_max) :=
      Real.sqrt_pos.mpr (div_pos hCR_pos (Real.sqrt_pos.mpr hηmax_pos))
    have hinv_rt : (Real.sqrt (localLawResConst c₁ c₂ c₃ / Real.sqrt η_max))⁻¹ =
        Real.sqrt (Real.sqrt η_max / localLawResConst c₁ c₂ c₃) := by
      rw [← Real.sqrt_inv, inv_div]
    have h1 := hN_rad N (by omega)
    rw [← hinv_rt] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hrad_pos.le
    rw [mul_left_comm, mul_inv_cancel₀ hrad_pos.ne', mul_one] at h2
    calc (4 : ℝ) ≤ Real.sqrt (localLawResConst c₁ c₂ c₃ / Real.sqrt η_max) *
            (N : ℝ) ^ (41 / 12 : ℝ) := h2
      _ = Real.sqrt (localLawResConst c₁ c₂ c₃ / Real.sqrt η_max) *
            ((N : ℝ) ^ (-(1 / 4 : ℝ)) * (N : ℝ) ^ (11 / 3 : ℝ)) := by rw [hinv_eq]
      _ = Real.sqrt (localLawResConst c₁ c₂ c₃ / Real.sqrt η_max) *
            ((N : ℝ) ^ (1 / 4 : ℝ))⁻¹ * (N : ℝ) ^ (11 / 3 : ℝ) := by
          rw [Real.rpow_neg hN_pos.le]; ring
  refine ⟨measurableSet_weakLocalLawEvent ν K' hη_pos, hprob, hNB_ge, hNB_le, hBη, hBη_ext,
    fun x hx z hre him i ↦ ?_⟩
  have hlaw := weak_local_semicircle_law_on_event hN2 ν hc₁ hc₂ hc₃ hN_ge hc₃_le hS_lo hS_le hrow
    hη_pos hη_le (by positivity) hNB_ge hBη hU_small hR_small hΔ_cap hΔ_rad hx hre
    (by linarith) (by linarith)
  have h1 := hlaw.1 i
  rw [him] at h1
  have hΛ₀_le : Λ₀ ≤ 1 / 1000 := min_le_left _ _
  linarith [hU_small, hR_small, hΛ₀_le]

/-- **Coarse bounded-entry operator-norm tail**: for independent centered real symmetric entries
bounded a.e. by `C_R N^{-1/2 + δ}` (`δ < 1 / 200`) with generalized Wigner variance profile
`(c₁, c₂, c₃)`, all eigenvalues satisfy `|λ_k| ≤ 2 (1 + 8 c₂)` with failure probability `≤ N^{-D}`.
-/
theorem coarse_operator_norm_tail_of_bounded {c₁ c₂ c₃ C_R δ : ℝ} (D : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hCR : 0 < C_R) (hδ_lt : δ < 1 / 200) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
      ∀ (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
        [∀ e, IsProbabilityMeasure (ν e)],
        (∀ e, ∫ r, r ∂(ν e) = 0) →
        (∀ i j : Fin N, i ≠ j → c₁ / (N : ℝ) ≤ ∫ r, r ^ 2 ∂(ν (upperIdx i j))) →
        (∀ i j : Fin N, ∫ r, r ^ 2 ∂(ν (upperIdx i j)) ≤ c₂ / (N : ℝ)) →
        (∀ i : Fin N,
          |∑ j : Fin N, (∫ r, r ^ 2 ∂(ν (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ)) →
        (∀ e, ∀ᵐ r ∂(ν e), |r| ≤ C_R * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ)) →
        ∃ Ω_op : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ),
          MeasurableSet Ω_op ∧
          (Measure.pi ν).real Ω_opᶜ ≤ (N : ℝ) ^ (-D) ∧
          ∀ x ∈ Ω_op, ∀ k : Fin (Fintype.card (Fin N)),
            |(isHermitian_symMatrixOfUpper x).eigenvalues₀ k| ≤ 2 * (1 + 8 * c₂) := by
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  obtain ⟨N_w, hN_w⟩ := weak_event_at_neg_two_thirds (D + 1) hc₁ hc₂ hc₃
  obtain ⟨N_K, hN_K⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 1 / 80 - 2 * δ)
    (by linarith) (C_R ^ 2)
  obtain ⟨N_MR, hN_MR⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 1 / 2 - δ) (by linarith)
    (C_R / 2)
  obtain ⟨N_st, hN_st⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := 1 / 6 - δ) (by linarith)
    (2 * C_R / c₂)
  obtain ⟨N_exp, hN_exp⟩ := PaperLib.Probability.exists_nat_exp_neg_rpow_le
    (σ := 1) zero_lt_one (c := 64) (by norm_num) (show 0 ≤ (4 : ℝ) by norm_num) D
  refine ⟨max 2 (max N_w (max N_K (max N_MR (max N_st N_exp)))), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  intro ν _ hmean hS_lo hS_le hrow hbd
  set M_R : ℝ := C_R * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ)
  have hMR_pos : 0 < M_R := mul_pos hCR (Real.rpow_pos_of_pos hN_pos _)
  let K : ℝ≥0 := ⟨M_R ^ 2, sq_nonneg M_R⟩
  have hsubg (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) : HasSubgaussianMGF id K (ν e) := by
    have hmem : ∀ᵐ r ∂(ν e), (id r : ℝ) ∈ Icc (-M_R) M_R := by
      filter_upwards [hbd e] with r hr; exact abs_le.mp hr
    have h1 := hasSubgaussianMGF_of_mem_Icc measurable_id.aemeasurable hmem
    have hpar : (‖M_R - -M_R‖₊ / 2 : ℝ≥0) ^ 2 = K := by
      apply NNReal.eq; change (‖M_R - -M_R‖ / 2) ^ 2 = M_R ^ 2
      rw [sub_neg_eq_add, ← two_mul, Real.norm_of_nonneg (by positivity)]; ring
    rw [hpar] at h1
    exact h1.congr (.of_forall fun r ↦ by simp [hmean e])
  have hNK : (N : ℝ) * (K : ℝ) ≤ (N : ℝ) ^ (1 / 80 : ℝ) := by
    change (N : ℝ) * M_R ^ 2 ≤ (N : ℝ) ^ (1 / 80 : ℝ)
    have hM2 : M_R ^ 2 = C_R ^ 2 * (N : ℝ) ^ (-1 + 2 * δ) := by
      dsimp only [M_R]
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(1 / 2 : ℝ) + δ)) 2,
        ← Real.rpow_mul hN_pos.le]
      congr 2; push_cast; ring
    have hNpow : (N : ℝ) * (N : ℝ) ^ (-1 + 2 * δ) = (N : ℝ) ^ (2 * δ) := by
      calc (N : ℝ) * (N : ℝ) ^ (-1 + 2 * δ)
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-1 + 2 * δ) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (1 + (-1 + 2 * δ)) := (Real.rpow_add hN_pos _ _).symm
        _ = (N : ℝ) ^ (2 * δ) := by congr 1; ring
    rw [hM2, ← mul_assoc, mul_comm (N : ℝ) (C_R ^ 2), mul_assoc, hNpow]
    calc C_R ^ 2 * (N : ℝ) ^ (2 * δ)
        ≤ (N : ℝ) ^ (1 / 80 - 2 * δ) * (N : ℝ) ^ (2 * δ) :=
          mul_le_mul_of_nonneg_right (hN_K N (by omega)) (by positivity)
      _ = (N : ℝ) ^ (1 / 80 : ℝ) := by rw [← Real.rpow_add hN_pos]; congr 1; ring
  obtain ⟨hΩw_meas, hΩw_prob, _, _, _, _, hΩw_diag⟩ :=
    hN_w N (by omega) ν hsubg hmean hS_lo hS_le hrow hNK
  set η_min : ℝ := (N : ℝ) ^ (-(2 / 3 : ℝ))
  have hη_pos : 0 < η_min := Real.rpow_pos_of_pos hN_pos _
  set D_inf : ℝ := Real.sqrt (2 * η_min)
  let T : Set (EuclideanSpace ℝ (Fin N)) := {v | ‖v‖ ≤ 1 ∧ ∀ i : Fin N, |v i| ≤ D_inf}
  obtain ⟨S, hScard, hS_mem, hS_net⟩ := exists_quarter_net_subset_closedBall hN1 T fun v hv ↦ hv.1
  let Ω_bd : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :=
    ⋂ e, {x | |x e| ≤ M_R}
  let Ω_net : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :=
    ⋂ s ∈ S, {x | |realSymQuad (symMatrixOfUpper x) s| < 1 + 8 * c₂}
  set K' : ℝ≥0 := max K ⟨(N : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg N)⟩
  set L : ℝ := (N : ℝ) ^ (1 / 80 : ℝ)
  set Ω_weak := weakLocalLawEvent N ν K' (localLawEtaMax c₁ c₂) η_min L
  let Ω_op := Ω_weak ∩ Ω_bd ∩ Ω_net
  have hΩbd_meas : MeasurableSet Ω_bd :=
    MeasurableSet.iInter fun e ↦ isClosed_le (continuous_abs.comp (continuous_apply e))
      continuous_const |>.measurableSet
  have hΩnet_meas : MeasurableSet Ω_net := by
    refine MeasurableSet.biInter S.countable_toSet fun s _ ↦ ?_
    have hcont : Continuous (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
        |realSymQuad (symMatrixOfUpper x) s|) := by
      have hlin : Continuous (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
          realSymQuad (symMatrixOfUpper x) s) := by
        have : (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
            realSymQuad (symMatrixOfUpper x) s) =
            fun x ↦ ∑ e, (if e.1.1 = e.1.2 then s e.1.1 ^ 2 else 2 * s e.1.1 * s e.1.2) * x e :=
          funext fun x ↦ realSymQuad_symMatrixOfUpper_eq_sum hN1 s x
        rw [this]; fun_prop
      exact continuous_abs.comp hlin
    exact isOpen_lt hcont continuous_const |>.measurableSet
  have hΩbd_null : (Measure.pi ν).real Ω_bdᶜ = 0 := by
    have hcompl : Ω_bdᶜ = ⋃ e, {x | M_R < |x e|} := by
      ext x; simp [Ω_bd, not_le]
    rw [hcompl]
    refine le_antisymm ?_ measureReal_nonneg
    refine (measureReal_iUnion_fintype_le _).trans ?_
    refine le_of_eq (Finset.sum_eq_zero fun e _ ↦ ?_)
    have hmp := measurePreserving_eval ν e
    have hpre : {x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ | M_R < |x e|} =
        (fun x ↦ x e) ⁻¹' {r : ℝ | M_R < |r|} := rfl
    rw [hpre,
      hmp.measureReal_preimage (isOpen_lt continuous_const continuous_abs).nullMeasurableSet]
    rw [measureReal_def, measure_mono_null (fun r hr ↦ not_le.mpr hr) (ae_iff.mp (hbd e)),
      ENNReal.toReal_zero]
  have hstep : ((N : ℝ) / c₂) * D_inf ^ 2 * M_R ≤ 1 := by
    rw [Real.sq_sqrt (by positivity)]
    have hpow : (N : ℝ) * η_min * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ) = (N : ℝ) ^ (-(1 / 6 - δ)) := by
      dsimp only [η_min]
      rw [← Real.rpow_one_add' hN_pos.le (by norm_num), ← Real.rpow_add hN_pos]
      congr 1; ring
    have hrew : ((N : ℝ) / c₂) * (2 * η_min) * M_R =
        (2 * C_R / c₂) * ((N : ℝ) * η_min * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ)) := by
      dsimp only [M_R]; ring
    rw [hrew, hpow, Real.rpow_neg hN_pos.le, ← div_eq_mul_inv,
      div_le_one (Real.rpow_pos_of_pos hN_pos _)]
    exact hN_st N (by omega)
  have hΩnet_prob : (Measure.pi ν).real Ω_netᶜ ≤ 2 * Real.exp (-(N : ℝ)) := by
    have hcompl : Ω_netᶜ = ⋃ s ∈ S, {x | 1 + 8 * c₂ ≤ |realSymQuad (symMatrixOfUpper x) s|} := by
      ext x; simp [Ω_net, not_lt]
    rw [hcompl]
    have hvar_e (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) :
        ∫ r, r ^ 2 ∂(ν e) ≤ c₂ / (N : ℝ) := by
      have hup : upperIdx e.1.1 e.1.2 = e := by ext <;> simp [upperIdx_def, e.2]
      simpa [hup] using hS_le e.1.1 e.1.2
    have hsingle (s : EuclideanSpace ℝ (Fin N)) (hs : s ∈ S) :
        (Measure.pi ν).real {x | 1 + 8 * c₂ ≤ |realSymQuad (symMatrixOfUpper x) s|} ≤
          2 * Real.exp (-(4 * (N : ℝ))) :=
      measureReal_abs_realSymQuad_ge_le_of_bounded hN1 ν hc₂_pos (Real.sqrt_nonneg _)
        hmean hvar_e hbd (hS_mem s hs).1 (hS_mem s hs).2 hstep
    have h9_le : (9 : ℝ) ≤ Real.exp 3 := by
      have h25 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg zero_le_one 3
        simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
      calc (9 : ℝ) ≤ (5 / 2 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h25 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow9 : (9 : ℝ) ^ N * Real.exp (-(4 * (N : ℝ))) ≤ Real.exp (-(N : ℝ)) := by
      calc (9 : ℝ) ^ N * Real.exp (-(4 * (N : ℝ)))
          ≤ (Real.exp 3) ^ N * Real.exp (-(4 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h9_le N) (Real.exp_pos _).le
        _ = Real.exp ((N : ℝ) * 3) * Real.exp (-(4 * (N : ℝ))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-(N : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    calc (Measure.pi ν).real (⋃ s ∈ S, {x | 1 + 8 * c₂ ≤ |realSymQuad (symMatrixOfUpper x) s|})
        ≤ ∑ s ∈ S, (Measure.pi ν).real
            {x | 1 + 8 * c₂ ≤ |realSymQuad (symMatrixOfUpper x) s|} :=
          measureReal_biUnion_finset_le S _
      _ ≤ ∑ _s ∈ S, (2 * Real.exp (-(4 * (N : ℝ)))) := Finset.sum_le_sum fun s hs ↦ hsingle s hs
      _ = (S.card : ℝ) * (2 * Real.exp (-(4 * (N : ℝ)))) := by simp
      _ ≤ (9 : ℝ) ^ N * (2 * Real.exp (-(4 * (N : ℝ)))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) (by positivity)
      _ = 2 * ((9 : ℝ) ^ N * Real.exp (-(4 * (N : ℝ)))) := by ring
      _ ≤ 2 * Real.exp (-(N : ℝ)) := mul_le_mul_of_nonneg_left hpow9 zero_le_two
  have hΩop_prob : (Measure.pi ν).real Ω_opᶜ ≤ (N : ℝ) ^ (-D) := by
    have hcompl : Ω_opᶜ = Ω_weakᶜ ∪ Ω_bdᶜ ∪ Ω_netᶜ := by
      simp [Ω_op]
    rw [hcompl]
    have h1 := measureReal_union_le (μ := Measure.pi ν) (Ω_weakᶜ ∪ Ω_bdᶜ) Ω_netᶜ
    have h2 := measureReal_union_le (μ := Measure.pi ν) Ω_weakᶜ Ω_bdᶜ
    have hw_half : (N : ℝ) ^ (-(D + 1)) ≤ (N : ℝ) ^ (-D) / 2 := by
      have hN2_real : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
      rw [show -(D + 1) = -D - 1 by ring, Real.rpow_sub hN_pos, Real.rpow_one]
      exact div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hN_pos _).le zero_lt_two hN2_real
    have hnet_half : 2 * Real.exp (-(N : ℝ)) ≤ (N : ℝ) ^ (-D) / 2 := by
      have hexp := hN_exp N (by omega)
      rw [Real.rpow_one] at hexp
      have hmono : Real.exp (-(N : ℝ)) ≤ Real.exp (-((N : ℝ) / 64)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h3 : 4 * (N : ℝ) ^ D * Real.exp (-(N : ℝ)) ≤ 1 := by
        calc 4 * (N : ℝ) ^ D * Real.exp (-(N : ℝ))
            ≤ 4 * (N : ℝ) ^ D * Real.exp (-((N : ℝ) / 64)) :=
              mul_le_mul_of_nonneg_left hmono (by positivity)
          _ ≤ 1 := hexp
      rw [Real.rpow_neg hN_pos.le, le_div_iff₀ zero_lt_two, ← one_div,
        le_div_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
      linarith
    linarith
  have hMR_le2 : M_R ≤ 2 := by
    dsimp only [M_R]
    rw [show -(1 / 2 : ℝ) + δ = -(1 / 2 - δ) by ring, Real.rpow_neg hN_pos.le, ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
    have h1 := hN_MR N (by omega)
    linarith
  refine ⟨Ω_op, (hΩw_meas.inter hΩbd_meas).inter hΩnet_meas, hΩop_prob, fun x hx ↦ ?_⟩
  rcases hx with ⟨⟨hxw, hxbd⟩, hxnet⟩
  have hR : ∀ a b, (symMatrixOfUpper x a b).im = 0 := fun a b ↦ by
    simp [symMatrixOfUpper_apply_eq_upperIdx]
  have hA_le (i j : Fin N) : ‖symMatrixOfUpper x i j‖ ≤ 2 := by
    rw [symMatrixOfUpper_apply_eq_upperIdx, Complex.norm_real, Real.norm_eq_abs]
    have hx_e : |x (upperIdx i j)| ≤ M_R := by
      have := Set.mem_iInter.mp hxbd (upperIdx i j)
      simpa using this
    exact hx_e.trans hMR_le2
  have hG_im (j i : Fin N) :
      ((symMatrixOfUpper x -
        (((isHermitian_symMatrixOfUpper x).eigenvalues j : ℂ) + (η_min : ℂ) * I) • 1)⁻¹ i i).im ≤
        2 := by
    set lam := (isHermitian_symMatrixOfUpper x).eigenvalues j
    have hlam_le : |lam| ≤ 2 * (N : ℝ) := by
      let k : Fin (Fintype.card (Fin N)) :=
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm j
      have hkj : (isHermitian_symMatrixOfUpper x).eigenvalues₀ k = lam := by
        simp [Matrix.IsHermitian.eigenvalues, k, lam]
      rw [← hkj]
      exact (abs_eigenvalue_le_mul_max_entry (isHermitian_symMatrixOfUpper x)
        zero_le_two hA_le k).trans (by ring_nf; exact le_rfl)
    set z : ℂ := (lam : ℂ) + (η_min : ℂ) * I
    have hdiag := hΩw_diag x hxw z (by simpa [z] using hlam_le) (by simp [z]) i
    have hm1 : ‖resolventTransform (semicircleReal 0 1) z‖ ≤ 1 :=
      norm_resolventTransform_semicircleReal_zero_one_le_one (by simpa [z] using hη_pos)
    have hnorm2 : ‖(symMatrixOfUpper x - z • 1)⁻¹ i i‖ ≤ 2 := by
      have h1 := norm_sub_norm_le ((symMatrixOfUpper x - z • 1)⁻¹ i i)
        (resolventTransform (semicircleReal 0 1) z)
      linarith
    exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hnorm2)
  exact abs_eigenvalue_le_two_mul_deloc_net hN1 (isHermitian_symMatrixOfUpper x) hR hη_pos
    (fun s hs ↦ (hS_mem s hs).1) (fun v hv1 hv2 ↦ hS_net v ⟨hv1, hv2⟩)
    (fun s hs ↦ (Set.mem_iInter₂.mp hxnet s hs).le) hG_im

end BoundedOperatorNorm

end

end ProbabilityTheory
