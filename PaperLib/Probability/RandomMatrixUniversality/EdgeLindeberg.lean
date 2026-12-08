module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeSmoothCount

/-!
# Edge Lindeberg Calculus and 3rd/4th-Order Green-Function Comparison Bounds

This module develops the deterministic 4-order Lindeberg calculus for the edge functional
`t ↦ gueEdgeCut (smoothedCount (A + t • B) E₁ E₂ η)` under elementary Hermitian perturbations
`B` supported on a `2 × 2` block `{a, b}`:

* **Hermitian trace reality**: for any Hermitian matrices `A, B`, `((B * A) ^ k).trace.im = 0`.
* **4th-order imaginary-part cancellation**: approximating the resolvent `G₀` on `{a, b}` by its
  real diagonal part `M₀` yields a Hermitian comparison resolvent `M_t` whose trace powers are
  purely real, bounding `|((B * G_t) ^ (k + 1)).trace.im| ≤ (k + 1) * 16 ^ (k + 1) * β` uniformly
  for `|t| ≤ 1 / 16` whenever `Im(G₀ a a), Im(G₀ b b)` and off-diagonal `G₀ a b, G₀ b a` are `≤ β`.
* **Faà di Bruno derivatives and Taylor bounds**: explicit order-2 and order-4 Taylor remainder
  bounds for `t ↦ gueEdgeCut (smoothedCount (A + t • B) E₁ E₂ η)`.
-/

open scoped ContDiff Matrix ComplexConjugate
open Complex Matrix

noncomputable section

public section

namespace ProbabilityTheory

/-! ### Hermitian trace reality -/

private lemma conjTranspose_pow_mul {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (k : ℕ) :
    ((B * A) ^ k)ᴴ = (A * B) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ', Matrix.conjTranspose_mul, ih, Matrix.conjTranspose_mul, hA.eq, hB.eq]

private lemma trace_pow_mul_comm {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (k : ℕ) :
    ((A * B) ^ k).trace = ((B * A) ^ k).trace := by
  cases k with
  | zero => simp
  | succ k =>
    have hmul : B * (A * B) ^ k * A = (B * A) ^ (k + 1) := by
      induction k with
      | zero => simp
      | succ m ih =>
        calc B * (A * B) ^ (m + 1) * A
            = B * ((A * B) ^ m * (A * B)) * A := by rw [pow_succ]
          _ = (B * (A * B) ^ m * A) * (B * A) := by simp [Matrix.mul_assoc]
          _ = (B * A) ^ (m + 1) * (B * A) := by rw [ih]
          _ = (B * A) ^ (m + 2) := (pow_succ _ _).symm
    calc ((A * B) ^ (k + 1)).trace
        = (A * (B * (A * B) ^ k)).trace := by rw [pow_succ', Matrix.mul_assoc]
      _ = (B * (A * B) ^ k * A).trace := Matrix.trace_mul_comm A (B * (A * B) ^ k)
      _ = ((B * A) ^ (k + 1)).trace := by rw [hmul]

/-- For any two Hermitian matrices `A` and `B`, `Tr ((B * A) ^ k)` is purely real for every `k`. -/
theorem im_trace_pow_mul_eq_zero_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (k : ℕ) :
    ((B * A) ^ k).trace.im = 0 := by
  have hconj : star (((B * A) ^ k).trace) = ((B * A) ^ k).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_pow_mul hA hB k, trace_pow_mul_comm]
  have him := congr_arg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-! ### Hermitian `2 × 2` comparison resolvent and imaginary-part cancellation -/

private lemma isUnit_one_add_block {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (a b : n)
    (hXsupp : ∀ i j : n, X i j ≠ 0 → (i = a ∨ i = b) ∧ (j = a ∨ j = b))
    (hXnorm : ∀ i j : n, ‖X i j‖ ≤ 2) {t : ℝ} (ht : |t| ≤ 1 / 16) :
    IsUnit ((1 : Matrix n n ℂ) + (t : ℂ) • X) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  by_contra hnu
  have hdet : ((1 : Matrix n n ℂ) + (t : ℂ) • X).det = 0 := by
    by_contra hne
    exact hnu (isUnit_iff_ne_zero.mpr hne)
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  set S : Finset n := {a, b}
  have hcard : S.card ≤ 2 := Finset.card_le_two
  have hne_univ : (Finset.univ : Finset n).Nonempty := ⟨a, Finset.mem_univ a⟩
  set M : ℝ := Finset.univ.sup' hne_univ fun i ↦ ‖v i‖
  have hM_ge (i : n) : ‖v i‖ ≤ M := Finset.le_sup' (fun i ↦ ‖v i‖) (Finset.mem_univ i)
  have hM_pos : 0 < M := by
    have ⟨i₀, hi₀⟩ : ∃ i₀ : n, v i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv_ne (funext hall)
    exact (norm_pos_iff.mpr hi₀).trans_le (hM_ge i₀)
  have hstep (i : n) : ‖v i‖ ≤ (1 / 4 : ℝ) * M := by
    have hi := congrFun hv_zero i
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi
    have hvi : v i = -((t : ℂ) * (X *ᵥ v) i) := eq_neg_of_add_eq_zero_left hi
    rw [hvi, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hXv : ‖(X *ᵥ v) i‖ ≤ 4 * M := by
      rw [Matrix.mulVec, dotProduct]
      have hsum : ∑ j : n, X i j * v j = ∑ j ∈ S, X i j * v j := by
        refine (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ ?_).symm
        by_cases hXij : X i j = 0
        · simp [hXij]
        · exfalso
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
          exact hj (hXsupp i j hXij).2
      rw [hsum]
      refine (norm_sum_le S _).trans ?_
      calc ∑ j ∈ S, ‖X i j * v j‖
          ≤ ∑ _j ∈ S, (2 * M) := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul]
            exact mul_le_mul (hXnorm i j) (hM_ge j) (norm_nonneg _) (by positivity)
        _ = (S.card : ℝ) * (2 * M) := by simp
        _ ≤ 2 * (2 * M) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = 4 * M := by ring
    calc |t| * ‖(X *ᵥ v) i‖ ≤ (1 / 16 : ℝ) * (4 * M) :=
          mul_le_mul ht hXv (norm_nonneg _) (by positivity)
      _ = (1 / 4 : ℝ) * M := by ring
  have hM_le : M ≤ (1 / 4 : ℝ) * M := Finset.sup'_le _ _ fun i _ ↦ hstep i
  linarith

private lemma conjTranspose_inv_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : IsUnit U) :
    U⁻¹ᴴ = Uᴴ⁻¹ := by
  have hUd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hUh : IsUnit Uᴴ.det := by
    rw [Matrix.det_conjTranspose]; exact hUd.map (starRingEnd ℂ)
  have h1 : U⁻¹ᴴ * Uᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv U hUd, Matrix.conjTranspose_one]
  calc U⁻¹ᴴ = U⁻¹ᴴ * (Uᴴ * Uᴴ⁻¹) := by rw [Matrix.mul_nonsing_inv Uᴴ hUh, Matrix.mul_one]
    _ = (U⁻¹ᴴ * Uᴴ) * Uᴴ⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = Uᴴ⁻¹ := by rw [h1, Matrix.one_mul]

private lemma norm_sub_pow_mul_block_le {n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℂ) (a b : n)
    (hXsupp : ∀ i j : n, i ∉ ({a, b} : Finset n) → X i j = 0)
    (hYsupp : ∀ i j : n, i ∉ ({a, b} : Finset n) → Y i j = 0)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hX : ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n), ‖X i j‖ ≤ R)
    (hY : ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n), ‖Y i j‖ ≤ R)
    (hXY : ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n), ‖(X - Y) i j‖ ≤ δ)
    (k : ℕ) :
    ‖(X ^ (k + 1) - Y ^ (k + 1)).trace‖ ≤ 2 * (k + 1 : ℝ) * (2 * R) ^ k * δ := by
  set S : Finset n := {a, b}
  have hcard : S.card ≤ 2 := Finset.card_le_two
  have hYpow : ∀ m : ℕ,
      (∀ i j : n, i ∉ S → (Y ^ (m + 1)) i j = 0) ∧
      (∀ i ∈ S, ∀ j ∈ S, ‖(Y ^ (m + 1)) i j‖ ≤ (2 * R) ^ m * R) := by
    intro m
    induction m with
    | zero =>
      exact ⟨fun i j hi ↦ by simpa [pow_one] using hYsupp i j hi,
        fun i hi j hj ↦ by simpa [pow_one] using hY i hi j hj⟩
    | succ m ih =>
      refine ⟨fun i j hi ↦ ?_, fun i hi j hj ↦ ?_⟩
      · rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun l _ ↦ by rw [ih.1 i l hi, zero_mul]
      · rw [pow_succ, Matrix.mul_apply]
        have hsum : ∑ l : n, (Y ^ (m + 1)) i l * Y l j = ∑ l ∈ S, (Y ^ (m + 1)) i l * Y l j := by
          refine (Finset.sum_subset (Finset.subset_univ S) fun l _ hl ↦ ?_).symm
          rw [hYsupp l j hl, mul_zero]
        rw [hsum]
        refine (norm_sum_le S _).trans ?_
        calc ∑ l ∈ S, ‖(Y ^ (m + 1)) i l * Y l j‖
            ≤ ∑ _l ∈ S, ((2 * R) ^ m * R * R) := Finset.sum_le_sum fun l hl ↦ by
              rw [norm_mul]
              exact mul_le_mul (ih.2 i hi l hl) (hY l hl j hj) (norm_nonneg _) (by positivity)
          _ = (S.card : ℝ) * ((2 * R) ^ m * R * R) := by simp
          _ ≤ 2 * ((2 * R) ^ m * R * R) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = (2 * R) ^ (m + 1) * R := by rw [pow_succ]; ring
  have hdiff : ∀ m : ℕ,
      (∀ i j : n, i ∉ S → (X ^ (m + 1) - Y ^ (m + 1)) i j = 0) ∧
      (∀ i ∈ S, ∀ j ∈ S, ‖(X ^ (m + 1) - Y ^ (m + 1)) i j‖ ≤ (m + 1 : ℝ) * (2 * R) ^ m * δ) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun i j hi ↦ by simp [pow_one, hXsupp i j hi, hYsupp i j hi],
        fun i hi j hj ↦ by simpa [pow_one] using hXY i hi j hj⟩
    | succ m ih =>
      have hdecomp : X ^ (m + 2) - Y ^ (m + 2) =
          (X ^ (m + 1) - Y ^ (m + 1)) * X + Y ^ (m + 1) * (X - Y) := by
        rw [pow_succ X (m + 1), pow_succ Y (m + 1)]; noncomm_ring
      refine ⟨fun i j hi ↦ ?_, fun i hi j hj ↦ ?_⟩
      · rw [hdecomp, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
        have h1 : ∑ l : n, (X ^ (m + 1) - Y ^ (m + 1)) i l * X l j = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by rw [ih.1 i l hi, zero_mul]
        have h2 : ∑ l : n, (Y ^ (m + 1)) i l * (X - Y) l j = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by rw [(hYpow m).1 i l hi, zero_mul]
        rw [h1, h2, add_zero]
      · rw [hdecomp, Matrix.add_apply]
        refine (norm_add_le _ _).trans ?_
        have hterm1 : ‖((X ^ (m + 1) - Y ^ (m + 1)) * X) i j‖ ≤
            (m + 1 : ℝ) * (2 * R) ^ (m + 1) * δ := by
          rw [Matrix.mul_apply]
          have hsum : ∑ l : n, (X ^ (m + 1) - Y ^ (m + 1)) i l * X l j =
              ∑ l ∈ S, (X ^ (m + 1) - Y ^ (m + 1)) i l * X l j := by
            refine (Finset.sum_subset (Finset.subset_univ S) fun l _ hl ↦ ?_).symm
            rw [hXsupp l j hl, mul_zero]
          rw [hsum]
          refine (norm_sum_le S _).trans ?_
          calc ∑ l ∈ S, ‖(X ^ (m + 1) - Y ^ (m + 1)) i l * X l j‖
              ≤ ∑ _l ∈ S, (((m + 1 : ℝ) * (2 * R) ^ m * δ) * R) :=
                Finset.sum_le_sum fun l hl ↦ by
                  rw [norm_mul]
                  exact mul_le_mul (ih.2 i hi l hl) (hX l hl j hj) (norm_nonneg _) (by positivity)
            _ = (S.card : ℝ) * (((m + 1 : ℝ) * (2 * R) ^ m * δ) * R) := by simp
            _ ≤ 2 * (((m + 1 : ℝ) * (2 * R) ^ m * δ) * R) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
            _ = (m + 1 : ℝ) * (2 * R) ^ (m + 1) * δ := by rw [pow_succ]; ring
        have hterm2 : ‖(Y ^ (m + 1) * (X - Y)) i j‖ ≤ (2 * R) ^ (m + 1) * δ := by
          rw [Matrix.mul_apply]
          have hsum : ∑ l : n, (Y ^ (m + 1)) i l * (X - Y) l j =
              ∑ l ∈ S, (Y ^ (m + 1)) i l * (X - Y) l j := by
            refine (Finset.sum_subset (Finset.subset_univ S) fun l _ hl ↦ ?_).symm
            rw [Matrix.sub_apply, hXsupp l j hl, hYsupp l j hl, sub_self, mul_zero]
          rw [hsum]
          refine (norm_sum_le S _).trans ?_
          calc ∑ l ∈ S, ‖(Y ^ (m + 1)) i l * (X - Y) l j‖
              ≤ ∑ _l ∈ S, ((2 * R) ^ m * R * δ) := Finset.sum_le_sum fun l hl ↦ by
                rw [norm_mul]
                exact mul_le_mul ((hYpow m).2 i hi l hl) (hXY l hl j hj)
                  (norm_nonneg _) (by positivity)
            _ = (S.card : ℝ) * ((2 * R) ^ m * R * δ) := by simp
            _ ≤ 2 * ((2 * R) ^ m * R * δ) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
            _ = (2 * R) ^ (m + 1) * δ := by rw [pow_succ]; ring
        have hadd := add_le_add hterm1 hterm2
        refine hadd.trans_eq ?_
        push_cast; ring
  have htr : (X ^ (k + 1) - Y ^ (k + 1)).trace = ∑ i ∈ S, (X ^ (k + 1) - Y ^ (k + 1)) i i := by
    rw [Matrix.trace]
    exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ (hdiff k).1 i i hi).symm
  rw [htr]
  refine (norm_sum_le S _).trans ?_
  calc ∑ i ∈ S, ‖(X ^ (k + 1) - Y ^ (k + 1)) i i‖
      ≤ ∑ _i ∈ S, ((k + 1 : ℝ) * (2 * R) ^ k * δ) :=
        Finset.sum_le_sum fun i hi ↦ (hdiff k).2 i hi i hi
    _ = (S.card : ℝ) * ((k + 1 : ℝ) * (2 * R) ^ k * δ) := by simp
    _ ≤ 2 * ((k + 1 : ℝ) * (2 * R) ^ k * δ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = 2 * (k + 1 : ℝ) * (2 * R) ^ k * δ := by ring

/-- **4th-order imaginary-part cancellation bound**: for any Hermitian elementary perturbation `B`
supported on `{a, b}` with entries of norm `≤ 1`, if the unperturbed resolvent `G₀` has entries on
`{a, b}` bounded by `2` and has diagonal imaginary parts and off-diagonal entries on `{a, b}`
bounded by `β ≥ 0`, then for every `|t| ≤ 1 / 16` and every `k : ℕ`,
`|((B * G(t)) ^ (k + 1)).trace.im| ≤ (k + 1) * 16 ^ (k + 1) * β`. -/
theorem abs_im_trace_pow_elementary_perturbed_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (a b : n)
    (hBsupp : ∀ i j : n, B i j ≠ 0 → (i = a ∨ i = b) ∧ (j = a ∨ j = b))
    (hBnorm : ∀ i j : n, ‖B i j‖ ≤ 1)
    {z : ℂ} (hz : z.im ≠ 0) {β : ℝ} (hβ : 0 ≤ β)
    (hG0_norm : ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n),
      ‖Matrix.perturbedResolvent A B z 0 i j‖ ≤ 2)
    (hG0_im : ∀ i ∈ ({a, b} : Finset n), |(Matrix.perturbedResolvent A B z 0 i i).im| ≤ β)
    (hG0_off : ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n), i ≠ j →
      ‖Matrix.perturbedResolvent A B z 0 i j‖ ≤ β)
    {t : ℝ} (ht : |t| ≤ 1 / 16) (k : ℕ) :
    |((B * Matrix.perturbedResolvent A B z t) ^ (k + 1)).trace.im| ≤
      (k + 1 : ℝ) * 16 ^ (k + 1) * β := by
  set S : Finset n := {a, b}
  have hcard : S.card ≤ 2 := Finset.card_le_two
  set G0 := Matrix.perturbedResolvent A B z 0
  set Gt := Matrix.perturbedResolvent A B z t
  let M0 : Matrix n n ℂ := Matrix.of fun i j ↦
    if i = j ∧ i ∈ S then ((G0 i i).re : ℂ) else 0
  have hM0_herm : M0.IsHermitian := by
    ext i j
    simp only [M0, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h : i = j ∧ i ∈ S
    · rcases h with ⟨rfl, hi⟩; simp [hi]
    · have h' : ¬(j = i ∧ j ∈ S) := fun ⟨hji, hj⟩ ↦ h ⟨hji.symm, hji ▸ hj⟩
      simp [h, h']
  have hM0_norm (i j : n) : ‖M0 i j‖ ≤ 2 := by
    simp only [M0, Matrix.of_apply]
    split_ifs with h
    · rcases h with ⟨rfl, hi⟩
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm (G0 i i)).trans (hG0_norm i hi i hi)
    · simp
  have hdiff0 (i : n) (hi : i ∈ S) (j : n) (hj : j ∈ S) : ‖(G0 - M0) i j‖ ≤ β := by
    simp only [Matrix.sub_apply, M0, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [hi, and_self, ↓reduceIte]
      have hsub : G0 i i - ((G0 i i).re : ℂ) = ((G0 i i).im : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hG0_im i hi
    · simp only [hij, false_and, ↓reduceIte, sub_zero]
      exact hG0_off i hi j hj hij
  have hBM0_supp (i j : n) (hne : (B * M0) i j ≠ 0) : (i = a ∨ i = b) ∧ (j = a ∨ j = b) := by
    have hval : (B * M0) i j = if j ∈ S then B i j * ((G0 j j).re : ℂ) else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [M0]
      · intro l _ hlj; simp [M0, hlj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hval] at hne
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte] at hne
      have hBij : B i j ≠ 0 := left_ne_zero_of_mul hne
      exact hBsupp i j hBij
    · simp [hj] at hne
  have hBM0_norm (i j : n) : ‖(B * M0) i j‖ ≤ 2 := by
    have hval : (B * M0) i j = if j ∈ S then B i j * ((G0 j j).re : ℂ) else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [M0]
      · intro l _ hlj; simp [M0, hlj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hval]
    split_ifs with hj
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (hBnorm i j) ((Complex.abs_re_le_norm (G0 j j)).trans (hG0_norm j hj j hj))
        (abs_nonneg _) zero_le_one).trans (by norm_num)
    · simp
  have hM0B_supp (i j : n) (hne : (M0 * B) i j ≠ 0) : (i = a ∨ i = b) ∧ (j = a ∨ j = b) := by
    have hval : (M0 * B) i j = if i ∈ S then ((G0 i i).re : ℂ) * B i j else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [M0]
      · intro l _ hli; simp [M0, Ne.symm hli]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hval] at hne
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte] at hne
      exact hBsupp i j (right_ne_zero_of_mul hne)
    · simp [hi] at hne
  have hM0B_norm (i j : n) : ‖(M0 * B) i j‖ ≤ 2 := by
    have hval : (M0 * B) i j = if i ∈ S then ((G0 i i).re : ℂ) * B i j else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [M0]
      · intro l _ hli; simp [M0, Ne.symm hli]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hval]
    split_ifs with hi
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul ((Complex.abs_re_le_norm (G0 i i)).trans (hG0_norm i hi i hi))
        (hBnorm i j) (norm_nonneg _) (by positivity)).trans (by norm_num)
    · simp
  have huR : IsUnit ((1 : Matrix n n ℂ) + (t : ℂ) • (B * M0)) :=
    isUnit_one_add_block (B * M0) a b hBM0_supp hBM0_norm ht
  have huL : IsUnit ((1 : Matrix n n ℂ) + (t : ℂ) • (M0 * B)) :=
    isUnit_one_add_block (M0 * B) a b hM0B_supp hM0B_norm ht
  set U := (1 : Matrix n n ℂ) + (t : ℂ) • (B * M0)
  set V := (1 : Matrix n n ℂ) + (t : ℂ) • (M0 * B)
  have hU_conj : Uᴴ = V := by
    simp only [U, V, Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_mul, hM0_herm.eq, hB.eq]
  have hcomm : M0 * U = V * M0 := by
    simp only [U, V, mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc]
  set Mt := M0 * U⁻¹
  have hMt_eqL : Mt = V⁻¹ * M0 := by
    have hUd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp huR
    have hVd : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp huL
    calc Mt = V⁻¹ * (V * M0) * U⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul V hVd, Matrix.one_mul]
      _ = V⁻¹ * (M0 * U) * U⁻¹ := by rw [hcomm]
      _ = V⁻¹ * M0 * (U * U⁻¹) := by simp [Matrix.mul_assoc]
      _ = V⁻¹ * M0 := by rw [Matrix.mul_nonsing_inv U hUd, Matrix.mul_one]
  have hMt_herm : Mt.IsHermitian := by
    change Mtᴴ = Mt
    rw [Matrix.conjTranspose_mul, conjTranspose_inv_of_isUnit huR, hU_conj, hM0_herm.eq, ← hMt_eqL]
  have hMt_id : Mt = M0 - (t : ℂ) • (M0 * B * Mt) := by
    have hVd : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp huL
    have hVMt : V * Mt = M0 := by
      rw [hMt_eqL, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv V hVd, Matrix.one_mul]
    have hexp : Mt + (t : ℂ) • (M0 * B * Mt) = M0 := by
      simpa only [V, add_mul, Matrix.one_mul, Matrix.smul_mul] using hVMt
    exact eq_sub_of_add_eq hexp
  have hGt_id : Gt = G0 - (t : ℂ) • (G0 * B * Gt) := by
    have hAt : (A + t • B).IsHermitian := by
      rw [show t • B = (t : ℂ) • B by ext i j; simp [Complex.real_smul]]
      exact hA.add (by
        change ((t : ℂ) • B)ᴴ = (t : ℂ) • B
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hB.eq])
    have hu0 : IsUnit (A - z • 1) := hA.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz)
    have hut : IsUnit (A + t • B - z • 1) :=
      hAt.isUnit_sub_smul_one_of_im_ne_zero (by simpa using hz)
    have hmul0 : G0 * (A - z • 1) = 1 := by
      simp only [G0, Matrix.perturbedResolvent_def, zero_smul, add_zero]
      exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu0)
    have hmult : (A + t • B - z • 1) * Gt = 1 := by
      simp only [Gt, Matrix.perturbedResolvent_def]
      exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hut)
    have htB : t • B = (t : ℂ) • B := by ext i j; simp [Complex.real_smul]
    calc Gt = 1 * Gt := (Matrix.one_mul _).symm
      _ = G0 * (A - z • 1) * Gt := by rw [hmul0]
      _ = G0 * ((A + t • B - z • 1) - (t : ℂ) • B) * Gt := by congr 2; rw [htB]; abel
      _ = G0 * ((A + t • B - z • 1) * Gt) - (t : ℂ) • (G0 * B * Gt) := by
            simp [mul_sub, sub_mul, Matrix.mul_assoc]
      _ = G0 - (t : ℂ) • (G0 * B * Gt) := by rw [hmult, Matrix.mul_one]
  have hGt_block : ∀ i ∈ S, ∀ j ∈ S, ‖Gt i j‖ ≤ 4 :=
    norm_perturbedResolvent_block_le_of_elementary hA hB a b hBsupp hBnorm hz hG0_norm ht
  have hmul_B_le (P Q : Matrix n n ℂ) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
      (hP : ∀ i ∈ S, ∀ k ∈ S, ‖P i k‖ ≤ p) (hQ : ∀ l ∈ S, ∀ j ∈ S, ‖Q l j‖ ≤ q)
      (i : n) (hi : i ∈ S) (j : n) (hj : j ∈ S) :
      ‖(P * B * Q) i j‖ ≤ 4 * p * q := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    have hrow : ∑ k : n, P i k * (B * Q) k j = ∑ k ∈ S, P i k * (B * Q) k j := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ ?_).symm
      have hBk : (B * Q) k j = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun l _ ↦ by
          by_cases hBkl : B k l = 0
          · simp [hBkl]
          · exfalso; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hk
            exact hk (hBsupp k l hBkl).1
      rw [hBk, mul_zero]
    rw [hrow]
    refine (norm_sum_le S _).trans ?_
    calc ∑ k ∈ S, ‖P i k * (B * Q) k j‖
        ≤ ∑ _k ∈ S, (p * (2 * q)) := Finset.sum_le_sum fun k hk ↦ by
          rw [norm_mul]
          refine mul_le_mul (hP i hi k hk) ?_ (norm_nonneg _) hp
          rw [Matrix.mul_apply]
          have hcol : ∑ l : n, B k l * Q l j = ∑ l ∈ S, B k l * Q l j := by
            refine (Finset.sum_subset (Finset.subset_univ S) fun l _ hl ↦ ?_).symm
            by_cases hBkl : B k l = 0
            · simp [hBkl]
            · exfalso; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hl
              exact hl (hBsupp k l hBkl).2
          rw [hcol]
          refine (norm_sum_le S _).trans ?_
          calc ∑ l ∈ S, ‖B k l * Q l j‖
              ≤ ∑ _l ∈ S, q := Finset.sum_le_sum fun l hl ↦ by
                rw [norm_mul]
                exact (mul_le_mul (hBnorm k l) (hQ l hl j hj) (norm_nonneg _) zero_le_one).trans
                  (by rw [one_mul])
            _ = (S.card : ℝ) * q := by simp
            _ ≤ 2 * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hq
      _ = (S.card : ℝ) * (p * (2 * q)) := by simp
      _ ≤ 2 * (p * (2 * q)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 4 * p * q := by ring
  have hMt_block : ∀ i ∈ S, ∀ j ∈ S, ‖Mt i j‖ ≤ 4 := by
    set MM : ℝ := S.sup' ⟨a, by simp [S]⟩ fun i ↦ S.sup' ⟨a, by simp [S]⟩ fun j ↦ ‖Mt i j‖
    have hMM_ge (i : n) (hi : i ∈ S) (j : n) (hj : j ∈ S) : ‖Mt i j‖ ≤ MM :=
      (Finset.le_sup' (fun j ↦ ‖Mt i j‖) hj).trans
        (Finset.le_sup' (fun i ↦ S.sup' ⟨a, by simp [S]⟩ fun j ↦ ‖Mt i j‖) hi)
    have hMM_nn : 0 ≤ MM := (norm_nonneg (Mt a a)).trans (hMM_ge a (by simp [S]) a (by simp [S]))
    have hMM_le : MM ≤ 2 + |t| * (4 * 2 * MM) := by
      refine Finset.sup'_le _ _ fun i hi ↦ Finset.sup'_le _ _ fun j hj ↦ ?_
      have h1 := congrFun (congrFun hMt_id i) j
      rw [h1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      refine (norm_sub_le _ _).trans (add_le_add (hM0_norm i j) ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (hmul_B_le M0 Mt (by positivity) hMM_nn (fun u _ v _ ↦ hM0_norm u v) hMM_ge i hi j hj)
        (abs_nonneg t)
    have hMM4 : MM ≤ 4 := by nlinarith
    exact fun i hi j hj ↦ (hMM_ge i hi j hj).trans hMM4
  have hdiff_block : ∀ i ∈ S, ∀ j ∈ S, ‖(Gt - Mt) i j‖ ≤ 4 * β := by
    have hsub_id : Gt - Mt =
        (G0 - M0) - (t : ℂ) • ((G0 - M0) * B * Gt) - (t : ℂ) • (M0 * B * (Gt - Mt)) := by
      calc Gt - Mt
          = (G0 - (t : ℂ) • (G0 * B * Gt)) - (M0 - (t : ℂ) • (M0 * B * Mt)) := by
            rw [← hGt_id, ← hMt_id]
        _ = (G0 - M0) - (t : ℂ) • (G0 * B * Gt - M0 * B * Mt) := by
            rw [smul_sub]; abel
        _ = (G0 - M0) - (t : ℂ) • ((G0 - M0) * B * Gt + M0 * B * (Gt - Mt)) := by
            congr 2; noncomm_ring
        _ = (G0 - M0) - (t : ℂ) • ((G0 - M0) * B * Gt) - (t : ℂ) • (M0 * B * (Gt - Mt)) := by
            rw [smul_add]; abel
    set D : ℝ := S.sup' ⟨a, by simp [S]⟩ fun i ↦ S.sup' ⟨a, by simp [S]⟩ fun j ↦ ‖(Gt - Mt) i j‖
    have hD_ge (i : n) (hi : i ∈ S) (j : n) (hj : j ∈ S) : ‖(Gt - Mt) i j‖ ≤ D :=
      (Finset.le_sup' (fun j ↦ ‖(Gt - Mt) i j‖) hj).trans
        (Finset.le_sup' (fun i ↦ S.sup' ⟨a, by simp [S]⟩ fun j ↦ ‖(Gt - Mt) i j‖) hi)
    have hD_nn : 0 ≤ D :=
      (norm_nonneg ((Gt - Mt) a a)).trans (hD_ge a (by simp [S]) a (by simp [S]))
    have hD_le : D ≤ β + |t| * (4 * β * 4) + |t| * (4 * 2 * D) := by
      refine Finset.sup'_le _ _ fun i hi ↦ Finset.sup'_le _ _ fun j hj ↦ ?_
      have h1 := congrFun (congrFun hsub_id i) j
      rw [h1, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
        (add_le_add (hdiff0 i hi j hj) ?_)) ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (hmul_B_le (G0 - M0) Gt hβ (by positivity) hdiff0 hGt_block i hi j hj) (abs_nonneg t)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (hmul_B_le M0 (Gt - Mt) (by positivity) hD_nn
            (fun u _ v _ ↦ hM0_norm u v) hD_ge i hi j hj)
          (abs_nonneg t)
    have hD4 : D ≤ 4 * β := by nlinarith
    exact fun i hi j hj ↦ (hD_ge i hi j hj).trans hD4
  have hBmul_supp (Q : Matrix n n ℂ) (i j : n) (hi : i ∉ S) : (B * Q) i j = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by
      by_cases hBil : B i l = 0
      · simp [hBil]
      · exfalso; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
        exact hi (hBsupp i l hBil).1
  have hBmul_norm (Q : Matrix n n ℂ) {q : ℝ} (hq : 0 ≤ q) (hQ : ∀ l ∈ S, ∀ j ∈ S, ‖Q l j‖ ≤ q)
      (i : n) (_hi : i ∈ S) (j : n) (hj : j ∈ S) : ‖(B * Q) i j‖ ≤ 2 * q := by
    rw [Matrix.mul_apply]
    have hsum : ∑ l : n, B i l * Q l j = ∑ l ∈ S, B i l * Q l j := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun l _ hl ↦ ?_).symm
      by_cases hBil : B i l = 0
      · simp [hBil]
      · exfalso; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hl
        exact hl (hBsupp i l hBil).2
    rw [hsum]
    refine (norm_sum_le S _).trans ?_
    calc ∑ l ∈ S, ‖B i l * Q l j‖
        ≤ ∑ _l ∈ S, q := Finset.sum_le_sum fun l hl ↦ by
          rw [norm_mul]
          exact (mul_le_mul (hBnorm i l) (hQ l hl j hj) (norm_nonneg _) zero_le_one).trans
            (by rw [one_mul])
      _ = (S.card : ℝ) * q := by simp
      _ ≤ 2 * q := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hq
  have him_zero : ((B * Mt) ^ (k + 1)).trace.im = 0 :=
    im_trace_pow_mul_eq_zero_of_isHermitian hMt_herm hB (k + 1)
  have him_eq : ((B * Gt) ^ (k + 1)).trace.im =
      (((B * Gt) ^ (k + 1) - (B * Mt) ^ (k + 1)).trace).im := by
    rw [Matrix.trace_sub, Complex.sub_im, him_zero, sub_zero]
  rw [him_eq]
  refine (Complex.abs_im_le_norm _).trans ?_
  have htr := norm_sub_pow_mul_block_le (B * Gt) (B * Mt) a b
    (hBmul_supp Gt) (hBmul_supp Mt) (by positivity : (0 : ℝ) ≤ 8) (by positivity : 0 ≤ 8 * β)
    (fun i hi j hj ↦ (hBmul_norm Gt (by positivity) hGt_block i hi j hj).trans_eq (by norm_num))
    (fun i hi j hj ↦ (hBmul_norm Mt (by positivity) hMt_block i hi j hj).trans_eq (by norm_num))
    (fun i hi j hj ↦ by
      rw [← mul_sub]
      exact (hBmul_norm (Gt - Mt) (by positivity) hdiff_block i hi j hj).trans_eq (by ring))
    k
  refine htr.trans_eq ?_
  rw [show (2 : ℝ) * 8 = 16 by norm_num, pow_succ]
  ring

/-! ### Faà di Bruno derivatives and Taylor remainder bounds -/

/-- Global uniform bound on derivatives of orders `1..4` of `gueEdgeCut`. -/
def edgeCutoffDerivMax : ℝ :=
  1 + max (Classical.choose (exists_bound_iterDeriv_gueEdgeCut 1))
    (max (Classical.choose (exists_bound_iterDeriv_gueEdgeCut 2))
      (max (Classical.choose (exists_bound_iterDeriv_gueEdgeCut 3))
        (Classical.choose (exists_bound_iterDeriv_gueEdgeCut 4))))

/-- Positivity of `edgeCutoffDerivMax`. -/
theorem edgeCutoffDerivMax_pos : 0 < edgeCutoffDerivMax := by
  have h1 := (Classical.choose_spec (exists_bound_iterDeriv_gueEdgeCut 1)).1
  have hmax : 0 ≤ max (Classical.choose (exists_bound_iterDeriv_gueEdgeCut 1))
      (max (Classical.choose (exists_bound_iterDeriv_gueEdgeCut 2))
        (max (Classical.choose (exists_bound_iterDeriv_gueEdgeCut 3))
          (Classical.choose (exists_bound_iterDeriv_gueEdgeCut 4)))) :=
    le_max_of_le_left h1
  unfold edgeCutoffDerivMax
  linarith

/-- Uniform bound on `|iteratedDeriv m gueEdgeCut x|` for `m = 1, 2, 3, 4`. -/
theorem abs_iteratedDeriv_edgeCutoff_le (x : ℝ) :
    |deriv gueEdgeCut x| ≤ edgeCutoffDerivMax ∧
    |iteratedDeriv 2 gueEdgeCut x| ≤ edgeCutoffDerivMax ∧
    |iteratedDeriv 3 gueEdgeCut x| ≤ edgeCutoffDerivMax ∧
    |iteratedDeriv 4 gueEdgeCut x| ≤ edgeCutoffDerivMax := by
  set c1 := Classical.choose (exists_bound_iterDeriv_gueEdgeCut 1)
  set c2 := Classical.choose (exists_bound_iterDeriv_gueEdgeCut 2)
  set c3 := Classical.choose (exists_bound_iterDeriv_gueEdgeCut 3)
  set c4 := Classical.choose (exists_bound_iterDeriv_gueEdgeCut 4)
  have h1 : |deriv gueEdgeCut x| ≤ c1 := by
    rw [← iteratedDeriv_one]
    exact (Classical.choose_spec (exists_bound_iterDeriv_gueEdgeCut 1)).2 x
  have h2 : |iteratedDeriv 2 gueEdgeCut x| ≤ c2 :=
    (Classical.choose_spec (exists_bound_iterDeriv_gueEdgeCut 2)).2 x
  have h3 : |iteratedDeriv 3 gueEdgeCut x| ≤ c3 :=
    (Classical.choose_spec (exists_bound_iterDeriv_gueEdgeCut 3)).2 x
  have h4 : |iteratedDeriv 4 gueEdgeCut x| ≤ c4 :=
    (Classical.choose_spec (exists_bound_iterDeriv_gueEdgeCut 4)).2 x
  have hdef : edgeCutoffDerivMax = 1 + max c1 (max c2 (max c3 c4)) := rfl
  have hm1 : c1 ≤ max c1 (max c2 (max c3 c4)) := le_max_left _ _
  have hm2 : c2 ≤ max c1 (max c2 (max c3 c4)) := le_max_of_le_right (le_max_left _ _)
  have hm3 : c3 ≤ max c1 (max c2 (max c3 c4)) :=
    le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hm4 : c4 ≤ max c1 (max c2 (max c3 c4)) :=
    le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  rw [hdef]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma hasDerivAt_iteratedDeriv_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t := by
  have hd : DifferentiableAt ℝ (iteratedDeriv k f) t :=
    ((hf.of_le (by simp)).differentiable_iteratedDeriv' k).differentiableAt
  rw [iteratedDeriv_succ]
  exact hd.hasDerivAt

/-- Explicit Faà di Bruno derivatives of orders `1..4` for `φ ∘ g` when `φ, g ∈ C^∞(ℝ, ℝ)`. -/
theorem faaDiBruno_four {φ g : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    deriv (fun s ↦ φ (g s)) t = deriv φ (g t) * deriv g t ∧
    iteratedDeriv 2 (fun s ↦ φ (g s)) t =
      iteratedDeriv 2 φ (g t) * deriv g t ^ 2 + deriv φ (g t) * iteratedDeriv 2 g t ∧
    iteratedDeriv 3 (fun s ↦ φ (g s)) t =
      iteratedDeriv 3 φ (g t) * deriv g t ^ 3 +
        3 * iteratedDeriv 2 φ (g t) * deriv g t * iteratedDeriv 2 g t +
        deriv φ (g t) * iteratedDeriv 3 g t ∧
    iteratedDeriv 4 (fun s ↦ φ (g s)) t =
      iteratedDeriv 4 φ (g t) * deriv g t ^ 4 +
        6 * iteratedDeriv 3 φ (g t) * deriv g t ^ 2 * iteratedDeriv 2 g t +
        3 * iteratedDeriv 2 φ (g t) * iteratedDeriv 2 g t ^ 2 +
        4 * iteratedDeriv 2 φ (g t) * deriv g t * iteratedDeriv 3 g t +
        deriv φ (g t) * iteratedDeriv 4 g t := by
  have hdφ (k : ℕ) (x : ℝ) : HasDerivAt (iteratedDeriv k φ) (iteratedDeriv (k + 1) φ x) x :=
    hasDerivAt_iteratedDeriv_of_contDiff hφ k x
  have hdg (k : ℕ) (x : ℝ) : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g x) x :=
    hasDerivAt_iteratedDeriv_of_contDiff hg k x
  have hdg0 (x : ℝ) : HasDerivAt g (deriv g x) x := by
    simpa [iteratedDeriv_zero, iteratedDeriv_one] using hdg 0 x
  have hdg1 (x : ℝ) : HasDerivAt (deriv g) (iteratedDeriv 2 g x) x := by
    simpa [iteratedDeriv_one] using hdg 1 x
  have hdg2 (x : ℝ) : HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g x) x := hdg 2 x
  have hdg3 (x : ℝ) : HasDerivAt (iteratedDeriv 3 g) (iteratedDeriv 4 g x) x := hdg 3 x
  have hcφ1 (x : ℝ) : HasDerivAt (fun s ↦ deriv φ (g s))
      (iteratedDeriv 2 φ (g x) * deriv g x) x := by
    have := (hdφ 1 (g x)).comp x (hdg0 x)
    simpa [iteratedDeriv_one, Function.comp_def] using this
  have hcφ2 (x : ℝ) : HasDerivAt (fun s ↦ iteratedDeriv 2 φ (g s))
      (iteratedDeriv 3 φ (g x) * deriv g x) x := (hdφ 2 (g x)).comp x (hdg0 x)
  have hcφ3 (x : ℝ) : HasDerivAt (fun s ↦ iteratedDeriv 3 φ (g s))
      (iteratedDeriv 4 φ (g x) * deriv g x) x := (hdφ 3 (g x)).comp x (hdg0 x)
  have h1 : ∀ x, deriv (fun s ↦ φ (g s)) x = deriv φ (g x) * deriv g x := fun x ↦ by
    have := (hdφ 0 (g x)).comp x (hdg0 x)
    simpa [iteratedDeriv_zero, iteratedDeriv_one, Function.comp_def] using this.deriv
  have h2 : ∀ x, iteratedDeriv 2 (fun s ↦ φ (g s)) x =
      iteratedDeriv 2 φ (g x) * deriv g x ^ 2 + deriv φ (g x) * iteratedDeriv 2 g x := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext h1]
    have hd := (hcφ1 x).fun_mul (hdg1 x)
    rw [hd.deriv]; ring
  have h3 : ∀ x, iteratedDeriv 3 (fun s ↦ φ (g s)) x =
      iteratedDeriv 3 φ (g x) * deriv g x ^ 3 +
        3 * iteratedDeriv 2 φ (g x) * deriv g x * iteratedDeriv 2 g x +
        deriv φ (g x) * iteratedDeriv 3 g x := fun x ↦ by
    rw [iteratedDeriv_succ, funext h2]
    have hta := (hcφ2 x).fun_mul ((hdg1 x).fun_pow 2)
    have htb := (hcφ1 x).fun_mul (hdg2 x)
    rw [(hta.fun_add htb).deriv]; ring
  have h4 : iteratedDeriv 4 (fun s ↦ φ (g s)) t =
      iteratedDeriv 4 φ (g t) * deriv g t ^ 4 +
        6 * iteratedDeriv 3 φ (g t) * deriv g t ^ 2 * iteratedDeriv 2 g t +
        3 * iteratedDeriv 2 φ (g t) * iteratedDeriv 2 g t ^ 2 +
        4 * iteratedDeriv 2 φ (g t) * deriv g t * iteratedDeriv 3 g t +
        deriv φ (g t) * iteratedDeriv 4 g t := by
    rw [iteratedDeriv_succ, funext h3]
    have hta := (hcφ3 t).fun_mul ((hdg1 t).fun_pow 3)
    have htb := (((hcφ2 t).const_mul 3).fun_mul (hdg1 t)).fun_mul (hdg2 t)
    have htc := (hcφ1 t).fun_mul (hdg3 t)
    rw [((hta.fun_add htb).fun_add htc).deriv]; ring
  exact ⟨h1 t, h2 t, h3 t, h4⟩

private lemma abs_sub_le_mul_of_abs_deriv_le {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {r M : ℝ} (hM : ∀ s ∈ Set.Icc (-r) r, |deriv f s| ≤ M) {t : ℝ} (ht : |t| ≤ r) :
    |f t - f 0| ≤ M * |t| := by
  have ht_mem : t ∈ Set.Icc (-r) r := abs_le.mp ht
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-r) r := by
    have hr : 0 ≤ r := (abs_nonneg t).trans ht
    exact ⟨by linarith, hr⟩
  have hbound := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hf s).hasDerivAt.hasDerivWithinAt)
    (fun s hs ↦ by simpa [Real.norm_eq_abs] using hM s hs) h0_mem ht_mem
  simpa [Real.norm_eq_abs, sub_zero] using hbound

/-- Order-2 Taylor remainder bound for smooth functions on `[-r, r]`. -/
theorem abs_sub_taylor2_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {r M : ℝ}
    (hM : ∀ s ∈ Set.Icc (-r) r, |iteratedDeriv 2 f s| ≤ M) {t : ℝ} (ht : |t| ≤ r) :
    |f t - (f 0 + deriv f 0 * t)| ≤ M * t ^ 2 := by
  have hg1_hd (s : ℝ) : HasDerivAt (fun u ↦ deriv f u - deriv f 0) (iteratedDeriv 2 f s) s := by
    have h1 := hasDerivAt_iteratedDeriv_of_contDiff hf 1 s
    rw [iteratedDeriv_one] at h1
    simpa [sub_zero] using h1.fun_sub (hasDerivAt_const s (deriv f 0))
  have hg1_bd (s : ℝ) (hs : s ∈ Set.Icc (-|t|) |t|) :
      |deriv f s - deriv f 0| ≤ M * |t| := by
    have hs_abs : |s| ≤ |t| := abs_le.mpr hs
    have hM_sub : ∀ u ∈ Set.Icc (-|t|) |t|, |deriv (fun v ↦ deriv f v - deriv f 0) u| ≤ M :=
      fun u hu ↦ by
        rw [(hg1_hd u).deriv]
        exact hM u (abs_le.mp ((abs_le.mpr hu).trans ht))
    have h1 := abs_sub_le_mul_of_abs_deriv_le (fun u ↦ (hg1_hd u).differentiableAt) hM_sub hs_abs
    simp only [sub_self, sub_zero] at h1
    have hMnn : 0 ≤ M := (abs_nonneg (iteratedDeriv 2 f 0)).trans
      (hM 0 ⟨by linarith [(abs_nonneg t).trans ht], (abs_nonneg t).trans ht⟩)
    exact h1.trans (mul_le_mul_of_nonneg_left hs_abs hMnn)
  have hg0_hd (s : ℝ) :
      HasDerivAt (fun u ↦ f u - f 0 - deriv f 0 * u) (deriv f s - deriv f 0) s := by
    have hd := (((hf.differentiable (by simp) s).hasDerivAt).fun_sub
      (hasDerivAt_const s (f 0))).fun_sub ((hasDerivAt_id s).const_mul (deriv f 0))
    simpa [sub_zero, mul_one] using hd
  have h2 := abs_sub_le_mul_of_abs_deriv_le (fun u ↦ (hg0_hd u).differentiableAt)
    (r := |t|) (M := M * |t|) (fun s hs ↦ by rw [(hg0_hd s).deriv]; exact hg1_bd s hs) le_rfl
  simpa only [mul_zero, sub_self, sub_zero, sub_sub, mul_assoc, ← sq, sq_abs] using h2

/-- Order-4 Taylor remainder bound for smooth functions on `[-r, r]`. -/
theorem abs_sub_taylor4_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {r M : ℝ}
    (hM : ∀ s ∈ Set.Icc (-r) r, |iteratedDeriv 4 f s| ≤ M) {t : ℝ} (ht : |t| ≤ r) :
    |f t - (f 0 + deriv f 0 * t + iteratedDeriv 2 f 0 * t ^ 2 / 2 +
        iteratedDeriv 3 f 0 * t ^ 3 / 6)| ≤ M * t ^ 4 := by
  have hMnn : 0 ≤ M := (abs_nonneg (iteratedDeriv 4 f 0)).trans
    (hM 0 ⟨by linarith [(abs_nonneg t).trans ht], (abs_nonneg t).trans ht⟩)
  let g3 (s : ℝ) : ℝ := iteratedDeriv 3 f s - iteratedDeriv 3 f 0
  let g2 (s : ℝ) : ℝ := iteratedDeriv 2 f s - iteratedDeriv 2 f 0 - iteratedDeriv 3 f 0 * s
  let g1 (s : ℝ) : ℝ := deriv f s - deriv f 0 - iteratedDeriv 2 f 0 * s -
      iteratedDeriv 3 f 0 * s ^ 2 / 2
  let g0 (s : ℝ) : ℝ := f s - f 0 - deriv f 0 * s - iteratedDeriv 2 f 0 * s ^ 2 / 2 -
      iteratedDeriv 3 f 0 * s ^ 3 / 6
  have hg3_hd (s : ℝ) : HasDerivAt g3 (iteratedDeriv 4 f s) s := by
    have hd := (hasDerivAt_iteratedDeriv_of_contDiff hf 3 s).fun_sub
      (hasDerivAt_const s (iteratedDeriv 3 f 0))
    simpa [g3, sub_zero] using hd
  have hg2_hd (s : ℝ) : HasDerivAt g2 (g3 s) s := by
    have hd := ((hasDerivAt_iteratedDeriv_of_contDiff hf 2 s).fun_sub
      (hasDerivAt_const s (iteratedDeriv 2 f 0))).fun_sub
      ((hasDerivAt_id s).const_mul (iteratedDeriv 3 f 0))
    simpa [g2, g3, sub_zero, mul_one] using hd
  have hg1_hd (s : ℝ) : HasDerivAt g1 (g2 s) s := by
    have h1 := hasDerivAt_iteratedDeriv_of_contDiff hf 1 s
    rw [iteratedDeriv_one] at h1
    have hd := ((h1.fun_sub (hasDerivAt_const s (deriv f 0))).fun_sub
      ((hasDerivAt_id s).const_mul (iteratedDeriv 2 f 0))).fun_sub
      ((((hasDerivAt_id s).fun_pow 2).const_mul (iteratedDeriv 3 f 0)).div_const 2)
    have hval : iteratedDeriv (1 + 1) f s - 0 - iteratedDeriv 2 f 0 * 1 -
        iteratedDeriv 3 f 0 * ((2 : ℕ) * s ^ (2 - 1) * 1) / 2 = g2 s := by
      dsimp only [g2]; norm_num; ring
    exact hd.congr_deriv hval
  have hg0_hd (s : ℝ) : HasDerivAt g0 (g1 s) s := by
    have h0 := (hf.differentiable (by simp) s).hasDerivAt
    have hd := (((h0.fun_sub (hasDerivAt_const s (f 0))).fun_sub
      ((hasDerivAt_id s).const_mul (deriv f 0))).fun_sub
      ((((hasDerivAt_id s).fun_pow 2).const_mul (iteratedDeriv 2 f 0)).div_const 2)).fun_sub
      ((((hasDerivAt_id s).fun_pow 3).const_mul (iteratedDeriv 3 f 0)).div_const 6)
    have hval : deriv f s - 0 - deriv f 0 * 1 -
        iteratedDeriv 2 f 0 * ((2 : ℕ) * s ^ (2 - 1) * 1) / 2 -
        iteratedDeriv 3 f 0 * ((3 : ℕ) * s ^ (3 - 1) * 1) / 6 = g1 s := by
      dsimp only [g1]; norm_num; ring
    exact hd.congr_deriv hval
  have hg3_bd (s : ℝ) (hs : s ∈ Set.Icc (-|t|) |t|) : |g3 s| ≤ M * |t| := by
    have h1 := abs_sub_le_mul_of_abs_deriv_le (fun u ↦ (hg3_hd u).differentiableAt)
      (r := |t|) (M := M)
      (fun u hu ↦ by
        rw [(hg3_hd u).deriv]
        exact hM u (abs_le.mp ((abs_le.mpr hu).trans ht))) (abs_le.mpr hs)
    have h0 : g3 0 = 0 := by simp [g3]
    rw [h0, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hs) hMnn)
  have hg2_bd (s : ℝ) (hs : s ∈ Set.Icc (-|t|) |t|) : |g2 s| ≤ M * |t| ^ 2 := by
    have h1 := abs_sub_le_mul_of_abs_deriv_le (fun u ↦ (hg2_hd u).differentiableAt)
      (r := |t|) (M := M * |t|)
      (fun u hu ↦ by rw [(hg2_hd u).deriv]; exact hg3_bd u hu) (abs_le.mpr hs)
    have h0 : g2 0 = 0 := by simp [g2]
    rw [h0, sub_zero] at h1
    exact h1.trans (by
      rw [mul_assoc, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_le.mpr hs) (abs_nonneg t))
        hMnn)
  have hg1_bd (s : ℝ) (hs : s ∈ Set.Icc (-|t|) |t|) : |g1 s| ≤ M * |t| ^ 3 := by
    have h1 := abs_sub_le_mul_of_abs_deriv_le (fun u ↦ (hg1_hd u).differentiableAt)
      (r := |t|) (M := M * |t| ^ 2)
      (fun u hu ↦ by rw [(hg1_hd u).deriv]; exact hg2_bd u hu) (abs_le.mpr hs)
    have h0 : g1 0 = 0 := by simp [g1]
    rw [h0, sub_zero] at h1
    exact h1.trans (by
      rw [mul_assoc, pow_succ]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (abs_le.mpr hs) (sq_nonneg |t|)) hMnn)
  have hg0_bd := abs_sub_le_mul_of_abs_deriv_le (fun u ↦ (hg0_hd u).differentiableAt)
    (r := |t|) (M := M * |t| ^ 3)
    (fun u hu ↦ by rw [(hg0_hd u).deriv]; exact hg1_bd u hu) le_rfl
  have h0 : g0 0 = 0 := by simp [g0]
  rw [h0, sub_zero] at hg0_bd
  have heq : g0 t = f t - (f 0 + deriv f 0 * t + iteratedDeriv 2 f 0 * t ^ 2 / 2 +
      iteratedDeriv 3 f 0 * t ^ 3 / 6) := by dsimp only [g0]; ring
  rw [← heq]
  refine hg0_bd.trans_eq ?_
  have hpow4 : |t| ^ 4 = t ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  rw [mul_assoc, ← pow_succ, hpow4]

/-- Smoothness (`C^∞`) of `t ↦ gueEdgeCut (smoothedCount (A + t • B) E₁ E₂ η)`. -/
theorem contDiff_edgeCutoff_smoothedCount_perturbed {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (E₁ E₂ : ℝ)
    {η : ℝ} (hη : η ≠ 0) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ gueEdgeCut (smoothedCount (A + t • B) E₁ E₂ η)) :=
  contDiff_gueEdgeCut.comp (contDiff_smoothedCount_perturbed hA hB E₁ E₂ hη)

/-- Uniform bound on derivatives of orders `1..4` of
`t ↦ gueEdgeCut (smoothedCount (A + t • B) E₁ E₂ η)` for `|t| ≤ 1 / 16`, scaling linearly in `β`.
-/
theorem abs_iteratedDeriv_edgeCutoff_smoothedCount_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (a b : n)
    (hBsupp : ∀ i j : n, B i j ≠ 0 → (i = a ∨ i = b) ∧ (j = a ∨ j = b))
    (hBnorm : ∀ i j : n, ‖B i j‖ ≤ 1)
    (E₁ E₂ : ℝ) {η : ℝ} (hη : η ≠ 0) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hG0_norm : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n),
        ‖Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0 i j‖ ≤ 2)
    (hG0_im : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset n),
        |(Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0 i i).im| ≤ β)
    (hG0_off : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n), i ≠ j →
        ‖Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0 i j‖ ≤ β)
    {t : ℝ} (ht : |t| ≤ 1 / 16) :
    let F := fun s : ℝ ↦ gueEdgeCut (smoothedCount (A + s • B) E₁ E₂ η)
    |deriv F t| ≤ 32 * edgeCutoffDerivMax * β ∧
    |iteratedDeriv 2 F t| ≤ 2048 * edgeCutoffDerivMax * β ∧
    |iteratedDeriv 3 F t| ≤ 200000 * edgeCutoffDerivMax * β ∧
    |iteratedDeriv 4 F t| ≤ 500000000 * edgeCutoffDerivMax * β := by
  set g := fun s : ℝ ↦ smoothedCount (A + s • B) E₁ E₂ η
  have hg_cd : ContDiff ℝ ∞ g := contDiff_smoothedCount_perturbed hA hB E₁ E₂ hη
  have hpi : (Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hg_bd (k : ℕ) :
      |iteratedDeriv (k + 1) g t| ≤
        2 * (k.factorial : ℝ) * (k + 1 : ℝ) * 16 ^ (k + 1) * β := by
    rw [iteratedDeriv_smoothedCount_perturbed hA hB E₁ E₂ hη k t, abs_mul, abs_div, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_pos Real.pi_pos]
    have hE₁ := abs_im_trace_pow_elementary_perturbed_le hA hB a b hBsupp hBnorm
      (z := (E₁ : ℂ) + (η : ℂ) * I) (by simp [hη]) hβ
      (hG0_norm E₁ (by simp)) (hG0_im E₁ (by simp)) (hG0_off E₁ (by simp)) ht k
    have hE₂ := abs_im_trace_pow_elementary_perturbed_le hA hB a b hBsupp hBnorm
      (z := (E₂ : ℂ) + (η : ℂ) * I) (by simp [hη]) hβ
      (hG0_norm E₂ (by simp)) (hG0_im E₂ (by simp)) (hG0_off E₂ (by simp)) ht k
    have hdiff : |((B * Matrix.perturbedResolvent A B ((E₂ : ℂ) + (η : ℂ) * I) t) ^
          (k + 1)).trace.im -
        ((B * Matrix.perturbedResolvent A B ((E₁ : ℂ) + (η : ℂ) * I) t) ^
          (k + 1)).trace.im| ≤ 2 * ((k + 1 : ℝ) * 16 ^ (k + 1) * β) := by
      calc _ ≤ _ + _ := abs_sub _ _
        _ ≤ _ + _ := add_le_add hE₂ hE₁
        _ = 2 * ((k + 1 : ℝ) * 16 ^ (k + 1) * β) := by ring
    have hfac : (k.factorial : ℝ) / Real.pi ≤ (k.factorial : ℝ) := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hpi
    calc (k.factorial : ℝ) / Real.pi * _
        ≤ (k.factorial : ℝ) * (2 * ((k + 1 : ℝ) * 16 ^ (k + 1) * β)) :=
          mul_le_mul hfac hdiff (abs_nonneg _) (Nat.cast_nonneg _)
      _ = 2 * (k.factorial : ℝ) * (k + 1 : ℝ) * 16 ^ (k + 1) * β := by ring
  have hg1 : |deriv g t| ≤ 32 * β := by
    have h := hg_bd 0; rw [iteratedDeriv_one] at h; norm_num at h; exact h
  have hg2 : |iteratedDeriv 2 g t| ≤ 1024 * β := by
    have h := hg_bd 1; norm_num at h; exact h
  have hg3 : |iteratedDeriv 3 g t| ≤ 49152 * β := by
    have h := hg_bd 2; norm_num [Nat.factorial] at h; exact h
  have hg4 : |iteratedDeriv 4 g t| ≤ 3145728 * β := by
    have h := hg_bd 3; norm_num [Nat.factorial] at h; exact h
  have ⟨hφ1, hφ2, hφ3, hφ4⟩ := abs_iteratedDeriv_edgeCutoff_le (g t)
  have ⟨hf1, hf2, hf3, hf4⟩ := faaDiBruno_four contDiff_gueEdgeCut hg_cd t
  have hMpos : 0 ≤ edgeCutoffDerivMax := edgeCutoffDerivMax_pos.le
  have hβ2 : β ^ 2 ≤ β := by rw [sq]; exact mul_le_of_le_one_right hβ hβ1
  have hβ3 : β ^ 3 ≤ β := by
    rw [pow_succ]; exact (mul_le_of_le_one_right (sq_nonneg β) hβ1).trans hβ2
  have hβ4 : β ^ 4 ≤ β := by
    rw [pow_succ]; exact (mul_le_of_le_one_right (pow_nonneg hβ 3) hβ1).trans hβ3
  have hMβ : 0 ≤ edgeCutoffDerivMax * β := mul_nonneg hMpos hβ
  have hsq1 : |deriv g t| ^ 2 ≤ 1024 * β :=
    (pow_le_pow_left₀ (abs_nonneg _) hg1 2).trans (by
      calc (32 * β) ^ 2 = 1024 * β ^ 2 := by ring
        _ ≤ 1024 * β := mul_le_mul_of_nonneg_left hβ2 (by norm_num))
  have hcb1 : |deriv g t| ^ 3 ≤ 32768 * β :=
    (pow_le_pow_left₀ (abs_nonneg _) hg1 3).trans (by
      calc (32 * β) ^ 3 = 32768 * β ^ 3 := by ring
        _ ≤ 32768 * β := mul_le_mul_of_nonneg_left hβ3 (by norm_num))
  have hq1 : |deriv g t| ^ 4 ≤ 1048576 * β :=
    (pow_le_pow_left₀ (abs_nonneg _) hg1 4).trans (by
      calc (32 * β) ^ 4 = 1048576 * β ^ 4 := by ring
        _ ≤ 1048576 * β := mul_le_mul_of_nonneg_left hβ4 (by norm_num))
  have hsq2 : |iteratedDeriv 2 g t| ^ 2 ≤ 1048576 * β :=
    (pow_le_pow_left₀ (abs_nonneg _) hg2 2).trans (by
      calc (1024 * β) ^ 2 = 1048576 * β ^ 2 := by ring
        _ ≤ 1048576 * β := mul_le_mul_of_nonneg_left hβ2 (by norm_num))
  have hprod12 : |deriv g t| * |iteratedDeriv 2 g t| ≤ 32768 * β :=
    (mul_le_mul hg1 hg2 (abs_nonneg _) (by positivity)).trans (by
      calc (32 * β) * (1024 * β) = 32768 * β ^ 2 := by ring
        _ ≤ 32768 * β := mul_le_mul_of_nonneg_left hβ2 (by norm_num))
  have hprod112 : |deriv g t| ^ 2 * |iteratedDeriv 2 g t| ≤ 1048576 * β :=
    (mul_le_mul hsq1 hg2 (abs_nonneg _) (by positivity)).trans (by
      calc (1024 * β) * (1024 * β) = 1048576 * β ^ 2 := by ring
        _ ≤ 1048576 * β := mul_le_mul_of_nonneg_left hβ2 (by norm_num))
  have hprod13 : |deriv g t| * |iteratedDeriv 3 g t| ≤ 1572864 * β :=
    (mul_le_mul hg1 hg3 (abs_nonneg _) (by positivity)).trans (by
      calc (32 * β) * (49152 * β) = 1572864 * β ^ 2 := by ring
        _ ≤ 1572864 * β := mul_le_mul_of_nonneg_left hβ2 (by norm_num))
  refine ⟨?_, ?_, ?_, ?_⟩
  · change |deriv (fun s ↦ gueEdgeCut (g s)) t| ≤ _
    rw [hf1, abs_mul]
    exact (mul_le_mul hφ1 hg1 (abs_nonneg _) hMpos).trans_eq (by ring)
  · change |iteratedDeriv 2 (fun s ↦ gueEdgeCut (g s)) t| ≤ _
    rw [hf2]
    have ht1 : |iteratedDeriv 2 gueEdgeCut (g t) * deriv g t ^ 2| ≤
        1024 * edgeCutoffDerivMax * β := by
      rw [abs_mul, abs_pow]
      exact (mul_le_mul hφ2 hsq1 (sq_nonneg _) hMpos).trans_eq (by ring)
    have ht2 : |deriv gueEdgeCut (g t) * iteratedDeriv 2 g t| ≤
        1024 * edgeCutoffDerivMax * β := by
      rw [abs_mul]
      exact (mul_le_mul hφ1 hg2 (abs_nonneg _) hMpos).trans_eq (by ring)
    exact (abs_add_le _ _).trans (by linarith)
  · change |iteratedDeriv 3 (fun s ↦ gueEdgeCut (g s)) t| ≤ _
    rw [hf3]
    have ht1 : |iteratedDeriv 3 gueEdgeCut (g t) * deriv g t ^ 3| ≤
        32768 * edgeCutoffDerivMax * β := by
      rw [abs_mul, abs_pow]
      exact (mul_le_mul hφ3 hcb1 (pow_nonneg (abs_nonneg _) 3) hMpos).trans_eq (by ring)
    have ht2 : |3 * iteratedDeriv 2 gueEdgeCut (g t) * deriv g t * iteratedDeriv 2 g t| ≤
        98304 * edgeCutoffDerivMax * β := by
      rw [show 3 * iteratedDeriv 2 gueEdgeCut (g t) * deriv g t * iteratedDeriv 2 g t =
        3 * (iteratedDeriv 2 gueEdgeCut (g t) * (deriv g t * iteratedDeriv 2 g t)) by ring,
        abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h1 := mul_le_mul hφ2 hprod12 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hMpos
      linarith
    have ht3 : |deriv gueEdgeCut (g t) * iteratedDeriv 3 g t| ≤
        49152 * edgeCutoffDerivMax * β := by
      rw [abs_mul]
      exact (mul_le_mul hφ1 hg3 (abs_nonneg _) hMpos).trans_eq (by ring)
    exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
  · change |iteratedDeriv 4 (fun s ↦ gueEdgeCut (g s)) t| ≤ _
    rw [hf4]
    have ht1 : |iteratedDeriv 4 gueEdgeCut (g t) * deriv g t ^ 4| ≤
        1048576 * edgeCutoffDerivMax * β := by
      rw [abs_mul, abs_pow]
      exact (mul_le_mul hφ4 hq1 (pow_nonneg (abs_nonneg _) 4) hMpos).trans_eq (by ring)
    have ht2 : |6 * iteratedDeriv 3 gueEdgeCut (g t) * deriv g t ^ 2 * iteratedDeriv 2 g t| ≤
        6291456 * edgeCutoffDerivMax * β := by
      rw [show 6 * iteratedDeriv 3 gueEdgeCut (g t) * deriv g t ^ 2 * iteratedDeriv 2 g t =
        6 * (iteratedDeriv 3 gueEdgeCut (g t) * (deriv g t ^ 2 * iteratedDeriv 2 g t)) by ring,
        abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have h1 := mul_le_mul hφ3 hprod112 (mul_nonneg (sq_nonneg _) (abs_nonneg _)) hMpos
      linarith
    have ht3 : |3 * iteratedDeriv 2 gueEdgeCut (g t) * iteratedDeriv 2 g t ^ 2| ≤
        3145728 * edgeCutoffDerivMax * β := by
      rw [show 3 * iteratedDeriv 2 gueEdgeCut (g t) * iteratedDeriv 2 g t ^ 2 =
        3 * (iteratedDeriv 2 gueEdgeCut (g t) * iteratedDeriv 2 g t ^ 2) by ring,
        abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h1 := mul_le_mul hφ2 hsq2 (sq_nonneg _) hMpos
      linarith
    have ht4 : |4 * iteratedDeriv 2 gueEdgeCut (g t) * deriv g t * iteratedDeriv 3 g t| ≤
        6291456 * edgeCutoffDerivMax * β := by
      rw [show 4 * iteratedDeriv 2 gueEdgeCut (g t) * deriv g t * iteratedDeriv 3 g t =
        4 * (iteratedDeriv 2 gueEdgeCut (g t) * (deriv g t * iteratedDeriv 3 g t)) by ring,
        abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have h1 := mul_le_mul hφ2 hprod13 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hMpos
      linarith
    have ht5 : |deriv gueEdgeCut (g t) * iteratedDeriv 4 g t| ≤
        3145728 * edgeCutoffDerivMax * β := by
      rw [abs_mul]
      exact (mul_le_mul hφ1 hg4 (abs_nonneg _) hMpos).trans_eq (by ring)
    calc |iteratedDeriv 4 gueEdgeCut (g t) * deriv g t ^ 4 +
          6 * iteratedDeriv 3 gueEdgeCut (g t) * deriv g t ^ 2 * iteratedDeriv 2 g t +
          3 * iteratedDeriv 2 gueEdgeCut (g t) * iteratedDeriv 2 g t ^ 2 +
          4 * iteratedDeriv 2 gueEdgeCut (g t) * deriv g t * iteratedDeriv 3 g t +
          deriv gueEdgeCut (g t) * iteratedDeriv 4 g t|
        ≤ |iteratedDeriv 4 gueEdgeCut (g t) * deriv g t ^ 4 +
            6 * iteratedDeriv 3 gueEdgeCut (g t) * deriv g t ^ 2 * iteratedDeriv 2 g t +
            3 * iteratedDeriv 2 gueEdgeCut (g t) * iteratedDeriv 2 g t ^ 2 +
            4 * iteratedDeriv 2 gueEdgeCut (g t) * deriv g t * iteratedDeriv 3 g t| +
          |deriv gueEdgeCut (g t) * iteratedDeriv 4 g t| := abs_add_le _ _
      _ ≤ |iteratedDeriv 4 gueEdgeCut (g t) * deriv g t ^ 4 +
            6 * iteratedDeriv 3 gueEdgeCut (g t) * deriv g t ^ 2 * iteratedDeriv 2 g t +
            3 * iteratedDeriv 2 gueEdgeCut (g t) * iteratedDeriv 2 g t ^ 2| +
          |4 * iteratedDeriv 2 gueEdgeCut (g t) * deriv g t * iteratedDeriv 3 g t| +
          |deriv gueEdgeCut (g t) * iteratedDeriv 4 g t| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |iteratedDeriv 4 gueEdgeCut (g t) * deriv g t ^ 4 +
            6 * iteratedDeriv 3 gueEdgeCut (g t) * deriv g t ^ 2 * iteratedDeriv 2 g t| +
          |3 * iteratedDeriv 2 gueEdgeCut (g t) * iteratedDeriv 2 g t ^ 2| +
          |4 * iteratedDeriv 2 gueEdgeCut (g t) * deriv g t * iteratedDeriv 3 g t| +
          |deriv gueEdgeCut (g t) * iteratedDeriv 4 g t| :=
          add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ |iteratedDeriv 4 gueEdgeCut (g t) * deriv g t ^ 4| +
          |6 * iteratedDeriv 3 gueEdgeCut (g t) * deriv g t ^ 2 * iteratedDeriv 2 g t| +
          |3 * iteratedDeriv 2 gueEdgeCut (g t) * iteratedDeriv 2 g t ^ 2| +
          |4 * iteratedDeriv 2 gueEdgeCut (g t) * deriv g t * iteratedDeriv 3 g t| +
          |deriv gueEdgeCut (g t) * iteratedDeriv 4 g t| :=
          add_le_add (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl) le_rfl
      _ ≤ 500000000 * edgeCutoffDerivMax * β := by linarith

/-- Order-2 Taylor remainder bound for `t ↦ gueEdgeCut (smoothedCount (A + t • B) E₁ E₂ η)`. -/
theorem abs_edgeCutoff_smoothedCount_taylor2_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (a b : n)
    (hBsupp : ∀ i j : n, B i j ≠ 0 → (i = a ∨ i = b) ∧ (j = a ∨ j = b))
    (hBnorm : ∀ i j : n, ‖B i j‖ ≤ 1)
    (E₁ E₂ : ℝ) {η : ℝ} (hη : η ≠ 0) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hG0_norm : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n),
        ‖Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0 i j‖ ≤ 2)
    (hG0_im : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset n),
        |(Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0 i i).im| ≤ β)
    (hG0_off : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n), i ≠ j →
        ‖Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0 i j‖ ≤ β)
    {t : ℝ} (ht : |t| ≤ 1 / 16) :
    let F := fun s : ℝ ↦ gueEdgeCut (smoothedCount (A + s • B) E₁ E₂ η)
    |F t - (F 0 + deriv F 0 * t)| ≤ 2048 * edgeCutoffDerivMax * β * t ^ 2 :=
  abs_sub_taylor2_le (contDiff_edgeCutoff_smoothedCount_perturbed hA hB E₁ E₂ hη) (r := 1 / 16)
    (fun _ hs ↦ (abs_iteratedDeriv_edgeCutoff_smoothedCount_le hA hB a b hBsupp hBnorm E₁ E₂ hη
      hβ hβ1 hG0_norm hG0_im hG0_off (abs_le.mpr hs)).2.1) ht

/-- Order-4 Taylor remainder bound for `t ↦ gueEdgeCut (smoothedCount (A + t • B) E₁ E₂ η)`. -/
theorem abs_edgeCutoff_smoothedCount_taylor4_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (a b : n)
    (hBsupp : ∀ i j : n, B i j ≠ 0 → (i = a ∨ i = b) ∧ (j = a ∨ j = b))
    (hBnorm : ∀ i j : n, ‖B i j‖ ≤ 1)
    (E₁ E₂ : ℝ) {η : ℝ} (hη : η ≠ 0) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hG0_norm : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n),
        ‖Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0 i j‖ ≤ 2)
    (hG0_im : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset n),
        |(Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0 i i).im| ≤ β)
    (hG0_off : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      ∀ i ∈ ({a, b} : Finset n), ∀ j ∈ ({a, b} : Finset n), i ≠ j →
        ‖Matrix.perturbedResolvent A B ((E : ℂ) + (η : ℂ) * I) 0 i j‖ ≤ β)
    {t : ℝ} (ht : |t| ≤ 1 / 16) :
    let F := fun s : ℝ ↦ gueEdgeCut (smoothedCount (A + s • B) E₁ E₂ η)
    |F t - (F 0 + deriv F 0 * t + iteratedDeriv 2 F 0 * t ^ 2 / 2 +
        iteratedDeriv 3 F 0 * t ^ 3 / 6)| ≤ 500000000 * edgeCutoffDerivMax * β * t ^ 4 :=
  abs_sub_taylor4_le (contDiff_edgeCutoff_smoothedCount_perturbed hA hB E₁ E₂ hη) (r := 1 / 16)
    (fun _ hs ↦ (abs_iteratedDeriv_edgeCutoff_smoothedCount_le hA hB a b hBsupp hBnorm E₁ E₂ hη
      hβ hβ1 hG0_norm hG0_im hG0_off (abs_le.mpr hs)).2.2.2) ht

/-- Universal bound `|gueEdgeCut (smoothedCount A ...) - gueEdgeCut (smoothedCount B ...)| ≤ 1`. -/
theorem abs_edgeCutoff_smoothedCount_sub_le_one {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (E₁ E₂ η : ℝ) :
    |gueEdgeCut (smoothedCount A E₁ E₂ η) - gueEdgeCut (smoothedCount B E₁ E₂ η)| ≤ 1 := by
  have h1 := edgeCutoff_mem_Icc (smoothedCount A E₁ E₂ η)
  have h2 := edgeCutoff_mem_Icc (smoothedCount B E₁ E₂ η)
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Support and entry-norm properties of `Matrix.symmElementary a b`. -/
theorem symmElementary_supp_and_norm {n : Type*} [DecidableEq n] (a b : n) :
    (∀ i j : n, Matrix.symmElementary a b i j ≠ 0 → (i = a ∨ i = b) ∧ (j = a ∨ j = b)) ∧
    (∀ i j : n, ‖Matrix.symmElementary a b i j‖ ≤ 1) := by
  by_cases hab : a = b
  · subst hab
    refine ⟨fun i j hne ↦ ?_, fun i j ↦ ?_⟩
    · rw [Matrix.symmElementary_self, Matrix.single_apply] at hne
      split_ifs at hne with h
      · exact ⟨Or.inl h.1.symm, Or.inl h.2.symm⟩
      · exact absurd rfl hne
    · rw [Matrix.symmElementary_self, Matrix.single_apply]
      split_ifs <;> simp
  · refine ⟨fun i j hne ↦ ?_, fun i j ↦ ?_⟩
    · rw [Matrix.symmElementary_of_ne hab, Matrix.add_apply, Matrix.single_apply,
        Matrix.single_apply] at hne
      split_ifs at hne with h1 h2 h2
      · exact ⟨Or.inl h1.1.symm, Or.inr h1.2.symm⟩
      · exact ⟨Or.inl h1.1.symm, Or.inr h1.2.symm⟩
      · exact ⟨Or.inr h2.1.symm, Or.inl h2.2.symm⟩
      · simp at hne
    · rw [Matrix.symmElementary_of_ne hab, Matrix.add_apply, Matrix.single_apply,
        Matrix.single_apply]
      split_ifs with h1 h2 h2
      · exact absurd (h1.1.trans h2.1.symm) hab
      · simp
      · simp
      · simp

/-- Support and entry-norm properties of `Matrix.skewHermitianElementary a b` (`a ≠ b`). -/
theorem skewHermitianElementary_supp_and_norm {n : Type*} [DecidableEq n] {a b : n} (hab : a ≠ b) :
    (∀ i j : n, Matrix.skewHermitianElementary a b i j ≠ 0 →
      (i = a ∨ i = b) ∧ (j = a ∨ j = b)) ∧
    (∀ i j : n, ‖Matrix.skewHermitianElementary a b i j‖ ≤ 1) := by
  refine ⟨fun i j hne ↦ ?_, fun i j ↦ ?_⟩
  · rw [Matrix.skewHermitianElementary_of_ne hab, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.single_apply, Matrix.single_apply] at hne
    split_ifs at hne with h1 h2 h2
    · exact ⟨Or.inl h1.1.symm, Or.inr h1.2.symm⟩
    · exact ⟨Or.inl h1.1.symm, Or.inr h1.2.symm⟩
    · exact ⟨Or.inr h2.1.symm, Or.inl h2.2.symm⟩
    · simp at hne
  · rw [Matrix.skewHermitianElementary_of_ne hab, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.single_apply, Matrix.single_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h1.1.trans h2.1.symm) hab
    · simp
    · simp
    · simp

end ProbabilityTheory
end
end
