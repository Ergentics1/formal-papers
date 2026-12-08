module

public import PaperLib.Analysis.Toeplitz.Basic

/-!
# Normal Banded Toeplitz Matrices and Structured Distance to Normality

This module classifies normal `(2k + 1)`-banded Toeplitz matrices of bandwidth `2k + 1 ≤ n + 1`
(`k ≤ n / 2`) over `ℝ` and computes the exact Frobenius distance and closest-point projections onto
the algebraic variety of normal `(2k + 1)`-banded Toeplitz matrices (Noschese–Reichel 2009):

- **Characterization of normality**: For `k ≤ n / 2`, a real `(2k + 1)`-banded Toeplitz matrix
  `T_{(k)} = (n; k; σ, δ, τ)` satisfies `T_{(k)}ᵀ * T_{(k)} = T_{(k)} * T_{(k)}ᵀ` (equivalently,
  `IsStarNormal T_{(k)}`) if and only if it is symmetric (`σ = τ`) or shifted skew-symmetric
  (`σ = -τ`).
- **Noschese–Reichel distance and projections**: Using the weighted off-diagonal correlation
  `C(T_{(k)}) = ∑ j : Fin k, (n - (j + 1)) * σ j * τ j`, the squared Frobenius distance to normal
  `(2k + 1)`-banded Toeplitz matrices equals
  `(1 / 2) * min (∑ (n - j - 1)(σ_j - τ_j)²) (∑ (n - j - 1)(σ_j + τ_j)²)`, attained uniquely by
  `T_{1,(k)}^*` when `C(T_{(k)}) > 0`, uniquely by `T_{2,(k)}^*` when `C(T_{(k)}) < 0`, and by
  both when `C(T_{(k)}) = 0`.
- **Shift invariance and tridiagonal specialization**: `T_{(k)}` and `T_{(k)} - δ I` share the
  same structured distance to normality while their nearest normal projections lie at distance
  `√n |δ|`; for `k = 1` and `2 ≤ n`, the squared distance simplifies to
  `((n - 1) / 2) * (|σ 0| - |τ 0|)²`.

## Main declarations

- `Matrix.bandedToeplitzNormPairCorr`, `Matrix.bandedToeplitzNormalSet`,
  `Matrix.bandedToeplitzNormalDist`.
- `Matrix.isNormal_bandedToeplitz_iff`, `Matrix.isStarNormal_bandedToeplitz_iff`.
- `Matrix.frobenius_norm_sq_bandedToeplitz_sub_bandedToeplitzSymPart`,
  `Matrix.frobenius_norm_sq_bandedToeplitz_sub_bandedToeplitzSkewPart`,
  `Matrix.bandedToeplitzNormalDist_sq_eq`,
  `Matrix.frobenius_norm_sub_bandedToeplitzSymPart_le_of_isNormal`,
  `Matrix.frobenius_norm_sub_bandedToeplitzSymPart_eq_iff_of_pos`,
  `Matrix.frobenius_norm_sub_bandedToeplitzSkewPart_le_of_isNormal`,
  `Matrix.frobenius_norm_sub_bandedToeplitzSkewPart_eq_iff_of_neg`,
  `Matrix.bandedToeplitzNormalDist_sub_diag`, `Matrix.bandedToeplitzNormalDist_tridiag_sq`.
-/

@[expose] public section

noncomputable section

namespace Matrix

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Displacement Identities and Classification of Normal Banded Toeplitz Matrices -/

section Classification

private lemma isStarNormal_iff_transpose_mul_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsStarNormal A ↔ Aᵀ * A = A * Aᵀ := by
  constructor
  · intro _
    have hcomm : star A * A = A * star A := star_comm_self' A
    simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hcomm
  · intro h
    refine ⟨by simpa [Commute, SemiconjBy, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using h⟩

private lemma transpose_mul_self_of_isShiftedSkewSymm {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (h : (T - δ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = -(T - δ • 1)) :
    Tᵀ * T = T * Tᵀ := by
  have h1 := h
  rw [transpose_sub, transpose_smul, transpose_one, neg_sub] at h1
  have h2 : Tᵀ = (2 * δ) • (1 : Matrix (Fin n) (Fin n) ℝ) - T := by
    calc Tᵀ = (Tᵀ - δ • 1) + δ • 1 := (sub_add_cancel _ _).symm
      _ = (δ • 1 - T) + δ • 1 := by rw [h1]
      _ = (2 * δ) • (1 : Matrix (Fin n) (Fin n) ℝ) - T := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
  rw [h2]
  simp [sub_mul, mul_sub]

private lemma bandedToeplitz_transpose_mul_self_diag {n k : ℕ} (hk : k ≤ n / 2)
    (σ τ : Fin k → ℝ) (r : Fin n) (hr : r.1 < k) :
    ((bandedToeplitz n k σ 0 τ)ᵀ * bandedToeplitz n k σ 0 τ) r r =
      (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < r.1), τ j ^ 2) +
        ∑ j : Fin k, σ j ^ 2 := by
  set A := bandedToeplitz n k σ 0 τ
  have hdiag : (Aᵀ * A) r r = ∑ i : Fin n, A i r ^ 2 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [transpose_apply, sq]
  rw [hdiag]
  let S₁ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 < r.1)
  let S₂ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ r.1 < i.1 ∧ i.1 - r.1 ≤ k)
  let S₃ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.1 = r.1 ∨ r.1 + k < i.1)
  have hpart : (Finset.univ : Finset (Fin n)) = S₁ ∪ S₂ ∪ S₃ := by
    ext i
    simp only [S₁, S₂, S₃, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    omega
  have hdisj₁₂ : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    omega
  have hdisj₁₂₃ : Disjoint (S₁ ∪ S₂) S₃ := by
    rw [Finset.disjoint_left]
    intro i hi₁₂ hi₃
    simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      at hi₁₂ hi₃
    omega
  rw [hpart, Finset.sum_union hdisj₁₂₃, Finset.sum_union hdisj₁₂]
  have hzero₃ : ∑ i ∈ S₃, A i r ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [S₃, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with heq | hgt
    · have hir : i = r := Fin.ext heq
      subst hir
      simp [A]
    · dsimp only [A]
      rw [bandedToeplitz_apply_of_dist_gt _ _ _ (Or.inr hgt), zero_pow (by positivity)]
  rw [hzero₃, add_zero]
  have hS₁ : ∑ i ∈ S₁, A i r ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < r.1), τ j ^ 2 := by
    refine Finset.sum_bij (fun i hi ↦ ⟨r.1 - i.1 - 1,
        by simp only [S₁, Finset.mem_filter] at hi; omega⟩) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · intro i₁ hi₁ i₂ hi₂ hEq
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hval := congrArg Fin.val hEq
      dsimp at hval
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨r.1 - j.1 - 1, by omega⟩, ?_, ?_⟩
      · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · exact Fin.ext (by dsimp; omega)
    · intro i hi
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      dsimp only [A]
      rw [bandedToeplitz_apply_upper _ _ _ hi (by omega)]
  have hS₂ : ∑ i ∈ S₂, A i r ^ 2 = ∑ j : Fin k, σ j ^ 2 := by
    refine Finset.sum_bij (fun i hi ↦ ⟨i.1 - r.1 - 1,
        by simp only [S₂, Finset.mem_filter] at hi; omega⟩) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ hEq
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hval := congrArg Fin.val hEq
      dsimp at hval
      exact Fin.ext (by omega)
    · intro j _
      have hjlt : j.1 < k := j.isLt
      have hbd : r.1 + j.1 + 1 < n := by omega
      refine ⟨⟨r.1 + j.1 + 1, hbd⟩, ?_, ?_⟩
      · simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · exact Fin.ext (by dsimp; omega)
    · intro i hi
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      dsimp only [A]
      rw [bandedToeplitz_apply_lower _ _ _ hi.1 hi.2]
  rw [hS₁, hS₂]

private lemma displacement_transpose_mul_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsToeplitz) (hn : 2 ≤ n) (a b : Fin (n - 1)) :
    (Aᵀ * A) ⟨a.1 + 1, by omega⟩ ⟨b.1 + 1, by omega⟩ -
        (Aᵀ * A) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ =
      A ⟨0, by omega⟩ ⟨a.1 + 1, by omega⟩ * A ⟨0, by omega⟩ ⟨b.1 + 1, by omega⟩ -
        A ⟨n - 1, by omega⟩ ⟨a.1, by omega⟩ * A ⟨n - 1, by omega⟩ ⟨b.1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : 1 ≤ m := by omega
    simp only [Matrix.mul_apply, transpose_apply]
    let f₁ : Fin (m + 1) → ℝ := fun i ↦ A i ⟨a.1 + 1, by omega⟩ * A i ⟨b.1 + 1, by omega⟩
    let f₂ : Fin (m + 1) → ℝ := fun i ↦ A i ⟨a.1, by omega⟩ * A i ⟨b.1, by omega⟩
    have h₁ : (∑ i : Fin (m + 1), f₁ i) = f₁ 0 + ∑ i : Fin m, f₁ i.succ := Fin.sum_univ_succ f₁
    have h₂ : (∑ i : Fin (m + 1), f₂ i) = (∑ i : Fin m, f₂ i.castSucc) + f₂ (Fin.last m) :=
      Fin.sum_univ_castSucc f₂
    have hshift : (∑ i : Fin m, f₁ i.succ) = ∑ i : Fin m, f₂ i.castSucc := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [f₁, f₂]
      rw [hA i.succ ⟨a.1 + 1, by omega⟩ i.castSucc ⟨a.1, by omega⟩ (by
          simp only [Fin.val_succ, Fin.val_castSucc]; omega),
        hA i.succ ⟨b.1 + 1, by omega⟩ i.castSucc ⟨b.1, by omega⟩ (by
          simp only [Fin.val_succ, Fin.val_castSucc]; omega)]
    have h0eq : f₁ 0 = A ⟨0, by omega⟩ ⟨a.1 + 1, by omega⟩ *
        A ⟨0, by omega⟩ ⟨b.1 + 1, by omega⟩ := rfl
    have hlasteq : f₂ (Fin.last m) = A ⟨m + 1 - 1, by omega⟩ ⟨a.1, by omega⟩ *
        A ⟨m + 1 - 1, by omega⟩ ⟨b.1, by omega⟩ := rfl
    change (∑ i : Fin (m + 1), f₁ i) - ∑ i : Fin (m + 1), f₂ i = _
    rw [h₁, h₂, hshift, h0eq, hlasteq]
    ring

private lemma bandedToeplitz_sq_eq_of_normal {n k : ℕ} (hk : k ≤ n / 2) (hk1 : 1 ≤ k)
    (σ τ : Fin k → ℝ)
    (hAnorm : (bandedToeplitz n k σ 0 τ)ᵀ * bandedToeplitz n k σ 0 τ =
      bandedToeplitz n k σ 0 τ * (bandedToeplitz n k σ 0 τ)ᵀ) :
    ∀ j : Fin k, σ j ^ 2 = τ j ^ 2 := by
  set A := bandedToeplitz n k σ 0 τ
  have hAt : Aᵀ = bandedToeplitz n k τ 0 σ := bandedToeplitz_transpose σ 0 τ
  have hsum_eq : ∑ j : Fin k, σ j ^ 2 = ∑ j : Fin k, τ j ^ 2 := by
    have h0 := congr_fun (congr_fun hAnorm ⟨0, by omega⟩) ⟨0, by omega⟩
    have hL := bandedToeplitz_transpose_mul_self_diag hk σ τ ⟨0, by omega⟩ (by dsimp; omega)
    have hR : (A * Aᵀ) ⟨0, by omega⟩ ⟨0, by omega⟩ =
        (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < 0), σ j ^ 2) + ∑ j : Fin k, τ j ^ 2 := by
      calc (A * Aᵀ) ⟨0, by omega⟩ ⟨0, by omega⟩
          = ((Aᵀ)ᵀ * Aᵀ) ⟨0, by omega⟩ ⟨0, by omega⟩ := by rw [transpose_transpose]
        _ = _ := by
          rw [hAt]
          exact bandedToeplitz_transpose_mul_self_diag hk τ σ ⟨0, by omega⟩ (by dsimp; omega)
    simp only [A] at h0 hR
    rw [hL, hR] at h0
    simp only [not_lt_zero, Finset.filter_false, Finset.sum_empty, zero_add] at h0
    exact h0
  have hpref : ∀ m : ℕ, m ≤ k →
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m), σ j ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m), τ j ^ 2 := by
    intro m hm
    by_cases hmk : m = k
    · rw [hmk]
      have hall : Finset.univ.filter (fun j : Fin k ↦ j.1 < k) = Finset.univ := by ext j; simp
      rw [hall, hsum_eq]
    · have hmlt : m < k := lt_of_le_of_ne hm hmk
      have hr := congr_fun (congr_fun hAnorm ⟨m, by omega⟩) ⟨m, by omega⟩
      have hL := bandedToeplitz_transpose_mul_self_diag hk σ τ ⟨m, by omega⟩ (by dsimp; omega)
      have hR : (A * Aᵀ) ⟨m, by omega⟩ ⟨m, by omega⟩ =
          (∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m), σ j ^ 2) +
            ∑ j : Fin k, τ j ^ 2 := by
        calc (A * Aᵀ) ⟨m, by omega⟩ ⟨m, by omega⟩
            = ((Aᵀ)ᵀ * Aᵀ) ⟨m, by omega⟩ ⟨m, by omega⟩ := by rw [transpose_transpose]
          _ = _ := by
            rw [hAt]
            exact bandedToeplitz_transpose_mul_self_diag hk τ σ ⟨m, by omega⟩ (by dsimp; omega)
      simp only [A] at hr hR
      rw [hL, hR, hsum_eq] at hr
      dsimp at hr
      linarith
  intro j
  have h1 := hpref j.1 (le_of_lt j.isLt)
  have h2 := hpref (j.1 + 1) (Nat.succ_le_of_lt j.isLt)
  have hsplit : ∀ f : Fin k → ℝ,
      (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1 + 1), f i) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1), f i) + f j := fun f ↦ by
    have heq : Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1 + 1) =
        insert j (Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : j ∉ Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1) := by simp
    rw [heq, Finset.sum_insert hnot, add_comm]
  rw [hsplit (fun i ↦ σ i ^ 2), hsplit (fun i ↦ τ i ^ 2)] at h2
  linarith

private lemma bandedToeplitz_prod_eq_of_normal {n k : ℕ} (hk : k ≤ n / 2) (hn2 : 2 ≤ n)
    (σ τ : Fin k → ℝ)
    (hAnorm : (bandedToeplitz n k σ 0 τ)ᵀ * bandedToeplitz n k σ 0 τ =
      bandedToeplitz n k σ 0 τ * (bandedToeplitz n k σ 0 τ)ᵀ)
    {a b : Fin k} (hab : a ≠ b) :
    σ a * σ b = τ a * τ b := by
  set A := bandedToeplitz n k σ 0 τ
  have hAt : Aᵀ = bandedToeplitz n k τ 0 σ := bandedToeplitz_transpose σ 0 τ
  have ha1 : a.1 < k := a.isLt
  have hb1 : b.1 < k := b.isLt
  let a' : Fin (n - 1) := ⟨a.1, by omega⟩
  let b' : Fin (n - 1) := ⟨b.1, by omega⟩
  have hL := displacement_transpose_mul_self (isToeplitz_bandedToeplitz σ 0 τ) hn2 a' b'
  have hR := displacement_transpose_mul_self (isToeplitz_bandedToeplitz τ 0 σ) hn2 a' b'
  rw [← hAt, transpose_transpose] at hR
  have heq1 : (Aᵀ * A) ⟨a'.1 + 1, by omega⟩ ⟨b'.1 + 1, by omega⟩ =
      (A * Aᵀ) ⟨a'.1 + 1, by omega⟩ ⟨b'.1 + 1, by omega⟩ :=
    congr_fun (congr_fun hAnorm _) _
  have heq2 : (Aᵀ * A) ⟨a'.1, by omega⟩ ⟨b'.1, by omega⟩ =
      (A * Aᵀ) ⟨a'.1, by omega⟩ ⟨b'.1, by omega⟩ :=
    congr_fun (congr_fun hAnorm _) _
  have hbotL : A ⟨n - 1, by omega⟩ ⟨a'.1, by omega⟩ *
      A ⟨n - 1, by omega⟩ ⟨b'.1, by omega⟩ = 0 := by
    have hne : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : A ⟨n - 1, by omega⟩ ⟨a'.1, by omega⟩ = 0 :=
        bandedToeplitz_apply_of_dist_gt _ _ _ (Or.inr (by dsimp [a']; omega))
      rw [this, zero_mul]
    · have : A ⟨n - 1, by omega⟩ ⟨b'.1, by omega⟩ = 0 :=
        bandedToeplitz_apply_of_dist_gt _ _ _ (Or.inr (by dsimp [b']; omega))
      rw [this, mul_zero]
  have hbotR : Aᵀ ⟨n - 1, by omega⟩ ⟨a'.1, by omega⟩ *
      Aᵀ ⟨n - 1, by omega⟩ ⟨b'.1, by omega⟩ = 0 := by
    have hne : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
    rw [hAt]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : bandedToeplitz n k τ 0 σ ⟨n - 1, by omega⟩ ⟨a'.1, by omega⟩ = 0 :=
        bandedToeplitz_apply_of_dist_gt _ _ _ (Or.inr (by dsimp [a']; omega))
      rw [this, zero_mul]
    · have : bandedToeplitz n k τ 0 σ ⟨n - 1, by omega⟩ ⟨b'.1, by omega⟩ = 0 :=
        bandedToeplitz_apply_of_dist_gt _ _ _ (Or.inr (by dsimp [b']; omega))
      rw [this, mul_zero]
  have htopLa : A ⟨0, by omega⟩ ⟨a'.1 + 1, by omega⟩ = τ a := by
    dsimp only [A]
    rw [bandedToeplitz_apply_upper _ _ _ (by dsimp [a']; omega) (by dsimp [a']; omega)]
    exact congrArg τ (Fin.ext rfl)
  have htopLb : A ⟨0, by omega⟩ ⟨b'.1 + 1, by omega⟩ = τ b := by
    dsimp only [A]
    rw [bandedToeplitz_apply_upper _ _ _ (by dsimp [b']; omega) (by dsimp [b']; omega)]
    exact congrArg τ (Fin.ext rfl)
  have htopRa : Aᵀ ⟨0, by omega⟩ ⟨a'.1 + 1, by omega⟩ = σ a := by
    rw [hAt, bandedToeplitz_apply_upper _ _ _ (by dsimp [a']; omega) (by dsimp [a']; omega)]
    exact congrArg σ (Fin.ext rfl)
  have htopRb : Aᵀ ⟨0, by omega⟩ ⟨b'.1 + 1, by omega⟩ = σ b := by
    rw [hAt, bandedToeplitz_apply_upper _ _ _ (by dsimp [b']; omega) (by dsimp [b']; omega)]
    exact congrArg σ (Fin.ext rfl)
  simp only [A] at hL hR heq1 heq2 hbotL hbotR htopLa htopLb htopRa htopRb
  rw [heq1, heq2, hR, hbotL, hbotR, sub_zero, sub_zero, htopLa, htopLb, htopRa, htopRb] at hL
  exact hL

/-- **Characterization of normal banded Toeplitz matrices**: for `k ≤ n / 2`, a real
`(2k + 1)`-banded Toeplitz matrix `T = bandedToeplitz n k σ δ τ` satisfies `Tᵀ * T = T * Tᵀ` if and
only if it is symmetric (`σ = τ`) or shifted skew-symmetric (`σ = -τ`). -/
theorem isNormal_bandedToeplitz_iff {n k : ℕ} (hk : k ≤ n / 2) (σ : Fin k → ℝ) (δ : ℝ)
    (τ : Fin k → ℝ) :
    (bandedToeplitz n k σ δ τ)ᵀ * bandedToeplitz n k σ δ τ =
        bandedToeplitz n k σ δ τ * (bandedToeplitz n k σ δ τ)ᵀ ↔
      σ = τ ∨ σ = -τ := by
  constructor
  · intro hnorm
    set A := bandedToeplitz n k σ 0 τ
    have hT : bandedToeplitz n k σ δ τ = A + δ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      simpa [A, zero_add] using (bandedToeplitz_add_smul_one σ 0 τ δ).symm
    have hAnorm : Aᵀ * A = A * Aᵀ := by
      have hsub : (A + δ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ *
            (A + δ • (1 : Matrix (Fin n) (Fin n) ℝ)) -
          (A + δ • (1 : Matrix (Fin n) (Fin n) ℝ)) *
            (A + δ • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ = Aᵀ * A - A * Aᵀ := by
        simp [transpose_add, transpose_smul, add_mul, mul_add, smul_smul]
        abel
      rw [← hT, hnorm, sub_self] at hsub
      exact sub_eq_zero.mp hsub.symm
    by_cases hk0 : k = 0
    · subst hk0; exact Or.inl (Subsingleton.elim σ τ)
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hn2 : 2 ≤ n := by omega
      have hsq := bandedToeplitz_sq_eq_of_normal hk hk1 σ τ hAnorm
      have hprod : ∀ a b : Fin k, a ≠ b → σ a * σ b = τ a * τ b := fun a b hab ↦
        bandedToeplitz_prod_eq_of_normal hk hn2 σ τ hAnorm hab
      by_cases hzero : ∀ j : Fin k, σ j = 0
      · refine Or.inl (funext fun j ↦ ?_)
        have hs := hsq j
        rw [hzero j, zero_pow two_ne_zero] at hs
        exact (hzero j).trans (sq_eq_zero_iff.mp hs.symm).symm
      · push Not at hzero
        obtain ⟨j₀, hj₀⟩ := hzero
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq j₀) with hpos | hneg
        · refine Or.inl (funext fun j ↦ ?_)
          by_cases hjj : j = j₀
          · exact hjj ▸ hpos
          · exact mul_left_cancel₀ hj₀ (by simpa [hpos] using hprod j₀ j (Ne.symm hjj))
        · refine Or.inr (funext fun j ↦ ?_)
          by_cases hjj : j = j₀
          · exact hjj ▸ hneg
          · have hp := hprod j₀ j (Ne.symm hjj)
            have htau : τ j₀ = -σ j₀ := by linarith
            have hp' : σ j₀ * σ j = σ j₀ * (-τ j) := by
              calc σ j₀ * σ j = τ j₀ * τ j := hp
                _ = (-σ j₀) * τ j := by rw [htau]
                _ = σ j₀ * (-τ j) := by ring
            exact mul_left_cancel₀ hj₀ hp'
  · rintro (rfl | rfl)
    · rw [(isSymm_bandedToeplitz_of_eq σ δ).eq]
    · refine transpose_mul_self_of_isShiftedSkewSymm (δ := δ) ?_
      rw [bandedToeplitz_sub_smul_one, sub_self, bandedToeplitz_transpose, bandedToeplitz_neg,
        neg_zero, neg_neg]

/-- `IsStarNormal` equivalence for banded Toeplitz matrices (`k ≤ n / 2`). -/
theorem isStarNormal_bandedToeplitz_iff {n k : ℕ} (hk : k ≤ n / 2) (σ : Fin k → ℝ) (δ : ℝ)
    (τ : Fin k → ℝ) :
    IsStarNormal (bandedToeplitz n k σ δ τ) ↔ σ = τ ∨ σ = -τ :=
  (isStarNormal_iff_transpose_mul_self _).trans (isNormal_bandedToeplitz_iff hk σ δ τ)

end Classification

/-! ### 2. Noschese–Reichel Structured Distance and Projections to Normality -/

section DistanceAndProjections

/-- Weighted off-diagonal parameter correlation `C(T_{(k)}) = ∑ j, (n - (j + 1)) σ_j τ_j`. -/
def bandedToeplitzNormPairCorr (n k : ℕ) (σ τ : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) * (σ j * τ j)

theorem bandedToeplitzNormPairCorr_def (n k : ℕ) (σ τ : Fin k → ℝ) :
    bandedToeplitzNormPairCorr n k σ τ =
      ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) * (σ j * τ j) := rfl

@[simp] theorem bandedToeplitzNormPairCorr_zero_left (n k : ℕ) (τ : Fin k → ℝ) :
    bandedToeplitzNormPairCorr n k 0 τ = 0 := by
  simp [bandedToeplitzNormPairCorr_def]

@[simp] theorem bandedToeplitzNormPairCorr_zero_right (n k : ℕ) (σ : Fin k → ℝ) :
    bandedToeplitzNormPairCorr n k σ 0 = 0 := by
  simp [bandedToeplitzNormPairCorr_def]

/-- The set of real normal `(2k + 1)`-banded Toeplitz matrices of order `n`. -/
def bandedToeplitzNormalSet (n k : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {N | N.IsToeplitz ∧ N.IsSymmBanded k ∧ Nᵀ * N = N * Nᵀ}

@[grind =] theorem mem_bandedToeplitzNormalSet_iff {n k : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} :
    N ∈ bandedToeplitzNormalSet n k ↔ N.IsToeplitz ∧ N.IsSymmBanded k ∧ Nᵀ * N = N * Nᵀ :=
  Iff.rfl

/-- Frobenius distance from `A : Matrix (Fin n) (Fin n) ℝ` to the variety of normal
`(2k + 1)`-banded Toeplitz matrices. -/
def bandedToeplitzNormalDist (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf ((fun N ↦ ‖A - N‖) '' bandedToeplitzNormalSet n k)

theorem bandedToeplitzNormalDist_def (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    bandedToeplitzNormalDist n k A = sInf ((fun N ↦ ‖A - N‖) '' bandedToeplitzNormalSet n k) :=
  rfl

@[simp] theorem zero_mem_bandedToeplitzNormalSet (n k : ℕ) :
    (0 : Matrix (Fin n) (Fin n) ℝ) ∈ bandedToeplitzNormalSet n k :=
  ⟨isToeplitz_zero, isSymmBanded_zero k, by simp⟩

theorem bandedToeplitzNormalDist_nonneg (n k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ bandedToeplitzNormalDist n k A := by
  rw [bandedToeplitzNormalDist_def]
  refine le_csInf ⟨‖A - 0‖, 0, zero_mem_bandedToeplitzNormalSet n k, rfl⟩ ?_
  rintro _ ⟨N, _, rfl⟩
  exact norm_nonneg _

/-- Upper bound `Matrix.bandedToeplitzNormalDist n k A ≤ ‖A - N‖` for any
`N ∈ bandedToeplitzNormalSet n k`. -/
theorem bandedToeplitzNormalDist_le_of_mem {n k : ℕ} {A N : Matrix (Fin n) (Fin n) ℝ}
    (hN : N ∈ bandedToeplitzNormalSet n k) : bandedToeplitzNormalDist n k A ≤ ‖A - N‖ := by
  rw [bandedToeplitzNormalDist_def]
  refine csInf_le ⟨0, ?_⟩ ⟨N, hN, rfl⟩
  rintro _ ⟨M, _, rfl⟩
  exact norm_nonneg _

@[simp] theorem isSymm_mem_bandedToeplitzNormalSet {n k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) :
    bandedToeplitz n k σ δ σ ∈ bandedToeplitzNormalSet n k :=
  ⟨isToeplitz_bandedToeplitz σ δ σ, isSymmBanded_bandedToeplitz σ δ σ, by
    rw [(isSymm_bandedToeplitz_of_eq σ δ).eq]⟩

@[simp] theorem isShiftedSkewSymm_mem_bandedToeplitzNormalSet {n k : ℕ} (τ : Fin k → ℝ) (δ : ℝ) :
    bandedToeplitz n k (-τ) δ τ ∈ bandedToeplitzNormalSet n k := by
  refine ⟨isToeplitz_bandedToeplitz (-τ) δ τ, isSymmBanded_bandedToeplitz (-τ) δ τ, ?_⟩
  refine transpose_mul_self_of_isShiftedSkewSymm (δ := δ) ?_
  rw [bandedToeplitz_sub_smul_one, sub_self, bandedToeplitz_transpose, bandedToeplitz_neg,
    neg_zero, neg_neg]

@[simp] theorem bandedToeplitzSymPart_mem_bandedToeplitzNormalSet (n k : ℕ) (σ : Fin k → ℝ)
    (δ : ℝ) (τ : Fin k → ℝ) : bandedToeplitzSymPart n k σ δ τ ∈ bandedToeplitzNormalSet n k := by
  rw [bandedToeplitzSymPart_def]
  exact isSymm_mem_bandedToeplitzNormalSet _ δ

@[simp] theorem bandedToeplitzSkewPart_mem_bandedToeplitzNormalSet (n k : ℕ) (σ : Fin k → ℝ)
    (δ : ℝ) (τ : Fin k → ℝ) : bandedToeplitzSkewPart n k σ δ τ ∈ bandedToeplitzNormalSet n k := by
  have hneg : (fun j : Fin k ↦ (σ j - τ j) / 2) = -(fun j : Fin k ↦ (τ j - σ j) / 2) := by
    ext j; simp only [Pi.neg_apply]; ring
  rw [bandedToeplitzSkewPart_def, hneg]
  exact isShiftedSkewSymm_mem_bandedToeplitzNormalSet _ δ

private lemma frobenius_norm_sq_bandedToeplitz_sub_symm_param {n k : ℕ} (hk : k ≤ n)
    (σ : Fin k → ℝ) (δ : ℝ) (τ : Fin k → ℝ) (u : Fin k → ℝ) (d : ℝ) :
    ‖bandedToeplitz n k σ δ τ - bandedToeplitz n k u d u‖ ^ 2 =
      (n : ℝ) * (δ - d) ^ 2 + ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) *
        (2 * (u j - (σ j + τ j) / 2) ^ 2 + (1 / 2) * (σ j - τ j) ^ 2) := by
  rw [bandedToeplitz_sub, frobenius_norm_sq_bandedToeplitz hk]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.sub_apply]
  ring

private lemma frobenius_norm_sq_bandedToeplitz_sub_skew_param {n k : ℕ} (hk : k ≤ n)
    (σ : Fin k → ℝ) (δ : ℝ) (τ : Fin k → ℝ) (v : Fin k → ℝ) (d : ℝ) :
    ‖bandedToeplitz n k σ δ τ - bandedToeplitz n k (-v) d v‖ ^ 2 =
      (n : ℝ) * (δ - d) ^ 2 + ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) *
        (2 * (v j - (τ j - σ j) / 2) ^ 2 + (1 / 2) * (σ j + τ j) ^ 2) := by
  rw [bandedToeplitz_sub, frobenius_norm_sq_bandedToeplitz hk]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.sub_apply, Pi.neg_apply]
  ring

/-- Exact squared Frobenius distance from `T_{(k)}` to its symmetric part `T_{1,(k)}^*`. -/
theorem frobenius_norm_sq_bandedToeplitz_sub_bandedToeplitzSymPart {n k : ℕ} (hk : k ≤ n)
    (σ : Fin k → ℝ) (δ : ℝ) (τ : Fin k → ℝ) :
    ‖bandedToeplitz n k σ δ τ - bandedToeplitzSymPart n k σ δ τ‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) * (σ j - τ j) ^ 2 := by
  rw [bandedToeplitzSymPart_def, frobenius_norm_sq_bandedToeplitz_sub_symm_param hk, sub_self,
    zero_pow two_ne_zero, mul_zero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Exact squared Frobenius distance from `T_{(k)}` to its shifted skew-symmetric part
`T_{2,(k)}^*`. -/
theorem frobenius_norm_sq_bandedToeplitz_sub_bandedToeplitzSkewPart {n k : ℕ} (hk : k ≤ n)
    (σ : Fin k → ℝ) (δ : ℝ) (τ : Fin k → ℝ) :
    ‖bandedToeplitz n k σ δ τ - bandedToeplitzSkewPart n k σ δ τ‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) * (σ j + τ j) ^ 2 := by
  have hneg : (fun j : Fin k ↦ (σ j - τ j) / 2) = -(fun j : Fin k ↦ (τ j - σ j) / 2) := by
    ext j; simp only [Pi.neg_apply]; ring
  rw [bandedToeplitzSkewPart_def, hneg, frobenius_norm_sq_bandedToeplitz_sub_skew_param hk,
    sub_self, zero_pow two_ne_zero, mul_zero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma frobenius_norm_sq_skew_sub_sym_eq_two_mul_corr {n k : ℕ} (hk : k ≤ n)
    (σ : Fin k → ℝ) (δ : ℝ) (τ : Fin k → ℝ) :
    ‖bandedToeplitz n k σ δ τ - bandedToeplitzSkewPart n k σ δ τ‖ ^ 2 -
        ‖bandedToeplitz n k σ δ τ - bandedToeplitzSymPart n k σ δ τ‖ ^ 2 =
      2 * bandedToeplitzNormPairCorr n k σ τ := by
  rw [frobenius_norm_sq_bandedToeplitz_sub_bandedToeplitzSkewPart hk,
    frobenius_norm_sq_bandedToeplitz_sub_bandedToeplitzSymPart hk,
    bandedToeplitzNormPairCorr_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma frobenius_norm_sq_bandedToeplitz_sub_symPart_le {n k : ℕ} (hk : k ≤ n)
    (σ : Fin k → ℝ) (δ : ℝ) (τ : Fin k → ℝ) (u : Fin k → ℝ) (d : ℝ) :
    ‖bandedToeplitz n k σ δ τ - bandedToeplitzSymPart n k σ δ τ‖ ^ 2 ≤
      ‖bandedToeplitz n k σ δ τ - bandedToeplitz n k u d u‖ ^ 2 := by
  rw [frobenius_norm_sq_bandedToeplitz_sub_bandedToeplitzSymPart hk,
    frobenius_norm_sq_bandedToeplitz_sub_symm_param hk, Finset.mul_sum]
  have h0 : 0 ≤ (n : ℝ) * (δ - d) ^ 2 := by positivity
  have hsum : ∑ j : Fin k, (1 / 2 : ℝ) * (((n - (j.1 + 1) : ℕ) : ℝ) * (σ j - τ j) ^ 2) ≤
      ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) *
        (2 * (u j - (σ j + τ j) / 2) ^ 2 + 1 / 2 * (σ j - τ j) ^ 2) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hn : 0 ≤ ((n - (j.1 + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [sq_nonneg (u j - (σ j + τ j) / 2)]
  linarith

private lemma frobenius_norm_sq_bandedToeplitz_sub_skewPart_le {n k : ℕ} (hk : k ≤ n)
    (σ : Fin k → ℝ) (δ : ℝ) (τ : Fin k → ℝ) (v : Fin k → ℝ) (d : ℝ) :
    ‖bandedToeplitz n k σ δ τ - bandedToeplitzSkewPart n k σ δ τ‖ ^ 2 ≤
      ‖bandedToeplitz n k σ δ τ - bandedToeplitz n k (-v) d v‖ ^ 2 := by
  rw [frobenius_norm_sq_bandedToeplitz_sub_bandedToeplitzSkewPart hk,
    frobenius_norm_sq_bandedToeplitz_sub_skew_param hk, Finset.mul_sum]
  have h0 : 0 ≤ (n : ℝ) * (δ - d) ^ 2 := by positivity
  have hsum : ∑ j : Fin k, (1 / 2 : ℝ) * (((n - (j.1 + 1) : ℕ) : ℝ) * (σ j + τ j) ^ 2) ≤
      ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) *
        (2 * (v j - (τ j - σ j) / 2) ^ 2 + 1 / 2 * (σ j + τ j) ^ 2) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hn : 0 ≤ ((n - (j.1 + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [sq_nonneg (v j - (τ j - σ j) / 2)]
  linarith

private lemma normal_bandedToeplitz_mem_cases {n k : ℕ} (hk : k ≤ n / 2)
    {N : Matrix (Fin n) (Fin n) ℝ} (hN : N ∈ bandedToeplitzNormalSet n k) :
    (∃ u : Fin k → ℝ, ∃ d : ℝ, N = bandedToeplitz n k u d u) ∨
      (∃ v : Fin k → ℝ, ∃ d : ℝ, N = bandedToeplitz n k (-v) d v) := by
  obtain ⟨hT, hB, hnorm⟩ := hN
  obtain ⟨u, d, v, rfl⟩ := (isToeplitz_and_isSymmBanded_iff_exists_bandedToeplitz N).mp ⟨hT, hB⟩
  rcases (isNormal_bandedToeplitz_iff hk u d v).mp hnorm with rfl | hneg
  · exact Or.inl ⟨u, d, rfl⟩
  · subst hneg
    have huv : -(-v) = v := neg_neg v
    exact Or.inr ⟨v, d, by simp⟩

/-- Exact squared Frobenius distance from `bandedToeplitz n k σ δ τ` to normal `(2k + 1)`-banded
Toeplitz matrices for `k ≤ n / 2`. -/
theorem bandedToeplitzNormalDist_sq_eq {n k : ℕ} (hk : k ≤ n / 2) (σ : Fin k → ℝ) (δ : ℝ)
    (τ : Fin k → ℝ) :
    bandedToeplitzNormalDist n k (bandedToeplitz n k σ δ τ) ^ 2 =
      (1 / 2 : ℝ) * min (∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) * (σ j - τ j) ^ 2)
        (∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) * (σ j + τ j) ^ 2) := by
  have hk_n : k ≤ n := le_trans hk (Nat.div_le_self n 2)
  set T := bandedToeplitz n k σ δ τ
  set T₁ := bandedToeplitzSymPart n k σ δ τ
  set T₂ := bandedToeplitzSkewPart n k σ δ τ
  set d := bandedToeplitzNormalDist n k T
  have h1 : d ≤ ‖T - T₁‖ :=
    bandedToeplitzNormalDist_le_of_mem (bandedToeplitzSymPart_mem_bandedToeplitzNormalSet n k σ δ τ)
  have h2 : d ≤ ‖T - T₂‖ :=
    bandedToeplitzNormalDist_le_of_mem
      (bandedToeplitzSkewPart_mem_bandedToeplitzNormalSet n k σ δ τ)
  have hmin_ge : min ‖T - T₁‖ ‖T - T₂‖ ≤ d := by
    change min ‖T - T₁‖ ‖T - T₂‖ ≤ bandedToeplitzNormalDist n k T
    rw [bandedToeplitzNormalDist_def]
    refine le_csInf ⟨‖T - 0‖, 0, zero_mem_bandedToeplitzNormalSet n k, rfl⟩ ?_
    rintro _ ⟨N, hN, rfl⟩
    rcases normal_bandedToeplitz_mem_cases hk hN with ⟨u, c, rfl⟩ | ⟨v, c, rfl⟩
    · exact (min_le_left _ _).trans (le_of_sq_le_sq
        (frobenius_norm_sq_bandedToeplitz_sub_symPart_le hk_n σ δ τ u c) (norm_nonneg _))
    · exact (min_le_right _ _).trans (le_of_sq_le_sq
        (frobenius_norm_sq_bandedToeplitz_sub_skewPart_le hk_n σ δ τ v c) (norm_nonneg _))
  have hmin_eq : d = min ‖T - T₁‖ ‖T - T₂‖ :=
    le_antisymm (le_min h1 h2) hmin_ge
  rw [hmin_eq]
  have hsq1 : ‖T - T₁‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) * (σ j - τ j) ^ 2 :=
    frobenius_norm_sq_bandedToeplitz_sub_bandedToeplitzSymPart hk_n σ δ τ
  have hsq2 : ‖T - T₂‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) * (σ j + τ j) ^ 2 :=
    frobenius_norm_sq_bandedToeplitz_sub_bandedToeplitzSkewPart hk_n σ δ τ
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← hsq1, ← hsq2]
  rcases le_total ‖T - T₁‖ ‖T - T₂‖ with hle | hge
  · have hsq : ‖T - T₁‖ ^ 2 ≤ ‖T - T₂‖ ^ 2 := by nlinarith [norm_nonneg (T - T₁)]
    rw [min_eq_left hle, min_eq_left hsq]
  · have hsq : ‖T - T₂‖ ^ 2 ≤ ‖T - T₁‖ ^ 2 := by nlinarith [norm_nonneg (T - T₂)]
    rw [min_eq_right hge, min_eq_right hsq]

/-- When `0 ≤ bandedToeplitzNormPairCorr n k σ τ`, the symmetric part `T_{1,(k)}^*` minimizes the
Frobenius distance to `T_{(k)}` over all normal `(2k + 1)`-banded Toeplitz matrices
(`k ≤ n / 2`). -/
theorem frobenius_norm_sub_bandedToeplitzSymPart_le_of_isNormal {n k : ℕ} (hk : k ≤ n / 2)
    {σ : Fin k → ℝ} (δ : ℝ) {τ : Fin k → ℝ} (hcorr : 0 ≤ bandedToeplitzNormPairCorr n k σ τ)
    {N : Matrix (Fin n) (Fin n) ℝ} (hN : N ∈ bandedToeplitzNormalSet n k) :
    ‖bandedToeplitz n k σ δ τ - bandedToeplitzSymPart n k σ δ τ‖ ≤
      ‖bandedToeplitz n k σ δ τ - N‖ := by
  have hk_n : k ≤ n := le_trans hk (Nat.div_le_self n 2)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hdiff := frobenius_norm_sq_skew_sub_sym_eq_two_mul_corr hk_n σ δ τ
  rcases normal_bandedToeplitz_mem_cases hk hN with ⟨u, d, rfl⟩ | ⟨v, d, rfl⟩
  · exact frobenius_norm_sq_bandedToeplitz_sub_symPart_le hk_n σ δ τ u d
  · have hle := frobenius_norm_sq_bandedToeplitz_sub_skewPart_le hk_n σ δ τ v d
    linarith

private lemma zero_sum_sq_param_eq {n k : ℕ} (hk : k ≤ n / 2) (hn_pos : 0 < n) (δ d : ℝ)
    (w tgt : Fin k → ℝ)
    (hsum0 : (n : ℝ) * (δ - d) ^ 2 +
      ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) * (2 * (w j - tgt j) ^ 2) = 0) :
    d = δ ∧ w = tgt := by
  have hnn1 : 0 ≤ (n : ℝ) * (δ - d) ^ 2 := by positivity
  have hnn2 : ∀ j : Fin k, 0 ≤ ((n - (j.1 + 1) : ℕ) : ℝ) * (2 * (w j - tgt j) ^ 2) :=
    fun j ↦ by positivity
  have hsum_nn : 0 ≤ ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) * (2 * (w j - tgt j) ^ 2) :=
    Finset.sum_nonneg fun j _ ↦ hnn2 j
  have hd_eq : d = δ := by
    have hnd0 : (n : ℝ) * (δ - d) ^ 2 = 0 := by linarith
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hsq0 : (δ - d) ^ 2 = 0 := (mul_eq_zero.mp hnd0).resolve_left hn_ne
    linarith [sq_eq_zero_iff.mp hsq0]
  have hw_eq : w = tgt := by
    ext j
    have hsum_eq0 : ∑ i : Fin k, ((n - (i.1 + 1) : ℕ) : ℝ) * (2 * (w i - tgt i) ^ 2) = 0 := by
      linarith
    have hj : ((n - (j.1 + 1) : ℕ) : ℝ) * (2 * (w j - tgt j) ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn2 i).mp hsum_eq0 j (Finset.mem_univ j)
    have hjlt := j.isLt
    have hnpos : (0 : ℝ) < ((n - (j.1 + 1) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < n - (j.1 + 1))
    have hsq0 : (w j - tgt j) ^ 2 = 0 := by nlinarith
    linarith [sq_eq_zero_iff.mp hsq0]
  exact ⟨hd_eq, hw_eq⟩

/-- When `0 < bandedToeplitzNormPairCorr n k σ τ`, `T_{1,(k)}^*` is the unique closest normal
`(2k + 1)`-banded Toeplitz matrix (`k ≤ n / 2`). -/
theorem frobenius_norm_sub_bandedToeplitzSymPart_eq_iff_of_pos {n k : ℕ} (hk : k ≤ n / 2)
    {σ : Fin k → ℝ} (δ : ℝ) {τ : Fin k → ℝ} (hcorr : 0 < bandedToeplitzNormPairCorr n k σ τ)
    {N : Matrix (Fin n) (Fin n) ℝ} (hN : N ∈ bandedToeplitzNormalSet n k) :
    ‖bandedToeplitz n k σ δ τ - N‖ =
        ‖bandedToeplitz n k σ δ τ - bandedToeplitzSymPart n k σ δ τ‖ ↔
      N = bandedToeplitzSymPart n k σ δ τ := by
  have hk_n : k ≤ n := le_trans hk (Nat.div_le_self n 2)
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hdiff := frobenius_norm_sq_skew_sub_sym_eq_two_mul_corr hk_n σ δ τ
  have hsq : ‖bandedToeplitz n k σ δ τ - N‖ ^ 2 =
      ‖bandedToeplitz n k σ δ τ - bandedToeplitzSymPart n k σ δ τ‖ ^ 2 := by rw [heq]
  rcases normal_bandedToeplitz_mem_cases hk hN with ⟨u, d, rfl⟩ | ⟨v, d, rfl⟩
  · rw [frobenius_norm_sq_bandedToeplitz_sub_symm_param hk_n,
      frobenius_norm_sq_bandedToeplitz_sub_bandedToeplitzSymPart hk_n, Finset.mul_sum] at hsq
    have hsum0 : (n : ℝ) * (δ - d) ^ 2 + ∑ j : Fin k,
        ((n - (j.1 + 1) : ℕ) : ℝ) * (2 * (u j - (σ j + τ j) / 2) ^ 2) = 0 := by
      have hexp : ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) *
            (2 * (u j - (σ j + τ j) / 2) ^ 2 + 1 / 2 * (σ j - τ j) ^ 2) =
          (∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) * (2 * (u j - (σ j + τ j) / 2) ^ 2)) +
            ∑ j : Fin k, 1 / 2 * (((n - (j.1 + 1) : ℕ) : ℝ) * (σ j - τ j) ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hn_pos : 0 < n := by
      by_contra hn0
      have h0 : n = 0 := Nat.eq_zero_of_not_pos hn0
      have hk0 : k = 0 := by omega
      subst h0 hk0
      simp [bandedToeplitzNormPairCorr_def] at hcorr
    obtain ⟨hd_eq, hu_eq⟩ := zero_sum_sq_param_eq hk hn_pos δ d u (fun j ↦ (σ j + τ j) / 2) hsum0
    rw [bandedToeplitzSymPart_def, hd_eq, hu_eq]
  · have hle := frobenius_norm_sq_bandedToeplitz_sub_skewPart_le hk_n σ δ τ v d
    exfalso; linarith

/-- When `bandedToeplitzNormPairCorr n k σ τ ≤ 0`, the shifted skew-symmetric part `T_{2,(k)}^*`
minimizes the Frobenius distance to `T_{(k)}` over all normal `(2k + 1)`-banded Toeplitz matrices
(`k ≤ n / 2`). -/
theorem frobenius_norm_sub_bandedToeplitzSkewPart_le_of_isNormal {n k : ℕ} (hk : k ≤ n / 2)
    {σ : Fin k → ℝ} (δ : ℝ) {τ : Fin k → ℝ} (hcorr : bandedToeplitzNormPairCorr n k σ τ ≤ 0)
    {N : Matrix (Fin n) (Fin n) ℝ} (hN : N ∈ bandedToeplitzNormalSet n k) :
    ‖bandedToeplitz n k σ δ τ - bandedToeplitzSkewPart n k σ δ τ‖ ≤
      ‖bandedToeplitz n k σ δ τ - N‖ := by
  have hk_n : k ≤ n := le_trans hk (Nat.div_le_self n 2)
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hdiff := frobenius_norm_sq_skew_sub_sym_eq_two_mul_corr hk_n σ δ τ
  rcases normal_bandedToeplitz_mem_cases hk hN with ⟨u, d, rfl⟩ | ⟨v, d, rfl⟩
  · have hle := frobenius_norm_sq_bandedToeplitz_sub_symPart_le hk_n σ δ τ u d
    linarith
  · exact frobenius_norm_sq_bandedToeplitz_sub_skewPart_le hk_n σ δ τ v d

/-- When `bandedToeplitzNormPairCorr n k σ τ < 0`, `T_{2,(k)}^*` is the unique closest normal
`(2k + 1)`-banded Toeplitz matrix (`k ≤ n / 2`). -/
theorem frobenius_norm_sub_bandedToeplitzSkewPart_eq_iff_of_neg {n k : ℕ} (hk : k ≤ n / 2)
    {σ : Fin k → ℝ} (δ : ℝ) {τ : Fin k → ℝ} (hcorr : bandedToeplitzNormPairCorr n k σ τ < 0)
    {N : Matrix (Fin n) (Fin n) ℝ} (hN : N ∈ bandedToeplitzNormalSet n k) :
    ‖bandedToeplitz n k σ δ τ - N‖ =
        ‖bandedToeplitz n k σ δ τ - bandedToeplitzSkewPart n k σ δ τ‖ ↔
      N = bandedToeplitzSkewPart n k σ δ τ := by
  have hk_n : k ≤ n := le_trans hk (Nat.div_le_self n 2)
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hdiff := frobenius_norm_sq_skew_sub_sym_eq_two_mul_corr hk_n σ δ τ
  have hsq : ‖bandedToeplitz n k σ δ τ - N‖ ^ 2 =
      ‖bandedToeplitz n k σ δ τ - bandedToeplitzSkewPart n k σ δ τ‖ ^ 2 := by rw [heq]
  rcases normal_bandedToeplitz_mem_cases hk hN with ⟨u, d, rfl⟩ | ⟨v, d, rfl⟩
  · have hle := frobenius_norm_sq_bandedToeplitz_sub_symPart_le hk_n σ δ τ u d
    exfalso; linarith
  · rw [frobenius_norm_sq_bandedToeplitz_sub_skew_param hk_n,
      frobenius_norm_sq_bandedToeplitz_sub_bandedToeplitzSkewPart hk_n, Finset.mul_sum] at hsq
    have hsum0 : (n : ℝ) * (δ - d) ^ 2 + ∑ j : Fin k,
        ((n - (j.1 + 1) : ℕ) : ℝ) * (2 * (v j - (τ j - σ j) / 2) ^ 2) = 0 := by
      have hexp : ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) *
            (2 * (v j - (τ j - σ j) / 2) ^ 2 + 1 / 2 * (σ j + τ j) ^ 2) =
          (∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) * (2 * (v j - (τ j - σ j) / 2) ^ 2)) +
            ∑ j : Fin k, 1 / 2 * (((n - (j.1 + 1) : ℕ) : ℝ) * (σ j + τ j) ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hn_pos : 0 < n := by
      by_contra hn0
      have h0 : n = 0 := Nat.eq_zero_of_not_pos hn0
      have hk0 : k = 0 := by omega
      subst h0 hk0
      simp [bandedToeplitzNormPairCorr_def] at hcorr
    obtain ⟨hd_eq, hv_eq⟩ := zero_sum_sq_param_eq hk hn_pos δ d v (fun j ↦ (τ j - σ j) / 2) hsum0
    have hneg : -v = fun j ↦ (σ j - τ j) / 2 := by
      ext j; simp only [Pi.neg_apply, hv_eq]; ring
    rw [bandedToeplitzSkewPart_def, hneg, hv_eq, hd_eq]

/-- When `bandedToeplitzNormPairCorr n k σ τ = 0`, both `T_{1,(k)}^*` and `T_{2,(k)}^*` attain
the minimum distance `bandedToeplitzNormalDist n k T_{(k)}`. -/
theorem frobenius_norm_sub_symPart_eq_skewPart_of_corr_zero {n k : ℕ} (hk : k ≤ n / 2)
    (σ : Fin k → ℝ) (δ : ℝ) (τ : Fin k → ℝ) (hcorr : bandedToeplitzNormPairCorr n k σ τ = 0) :
    ‖bandedToeplitz n k σ δ τ - bandedToeplitzSymPart n k σ δ τ‖ =
        bandedToeplitzNormalDist n k (bandedToeplitz n k σ δ τ) ∧
      ‖bandedToeplitz n k σ δ τ - bandedToeplitzSkewPart n k σ δ τ‖ =
        bandedToeplitzNormalDist n k (bandedToeplitz n k σ δ τ) := by
  have hk_n : k ≤ n := le_trans hk (Nat.div_le_self n 2)
  have hdiff := frobenius_norm_sq_skew_sub_sym_eq_two_mul_corr hk_n σ δ τ
  rw [hcorr, mul_zero] at hdiff
  have heq : ‖bandedToeplitz n k σ δ τ - bandedToeplitzSymPart n k σ δ τ‖ =
      ‖bandedToeplitz n k σ δ τ - bandedToeplitzSkewPart n k σ δ τ‖ :=
    le_antisymm
      (le_of_sq_le_sq (by linarith) (norm_nonneg _))
      (le_of_sq_le_sq (by linarith) (norm_nonneg _))
  have h1 : ‖bandedToeplitz n k σ δ τ - bandedToeplitzSymPart n k σ δ τ‖ =
      bandedToeplitzNormalDist n k (bandedToeplitz n k σ δ τ) := by
    refine le_antisymm ?_
      (bandedToeplitzNormalDist_le_of_mem
        (bandedToeplitzSymPart_mem_bandedToeplitzNormalSet n k σ δ τ))
    rw [bandedToeplitzNormalDist_def]
    refine le_csInf
      ⟨‖bandedToeplitz n k σ δ τ - 0‖, 0, zero_mem_bandedToeplitzNormalSet n k, rfl⟩ ?_
    rintro _ ⟨N, hN, rfl⟩
    exact frobenius_norm_sub_bandedToeplitzSymPart_le_of_isNormal hk δ (le_of_eq hcorr.symm) hN
  exact ⟨h1, heq.symm.trans h1⟩

private lemma frobenius_norm_bandedToeplitz_diag {n k : ℕ} (hk : k ≤ n) (δ : ℝ) :
    ‖bandedToeplitz n k 0 δ 0‖ = √(n : ℝ) * |δ| := by
  have hsq : ‖bandedToeplitz n k 0 δ 0‖ ^ 2 = (n : ℝ) * δ ^ 2 := by
    rw [frobenius_norm_sq_bandedToeplitz hk]
    simp
  refine le_antisymm ?_ ?_
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [hsq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), sq_abs]
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hsq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), sq_abs]

/-- Subtracting the main diagonal `δ • 1` leaves `bandedToeplitzNormalDist` invariant while
shifting each normal projection by `δ • 1` (at Frobenius distance `√n * |δ|`). -/
theorem bandedToeplitzNormalDist_sub_diag {n k : ℕ} (hk : k ≤ n / 2) (σ : Fin k → ℝ) (δ : ℝ)
    (τ : Fin k → ℝ) :
    bandedToeplitzNormalDist n k (bandedToeplitz n k σ 0 τ) =
        bandedToeplitzNormalDist n k (bandedToeplitz n k σ δ τ) ∧
      ‖bandedToeplitzSymPart n k σ δ τ - bandedToeplitzSymPart n k σ 0 τ‖ = √(n : ℝ) * |δ| ∧
      ‖bandedToeplitzSkewPart n k σ δ τ - bandedToeplitzSkewPart n k σ 0 τ‖ = √(n : ℝ) * |δ| := by
  have hk_n : k ≤ n := le_trans hk (Nat.div_le_self n 2)
  have hdist_sq :
      bandedToeplitzNormalDist n k (bandedToeplitz n k σ 0 τ) ^ 2 =
        bandedToeplitzNormalDist n k (bandedToeplitz n k σ δ τ) ^ 2 := by
    rw [bandedToeplitzNormalDist_sq_eq hk σ 0 τ, bandedToeplitzNormalDist_sq_eq hk σ δ τ]
  have hdist : bandedToeplitzNormalDist n k (bandedToeplitz n k σ 0 τ) =
      bandedToeplitzNormalDist n k (bandedToeplitz n k σ δ τ) :=
    le_antisymm
      (le_of_sq_le_sq (le_of_eq hdist_sq) (bandedToeplitzNormalDist_nonneg n k _))
      (le_of_sq_le_sq (le_of_eq hdist_sq.symm) (bandedToeplitzNormalDist_nonneg n k _))
  have hdiff1 : ‖bandedToeplitzSymPart n k σ δ τ - bandedToeplitzSymPart n k σ 0 τ‖ =
      √(n : ℝ) * |δ| := by
    rw [bandedToeplitzSymPart_def, bandedToeplitzSymPart_def, bandedToeplitz_sub, sub_self,
      sub_zero]
    exact frobenius_norm_bandedToeplitz_diag hk_n δ
  have hdiff2 : ‖bandedToeplitzSkewPart n k σ δ τ - bandedToeplitzSkewPart n k σ 0 τ‖ =
      √(n : ℝ) * |δ| := by
    rw [bandedToeplitzSkewPart_def, bandedToeplitzSkewPart_def, bandedToeplitz_sub, sub_self,
      sub_zero, sub_self]
    exact frobenius_norm_bandedToeplitz_diag hk_n δ
  exact ⟨hdist, hdiff1, hdiff2⟩

/-- Tridiagonal (`k = 1`, `2 ≤ n`) specialization of the Noschese–Reichel structured distance to
normality: `Δ_F(T_{(1)})² = ((n - 1) / 2) * (|σ 0| - |τ 0|)²`. -/
theorem bandedToeplitzNormalDist_tridiag_sq {n : ℕ} (hn : 2 ≤ n) (σ τ : Fin 1 → ℝ) (δ : ℝ) :
    bandedToeplitzNormalDist n 1 (bandedToeplitz n 1 σ δ τ) ^ 2 =
      ((n - 1 : ℕ) : ℝ) / 2 * (|σ 0| - |τ 0|) ^ 2 := by
  have hk : 1 ≤ n / 2 := by omega
  rw [bandedToeplitzNormalDist_sq_eq hk]
  simp only [Fin.sum_univ_one, Fin.val_zero, zero_add]
  have hmin : min (((n - 1 : ℕ) : ℝ) * (σ 0 - τ 0) ^ 2) (((n - 1 : ℕ) : ℝ) * (σ 0 + τ 0) ^ 2) =
      ((n - 1 : ℕ) : ℝ) * min ((σ 0 - τ 0) ^ 2) ((σ 0 + τ 0) ^ 2) :=
    (mul_min_of_nonneg _ _ (Nat.cast_nonneg (n - 1))).symm
  rw [hmin]
  have htr : min ((σ 0 - τ 0) ^ 2) ((σ 0 + τ 0) ^ 2) = (|σ 0| - |τ 0|) ^ 2 := by
    rcases le_or_gt 0 (σ 0 * τ 0) with hnn | hneg
    · have hle : (σ 0 - τ 0) ^ 2 ≤ (σ 0 + τ 0) ^ 2 := by nlinarith
      rw [min_eq_left hle]
      rcases mul_nonneg_iff.mp hnn with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · rw [abs_of_nonneg hs, abs_of_nonneg ht]
      · rw [abs_of_nonpos hs, abs_of_nonpos ht]; ring
    · have hle : (σ 0 + τ 0) ^ 2 ≤ (σ 0 - τ 0) ^ 2 := by nlinarith
      rw [min_eq_right hle]
      rcases mul_neg_iff.mp hneg with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · rw [abs_of_pos hs, abs_of_neg ht]; ring
      · rw [abs_of_neg hs, abs_of_pos ht]; ring
  rw [htr]
  ring

end DistanceAndProjections

end Matrix
