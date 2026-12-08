module

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
public import PaperLib.Optimization.IntegerProgramming.Basic

/-!
# Nonnegative Farkas Alternatives for Inequality, Equality, and Mixed Systems

This module derives the standard nonnegative-variable forms of Farkas's lemma over an arbitrary
linearly ordered field `K` from the Fourier–Motzkin feasibility alternative
`Matrix.exists_mulVec_le_iff_not_exists_dual` in
`PaperLib.Optimization.IntegerProgramming.Basic`.

Specifically, for finite index types `m`, `n`, `m₁`, `m₂` and matrices over `K`, we establish
both equivalence (`↔`) and exclusive-or (`Xor`) theorems of the alternative for:

1. **Inequality systems (`x ≥ 0`, `A *ᵥ x ≤ b`)**: primal feasibility holds if and only if every
   dual vector `y ≥ 0` with `Aᵀ *ᵥ y ≥ 0` (equivalently, `y ᵥ* A ≥ 0`) satisfies `b ⬝ᵥ y ≥ 0`.
2. **Mixed inequality-equality systems (`x ≥ 0`, `A *ᵥ x ≤ b`, `E *ᵥ x = d`)**: primal feasibility
   holds if and only if every `u ≥ 0` and sign-unconstrained `v` with `Aᵀ *ᵥ u + Eᵀ *ᵥ v ≥ 0`
   satisfies `b ⬝ᵥ u + d ⬝ᵥ v ≥ 0`.
3. **Standard-form equality systems (`x ≥ 0`, `A *ᵥ x = b`)**: primal feasibility holds if and only
   if every sign-unconstrained `y` with `Aᵀ *ᵥ y ≥ 0` satisfies `b ⬝ᵥ y ≥ 0`.

We also provide nontrivial positive and negative separation witnesses on `Fin 2 → ℝ` for both
inequality and mixed systems, exhibiting feasible primal solutions alongside infeasible systems
with explicit dual Farkas certificates.

## Main declarations

- `Matrix.exists_nonneg_mulVec_le_iff`, `Matrix.exists_nonneg_mulVec_le_iff_vecMul`,
  `Matrix.xor_exists_nonneg_mulVec_le`: nonnegative Farkas alternative for `x ≥ 0, A *ᵥ x ≤ b`.
- `Matrix.exists_nonneg_mulVec_le_and_eq_iff`, `Matrix.xor_exists_nonneg_mulVec_le_and_eq`:
  nonnegative Farkas alternative for mixed systems `x ≥ 0, A *ᵥ x ≤ b, E *ᵥ x = d`.
- `Matrix.xor_exists_nonneg_mulVec_eq`: exclusive-or nonnegative Farkas alternative for
  standard-form equality systems `x ≥ 0, A *ᵥ x = b` (complementing the upstream equivalence
  `Matrix.exists_nonneg_mulVec_eq_iff` from `CslibFrontier`).
- `Matrix.exists_nontrivial_nonneg_mulVec_le_separation`,
  `Matrix.exists_nontrivial_nonneg_mulVec_eq_separation`,
  `Matrix.exists_nontrivial_nonneg_mulVec_le_and_eq_separation`: explicit positive and negative
  separation witnesses on `Fin 2 → ℝ`.
-/

@[expose] public section

namespace Matrix

section NonnegFarkas

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Nonnegative Farkas lemma for linear inequalities (equivalence form).** Over any linearly
ordered field `K`, the system `x ≥ 0`, `A *ᵥ x ≤ b` has a solution `x : n → K` if and only if
every nonnegative multiplier vector `y : m → K` satisfying `0 ≤ Aᵀ *ᵥ y` also satisfies
`0 ≤ b ⬝ᵥ y`. -/
theorem exists_nonneg_mulVec_le_iff {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) (b : m → K) :
    (∃ x : n → K, 0 ≤ x ∧ A *ᵥ x ≤ b) ↔
      ∀ y : m → K, 0 ≤ y → 0 ≤ Aᵀ *ᵥ y → 0 ≤ b ⬝ᵥ y := by
  classical
  let D : Matrix (m ⊕ n) n K :=
    Matrix.of fun r c ↦ Sum.elim (fun i ↦ A i c) (fun j ↦ if j = c then (-1 : K) else 0) r
  let d : m ⊕ n → K := Sum.elim b 0
  have hD_inl (x : n → K) (i : m) : (D *ᵥ x) (Sum.inl i) = (A *ᵥ x) i := by
    simp [D, mulVec, dotProduct]
  have hD_inr (x : n → K) (j : n) : (D *ᵥ x) (Sum.inr j) = -x j := by
    simp [D, mulVec, dotProduct]
  have hprimal : (∃ x : n → K, 0 ≤ x ∧ A *ᵥ x ≤ b) ↔ ∃ x : n → K, D *ᵥ x ≤ d := by
    refine exists_congr fun x ↦ ?_
    constructor
    · rintro ⟨hx0, hAx⟩ r
      cases r with
      | inl i => simpa [d, hD_inl] using hAx i
      | inr j => simpa [d, hD_inr] using neg_nonpos.mpr (hx0 j)
    · intro hDx
      refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · exact neg_nonpos.mp (by simpa [d, hD_inr] using hDx (Sum.inr j))
      · simpa [d, hD_inl] using hDx (Sum.inl i)
  rw [hprimal, D.exists_mulVec_le_iff_not_exists_dual d]
  have hDt (w : m ⊕ n → K) (j : n) :
      (Dᵀ *ᵥ w) j = (Aᵀ *ᵥ fun i ↦ w (Sum.inl i)) j - w (Sum.inr j) := by
    simp [D, mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, sub_eq_add_neg]
  have hdual :
      (∃ w : m ⊕ n → K, 0 ≤ w ∧ Dᵀ *ᵥ w = 0 ∧ w ⬝ᵥ d < 0) ↔
        ∃ y : m → K, 0 ≤ y ∧ 0 ≤ Aᵀ *ᵥ y ∧ b ⬝ᵥ y < 0 := by
    constructor
    · rintro ⟨w, hw0, hDw, hwd⟩
      let y : m → K := fun i ↦ w (Sum.inl i)
      have hz_eq : Aᵀ *ᵥ y = fun j ↦ w (Sum.inr j) := by
        ext j
        have hj : (Dᵀ *ᵥ w) j = 0 := congrFun hDw j
        rw [hDt w j] at hj
        exact sub_eq_zero.mp hj
      have hdot : b ⬝ᵥ y = w ⬝ᵥ d := by
        rw [dotProduct_comm b y]
        simp [d, y, dotProduct, Fintype.sum_sum_type]
      refine ⟨y, fun i ↦ hw0 (Sum.inl i), ?_, hdot ▸ hwd⟩
      rw [hz_eq]
      exact fun j ↦ hw0 (Sum.inr j)
    · rintro ⟨y, hy0, hAy0, hby⟩
      refine ⟨Sum.elim y (Aᵀ *ᵥ y), fun r ↦ ?_, ?_, ?_⟩
      · cases r with
        | inl i => exact hy0 i
        | inr j => exact hAy0 j
      · ext j
        rw [hDt _ j]
        simp
      · have hdot : Sum.elim y (Aᵀ *ᵥ y) ⬝ᵥ d = b ⬝ᵥ y := by
          rw [dotProduct_comm b y]
          simp [d, dotProduct, Fintype.sum_sum_type]
        rwa [hdot]
  rw [hdual]
  push Not
  rfl

/-- **Nonnegative Farkas lemma for linear inequalities (row-vector `vecMul` form).** Over any
linearly ordered field `K`, the system `x ≥ 0`, `A *ᵥ x ≤ b` has a solution `x : n → K` if and
only if every nonnegative vector `y : m → K` satisfying `0 ≤ y ᵥ* A` also satisfies
`0 ≤ y ⬝ᵥ b`. -/
theorem exists_nonneg_mulVec_le_iff_vecMul {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) (b : m → K) :
    (∃ x : n → K, 0 ≤ x ∧ A *ᵥ x ≤ b) ↔
      ∀ y : m → K, 0 ≤ y → 0 ≤ y ᵥ* A → 0 ≤ y ⬝ᵥ b := by
  rw [A.exists_nonneg_mulVec_le_iff b]
  simp only [mulVec_transpose, dotProduct_comm b]

/-- **Nonnegative Farkas alternative for linear inequalities (exclusive-or form).** Over any
linearly ordered field `K`, either `x ≥ 0, A *ᵥ x ≤ b` has a primal solution `x : n → K`, or there
exists a nonnegative dual certificate `y : m → K` with `0 ≤ Aᵀ *ᵥ y` and `b ⬝ᵥ y < 0`, and never
both. -/
theorem xor_exists_nonneg_mulVec_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) (b : m → K) :
    Xor (∃ x : n → K, 0 ≤ x ∧ A *ᵥ x ≤ b)
      (∃ y : m → K, 0 ≤ y ∧ 0 ≤ Aᵀ *ᵥ y ∧ b ⬝ᵥ y < 0) := by
  rw [xor_iff_iff_not, A.exists_nonneg_mulVec_le_iff b]
  push Not
  rfl

/-- **Nonnegative Farkas lemma for mixed inequality-equality systems (equivalence form).** Over
any linearly ordered field `K`, the mixed system `x ≥ 0`, `A *ᵥ x ≤ b`, `E *ᵥ x = d` has a
solution `x : n → K` if and only if for every nonnegative `u : m₁ → K` and every
sign-unconstrained `v : m₂ → K`, `0 ≤ Aᵀ *ᵥ u + Eᵀ *ᵥ v` implies `0 ≤ b ⬝ᵥ u + d ⬝ᵥ v`. -/
theorem exists_nonneg_mulVec_le_and_eq_iff {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix m₁ n K) (b : m₁ → K) (E : Matrix m₂ n K) (d : m₂ → K) :
    (∃ x : n → K, 0 ≤ x ∧ A *ᵥ x ≤ b ∧ E *ᵥ x = d) ↔
      ∀ (u : m₁ → K) (v : m₂ → K), 0 ≤ u → 0 ≤ Aᵀ *ᵥ u + Eᵀ *ᵥ v → 0 ≤ b ⬝ᵥ u + d ⬝ᵥ v := by
  let M : Matrix (m₁ ⊕ (m₂ ⊕ m₂)) n K :=
    Matrix.of fun r c ↦
      Sum.elim (fun i ↦ A i c) (Sum.elim (fun j ↦ E j c) (fun j ↦ -E j c)) r
  let rhs : m₁ ⊕ (m₂ ⊕ m₂) → K := Sum.elim b (Sum.elim d (-d))
  have hM_inl (x : n → K) (i : m₁) : (M *ᵥ x) (Sum.inl i) = (A *ᵥ x) i := by
    simp [M, mulVec, dotProduct]
  have hM_inr_inl (x : n → K) (j : m₂) : (M *ᵥ x) (Sum.inr (Sum.inl j)) = (E *ᵥ x) j := by
    simp [M, mulVec, dotProduct]
  have hM_inr_inr (x : n → K) (j : m₂) : (M *ᵥ x) (Sum.inr (Sum.inr j)) = -(E *ᵥ x) j := by
    simp [M, mulVec, dotProduct, Finset.sum_neg_distrib]
  have hprimal :
      (∃ x : n → K, 0 ≤ x ∧ A *ᵥ x ≤ b ∧ E *ᵥ x = d) ↔
        ∃ x : n → K, 0 ≤ x ∧ M *ᵥ x ≤ rhs := by
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨hAx, hEx⟩ r
      cases r with
      | inl i => simpa [rhs, hM_inl] using hAx i
      | inr r' =>
        cases r' with
        | inl j =>
          have hj : (E *ᵥ x) j = d j := congrFun hEx j
          simpa [rhs, hM_inr_inl] using hj.le
        | inr j =>
          have hj : (E *ᵥ x) j = d j := congrFun hEx j
          simp [rhs, hM_inr_inr, hj]
    · intro hMx
      refine ⟨fun i ↦ ?_, funext fun j ↦ le_antisymm ?_ ?_⟩
      · simpa [rhs, hM_inl] using hMx (Sum.inl i)
      · simpa [rhs, hM_inr_inl] using hMx (Sum.inr (Sum.inl j))
      · exact neg_le_neg_iff.mp (by simpa [rhs, hM_inr_inr] using hMx (Sum.inr (Sum.inr j)))
  have hMt (w : m₁ ⊕ (m₂ ⊕ m₂) → K) :
      Mᵀ *ᵥ w = Aᵀ *ᵥ (fun i ↦ w (Sum.inl i)) +
        Eᵀ *ᵥ ((fun j ↦ w (Sum.inr (Sum.inl j))) - fun j ↦ w (Sum.inr (Sum.inr j))) := by
    ext k
    simp only [M, mulVec, dotProduct, transpose_apply, Fintype.sum_sum_type, of_apply,
      Sum.elim_inl, Sum.elim_inr, neg_mul, Pi.add_apply, Pi.sub_apply, mul_sub,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  have hdot (w : m₁ ⊕ (m₂ ⊕ m₂) → K) :
      rhs ⬝ᵥ w = b ⬝ᵥ (fun i ↦ w (Sum.inl i)) +
        d ⬝ᵥ ((fun j ↦ w (Sum.inr (Sum.inl j))) - fun j ↦ w (Sum.inr (Sum.inr j))) := by
    simp only [rhs, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      Pi.sub_apply, neg_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  rw [hprimal, M.exists_nonneg_mulVec_le_iff rhs]
  constructor
  · intro h u v hu huv
    let vpos : m₂ → K := fun j ↦ max (v j) 0
    let vneg : m₂ → K := fun j ↦ max (-v j) 0
    have hv_sub : vpos - vneg = v := by
      ext j
      simp only [Pi.sub_apply, vpos, vneg]
      rcases le_total 0 (v j) with hj | hj
      · rw [max_eq_left hj, max_eq_right (neg_nonpos.mpr hj), sub_zero]
      · rw [max_eq_right hj, max_eq_left (neg_nonneg.mpr hj), zero_sub, neg_neg]
    let w : m₁ ⊕ (m₂ ⊕ m₂) → K := Sum.elim u (Sum.elim vpos vneg)
    have hw0 : 0 ≤ w := fun r ↦ by
      cases r with
      | inl i => exact hu i
      | inr r' =>
        cases r' with
        | inl j => exact le_max_right (v j) 0
        | inr j => exact le_max_right (-v j) 0
    have hMtw : Mᵀ *ᵥ w = Aᵀ *ᵥ u + Eᵀ *ᵥ v := by
      rw [hMt w]
      simpa [w] using congrArg (fun t ↦ Aᵀ *ᵥ u + Eᵀ *ᵥ t) hv_sub
    have hrhsw : rhs ⬝ᵥ w = b ⬝ᵥ u + d ⬝ᵥ v := by
      rw [hdot w]
      simpa [w] using congrArg (fun t ↦ b ⬝ᵥ u + d ⬝ᵥ t) hv_sub
    rw [← hrhsw]
    exact h w hw0 (hMtw ▸ huv)
  · intro h w hw0 hMtw
    rw [hdot w]
    rw [hMt w] at hMtw
    exact h (fun i ↦ w (Sum.inl i))
      ((fun j ↦ w (Sum.inr (Sum.inl j))) - fun j ↦ w (Sum.inr (Sum.inr j)))
      (fun i ↦ hw0 (Sum.inl i)) hMtw

/-- **Nonnegative Farkas alternative for mixed inequality-equality systems (exclusive-or form).**
Over any linearly ordered field `K`, either `x ≥ 0, A *ᵥ x ≤ b, E *ᵥ x = d` has a primal solution
`x : n → K`, or there exist `u : m₁ → K` with `0 ≤ u` and sign-unconstrained `v : m₂ → K`
satisfying `0 ≤ Aᵀ *ᵥ u + Eᵀ *ᵥ v` and `b ⬝ᵥ u + d ⬝ᵥ v < 0`, and never both. -/
theorem xor_exists_nonneg_mulVec_le_and_eq {m₁ m₂ n : Type*}
    [Fintype m₁] [Fintype m₂] [Fintype n]
    (A : Matrix m₁ n K) (b : m₁ → K) (E : Matrix m₂ n K) (d : m₂ → K) :
    Xor (∃ x : n → K, 0 ≤ x ∧ A *ᵥ x ≤ b ∧ E *ᵥ x = d)
      (∃ (u : m₁ → K) (v : m₂ → K),
        0 ≤ u ∧ 0 ≤ Aᵀ *ᵥ u + Eᵀ *ᵥ v ∧ b ⬝ᵥ u + d ⬝ᵥ v < 0) := by
  rw [xor_iff_iff_not, A.exists_nonneg_mulVec_le_and_eq_iff b E d]
  push Not
  rfl

/-- **Nonnegative Farkas alternative for standard-form linear equalities (exclusive-or form).**
Over any linearly ordered field `K`, either `x ≥ 0, A *ᵥ x = b` has a primal solution `x : n → K`,
or there exists a sign-unconstrained dual certificate `y : m → K` with `0 ≤ Aᵀ *ᵥ y` and
`b ⬝ᵥ y < 0`, and never both. -/
theorem xor_exists_nonneg_mulVec_eq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) (b : m → K) :
    Xor (∃ x : n → K, 0 ≤ x ∧ A *ᵥ x = b)
      (∃ y : m → K, 0 ≤ Aᵀ *ᵥ y ∧ b ⬝ᵥ y < 0) := by
  rw [xor_iff_iff_not, A.exists_nonneg_mulVec_eq_iff b]
  simp only [← mulVec_transpose, dotProduct_comm _ b]
  push Not
  rfl

end NonnegFarkas

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Nontrivial positive and negative separation witness on `Fin 2 → ℝ` for the nonnegative
inequality Farkas alternative: exhibits a feasible system `x ≥ 0, A₁ *ᵥ x ≤ b₁` alongside an
infeasible system `x ≥ 0, A₂ *ᵥ x ≤ b₂` certified by an explicit dual vector `y ≥ 0` with
`0 ≤ A₂ᵀ *ᵥ y` and `b₂ ⬝ᵥ y < 0`. -/
theorem exists_nontrivial_nonneg_mulVec_le_separation :
    ∃ (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℝ) (b₁ b₂ : Fin 2 → ℝ),
      Nontrivial (Fin 2 → ℝ) ∧
        (∃ x : Fin 2 → ℝ, 0 ≤ x ∧ A₁ *ᵥ x ≤ b₁) ∧
        (¬ ∃ x : Fin 2 → ℝ, 0 ≤ x ∧ A₂ *ᵥ x ≤ b₂) ∧
        (∃ y : Fin 2 → ℝ, 0 ≤ y ∧ 0 ≤ A₂ᵀ *ᵥ y ∧ b₂ ⬝ᵥ y < 0) := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else 2
  let b₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 3
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then 2 else -1
  let b₂ : Fin 2 → ℝ := fun _ ↦ -1
  have hfeas : ∃ x : Fin 2 → ℝ, 0 ≤ x ∧ A₁ *ᵥ x ≤ b₁ := by
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun i ↦ ?_⟩
    fin_cases i <;> norm_num [A₁, b₁, mulVec, dotProduct, Fin.sum_univ_two]
  have hcert : ∃ y : Fin 2 → ℝ, 0 ≤ y ∧ 0 ≤ A₂ᵀ *ᵥ y ∧ b₂ ⬝ᵥ y < 0 := by
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun j ↦ ?_, ?_⟩
    · fin_cases j <;> simp [A₂, mulVec, dotProduct, Fin.sum_univ_two]
    · simp [b₂, dotProduct]
  have hinfeas : ¬ ∃ x : Fin 2 → ℝ, 0 ≤ x ∧ A₂ *ᵥ x ≤ b₂ :=
    (A₂.xor_exists_nonneg_mulVec_le b₂).elim (fun h ↦ absurd hcert h.2) (fun h ↦ h.2)
  exact ⟨A₁, A₂, b₁, b₂, inferInstance, hfeas, hinfeas, hcert⟩

/-- Nontrivial positive and negative separation witness on `Fin 2 → ℝ` for the standard-form
equality Farkas alternative: exhibits a feasible system `x ≥ 0, A *ᵥ x = b₁` alongside an
infeasible system `x ≥ 0, A *ᵥ x = b₂` certified by an explicit sign-unconstrained dual vector `y`
with `0 ≤ Aᵀ *ᵥ y` and `b₂ ⬝ᵥ y < 0`. -/
theorem exists_nontrivial_nonneg_mulVec_eq_separation :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b₁ b₂ : Fin 2 → ℝ),
      Nontrivial (Fin 2 → ℝ) ∧
        (∃ x : Fin 2 → ℝ, 0 ≤ x ∧ A *ᵥ x = b₁) ∧
        (¬ ∃ x : Fin 2 → ℝ, 0 ≤ x ∧ A *ᵥ x = b₂) ∧
        (∃ y : Fin 2 → ℝ, 0 ≤ Aᵀ *ᵥ y ∧ b₂ ⬝ᵥ y < 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else 2
  let b₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 3
  let b₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 1
  have hfeas : ∃ x : Fin 2 → ℝ, 0 ≤ x ∧ A *ᵥ x = b₁ := by
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, funext fun i ↦ ?_⟩
    fin_cases i <;> norm_num [A, b₁, mulVec, dotProduct, Fin.sum_univ_two]
  have hcert : ∃ y : Fin 2 → ℝ, 0 ≤ Aᵀ *ᵥ y ∧ b₂ ⬝ᵥ y < 0 := by
    refine ⟨fun i ↦ if i = 0 then -1 else 1, fun j ↦ ?_, ?_⟩
    · fin_cases j <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_two]
    · norm_num [b₂, dotProduct, Fin.sum_univ_two]
  have hinfeas : ¬ ∃ x : Fin 2 → ℝ, 0 ≤ x ∧ A *ᵥ x = b₂ :=
    (A.xor_exists_nonneg_mulVec_eq b₂).elim (fun h ↦ absurd hcert h.2) (fun h ↦ h.2)
  exact ⟨A, b₁, b₂, inferInstance, hfeas, hinfeas, hcert⟩

/-- Nontrivial positive and negative separation witness on `Fin 2 → ℝ` for the mixed nonnegative
Farkas alternative: exhibits a feasible mixed system `x ≥ 0, A *ᵥ x ≤ b₁, E *ᵥ x = d` alongside an
infeasible mixed system `x ≥ 0, A *ᵥ x ≤ b₂, E *ᵥ x = d` certified by an explicit dual pair
`(u, v)` with `u ≥ 0`, negative equality multiplier `v`, `0 ≤ Aᵀ *ᵥ u + Eᵀ *ᵥ v`, and
`b₂ ⬝ᵥ u + d ⬝ᵥ v < 0`. -/
theorem exists_nontrivial_nonneg_mulVec_le_and_eq_separation :
    ∃ (A E : Matrix (Fin 1) (Fin 2) ℝ) (b₁ b₂ d : Fin 1 → ℝ),
      Nontrivial (Fin 2 → ℝ) ∧
        (∃ x : Fin 2 → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ b₁ ∧ E *ᵥ x = d) ∧
        (¬ ∃ x : Fin 2 → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ b₂ ∧ E *ᵥ x = d) ∧
        (∃ (u v : Fin 1 → ℝ), 0 ≤ u ∧ 0 ≤ Aᵀ *ᵥ u + Eᵀ *ᵥ v ∧ b₂ ⬝ᵥ u + d ⬝ᵥ v < 0) := by
  let A : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun _ j ↦ if j = 0 then 1 else 2
  let E : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let b₁ : Fin 1 → ℝ := fun _ ↦ 3
  let b₂ : Fin 1 → ℝ := fun _ ↦ 1
  let d : Fin 1 → ℝ := fun _ ↦ 2
  have hfeas : ∃ x : Fin 2 → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ b₁ ∧ E *ᵥ x = d := by
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun i ↦ ?_, funext fun i ↦ ?_⟩
    · fin_cases i
      norm_num [A, b₁, mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases i
      simp [E, d, mulVec, dotProduct]
  have hcert :
      ∃ (u v : Fin 1 → ℝ), 0 ≤ u ∧ 0 ≤ Aᵀ *ᵥ u + Eᵀ *ᵥ v ∧ b₂ ⬝ᵥ u + d ⬝ᵥ v < 0 := by
    refine ⟨fun _ ↦ 1, fun _ ↦ -1, fun _ ↦ zero_le_one, fun j ↦ ?_, ?_⟩
    · fin_cases j <;> simp [A, E, mulVec, dotProduct]
    · simp [b₂, d, dotProduct]
  have hinfeas : ¬ ∃ x : Fin 2 → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ b₂ ∧ E *ᵥ x = d :=
    (A.xor_exists_nonneg_mulVec_le_and_eq b₂ E d).elim (fun h ↦ absurd hcert h.2) (fun h ↦ h.2)
  exact ⟨A, E, b₁, b₂, d, inferInstance, hfeas, hinfeas, hcert⟩

end Witnesses

end Matrix
