module

public import Mathlib.Analysis.Convex.Basic
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Toeplitz Matrices, Banded Toeplitz Matrices, and Diagonal-Averaging Projections

This module develops foundational algebraic, symmetry, Frobenius-norm, and projection theory for
finite square Toeplitz and `(2k + 1)`-banded Toeplitz matrices over general rings,
characteristic-zero fields, and `ℝ`:

- **Toeplitz and `(2k + 1)`-banded predicates and constructors**: `Matrix.IsToeplitz`,
  `Matrix.IsSymmBanded`, `Matrix.toeplitzOfInt`, `Matrix.bandedToeplitz`,
  `Matrix.IsShiftedSkewSymm`, `Matrix.bandedToeplitzSymPart`, and `Matrix.bandedToeplitzSkewPart`,
  together with closedness, convexity, entrywise `@[simp]` API, and the equivalence
  `A.IsToeplitz ∧ A.IsSymmBanded k ↔ ∃ σ δ τ, A = bandedToeplitz n k σ δ τ`.
- **Algebraic, symmetry, and Frobenius norm properties**: linearity, transpose, symmetry and
  shifted skew-symmetry characterizations (`σ = τ` and `σ = -τ` when `k ≤ n / 2`), exact
  Frobenius norm identity for `bandedToeplitz n k σ δ τ` when `k ≤ n`, and symmetric/skew-symmetric
  Frobenius orthogonality splitting
  `‖T_{(k)} - X‖_F² = ‖T_{1,(k)}^* - X‖_F² + ‖T_{2,(k)}^* - δ I‖_F²`.
- **Diagonal-averaging Frobenius projections**: `Matrix.toeplitzDiagAvg`, `Matrix.toeplitzProj`,
  and `Matrix.bandedToeplitzProj`, proved to be the Frobenius-orthogonal projections (and unique
  closest approximations) onto the subspaces of Toeplitz and `(2k + 1)`-banded Toeplitz matrices.

## Main declarations

- `Matrix.IsToeplitz`, `Matrix.IsSymmBanded`, `Matrix.toeplitzOfInt`, `Matrix.bandedToeplitz`,
  `Matrix.IsShiftedSkewSymm`, `Matrix.bandedToeplitzSymPart`, `Matrix.bandedToeplitzSkewPart`.
- `Matrix.isSymm_bandedToeplitz_iff`, `Matrix.isShiftedSkewSymm_bandedToeplitz_iff`,
  `Matrix.frobenius_norm_sq_bandedToeplitz`, `Matrix.frobenius_inner_eq_zero_of_isSymm_of_skew`,
  `Matrix.frobenius_norm_sq_bandedToeplitz_sub_isSymm`.
- `Matrix.toeplitzDiagAvg`, `Matrix.toeplitzProj`, `Matrix.bandedToeplitzProj`,
  `Matrix.frobenius_norm_sub_toeplitzProj_le`, `Matrix.frobenius_norm_sub_toeplitzProj_eq_iff`,
  `Matrix.frobenius_norm_sub_bandedToeplitzProj_le`,
  `Matrix.frobenius_norm_sub_bandedToeplitzProj_eq_iff`.
-/

@[expose] public section

noncomputable section

namespace Matrix

/-! ### 1. Toeplitz, Banded, and Parameterized Banded Toeplitz Matrices -/

section PredicatesAndConstructors

/-- A square matrix `A : Matrix (Fin n) (Fin n) R` is **Toeplitz** if entries depend only on the
diagonal offset `(i : ℤ) - j`. -/
def IsToeplitz {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j i' j' : Fin n, (i : ℤ) - j = (i' : ℤ) - j' → A i j = A i' j'

/-- Definitional expansion of `Matrix.IsToeplitz`. -/
theorem isToeplitz_def {n : ℕ} {R : Type*} (A : Matrix (Fin n) (Fin n) R) :
    A.IsToeplitz ↔ ∀ i j i' j' : Fin n, (i : ℤ) - j = (i' : ℤ) - j' → A i j = A i' j' :=
  Iff.rfl

/-- Characterization of `Matrix.IsToeplitz`. -/
theorem isToeplitz_iff {n : ℕ} {R : Type*} {A : Matrix (Fin n) (Fin n) R} :
    A.IsToeplitz ↔ ∀ i j i' j' : Fin n, (i : ℤ) - j = (i' : ℤ) - j' → A i j = A i' j' :=
  Iff.rfl

@[simp] theorem isToeplitz_zero {n : ℕ} {R : Type*} [Zero R] :
    (0 : Matrix (Fin n) (Fin n) R).IsToeplitz :=
  fun _ _ _ _ _ ↦ rfl

@[simp] theorem isToeplitz_one {n : ℕ} {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin n) (Fin n) R).IsToeplitz := by
  intro i j i' j' hij
  by_cases h : i = j
  · subst h
    have h' : i' = j' := Fin.ext (by omega)
    subst h'
    simp only [Matrix.one_apply_eq]
  · have h' : i' ≠ j' := fun hEq ↦ h (Fin.ext (by omega))
    simp [Matrix.one_apply_ne h, Matrix.one_apply_ne h']

theorem IsToeplitz.add {n : ℕ} {R : Type*} [Add R] {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsToeplitz) (hB : B.IsToeplitz) : (A + B).IsToeplitz :=
  fun i j i' j' h ↦ congrArg₂ (· + ·) (hA i j i' j' h) (hB i j i' j' h)

theorem IsToeplitz.neg {n : ℕ} {R : Type*} [Neg R] {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsToeplitz) : (-A).IsToeplitz :=
  fun i j i' j' h ↦ congrArg Neg.neg (hA i j i' j' h)

theorem IsToeplitz.sub {n : ℕ} {R : Type*} [Sub R] {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsToeplitz) (hB : B.IsToeplitz) : (A - B).IsToeplitz :=
  fun i j i' j' h ↦ congrArg₂ (· - ·) (hA i j i' j' h) (hB i j i' j' h)

theorem IsToeplitz.smul {n : ℕ} {S R : Type*} [SMul S R] (c : S)
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsToeplitz) : (c • A).IsToeplitz :=
  fun i j i' j' h ↦ congrArg (c • ·) (hA i j i' j' h)

@[simp] theorem isToeplitz_smul_one {n : ℕ} {R : Type*} [MonoidWithZero R] (c : R) :
    (c • (1 : Matrix (Fin n) (Fin n) R)).IsToeplitz :=
  (isToeplitz_one).smul c

theorem IsToeplitz.transpose {n : ℕ} {R : Type*} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsToeplitz) : Aᵀ.IsToeplitz :=
  fun i j i' j' h ↦ hA j i j' i' (by omega)

theorem IsToeplitz.conjTranspose {n : ℕ} {R : Type*} [Star R] {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsToeplitz) : Aᴴ.IsToeplitz :=
  fun i j i' j' h ↦ congrArg star (hA j i j' i' (by omega))

/-- The set of real `n × n` Toeplitz matrices is closed. -/
theorem isClosed_setOf_isToeplitz (n : ℕ) :
    IsClosed {A : Matrix (Fin n) (Fin n) ℝ | A.IsToeplitz} := by
  have heq : {A : Matrix (Fin n) (Fin n) ℝ | A.IsToeplitz} =
      ⋂ (p : (Fin n × Fin n) × (Fin n × Fin n))
        (_ : (p.1.1 : ℤ) - p.1.2 = (p.2.1 : ℤ) - p.2.2),
        {A : Matrix (Fin n) (Fin n) ℝ | A p.1.1 p.1.2 = A p.2.1 p.2.2} := by
    ext A; simp [IsToeplitz]
  rw [heq]
  refine isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_eq ((continuous_apply p.1.2).comp (continuous_apply p.1.1))
    ((continuous_apply p.2.2).comp (continuous_apply p.2.1))

/-- The set of real `n × n` Toeplitz matrices is convex. -/
theorem convex_setOf_isToeplitz (n : ℕ) :
    Convex ℝ {A : Matrix (Fin n) (Fin n) ℝ | A.IsToeplitz} := by
  intro A hA B hB a b _ _ _
  exact (hA.smul a).add (hB.smul b)

/-- A square matrix `A : Matrix (Fin n) (Fin n) R` is **`(2k + 1)`-banded** (symmetrically banded
with half-bandwidth `k`) if all entries with index distance `|i - j| > k` vanish. -/
def IsSymmBanded {n : ℕ} {R : Type*} [Zero R] (k : ℕ) (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, i.1 + k < j.1 ∨ j.1 + k < i.1 → A i j = 0

/-- Definitional expansion of `Matrix.IsSymmBanded`. -/
theorem isSymmBanded_def {n : ℕ} {R : Type*} [Zero R] (k : ℕ) (A : Matrix (Fin n) (Fin n) R) :
    A.IsSymmBanded k ↔ ∀ i j : Fin n, i.1 + k < j.1 ∨ j.1 + k < i.1 → A i j = 0 :=
  Iff.rfl

/-- Characterization of `Matrix.IsSymmBanded`. -/
theorem isSymmBanded_iff {n : ℕ} {R : Type*} [Zero R] {k : ℕ} {A : Matrix (Fin n) (Fin n) R} :
    A.IsSymmBanded k ↔ ∀ i j : Fin n, i.1 + k < j.1 ∨ j.1 + k < i.1 → A i j = 0 :=
  Iff.rfl

theorem IsSymmBanded.mono {n : ℕ} {R : Type*} [Zero R] {k m : ℕ} (hkm : k ≤ m)
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSymmBanded k) : A.IsSymmBanded m := by
  intro i j hij
  exact hA i j (hij.imp (fun h ↦ by omega) (fun h ↦ by omega))

@[simp] theorem isSymmBanded_zero {n : ℕ} {R : Type*} [Zero R] (k : ℕ) :
    (0 : Matrix (Fin n) (Fin n) R).IsSymmBanded k :=
  fun _ _ _ ↦ rfl

@[simp] theorem isSymmBanded_one {n : ℕ} {R : Type*} [Zero R] [One R] (k : ℕ) :
    (1 : Matrix (Fin n) (Fin n) R).IsSymmBanded k := by
  intro i j hij
  have hne : i ≠ j := fun h ↦ by subst h; omega
  exact Matrix.one_apply_ne hne

theorem IsSymmBanded.add {n : ℕ} {R : Type*} [AddZeroClass R] {k : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : A.IsSymmBanded k) (hB : B.IsSymmBanded k) :
    (A + B).IsSymmBanded k :=
  fun i j h ↦ by simp [hA i j h, hB i j h]

theorem IsSymmBanded.neg {n : ℕ} {R : Type*} [AddGroup R] {k : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSymmBanded k) : (-A).IsSymmBanded k :=
  fun i j h ↦ by simp [hA i j h]

theorem IsSymmBanded.sub {n : ℕ} {R : Type*} [AddGroup R] {k : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (hA : A.IsSymmBanded k) (hB : B.IsSymmBanded k) :
    (A - B).IsSymmBanded k :=
  fun i j h ↦ by simp [hA i j h, hB i j h]

theorem IsSymmBanded.smul {n : ℕ} {S R : Type*} [Zero R] [SMulZeroClass S R] (c : S) {k : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSymmBanded k) : (c • A).IsSymmBanded k :=
  fun i j h ↦ by simp [hA i j h]

@[simp] theorem isSymmBanded_smul_one {n : ℕ} {R : Type*} [MonoidWithZero R] (k : ℕ) (c : R) :
    (c • (1 : Matrix (Fin n) (Fin n) R)).IsSymmBanded k :=
  (isSymmBanded_one k).smul c

theorem IsSymmBanded.transpose {n : ℕ} {R : Type*} [Zero R] {k : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsSymmBanded k) : Aᵀ.IsSymmBanded k :=
  fun i j h ↦ hA j i h.symm

/-- The set of real `n × n` `(2k + 1)`-banded matrices is closed. -/
theorem isClosed_setOf_isSymmBanded (n k : ℕ) :
    IsClosed {A : Matrix (Fin n) (Fin n) ℝ | A.IsSymmBanded k} := by
  have heq : {A : Matrix (Fin n) (Fin n) ℝ | A.IsSymmBanded k} =
      ⋂ (p : Fin n × Fin n) (_ : p.1.1 + k < p.2.1 ∨ p.2.1 + k < p.1.1),
        {A : Matrix (Fin n) (Fin n) ℝ | A p.1 p.2 = 0} := by
    ext A; simp [IsSymmBanded]
  rw [heq]
  refine isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ ?_
  exact isClosed_eq ((continuous_apply p.2).comp (continuous_apply p.1)) continuous_const

/-- The set of real `n × n` `(2k + 1)`-banded matrices is convex. -/
theorem convex_setOf_isSymmBanded (n k : ℕ) :
    Convex ℝ {A : Matrix (Fin n) (Fin n) ℝ | A.IsSymmBanded k} := by
  intro A hA B hB a b _ _ _
  exact (hA.smul a).add (hB.smul b)

/-- Toeplitz matrix `T_{i, j} = c (i - j)` of order `n` determined by `c : ℤ → R`. -/
def toeplitzOfInt (n : ℕ) {R : Type*} (c : ℤ → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ c ((i : ℤ) - j)

/-- Definitional expansion of `Matrix.toeplitzOfInt`. -/
theorem toeplitzOfInt_def (n : ℕ) {R : Type*} (c : ℤ → R) :
    toeplitzOfInt n c = Matrix.of (fun (i j : Fin n) ↦ c ((i : ℤ) - j)) := rfl

/-- Entry formula for `Matrix.toeplitzOfInt`. -/
@[simp, grind =] theorem toeplitzOfInt_apply (n : ℕ) {R : Type*} (c : ℤ → R) (i j : Fin n) :
    toeplitzOfInt n c i j = c ((i : ℤ) - j) := rfl

/-- Every `Matrix.toeplitzOfInt n c` satisfies `Matrix.IsToeplitz`. -/
theorem isToeplitz_toeplitzOfInt (n : ℕ) {R : Type*} (c : ℤ → R) :
    (toeplitzOfInt n c).IsToeplitz :=
  fun _ _ _ _ h ↦ by simp [h]

/-- A matrix over a pointed set (`[Zero R]`) satisfies `Matrix.IsToeplitz` if and only if it is of
the form `Matrix.toeplitzOfInt n c`. -/
theorem isToeplitz_iff_exists_toeplitzOfInt {n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) :
    A.IsToeplitz ↔ ∃ c : ℤ → R, A = toeplitzOfInt n c := by
  classical
  refine ⟨fun hA ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ isToeplitz_toeplitzOfInt n c⟩
  cases n with
  | zero => exact ⟨fun _ ↦ 0, ext fun i ↦ i.elim0⟩
  | succ m =>
    let c : ℤ → R := fun d ↦
      if h : 0 ≤ d ∧ d ≤ m then A ⟨d.toNat, by omega⟩ 0
      else if h' : 0 ≤ -d ∧ (-d) ≤ m then A 0 ⟨(-d).toNat, by omega⟩
      else 0
    refine ⟨c, ext fun i j ↦ ?_⟩
    rw [toeplitzOfInt_apply]
    dsimp only [c]
    split_ifs with h1 h2
    · have hto : (((i : ℤ) - j).toNat : ℤ) = (i : ℤ) - j := Int.toNat_of_nonneg h1.1
      exact hA i j ⟨((i : ℤ) - j).toNat, by omega⟩ 0 (by dsimp; omega)
    · have hto : ((-((i : ℤ) - j)).toNat : ℤ) = -((i : ℤ) - j) := Int.toNat_of_nonneg h2.1
      exact hA i j 0 ⟨(-((i : ℤ) - j)).toNat, by omega⟩ (by dsimp; omega)
    · exfalso; omega

/-- The `(2k + 1)`-banded Toeplitz matrix `T_{(k)} = (n; k; σ, δ, τ)` with main diagonal `δ`,
subdiagonals `σ : Fin k → R`, and superdiagonals `τ : Fin k → R`. -/
def bandedToeplitz (n k : ℕ) {R : Type*} [Zero R] (σ : Fin k → R) (δ : R)
    (τ : Fin k → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if i = j then δ
    else if h₁ : i.1 < j.1 ∧ j.1 - i.1 ≤ k then τ ⟨j.1 - i.1 - 1, by omega⟩
    else if h₂ : j.1 < i.1 ∧ i.1 - j.1 ≤ k then σ ⟨i.1 - j.1 - 1, by omega⟩
    else 0

/-- Definitional expansion of `Matrix.bandedToeplitz`. -/
theorem bandedToeplitz_def (n k : ℕ) {R : Type*} [Zero R] (σ : Fin k → R) (δ : R)
    (τ : Fin k → R) :
    bandedToeplitz n k σ δ τ = Matrix.of fun i j ↦
      if i = j then δ
      else if h₁ : i.1 < j.1 ∧ j.1 - i.1 ≤ k then τ ⟨j.1 - i.1 - 1, by omega⟩
      else if h₂ : j.1 < i.1 ∧ i.1 - j.1 ≤ k then σ ⟨i.1 - j.1 - 1, by omega⟩
      else 0 := rfl

@[simp, grind =] theorem bandedToeplitz_apply_self {n k : ℕ} {R : Type*} [Zero R]
    (σ : Fin k → R) (δ : R) (τ : Fin k → R) (i : Fin n) :
    bandedToeplitz n k σ δ τ i i = δ := by
  simp [bandedToeplitz_def]

theorem bandedToeplitz_apply_upper {n k : ℕ} {R : Type*} [Zero R] (σ : Fin k → R) (δ : R)
    (τ : Fin k → R) {i j : Fin n} (h₁ : i.1 < j.1) (h₂ : j.1 - i.1 ≤ k) :
    bandedToeplitz n k σ δ τ i j = τ ⟨j.1 - i.1 - 1, by omega⟩ := by
  rw [bandedToeplitz_def, of_apply]
  split_ifs with h0 hup hlo
  · exact absurd (congrArg Fin.val h0) (by omega)
  · rfl
  · exfalso; omega
  · exact absurd ⟨h₁, h₂⟩ hup

theorem bandedToeplitz_apply_lower {n k : ℕ} {R : Type*} [Zero R] (σ : Fin k → R) (δ : R)
    (τ : Fin k → R) {i j : Fin n} (h₁ : j.1 < i.1) (h₂ : i.1 - j.1 ≤ k) :
    bandedToeplitz n k σ δ τ i j = σ ⟨i.1 - j.1 - 1, by omega⟩ := by
  rw [bandedToeplitz_def, of_apply]
  split_ifs with h0 hup hlo
  · exact absurd (congrArg Fin.val h0) (by omega)
  · exfalso; omega
  · rfl
  · exact absurd ⟨h₁, h₂⟩ hlo

theorem bandedToeplitz_apply_of_dist_gt {n k : ℕ} {R : Type*} [Zero R] (σ : Fin k → R) (δ : R)
    (τ : Fin k → R) {i j : Fin n} (hij : i.1 + k < j.1 ∨ j.1 + k < i.1) :
    bandedToeplitz n k σ δ τ i j = 0 := by
  rw [bandedToeplitz_def, of_apply]
  split_ifs with h0 hup hlo
  · exact absurd (congrArg Fin.val h0) (by omega)
  · exfalso; omega
  · exfalso; omega
  · rfl

@[simp] theorem bandedToeplitz_zero_k (n : ℕ) {R : Type*} [MonoidWithZero R]
    (σ : Fin 0 → R) (δ : R) (τ : Fin 0 → R) :
    bandedToeplitz n 0 σ δ τ = δ • (1 : Matrix (Fin n) (Fin n) R) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · rw [bandedToeplitz_apply_of_dist_gt _ _ _ (by
      have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne h; omega), Matrix.smul_apply,
      Matrix.one_apply_ne h, smul_zero]

/-- Every `Matrix.bandedToeplitz n k σ δ τ` is Toeplitz. -/
theorem isToeplitz_bandedToeplitz {n k : ℕ} {R : Type*} [Zero R] (σ : Fin k → R) (δ : R)
    (τ : Fin k → R) : (bandedToeplitz n k σ δ τ).IsToeplitz := by
  intro i j i' j' hij
  by_cases h0 : i = j
  · have h0' : i' = j' := Fin.ext (by omega)
    subst h0 h0'; simp
  · by_cases hup : i.1 < j.1 ∧ j.1 - i.1 ≤ k
    · have hup' : i'.1 < j'.1 ∧ j'.1 - i'.1 ≤ k := by omega
      rw [bandedToeplitz_apply_upper _ _ _ hup.1 hup.2,
        bandedToeplitz_apply_upper _ _ _ hup'.1 hup'.2]
      congr 1; exact Fin.ext (by dsimp; omega)
    · by_cases hlo : j.1 < i.1 ∧ i.1 - j.1 ≤ k
      · have hlo' : j'.1 < i'.1 ∧ i'.1 - j'.1 ≤ k := by omega
        rw [bandedToeplitz_apply_lower _ _ _ hlo.1 hlo.2,
          bandedToeplitz_apply_lower _ _ _ hlo'.1 hlo'.2]
        congr 1; exact Fin.ext (by dsimp; omega)
      · have hgt : i.1 + k < j.1 ∨ j.1 + k < i.1 := by
          have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne h0; omega
        have hgt' : i'.1 + k < j'.1 ∨ j'.1 + k < i'.1 := by omega
        rw [bandedToeplitz_apply_of_dist_gt _ _ _ hgt,
          bandedToeplitz_apply_of_dist_gt _ _ _ hgt']

/-- Every `Matrix.bandedToeplitz n k σ δ τ` is `(2k + 1)`-banded. -/
theorem isSymmBanded_bandedToeplitz {n k : ℕ} {R : Type*} [Zero R] (σ : Fin k → R) (δ : R)
    (τ : Fin k → R) : (bandedToeplitz n k σ δ τ).IsSymmBanded k :=
  fun _ _ hij ↦ bandedToeplitz_apply_of_dist_gt σ δ τ hij

/-- A matrix is Toeplitz and `(2k + 1)`-banded iff it equals `bandedToeplitz n k σ δ τ`. -/
theorem isToeplitz_and_isSymmBanded_iff_exists_bandedToeplitz {n k : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) :
    A.IsToeplitz ∧ A.IsSymmBanded k ↔ ∃ σ δ τ, A = bandedToeplitz n k σ δ τ := by
  refine ⟨fun ⟨hT, hB⟩ ↦ ?_, fun ⟨σ, δ, τ, hA⟩ ↦ hA ▸
    ⟨isToeplitz_bandedToeplitz σ δ τ, isSymmBanded_bandedToeplitz σ δ τ⟩⟩
  cases n with
  | zero => exact ⟨fun _ ↦ 0, 0, fun _ ↦ 0, ext fun i ↦ i.elim0⟩
  | succ m =>
    let δ : R := A 0 0
    let τ : Fin k → R := fun r ↦ if h : r.1 + 1 < m + 1 then A 0 ⟨r.1 + 1, h⟩ else 0
    let σ : Fin k → R := fun r ↦ if h : r.1 + 1 < m + 1 then A ⟨r.1 + 1, h⟩ 0 else 0
    refine ⟨σ, δ, τ, ext fun i j ↦ ?_⟩
    by_cases h0 : i = j
    · subst h0; rw [bandedToeplitz_apply_self]; exact hT i i 0 0 (by omega)
    · by_cases hup : i.1 < j.1 ∧ j.1 - i.1 ≤ k
      · rw [bandedToeplitz_apply_upper _ _ _ hup.1 hup.2]
        dsimp only [τ]
        split_ifs with hj
        · exact hT i j 0 ⟨(j.1 - i.1 - 1) + 1, hj⟩ (by dsimp; omega)
        · exfalso; omega
      · by_cases hlo : j.1 < i.1 ∧ i.1 - j.1 ≤ k
        · rw [bandedToeplitz_apply_lower _ _ _ hlo.1 hlo.2]
          dsimp only [σ]
          split_ifs with hi
          · exact hT i j ⟨(i.1 - j.1 - 1) + 1, hi⟩ 0 (by dsimp; omega)
          · exfalso; omega
        · have hgt : i.1 + k < j.1 ∨ j.1 + k < i.1 := by
            have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne h0; omega
          rw [bandedToeplitz_apply_of_dist_gt _ _ _ hgt]
          exact hB i j hgt

/-- Predicate asserting that `A` is shifted skew-symmetric: `A - d • 1` is skew-symmetric for
some scalar `d`. -/
def IsShiftedSkewSymm {n : ℕ} {R : Type*} [Ring R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ d : R, (A - d • (1 : Matrix (Fin n) (Fin n) R))ᵀ = -(A - d • 1)

theorem isShiftedSkewSymm_def {n : ℕ} {R : Type*} [Ring R] (A : Matrix (Fin n) (Fin n) R) :
    IsShiftedSkewSymm A ↔ ∃ d : R, (A - d • (1 : Matrix (Fin n) (Fin n) R))ᵀ = -(A - d • 1) :=
  Iff.rfl

theorem isShiftedSkewSymm_iff {n : ℕ} {R : Type*} [Ring R] {A : Matrix (Fin n) (Fin n) R} :
    IsShiftedSkewSymm A ↔ ∃ d : R, (A - d • (1 : Matrix (Fin n) (Fin n) R))ᵀ = -(A - d • 1) :=
  Iff.rfl

theorem IsShiftedSkewSymm.of_sub_smul_one {n : ℕ} {R : Type*} [Ring R]
    {A : Matrix (Fin n) (Fin n) R} {d : R}
    (h : (A - d • (1 : Matrix (Fin n) (Fin n) R))ᵀ = -(A - d • 1)) : IsShiftedSkewSymm A :=
  ⟨d, h⟩

theorem isShiftedSkewSymm_iff_sub_diag_skew {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    IsShiftedSkewSymm A ↔ (A - (A ⟨0, hn⟩ ⟨0, hn⟩) • (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ =
      -(A - (A ⟨0, hn⟩ ⟨0, hn⟩) • 1) := by
  refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun h ↦ ⟨A ⟨0, hn⟩ ⟨0, hn⟩, h⟩⟩
  have h00 := congr_fun (congr_fun hd ⟨0, hn⟩) ⟨0, hn⟩
  simp only [transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Matrix.neg_apply, neg_sub] at h00
  have hd_eq : d = A ⟨0, hn⟩ ⟨0, hn⟩ := by linarith
  rwa [← hd_eq]

/-- The symmetric part `T_{1,(k)}^* = (n; k; (σ + τ)/2, δ, (σ + τ)/2)` of `T_{(k)}`. -/
def bandedToeplitzSymPart (n k : ℕ) {R : Type*} [Field R] (σ : Fin k → R)
    (δ : R) (τ : Fin k → R) : Matrix (Fin n) (Fin n) R :=
  bandedToeplitz n k (fun j ↦ (σ j + τ j) / 2) δ (fun j ↦ (σ j + τ j) / 2)

theorem bandedToeplitzSymPart_def (n k : ℕ) {R : Type*} [Field R] (σ : Fin k → R)
    (δ : R) (τ : Fin k → R) :
    bandedToeplitzSymPart n k σ δ τ =
      bandedToeplitz n k (fun j ↦ (σ j + τ j) / 2) δ (fun j ↦ (σ j + τ j) / 2) := rfl

/-- The shifted skew-symmetric part `T_{2,(k)}^* = (n; k; (σ - τ)/2, δ, (τ - σ)/2)` of `T_{(k)}`. -/
def bandedToeplitzSkewPart (n k : ℕ) {R : Type*} [Field R] (σ : Fin k → R)
    (δ : R) (τ : Fin k → R) : Matrix (Fin n) (Fin n) R :=
  bandedToeplitz n k (fun j ↦ (σ j - τ j) / 2) δ (fun j ↦ (τ j - σ j) / 2)

theorem bandedToeplitzSkewPart_def (n k : ℕ) {R : Type*} [Field R] (σ : Fin k → R)
    (δ : R) (τ : Fin k → R) :
    bandedToeplitzSkewPart n k σ δ τ =
      bandedToeplitz n k (fun j ↦ (σ j - τ j) / 2) δ (fun j ↦ (τ j - σ j) / 2) := rfl

end PredicatesAndConstructors

/-! ### 2. Algebraic, Symmetry, and Frobenius Norm Properties -/

section AlgebraAndFrobenius

theorem bandedToeplitz_add {n k : ℕ} {R : Type*} [AddMonoid R] (σ₁ σ₂ : Fin k → R)
    (δ₁ δ₂ : R) (τ₁ τ₂ : Fin k → R) :
    bandedToeplitz n k σ₁ δ₁ τ₁ + bandedToeplitz n k σ₂ δ₂ τ₂ =
      bandedToeplitz n k (σ₁ + σ₂) (δ₁ + δ₂) (τ₁ + τ₂) := by
  ext i j
  rw [Matrix.add_apply, bandedToeplitz_def, bandedToeplitz_def, bandedToeplitz_def]
  simp only [of_apply]
  split_ifs <;> simp

theorem bandedToeplitz_smul {n k : ℕ} {R : Type*} [Semiring R] (c : R) (σ : Fin k → R)
    (δ : R) (τ : Fin k → R) :
    c • bandedToeplitz n k σ δ τ = bandedToeplitz n k (c • σ) (c * δ) (c • τ) := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, bandedToeplitz_def, bandedToeplitz_def]
  simp only [of_apply]
  split_ifs <;> simp

theorem bandedToeplitz_neg {n k : ℕ} {R : Type*} [AddGroup R] (σ : Fin k → R) (δ : R)
    (τ : Fin k → R) :
    -bandedToeplitz n k σ δ τ = bandedToeplitz n k (-σ) (-δ) (-τ) := by
  ext i j
  rw [Matrix.neg_apply, bandedToeplitz_def, bandedToeplitz_def]
  simp only [of_apply]
  split_ifs <;> simp

theorem bandedToeplitz_sub {n k : ℕ} {R : Type*} [AddGroup R] (σ₁ σ₂ : Fin k → R)
    (δ₁ δ₂ : R) (τ₁ τ₂ : Fin k → R) :
    bandedToeplitz n k σ₁ δ₁ τ₁ - bandedToeplitz n k σ₂ δ₂ τ₂ =
      bandedToeplitz n k (σ₁ - σ₂) (δ₁ - δ₂) (τ₁ - τ₂) := by
  simp only [sub_eq_add_neg, bandedToeplitz_neg, bandedToeplitz_add]

@[simp] theorem bandedToeplitz_transpose {n k : ℕ} {R : Type*} [Zero R] (σ : Fin k → R) (δ : R)
    (τ : Fin k → R) :
    (bandedToeplitz n k σ δ τ)ᵀ = bandedToeplitz n k τ δ σ := by
  ext i j
  rw [transpose_apply]
  by_cases h0 : i = j
  · subst h0; simp
  · by_cases hup : i.1 < j.1 ∧ j.1 - i.1 ≤ k
    · rw [bandedToeplitz_apply_lower _ _ _ hup.1 hup.2,
        bandedToeplitz_apply_upper _ _ _ hup.1 hup.2]
    · by_cases hlo : j.1 < i.1 ∧ i.1 - j.1 ≤ k
      · rw [bandedToeplitz_apply_upper _ _ _ hlo.1 hlo.2,
          bandedToeplitz_apply_lower _ _ _ hlo.1 hlo.2]
      · have hgt1 : j.1 + k < i.1 ∨ i.1 + k < j.1 := by
          have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne h0; omega
        have hgt2 : i.1 + k < j.1 ∨ j.1 + k < i.1 := hgt1.symm
        rw [bandedToeplitz_apply_of_dist_gt _ _ _ hgt1,
          bandedToeplitz_apply_of_dist_gt _ _ _ hgt2]

theorem bandedToeplitz_add_smul_one {n k : ℕ} {R : Type*} [NonAssocSemiring R]
    (σ : Fin k → R) (δ : R) (τ : Fin k → R) (c : R) :
    bandedToeplitz n k σ δ τ + c • (1 : Matrix (Fin n) (Fin n) R) =
      bandedToeplitz n k σ (δ + c) τ := by
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h0 : i = j
  · subst h0; simp
  · rw [Matrix.one_apply_ne h0, mul_zero, add_zero]
    by_cases hup : i.1 < j.1 ∧ j.1 - i.1 ≤ k
    · rw [bandedToeplitz_apply_upper _ _ _ hup.1 hup.2,
        bandedToeplitz_apply_upper _ _ _ hup.1 hup.2]
    · by_cases hlo : j.1 < i.1 ∧ i.1 - j.1 ≤ k
      · rw [bandedToeplitz_apply_lower _ _ _ hlo.1 hlo.2,
          bandedToeplitz_apply_lower _ _ _ hlo.1 hlo.2]
      · have hgt : i.1 + k < j.1 ∨ j.1 + k < i.1 := by
          have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne h0; omega
        rw [bandedToeplitz_apply_of_dist_gt _ _ _ hgt,
          bandedToeplitz_apply_of_dist_gt _ _ _ hgt]

theorem bandedToeplitz_sub_smul_one {n k : ℕ} {R : Type*} [Ring R]
    (σ : Fin k → R) (δ : R) (τ : Fin k → R) (c : R) :
    bandedToeplitz n k σ δ τ - c • (1 : Matrix (Fin n) (Fin n) R) =
      bandedToeplitz n k σ (δ - c) τ := by
  rw [sub_eq_add_neg, ← neg_smul, bandedToeplitz_add_smul_one, ← sub_eq_add_neg]

theorem isSymm_bandedToeplitz_of_eq {n k : ℕ} {R : Type*} [Zero R] (σ : Fin k → R) (δ : R) :
    (bandedToeplitz n k σ δ σ).IsSymm := by
  rw [IsSymm, bandedToeplitz_transpose]

/-- For `k ≤ n / 2`, `bandedToeplitz n k σ δ τ` is symmetric if and only if `σ = τ`. -/
theorem isSymm_bandedToeplitz_iff {n k : ℕ} {R : Type*} [Zero R] (hk : k ≤ n / 2)
    (σ : Fin k → R) (δ : R) (τ : Fin k → R) :
    (bandedToeplitz n k σ δ τ).IsSymm ↔ σ = τ := by
  refine ⟨fun h ↦ funext fun r ↦ ?_, fun h ↦ h ▸ isSymm_bandedToeplitz_of_eq σ δ⟩
  have hrk : r.1 < k := r.isLt
  have hn : 2 ≤ n := by omega
  have hr : r.1 + 1 < n := by omega
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨r.1 + 1, hr⟩
  have hval := congr_fun (congr_fun h.eq i₀) j₀
  rw [transpose_apply,
    bandedToeplitz_apply_lower _ _ _ (by dsimp [i₀, j₀]; omega) (by dsimp [i₀, j₀]; omega),
    bandedToeplitz_apply_upper _ _ _ (by dsimp [i₀, j₀]; omega) (by dsimp [i₀, j₀]; omega)]
    at hval
  have hfin : (⟨j₀.1 - i₀.1 - 1, by dsimp [i₀, j₀]; omega⟩ : Fin k) = r :=
    Fin.ext (by dsimp [i₀, j₀])
  rw [hfin] at hval
  exact hval

theorem isShiftedSkewSymm_bandedToeplitz_of_eq_neg {n k : ℕ} {R : Type*} [Ring R]
    (τ : Fin k → R) (δ : R) :
    IsShiftedSkewSymm (bandedToeplitz n k (-τ) δ τ) := by
  refine ⟨δ, ?_⟩
  rw [bandedToeplitz_sub_smul_one, sub_self, bandedToeplitz_transpose, bandedToeplitz_neg,
    neg_zero, neg_neg]

/-- Over `ℝ`, for `k ≤ n / 2`, `bandedToeplitz n k σ δ τ` is shifted skew-symmetric if and only if
`σ = -τ`. -/
theorem isShiftedSkewSymm_bandedToeplitz_iff {n k : ℕ} (hk : k ≤ n / 2)
    (σ : Fin k → ℝ) (δ : ℝ) (τ : Fin k → ℝ) :
    IsShiftedSkewSymm (bandedToeplitz n k σ δ τ) ↔ σ = -τ := by
  refine ⟨fun h ↦ funext fun r ↦ ?_, fun h ↦ h ▸ isShiftedSkewSymm_bandedToeplitz_of_eq_neg τ δ⟩
  have hrk : r.1 < k := r.isLt
  have hn : 1 ≤ n := by omega
  have hsk := (isShiftedSkewSymm_iff_sub_diag_skew hn (bandedToeplitz n k σ δ τ)).mp h
  rw [bandedToeplitz_apply_self, bandedToeplitz_sub_smul_one, sub_self, bandedToeplitz_transpose,
    bandedToeplitz_neg, neg_zero] at hsk
  have hr : r.1 + 1 < n := by omega
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨r.1 + 1, hr⟩
  have hval := congr_fun (congr_fun hsk i₀) j₀
  rw [bandedToeplitz_apply_upper _ _ _ (by dsimp [i₀, j₀]; omega) (by dsimp [i₀, j₀]; omega),
    bandedToeplitz_apply_upper _ _ _ (by dsimp [i₀, j₀]; omega) (by dsimp [i₀, j₀]; omega)]
    at hval
  have hfin : (⟨j₀.1 - i₀.1 - 1, by dsimp [i₀, j₀]; omega⟩ : Fin k) = r :=
    Fin.ext (by dsimp [i₀, j₀])
  rw [hfin] at hval
  exact hval

/-- Formula `T_{1,(k)}^* = (1 / 2) • (T_{(k)} + T_{(k)}ᵀ)`. -/
theorem bandedToeplitzSymPart_eq_half_add_transpose {n k : ℕ} {R : Type*} [Field R] [CharZero R]
    (σ : Fin k → R) (δ : R) (τ : Fin k → R) :
    bandedToeplitzSymPart n k σ δ τ =
      (1 / 2 : R) • (bandedToeplitz n k σ δ τ + (bandedToeplitz n k σ δ τ)ᵀ) := by
  rw [bandedToeplitzSymPart_def, bandedToeplitz_transpose, bandedToeplitz_add, bandedToeplitz_smul]
  congr 1
  · ext j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  · ring
  · ext j; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, add_comm]

/-- Formula `T_{2,(k)}^* - δ • 1 = (1 / 2) • (T_{(k)} - T_{(k)}ᵀ)`. -/
theorem bandedToeplitzSkewPart_sub_smul_one_eq_half_sub_transpose {n k : ℕ} {R : Type*} [Field R]
    [CharZero R] (σ : Fin k → R) (δ : R) (τ : Fin k → R) :
    bandedToeplitzSkewPart n k σ δ τ - δ • (1 : Matrix (Fin n) (Fin n) R) =
      (1 / 2 : R) • (bandedToeplitz n k σ δ τ - (bandedToeplitz n k σ δ τ)ᵀ) := by
  rw [bandedToeplitzSkewPart_def, bandedToeplitz_sub_smul_one, sub_self, bandedToeplitz_transpose,
    bandedToeplitz_sub, bandedToeplitz_smul]
  congr 1
  · ext j; simp [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, sub_eq_add_neg]
  · ring
  · ext j; simp [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, sub_eq_add_neg]

@[simp] theorem isSymm_bandedToeplitzSymPart {n k : ℕ} {R : Type*} [Field R]
    (σ : Fin k → R) (δ : R) (τ : Fin k → R) :
    (bandedToeplitzSymPart n k σ δ τ).IsSymm :=
  isSymm_bandedToeplitz_of_eq _ _

/-- The shifted skew-symmetric part `T_{2,(k)}^*` is shifted skew-symmetric. -/
theorem isShiftedSkewSymm_bandedToeplitzSkewPart {n k : ℕ} {R : Type*} [Field R]
    (σ : Fin k → R) (δ : R) (τ : Fin k → R) :
    IsShiftedSkewSymm (bandedToeplitzSkewPart n k σ δ τ) := by
  have hneg : (fun j : Fin k ↦ (σ j - τ j) / 2) = -(fun j : Fin k ↦ (τ j - σ j) / 2) := by
    ext j; simp only [Pi.neg_apply]; ring
  rw [bandedToeplitzSkewPart_def, hneg]
  exact isShiftedSkewSymm_bandedToeplitz_of_eq_neg _ _

end AlgebraAndFrobenius

section DiagonalSummation

private lemma card_filter_sub_eq_of_lt (n : ℕ) {d : ℤ} (hd : d.natAbs < n) :
    (Finset.univ.filter (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - p.2 = d)).card = n - d.natAbs := by
  have hcard : (Finset.univ.filter (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - p.2 = d)).card =
      (Finset.univ : Finset (Fin (n - d.natAbs))).card := by
    symm
    refine Finset.card_bij (fun t _ ↦
        if h : 0 ≤ d then (⟨t.1 + d.natAbs, by omega⟩, ⟨t.1, by omega⟩)
        else (⟨t.1, by omega⟩, ⟨t.1 + d.natAbs, by omega⟩)) ?_ ?_ ?_
    · intro t _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h <;> dsimp <;> omega
    · intro t₁ _ t₂ _ hEq
      split_ifs at hEq with h
      · have := congrArg (fun p : Fin n × Fin n ↦ p.2.1) hEq
        exact Fin.ext (by dsimp at this; exact this)
      · have := congrArg (fun p : Fin n × Fin n ↦ p.1.1) hEq
        exact Fin.ext (by dsimp at this; exact this)
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      by_cases h : 0 ≤ d
      · refine ⟨⟨j.1, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp
        split_ifs
        exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
      · refine ⟨⟨i.1, by omega⟩, Finset.mem_univ _, ?_⟩
        dsimp
        split_ifs
        exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  simpa using hcard

private lemma sum_prod_toeplitz_eq {n : ℕ} {M : Type*} [AddCommMonoid M]
    [Module ℝ M] (f : ℤ → M) :
    (∑ i : Fin n, ∑ j : Fin n, f ((i : ℤ) - j)) =
      ∑ d ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ), ((n - d.natAbs : ℕ) : ℝ) • f d := by
  have hprod : (∑ i : Fin n, ∑ j : Fin n, f ((i : ℤ) - j)) =
      ∑ p : Fin n × Fin n, f ((p.1 : ℤ) - p.2) := (Fintype.sum_prod_type' _).symm
  have hpart : (∑ p : Fin n × Fin n, f ((p.1 : ℤ) - p.2)) =
      ∑ d ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ),
        ∑ _p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - p.2 = d), f d := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin n × Fin n ↦ (p.1 : ℤ) - p.2)
      (t := Finset.Ioo (-(n : ℤ)) (n : ℤ))]
    · refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2]
    · intro p _
      simp only [Finset.mem_Ioo]
      omega
  rw [hprod, hpart]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_lt : d.natAbs < n := by
    simp only [Finset.mem_Ioo] at hd
    omega
  rw [Finset.sum_const, card_filter_sub_eq_of_lt n hd_lt, ← Nat.cast_smul_eq_nsmul ℝ]

end DiagonalSummation

section FrobeniusTheory

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-- Two real matrices that are symmetric and skew-symmetric respectively are
Frobenius-orthogonal. -/
theorem frobenius_inner_eq_zero_of_isSymm_of_skew {m : Type*} [Fintype m]
    {B C : Matrix m m ℝ} (hB : Bᵀ = B) (hC : Cᵀ = -C) : ⟪B, C⟫_ℝ = 0 := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial, hB]
  have htr : (B * C).trace = -(B * C).trace := by
    calc (B * C).trace = ((B * C)ᵀ).trace := (trace_transpose (B * C)).symm
      _ = (Cᵀ * Bᵀ).trace := by rw [transpose_mul]
      _ = (-C * B).trace := by rw [hC, hB]
      _ = -(C * B).trace := by rw [neg_mul, trace_neg]
      _ = -(B * C).trace := by rw [trace_mul_comm]
  linarith

/-- Frobenius Pythagorean identity for symmetric `B` and skew-symmetric `C`:
`‖B + C‖_F² = ‖B‖_F² + ‖C‖_F²`. -/
theorem frobenius_norm_sq_add_eq_of_isSymm_of_skew {m : Type*} [Fintype m]
    {B C : Matrix m m ℝ} (hB : Bᵀ = B) (hC : Cᵀ = -C) :
    ‖B + C‖ ^ 2 = ‖B‖ ^ 2 + ‖C‖ ^ 2 := by
  rw [norm_add_sq_real, frobenius_inner_eq_zero_of_isSymm_of_skew hB hC, mul_zero, add_zero]

/-- Frobenius Pythagorean identity for symmetric `B` and skew-symmetric `C`:
`‖B - C‖_F² = ‖B‖_F² + ‖C‖_F²`. -/
theorem frobenius_norm_sq_sub_eq_of_isSymm_of_skew {m : Type*} [Fintype m]
    {B C : Matrix m m ℝ} (hB : Bᵀ = B) (hC : Cᵀ = -C) :
    ‖B - C‖ ^ 2 = ‖B‖ ^ 2 + ‖C‖ ^ 2 := by
  have hnegC : (-C)ᵀ = -(-C) := by rw [transpose_neg, hC]
  simpa only [sub_eq_add_neg, norm_neg] using frobenius_norm_sq_add_eq_of_isSymm_of_skew hB hnegC

/-- Squared Frobenius distance from `T_{(k)} = (n; k; σ, δ, τ)` to any symmetric matrix `X` splits
orthogonally into `‖T_{1,(k)}^* - X‖_F² + ‖T_{2,(k)}^* - δ I‖_F²`. -/
theorem frobenius_norm_sq_bandedToeplitz_sub_isSymm {n k : ℕ} (σ : Fin k → ℝ) (δ : ℝ)
    (τ : Fin k → ℝ) {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    ‖bandedToeplitz n k σ δ τ - X‖ ^ 2 =
      ‖bandedToeplitzSymPart n k σ δ τ - X‖ ^ 2 +
        ‖bandedToeplitzSkewPart n k σ δ τ - δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 := by
  set T := bandedToeplitz n k σ δ τ
  set B := bandedToeplitzSymPart n k σ δ τ
  set C := bandedToeplitzSkewPart n k σ δ τ - δ • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hBC : T = B + C := by
    rw [show B = (1 / 2 : ℝ) • (T + Tᵀ) from bandedToeplitzSymPart_eq_half_add_transpose σ δ τ,
      show C = (1 / 2 : ℝ) • (T - Tᵀ) from
        bandedToeplitzSkewPart_sub_smul_one_eq_half_sub_transpose σ δ τ]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hBX : (B - X)ᵀ = B - X := by
    rw [transpose_sub, (isSymm_bandedToeplitzSymPart σ δ τ).eq, hX.eq]
  have hCskew : Cᵀ = -C := by
    rw [show C = (1 / 2 : ℝ) • (T - Tᵀ) from
      bandedToeplitzSkewPart_sub_smul_one_eq_half_sub_transpose σ δ τ]
    rw [transpose_smul, transpose_sub, transpose_transpose, ← neg_sub T Tᵀ, smul_neg]
  rw [hBC, show B + C - X = (B - X) + C by abel]
  exact frobenius_norm_sq_add_eq_of_isSymm_of_skew hBX hCskew

/-- Exact squared Frobenius norm of `bandedToeplitz n k σ δ τ` for `k ≤ n`. -/
theorem frobenius_norm_sq_bandedToeplitz {n k : ℕ} (hk : k ≤ n) (σ : Fin k → ℝ) (δ : ℝ)
    (τ : Fin k → ℝ) :
    ‖bandedToeplitz n k σ δ τ‖ ^ 2 =
      (n : ℝ) * δ ^ 2 + ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) * (σ j ^ 2 + τ j ^ 2) := by
  classical
  have hnorm : ‖bandedToeplitz n k σ δ τ‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (bandedToeplitz n k σ δ τ i j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq _).symm
  let c : ℤ → ℝ := fun d ↦
    if d = 0 then δ
    else if h1 : 0 < d ∧ d.natAbs ≤ k then σ ⟨d.natAbs - 1, by omega⟩
    else if h2 : d < 0 ∧ d.natAbs ≤ k then τ ⟨d.natAbs - 1, by omega⟩
    else 0
  have hentry : ∀ i j : Fin n, (bandedToeplitz n k σ δ τ i j) ^ 2 = (c ((i : ℤ) - j)) ^ 2 := by
    intro i j
    congr 1
    by_cases h0 : i = j
    · subst h0; simp [c]
    · by_cases hup : i.1 < j.1 ∧ j.1 - i.1 ≤ k
      · rw [bandedToeplitz_apply_upper _ _ _ hup.1 hup.2]
        dsimp only [c]
        split_ifs <;> try omega
        congr 1; exact Fin.ext (by dsimp; omega)
      · by_cases hlo : j.1 < i.1 ∧ i.1 - j.1 ≤ k
        · rw [bandedToeplitz_apply_lower _ _ _ hlo.1 hlo.2]
          dsimp only [c]
          split_ifs <;> try omega
          congr 1; exact Fin.ext (by dsimp; omega)
        · have hgt : i.1 + k < j.1 ∨ j.1 + k < i.1 := by
            have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne h0; omega
          rw [bandedToeplitz_apply_of_dist_gt _ _ _ hgt]
          dsimp only [c]
          split_ifs <;> try omega
          rfl
  simp_rw [hnorm, hentry, sum_prod_toeplitz_eq (fun d ↦ c d ^ 2), smul_eq_mul]
  have hsum_split : (∑ d ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ),
        ((n - d.natAbs : ℕ) : ℝ) * c d ^ 2) =
      ((n - (0 : ℤ).natAbs : ℕ) : ℝ) * c 0 ^ 2 +
        (∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) * (c ((j.1 : ℤ) + 1) ^ 2 +
          c (-((j.1 : ℤ) + 1)) ^ 2)) := by
    by_cases hn0 : n = 0
    · subst hn0
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      simp
    · have h0mem : (0 : ℤ) ∈ Finset.Ioo (-(n : ℤ)) (n : ℤ) := by
        simp only [Finset.mem_Ioo]; omega
      rw [← Finset.add_sum_erase _ _ h0mem]
      congr 1
      let S : Finset (Fin k) := (Finset.univ : Finset (Fin k)).filter (fun j ↦ j.1 + 1 < n)
      have hsub : (Finset.Ioo (-(n : ℤ)) (n : ℤ)).erase 0 =
          (S.image (fun j : Fin k ↦ (j.1 : ℤ) + 1)) ∪
          (S.image (fun j : Fin k ↦ -((j.1 : ℤ) + 1))) ∪
          (((Finset.Ioo (-(n : ℤ)) (n : ℤ)).erase 0).filter (fun d ↦ ¬ d.natAbs ≤ k)) := by
        ext d
        simp only [S, Finset.mem_erase, Finset.mem_Ioo, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨hd0, hlo, hhi⟩
          by_cases hdk : d.natAbs ≤ k
          · by_cases hpos : 0 < d
            · have hnat : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hpos.le
              refine Or.inl (Or.inl ⟨⟨d.natAbs - 1, by omega⟩, ⟨by dsimp; omega, ?_⟩⟩)
              dsimp; omega
            · have hnat : (d.natAbs : ℤ) = -d := Int.ofNat_natAbs_of_nonpos (by omega)
              refine Or.inl (Or.inr ⟨⟨d.natAbs - 1, by omega⟩, ⟨by dsimp; omega, ?_⟩⟩)
              dsimp; omega
          · exact Or.inr ⟨⟨hd0, hlo, hhi⟩, hdk⟩
        · rintro ((⟨j, hj⟩ | ⟨j, hj⟩) | ⟨⟨hd0, hlo, hhi⟩, _⟩)
          · have hj1 := hj.1; have hj2 := hj.2; omega
          · have hj1 := hj.1; have hj2 := hj.2; omega
          · exact ⟨hd0, hlo, hhi⟩
      have hdisj1 : Disjoint
          (S.image (fun j : Fin k ↦ (j.1 : ℤ) + 1))
          (S.image (fun j : Fin k ↦ -((j.1 : ℤ) + 1))) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        simp only [Finset.mem_image] at hd1 hd2
        rcases hd1 with ⟨j₁, _, rfl⟩
        rcases hd2 with ⟨j₂, _, hj2⟩
        omega
      have hdisj2 : Disjoint
          ((S.image (fun j : Fin k ↦ (j.1 : ℤ) + 1)) ∪
            (S.image (fun j : Fin k ↦ -((j.1 : ℤ) + 1))))
          (((Finset.Ioo (-(n : ℤ)) (n : ℤ)).erase 0).filter (fun d ↦ ¬ d.natAbs ≤ k)) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and] at hd1 hd2
        rcases hd1 with ⟨j, _, rfl⟩ | ⟨j, _, rfl⟩
        · have hjlt := j.isLt; omega
        · have hjlt := j.isLt; omega
      have hzero_tail : ∑ d ∈ ((Finset.Ioo (-(n : ℤ)) (n : ℤ)).erase 0).filter
            (fun d ↦ ¬ d.natAbs ≤ k), ((n - d.natAbs : ℕ) : ℝ) * c d ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        have hnk := (Finset.mem_filter.mp hd).2
        have hd0 : d ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hd).1).1
        have h1 : ¬ (0 < d ∧ d.natAbs ≤ k) := fun h ↦ hnk h.2
        have h2 : ¬ (d < 0 ∧ d.natAbs ≤ k) := fun h ↦ hnk h.2
        simp [c, hd0, h1, h2]
      rw [hsub, Finset.sum_union hdisj2, Finset.sum_union hdisj1, hzero_tail, add_zero]
      rw [Finset.sum_image (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega)),
        Finset.sum_image (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega)), ← Finset.sum_add_distrib]
      have hcompl : ∑ j ∈ S, ((n - (j.1 + 1) : ℕ) : ℝ) *
            (c ((j.1 : ℤ) + 1) ^ 2 + c (-((j.1 : ℤ) + 1)) ^ 2) =
          ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) *
            (c ((j.1 : ℤ) + 1) ^ 2 + c (-((j.1 : ℤ) + 1)) ^ 2) := by
        refine Finset.sum_subset
          (Finset.filter_subset (fun j : Fin k ↦ j.1 + 1 < n) Finset.univ)
          fun j _ hjS ↦ ?_
        have hjlt := j.isLt
        have hge : n ≤ j.1 + 1 := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hjS
          exact hjS
        simp [Nat.sub_eq_zero_of_le hge]
      calc ∑ x ∈ S, (((n - ((x.1 : ℤ) + 1).natAbs : ℕ) : ℝ) * c ((x.1 : ℤ) + 1) ^ 2 +
              ((n - (-((x.1 : ℤ) + 1)).natAbs : ℕ) : ℝ) * c (-((x.1 : ℤ) + 1)) ^ 2)
          = ∑ j ∈ S, ((n - (j.1 + 1) : ℕ) : ℝ) *
              (c ((j.1 : ℤ) + 1) ^ 2 + c (-((j.1 : ℤ) + 1)) ^ 2) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hnat1 : ((j.1 : ℤ) + 1).natAbs = j.1 + 1 := by omega
            have hnat2 : (-((j.1 : ℤ) + 1)).natAbs = j.1 + 1 := by omega
            rw [hnat1, hnat2]; ring
        _ = ∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) *
              (c ((j.1 : ℤ) + 1) ^ 2 + c (-((j.1 : ℤ) + 1)) ^ 2) := hcompl
  rw [hsum_split]
  have hc0 : c 0 = δ := by simp [c]
  have hcpos : ∀ j : Fin k, c ((j.1 : ℤ) + 1) = σ j := fun j ↦ by
    dsimp only [c]
    split_ifs <;> try omega
    exact congrArg σ (Fin.ext (by dsimp; omega))
  have hcneg : ∀ j : Fin k, c (-((j.1 : ℤ) + 1)) = τ j := fun j ↦ by
    dsimp only [c]
    split_ifs <;> try omega
    exact congrArg τ (Fin.ext (by dsimp; omega))
  simp only [Int.natAbs_zero, Nat.sub_zero, hc0, hcpos, hcneg]

end FrobeniusTheory

/-! ### 3. Diagonal-Averaging Orthogonal Projections onto Toeplitz Subspaces -/

section Projections

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-- Diagonal average of a real `n × n` matrix `A` along offset `d : ℤ` (`A_{i,j}` averaged over
`(i, j)` with `i - j = d`). Defaults to `0` when `|d| ≥ n`. -/
def toeplitzDiagAvg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : ℤ) : ℝ :=
  if d.natAbs < n then
    (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - p.2 = d), A p.1 p.2) /
      ((n - d.natAbs : ℕ) : ℝ)
  else 0

theorem toeplitzDiagAvg_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : ℤ) :
    toeplitzDiagAvg A d =
      if d.natAbs < n then
        (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - p.2 = d), A p.1 p.2) /
          ((n - d.natAbs : ℕ) : ℝ)
      else 0 := rfl

/-- Orthogonal Frobenius projection of `A : Matrix (Fin n) (Fin n) ℝ` onto the subspace of
Toeplitz matrices, obtained by averaging each diagonal. -/
def toeplitzProj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  toeplitzOfInt n (toeplitzDiagAvg A)

theorem toeplitzProj_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    toeplitzProj A = toeplitzOfInt n (toeplitzDiagAvg A) := rfl

@[simp, grind =] theorem toeplitzProj_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : toeplitzProj A i j = toeplitzDiagAvg A ((i : ℤ) - j) := rfl

/-- `Matrix.toeplitzProj A` is a Toeplitz matrix. -/
theorem isToeplitz_toeplitzProj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (toeplitzProj A).IsToeplitz :=
  isToeplitz_toeplitzOfInt n (toeplitzDiagAvg A)

/-- Diagonal-averaging preserves Toeplitz matrices. -/
@[simp] theorem toeplitzProj_eq_self_of_isToeplitz {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsToeplitz) : toeplitzProj A = A := by
  ext i j
  rw [toeplitzProj_apply, toeplitzDiagAvg_def]
  have hd : ((i : ℤ) - j).natAbs < n := by omega
  split_ifs
  have hsum : (∑ p ∈ Finset.univ.filter
        (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - p.2 = (i : ℤ) - j), A p.1 p.2) =
      ((n - ((i : ℤ) - j).natAbs : ℕ) : ℝ) * A i j := by
    calc (∑ p ∈ Finset.univ.filter
            (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - p.2 = (i : ℤ) - j), A p.1 p.2)
        = ∑ _p ∈ Finset.univ.filter
            (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - p.2 = (i : ℤ) - j), A i j :=
          Finset.sum_congr rfl fun p hp ↦ hA p.1 p.2 i j (Finset.mem_filter.mp hp).2
      _ = ((n - ((i : ℤ) - j).natAbs : ℕ) : ℝ) * A i j := by
          rw [Finset.sum_const, card_filter_sub_eq_of_lt n hd, nsmul_eq_mul]
  have hne : ((n - ((i : ℤ) - j).natAbs : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  rw [hsum, mul_div_cancel_left₀ _ hne]

private lemma frobenius_inner_sub_toeplitz_of_diagAvg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (c t : ℤ → ℝ) (ht : ∀ d : ℤ, d.natAbs < n → t d = 0 ∨ c d = toeplitzDiagAvg A d) :
    ⟪A - toeplitzOfInt n c, toeplitzOfInt n t⟫_ℝ = 0 := by
  rw [frobenius_real_inner_eq_sum_mul]
  have hprod : (∑ i : Fin n, ∑ j : Fin n,
        (A - toeplitzOfInt n c) i j * toeplitzOfInt n t i j) =
      ∑ p : Fin n × Fin n, (A p.1 p.2 - c ((p.1 : ℤ) - p.2)) * t ((p.1 : ℤ) - p.2) := by
    rw [← Fintype.sum_prod_type']
    rfl
  rw [hprod, ← Finset.sum_fiberwise_of_maps_to
    (g := fun p : Fin n × Fin n ↦ (p.1 : ℤ) - p.2) (t := Finset.Ioo (-(n : ℤ)) (n : ℤ))]
  · refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hd_lt : d.natAbs < n := by simp only [Finset.mem_Ioo] at hd; omega
    rcases ht d hd_lt with htd | hcd
    · refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [(Finset.mem_filter.mp hp).2, htd, mul_zero]
    · have hne : ((n - d.natAbs : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hinner : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - p.2 = d),
            (A p.1 p.2 - c ((p.1 : ℤ) - p.2)) * t ((p.1 : ℤ) - p.2)) =
          (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ (p.1 : ℤ) - p.2 = d),
            (A p.1 p.2 - toeplitzDiagAvg A d)) * t d := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [(Finset.mem_filter.mp hp).2, hcd]
      rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, card_filter_sub_eq_of_lt n hd_lt,
        nsmul_eq_mul, toeplitzDiagAvg_def]
      split_ifs
      rw [mul_div_cancel₀ _ hne, sub_self, zero_mul]
  · intro p _; simp only [Finset.mem_Ioo]; omega

private lemma frobenius_norm_sq_eq_of_inner_sub_eq_zero {n : ℕ}
    {A P T : Matrix (Fin n) (Fin n) ℝ} (horth : ⟪A - P, P - T⟫_ℝ = 0) :
    ‖A - T‖ ^ 2 = ‖A - P‖ ^ 2 + ‖P - T‖ ^ 2 := by
  have hsplit : A - T = (A - P) + (P - T) := by abel
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

/-- Orthogonality of the Toeplitz diagonal-averaging residual to all Toeplitz matrices. -/
theorem frobenius_inner_sub_toeplitzProj_eq_zero {n : ℕ} (A T : Matrix (Fin n) (Fin n) ℝ)
    (hT : T.IsToeplitz) : ⟪A - toeplitzProj A, T⟫_ℝ = 0 := by
  obtain ⟨t, rfl⟩ := (isToeplitz_iff_exists_toeplitzOfInt T).mp hT
  exact frobenius_inner_sub_toeplitz_of_diagAvg A (toeplitzDiagAvg A) t fun _ _ ↦ Or.inr rfl

/-- `Matrix.toeplitzProj A` minimizes the Frobenius distance to `A` among all Toeplitz matrices. -/
theorem frobenius_norm_sub_toeplitzProj_le {n : ℕ} (A T : Matrix (Fin n) (Fin n) ℝ)
    (hT : T.IsToeplitz) : ‖A - toeplitzProj A‖ ≤ ‖A - T‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hsq := frobenius_norm_sq_eq_of_inner_sub_eq_zero
    (frobenius_inner_sub_toeplitzProj_eq_zero A _ ((isToeplitz_toeplitzProj A).sub hT))
  linarith [sq_nonneg ‖toeplitzProj A - T‖]

/-- Uniqueness of the closest Toeplitz matrix in Frobenius norm:
`‖A - T‖_F = ‖A - toeplitzProj A‖_F` if and only if `T = toeplitzProj A`. -/
theorem frobenius_norm_sub_toeplitzProj_eq_iff {n : ℕ} (A T : Matrix (Fin n) (Fin n) ℝ)
    (hT : T.IsToeplitz) : ‖A - T‖ = ‖A - toeplitzProj A‖ ↔ T = toeplitzProj A := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq := frobenius_norm_sq_eq_of_inner_sub_eq_zero
    (frobenius_inner_sub_toeplitzProj_eq_zero A _ ((isToeplitz_toeplitzProj A).sub hT))
  rw [heq] at hsq
  have h0 : ‖toeplitzProj A - T‖ ^ 2 = 0 := by linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm

/-- Orthogonal Frobenius projection of `A : Matrix (Fin n) (Fin n) ℝ` onto the subspace of
`(2k + 1)`-banded Toeplitz matrices. -/
def bandedToeplitzProj {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  toeplitzOfInt n (fun d ↦ if d.natAbs ≤ k then toeplitzDiagAvg A d else 0)

theorem bandedToeplitzProj_def {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    bandedToeplitzProj k A =
      toeplitzOfInt n (fun d ↦ if d.natAbs ≤ k then toeplitzDiagAvg A d else 0) := rfl

@[simp, grind =] theorem bandedToeplitzProj_apply {n : ℕ} (k : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    bandedToeplitzProj k A i j =
      if Int.natAbs ((i : ℤ) - j) ≤ k then toeplitzDiagAvg A ((i : ℤ) - j) else 0 := rfl

/-- `Matrix.bandedToeplitzProj k A` is a Toeplitz matrix. -/
theorem isToeplitz_bandedToeplitzProj {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (bandedToeplitzProj k A).IsToeplitz :=
  isToeplitz_toeplitzOfInt n _

/-- `Matrix.bandedToeplitzProj k A` is `(2k + 1)`-banded. -/
theorem isSymmBanded_bandedToeplitzProj {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (bandedToeplitzProj k A).IsSymmBanded k := by
  intro i j hij
  rw [bandedToeplitzProj_apply]
  split_ifs with h
  · exfalso; omega
  · rfl

@[simp] theorem bandedToeplitzProj_eq_self {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hT : A.IsToeplitz) (hB : A.IsSymmBanded k) : bandedToeplitzProj k A = A := by
  ext i j
  rw [bandedToeplitzProj_apply]
  split_ifs with hdk
  · exact congr_fun (congr_fun (toeplitzProj_eq_self_of_isToeplitz hT) i) j
  · exact (hB i j (by omega)).symm

/-- Orthogonality of the banded Toeplitz projection residual to all `(2k + 1)`-banded Toeplitz
matrices. -/
theorem frobenius_inner_sub_bandedToeplitzProj_eq_zero {n k : ℕ}
    (A T : Matrix (Fin n) (Fin n) ℝ) (hT : T.IsToeplitz) (hB : T.IsSymmBanded k) :
    ⟪A - bandedToeplitzProj k A, T⟫_ℝ = 0 := by
  obtain ⟨t, rfl⟩ := (isToeplitz_iff_exists_toeplitzOfInt T).mp hT
  refine frobenius_inner_sub_toeplitz_of_diagAvg A _ t fun d hd_lt ↦ ?_
  by_cases hdk : d.natAbs ≤ k
  · exact Or.inr (by simp [hdk])
  · refine Or.inl ?_
    by_cases h : 0 ≤ d
    · have hb := hB ⟨d.natAbs, hd_lt⟩ ⟨0, by omega⟩ (by dsimp; omega)
      have hsub : ((⟨d.natAbs, hd_lt⟩ : Fin n) : ℤ) - (⟨0, by omega⟩ : Fin n) = d := by
        dsimp; omega
      rw [toeplitzOfInt_apply, hsub] at hb
      exact hb
    · have hb := hB ⟨0, by omega⟩ ⟨d.natAbs, hd_lt⟩ (by dsimp; omega)
      have hsub : ((⟨0, by omega⟩ : Fin n) : ℤ) - (⟨d.natAbs, hd_lt⟩ : Fin n) = d := by
        dsimp; omega
      rw [toeplitzOfInt_apply, hsub] at hb
      exact hb

/-- `Matrix.bandedToeplitzProj k A` minimizes the Frobenius distance to `A` among all
`(2k + 1)`-banded Toeplitz matrices. -/
theorem frobenius_norm_sub_bandedToeplitzProj_le {n k : ℕ} (A T : Matrix (Fin n) (Fin n) ℝ)
    (hT : T.IsToeplitz) (hB : T.IsSymmBanded k) : ‖A - bandedToeplitzProj k A‖ ≤ ‖A - T‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hsq := frobenius_norm_sq_eq_of_inner_sub_eq_zero
    (frobenius_inner_sub_bandedToeplitzProj_eq_zero A _
      ((isToeplitz_bandedToeplitzProj k A).sub hT)
      ((isSymmBanded_bandedToeplitzProj k A).sub hB))
  linarith [sq_nonneg ‖bandedToeplitzProj k A - T‖]

/-- Uniqueness of the closest `(2k + 1)`-banded Toeplitz matrix in Frobenius norm. -/
theorem frobenius_norm_sub_bandedToeplitzProj_eq_iff {n k : ℕ}
    (A T : Matrix (Fin n) (Fin n) ℝ) (hT : T.IsToeplitz) (hB : T.IsSymmBanded k) :
    ‖A - T‖ = ‖A - bandedToeplitzProj k A‖ ↔ T = bandedToeplitzProj k A := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hsq := frobenius_norm_sq_eq_of_inner_sub_eq_zero
    (frobenius_inner_sub_bandedToeplitzProj_eq_zero A _
      ((isToeplitz_bandedToeplitzProj k A).sub hT)
      ((isSymmBanded_bandedToeplitzProj k A).sub hB))
  rw [heq] at hsq
  have h0 : ‖bandedToeplitzProj k A - T‖ ^ 2 = 0 := by linarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm

end Projections

end Matrix
