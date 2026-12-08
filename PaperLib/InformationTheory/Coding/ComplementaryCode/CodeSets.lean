module

public import PaperLib.InformationTheory.Coding.ComplementaryCode.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Complementary Code Sets, Symmetrical ZCCS, and Kronecker Block Concatenation

Core definitions and algebraic identities for complementary matrix code families over $\mathbb{C}$:

1. **Symmetrical zero-correlation zone (ZCZ) index sets and code sets**:
   `PaperLib.InformationTheory.symmZCZSet`, `PaperLib.InformationTheory.IsSymmetricalZCCS`,
   `PaperLib.InformationTheory.IsNondegenerateSymmetricalZCCS` (which requires non-zero code energy
   and automatically implies pairwise distinctness),
   `PaperLib.InformationTheory.IsOptimalSymmetricalZCCS`, and
   `PaperLib.InformationTheory.IsNondegenerateOptimalSymmetricalZCCS` (which additionally enforces
   $Z < N$ for the Tang-Fan-Matsufuji optimality bound $K = \lfloor MN / (Z + 1) \rfloor$).
2. **Complete complementary codes (CCC) and multiple CCCs (MCCC)**:
   `PaperLib.InformationTheory.IsCCC` and `PaperLib.InformationTheory.IsMultipleCCC`, together with
   injectivity of non-degenerate CCCs ($M, N > 0$) and MCCCs ($M, N, Z > 0$), and the
   non-degenerate optimal symmetrical ZCCS property of any $(M, N)$-CCC with $N > 0$ at
   $Z = N - 1$ (`PaperLib.InformationTheory.IsCCC.isNondegenerateOptimalSymmetricalZCCS`,
   `PaperLib.InformationTheory.IsCCC.isOptimalSymmetricalZCCS`).
3. **Horizontal block concatenation and scalar-scaled block concatenation**:
   `PaperLib.Matrix.horizConcatMatrix` (for arbitrary entry types),
   `PaperLib.Matrix.horizConcatBlocks` (complex specialization),
   `PaperLib.Matrix.kroneckerScalar` (equivalent to scalar multiplication `b • C`), and
   `PaperLib.Matrix.kroneckerConcat`, together with the exact lag-decomposition formulas
   `PaperLib.Matrix.aperiodicCrossCorrSum_horizConcatBlocks` and
   `PaperLib.Matrix.aperiodicCrossCorrSum_kroneckerConcat` expressing
   $\mathcal{C}(\mathcal{R}(C^{(1)}; b_1), \mathcal{R}(C^{(2)}; b_2))(uN + v)$ for
   $0 \le v < N$.
4. **Concrete $(2, 2)$-CCC and negative witnesses**:
   `PaperLib.InformationTheory.golayTwoByTwo`, proving `IsCCC`,
   `IsNondegenerateOptimalSymmetricalZCCS`, and `IsOptimalSymmetricalZCCS`, contrasted with the
   all-ones and zero-matrix families.

## Main declarations

* `PaperLib.InformationTheory.symmZCZSet`, `PaperLib.InformationTheory.IsSymmetricalZCCS`,
  `PaperLib.InformationTheory.IsNondegenerateSymmetricalZCCS`,
  `PaperLib.InformationTheory.IsOptimalSymmetricalZCCS`,
  `PaperLib.InformationTheory.IsNondegenerateOptimalSymmetricalZCCS`,
  `PaperLib.InformationTheory.IsCCC`, `PaperLib.InformationTheory.IsMultipleCCC`:
  complementary code set predicates and properties.
* `PaperLib.InformationTheory.IsCCC.isNondegenerateOptimalSymmetricalZCCS`,
  `PaperLib.InformationTheory.IsCCC.isOptimalSymmetricalZCCS`: optimality of CCCs as symmetrical
  ZCCSs at $Z = N - 1$.
* `PaperLib.Matrix.horizConcatMatrix`, `PaperLib.Matrix.horizConcatBlocks`,
  `PaperLib.Matrix.kroneckerScalar`, `PaperLib.Matrix.kroneckerConcat`:
  horizontal block concatenation and scalar-scaled block concatenation.
* `PaperLib.Matrix.aperiodicCrossCorrSum_horizConcatBlocks`,
  `PaperLib.Matrix.aperiodicCrossCorrSum_horizConcatBlocks_of_nonneg`,
  `PaperLib.Matrix.aperiodicCrossCorrSum_kroneckerConcat`,
  `PaperLib.Matrix.aperiodicCrossCorrSum_kroneckerConcat_of_nonneg`: general block-correlation
  formulas.
* `PaperLib.InformationTheory.golayTwoByTwo`, `PaperLib.InformationTheory.isCCC_golayTwoByTwo`,
  `PaperLib.InformationTheory.isNondegenerateOptimalSymmetricalZCCS_golayTwoByTwo`,
  `PaperLib.InformationTheory.isOptimalSymmetricalZCCS_golayTwoByTwo`,
  `PaperLib.InformationTheory.not_isCCC_constOneTwoByTwo`,
  `PaperLib.InformationTheory.not_isSymmetricalZCCS_constOneTwoByTwo`,
  `PaperLib.InformationTheory.not_isNondegenerateSymmetricalZCCS_zero`: positive and negative
  witnesses.
-/

public section

open scoped BigOperators Kronecker

namespace PaperLib.InformationTheory

/-! ### Symmetrical ZCCS, CCC, and MCCC Definitions and Basic Properties -/

section CodeSetDefs

/-- Symmetrical zero-correlation zone (ZCZ) shift-magnitude set
$\mathcal{T}_1 \cup \mathcal{T}_2$ where $\mathcal{T}_1 = \{1, \dots, Z\} \cap \{t < N\}$ and
$\mathcal{T}_2 = \{N - Z, \dots, N - 1\} \cap \{t > 0\}$. -/
def symmZCZSet (N Z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 Z).filter (· < N) ∪ (Finset.Icc (N - Z) (N - 1)).filter (0 < ·)

/-- Definitional formula for `PaperLib.InformationTheory.symmZCZSet`. -/
theorem symmZCZSet_def (N Z : ℕ) :
    symmZCZSet N Z =
      (Finset.Icc 1 Z).filter (· < N) ∪ (Finset.Icc (N - Z) (N - 1)).filter (0 < ·) := by
  rfl

/-- Membership characterization for `PaperLib.InformationTheory.symmZCZSet`. -/
@[simp, grind =]
theorem mem_symmZCZSet_iff {N Z t : ℕ} :
    t ∈ symmZCZSet N Z ↔
      (1 ≤ t ∧ t ≤ Z ∧ t < N) ∨ (N - Z ≤ t ∧ t ≤ N - 1 ∧ 0 < t) := by
  simp only [symmZCZSet_def, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
  tauto

/-- For `Z = 0`, the symmetrical ZCZ shift set is empty. -/
@[simp]
theorem symmZCZSet_zero (N : ℕ) : symmZCZSet N 0 = ∅ := by
  ext t
  simp only [mem_symmZCZSet_iff, Finset.notMem_empty, iff_false]
  omega

/-- Zero never belongs to `PaperLib.InformationTheory.symmZCZSet`. -/
theorem zero_notMem_symmZCZSet (N Z : ℕ) : 0 ∉ symmZCZSet N Z := by
  simp

/-- When `1 ≤ P`, `1 ≤ N`, and `Z < N`, no multiple of `N` belongs to `symmZCZSet (P * N) Z`. -/
theorem notMem_symmZCZSet_of_dvd {P N Z : ℕ} (hP : 0 < P) (hN : 0 < N) (hZ : Z < N) {t : ℕ}
    (ht : N ∣ t) : t ∉ symmZCZSet (P * N) Z := by
  rw [mem_symmZCZSet_iff]
  rintro (⟨ht1, htZ, _⟩ | ⟨ht_lo, ht_hi, _⟩)
  · have hle : N ≤ t := Nat.le_of_dvd ht1 ht
    omega
  · rcases ht with ⟨q, rfl⟩
    have hmul_lo : (P - 1) * N < N * q := by
      have hsub : (P - 1) * N = P * N - N := by
        cases P with
        | zero => omega
        | succ p => simp [Nat.succ_mul]
      omega
    have hmul_hi : N * q < P * N := by omega
    have hq_lo : P - 1 < q := by nlinarith
    have hq_hi : q < P := by nlinarith
    omega

/-- A family `C : Fin K → Matrix (Fin M) (Fin N) ℂ` of $K$ codes of order $M \times N$ is a
*symmetrical $(K, M, N, Z)$-ZCCS* if the codes are pairwise distinct and satisfy:
(C1) $\mathcal{C}(C_k)(\tau) = 0$ for all $|\tau| \in \mathcal{T}_1 \cup \mathcal{T}_2$, and
(C2) $\mathcal{C}(C_{k_1}, C_{k_2})(\tau) = 0$ for all $k_1 \neq k_2$ and
$|\tau| \in \mathcal{T}_1 \cup \mathcal{T}_2 \cup \{0\}$.

Note: this predicate does not require non-zero code energy $\mathcal{C}(C_k)(0) \neq 0$, so a zero
matrix may be adjoined. See `PaperLib.InformationTheory.IsNondegenerateSymmetricalZCCS` for the
non-degenerate version required by the Tang-Fan-Matsufuji upper bound. -/
def IsSymmetricalZCCS {K M N : ℕ} (C : Fin K → Matrix (Fin M) (Fin N) ℂ) (Z : ℕ) : Prop :=
  Function.Injective C ∧
    (∀ k : Fin K, ∀ τ : ℤ, τ.natAbs ∈ symmZCZSet N Z →
      Matrix.aperiodicAutoCorrSum (C k) τ = 0) ∧
    (∀ k₁ k₂ : Fin K, k₁ ≠ k₂ → ∀ τ : ℤ, τ.natAbs ∈ insert 0 (symmZCZSet N Z) →
      Matrix.aperiodicCrossCorrSum (C k₁) (C k₂) τ = 0)

/-- Definitional formula for `PaperLib.InformationTheory.IsSymmetricalZCCS`. -/
theorem isSymmetricalZCCS_def {K M N : ℕ} (C : Fin K → Matrix (Fin M) (Fin N) ℂ) (Z : ℕ) :
    IsSymmetricalZCCS C Z =
      (Function.Injective C ∧
        (∀ k : Fin K, ∀ τ : ℤ, τ.natAbs ∈ symmZCZSet N Z →
          Matrix.aperiodicAutoCorrSum (C k) τ = 0) ∧
        (∀ k₁ k₂ : Fin K, k₁ ≠ k₂ → ∀ τ : ℤ, τ.natAbs ∈ insert 0 (symmZCZSet N Z) →
          Matrix.aperiodicCrossCorrSum (C k₁) (C k₂) τ = 0)) := by
  rfl

/-- Equivalence characterizing `PaperLib.InformationTheory.IsSymmetricalZCCS`. -/
theorem isSymmetricalZCCS_iff {K M N : ℕ} {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {Z : ℕ} :
    IsSymmetricalZCCS C Z ↔
      Function.Injective C ∧
        (∀ k : Fin K, ∀ τ : ℤ, τ.natAbs ∈ symmZCZSet N Z →
          Matrix.aperiodicAutoCorrSum (C k) τ = 0) ∧
        (∀ k₁ k₂ : Fin K, k₁ ≠ k₂ → ∀ τ : ℤ, τ.natAbs ∈ insert 0 (symmZCZSet N Z) →
          Matrix.aperiodicCrossCorrSum (C k₁) (C k₂) τ = 0) := by
  rfl

/-- Distinctness of codes in a symmetrical ZCCS. -/
theorem IsSymmetricalZCCS.injective {K M N : ℕ} {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {Z : ℕ}
    (hC : IsSymmetricalZCCS C Z) : Function.Injective C :=
  hC.1

/-- Zero-autocorrelation-zone property (C1) of a symmetrical ZCCS. -/
theorem IsSymmetricalZCCS.aperiodicAutoCorrSum_eq_zero {K M N : ℕ}
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {Z : ℕ} (hC : IsSymmetricalZCCS C Z) (k : Fin K)
    {τ : ℤ} (hτ : τ.natAbs ∈ symmZCZSet N Z) :
    Matrix.aperiodicAutoCorrSum (C k) τ = 0 :=
  hC.2.1 k τ hτ

/-- Zero-cross-correlation-zone property (C2) of a symmetrical ZCCS. -/
theorem IsSymmetricalZCCS.aperiodicCrossCorrSum_eq_zero {K M N : ℕ}
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {Z : ℕ} (hC : IsSymmetricalZCCS C Z) {k₁ k₂ : Fin K}
    (hk : k₁ ≠ k₂) {τ : ℤ} (hτ : τ.natAbs ∈ insert 0 (symmZCZSet N Z)) :
    Matrix.aperiodicCrossCorrSum (C k₁) (C k₂) τ = 0 :=
  hC.2.2 k₁ k₂ hk τ hτ

/-- A symmetrical $(K, M, N, Z)$-ZCCS contains exactly `K` distinct matrix codes. -/
theorem IsSymmetricalZCCS.card_range {K M N : ℕ} {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {Z : ℕ}
    (hC : IsSymmetricalZCCS C Z) : (Finset.univ.image C).card = K := by
  classical
  rw [Finset.card_image_of_injective Finset.univ hC.injective, Finset.card_fin]

/-- A family `C : Fin K → Matrix (Fin M) (Fin N) ℂ` of $K$ codes of order $M \times N$ is a
*non-degenerate symmetrical $(K, M, N, Z)$-ZCCS* if every code has non-zero energy
$\mathcal{C}(C_k)(0) \neq 0$ and satisfies the symmetrical ZCZ correlation conditions (C1) and
(C2). Pairwise distinctness (`Function.Injective C`) follows automatically from non-zero energy
and zero-lag cross-correlation orthogonality. -/
def IsNondegenerateSymmetricalZCCS {K M N : ℕ}
    (C : Fin K → Matrix (Fin M) (Fin N) ℂ) (Z : ℕ) : Prop :=
  (∀ k : Fin K, Matrix.aperiodicAutoCorrSum (C k) 0 ≠ 0) ∧
    (∀ k : Fin K, ∀ τ : ℤ, τ.natAbs ∈ symmZCZSet N Z →
      Matrix.aperiodicAutoCorrSum (C k) τ = 0) ∧
    (∀ k₁ k₂ : Fin K, k₁ ≠ k₂ → ∀ τ : ℤ, τ.natAbs ∈ insert 0 (symmZCZSet N Z) →
      Matrix.aperiodicCrossCorrSum (C k₁) (C k₂) τ = 0)

/-- Definitional formula for `PaperLib.InformationTheory.IsNondegenerateSymmetricalZCCS`. -/
theorem isNondegenerateSymmetricalZCCS_def {K M N : ℕ}
    (C : Fin K → Matrix (Fin M) (Fin N) ℂ) (Z : ℕ) :
    IsNondegenerateSymmetricalZCCS C Z =
      ((∀ k : Fin K, Matrix.aperiodicAutoCorrSum (C k) 0 ≠ 0) ∧
        (∀ k : Fin K, ∀ τ : ℤ, τ.natAbs ∈ symmZCZSet N Z →
          Matrix.aperiodicAutoCorrSum (C k) τ = 0) ∧
        (∀ k₁ k₂ : Fin K, k₁ ≠ k₂ → ∀ τ : ℤ, τ.natAbs ∈ insert 0 (symmZCZSet N Z) →
          Matrix.aperiodicCrossCorrSum (C k₁) (C k₂) τ = 0)) := by
  rfl

/-- Equivalence characterizing `PaperLib.InformationTheory.IsNondegenerateSymmetricalZCCS`. -/
theorem isNondegenerateSymmetricalZCCS_iff {K M N : ℕ}
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {Z : ℕ} :
    IsNondegenerateSymmetricalZCCS C Z ↔
      (∀ k : Fin K, Matrix.aperiodicAutoCorrSum (C k) 0 ≠ 0) ∧
        (∀ k : Fin K, ∀ τ : ℤ, τ.natAbs ∈ symmZCZSet N Z →
          Matrix.aperiodicAutoCorrSum (C k) τ = 0) ∧
        (∀ k₁ k₂ : Fin K, k₁ ≠ k₂ → ∀ τ : ℤ, τ.natAbs ∈ insert 0 (symmZCZSet N Z) →
          Matrix.aperiodicCrossCorrSum (C k₁) (C k₂) τ = 0) := by
  rfl

/-- Non-zero code energy of each code in a non-degenerate symmetrical ZCCS. -/
theorem IsNondegenerateSymmetricalZCCS.aperiodicAutoCorrSum_zero_ne_zero {K M N : ℕ}
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {Z : ℕ}
    (hC : IsNondegenerateSymmetricalZCCS C Z) (k : Fin K) :
    Matrix.aperiodicAutoCorrSum (C k) 0 ≠ 0 :=
  hC.1 k

/-- Every code in a non-degenerate symmetrical ZCCS is non-zero. -/
theorem IsNondegenerateSymmetricalZCCS.ne_zero {K M N : ℕ}
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {Z : ℕ}
    (hC : IsNondegenerateSymmetricalZCCS C Z) (k : Fin K) :
    C k ≠ 0 := by
  intro h0
  apply hC.aperiodicAutoCorrSum_zero_ne_zero k
  rw [h0, Matrix.aperiodicAutoCorrSum_apply, Matrix.aperiodicCrossCorrSum_zero_left]

/-- Zero-autocorrelation-zone property (C1) of a non-degenerate symmetrical ZCCS. -/
theorem IsNondegenerateSymmetricalZCCS.aperiodicAutoCorrSum_eq_zero {K M N : ℕ}
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {Z : ℕ}
    (hC : IsNondegenerateSymmetricalZCCS C Z) (k : Fin K)
    {τ : ℤ} (hτ : τ.natAbs ∈ symmZCZSet N Z) :
    Matrix.aperiodicAutoCorrSum (C k) τ = 0 :=
  hC.2.1 k τ hτ

/-- Zero-cross-correlation-zone property (C2) of a non-degenerate symmetrical ZCCS. -/
theorem IsNondegenerateSymmetricalZCCS.aperiodicCrossCorrSum_eq_zero {K M N : ℕ}
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {Z : ℕ}
    (hC : IsNondegenerateSymmetricalZCCS C Z) {k₁ k₂ : Fin K}
    (hk : k₁ ≠ k₂) {τ : ℤ} (hτ : τ.natAbs ∈ insert 0 (symmZCZSet N Z)) :
    Matrix.aperiodicCrossCorrSum (C k₁) (C k₂) τ = 0 :=
  hC.2.2 k₁ k₂ hk τ hτ

/-- Non-zero code energy and zero-lag cross-correlation orthogonality automatically imply
pairwise distinctness of codes in a non-degenerate symmetrical ZCCS. -/
theorem IsNondegenerateSymmetricalZCCS.injective {K M N : ℕ}
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {Z : ℕ}
    (hC : IsNondegenerateSymmetricalZCCS C Z) : Function.Injective C := by
  intro k₁ k₂ heq
  by_contra hne
  have hzero := hC.aperiodicCrossCorrSum_eq_zero hne (τ := 0) (Finset.mem_insert_self 0 _)
  rw [heq, ← Matrix.aperiodicAutoCorrSum_apply] at hzero
  exact hC.aperiodicAutoCorrSum_zero_ne_zero k₂ hzero

/-- Every non-degenerate symmetrical ZCCS is a symmetrical ZCCS. -/
theorem IsNondegenerateSymmetricalZCCS.isSymmetricalZCCS {K M N : ℕ}
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {Z : ℕ}
    (hC : IsNondegenerateSymmetricalZCCS C Z) : IsSymmetricalZCCS C Z :=
  ⟨hC.injective, hC.2.1, hC.2.2⟩

/-- A family is a non-degenerate symmetrical ZCCS iff it is a symmetrical ZCCS whose codes all
have non-zero energy. -/
theorem isNondegenerateSymmetricalZCCS_iff_isSymmetricalZCCS {K M N : ℕ}
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {Z : ℕ} :
    IsNondegenerateSymmetricalZCCS C Z ↔
      IsSymmetricalZCCS C Z ∧ ∀ k : Fin K, Matrix.aperiodicAutoCorrSum (C k) 0 ≠ 0 :=
  ⟨fun hC ↦ ⟨hC.isSymmetricalZCCS, hC.1⟩, fun ⟨hC, hE⟩ ↦ ⟨hE, hC.2.1, hC.2.2⟩⟩

/-- A symmetrical $(K, M, N, Z)$-ZCCS is *optimal* if $K = \lfloor MN / (Z + 1) \rfloor$. -/
def IsOptimalSymmetricalZCCS {K M N : ℕ} (C : Fin K → Matrix (Fin M) (Fin N) ℂ) (Z : ℕ) : Prop :=
  IsSymmetricalZCCS C Z ∧ K = (M * N) / (Z + 1)

/-- Definitional formula for `PaperLib.InformationTheory.IsOptimalSymmetricalZCCS`. -/
theorem isOptimalSymmetricalZCCS_def {K M N : ℕ} (C : Fin K → Matrix (Fin M) (Fin N) ℂ) (Z : ℕ) :
    IsOptimalSymmetricalZCCS C Z = (IsSymmetricalZCCS C Z ∧ K = (M * N) / (Z + 1)) := by
  rfl

/-- Equivalence characterizing `PaperLib.InformationTheory.IsOptimalSymmetricalZCCS`. -/
@[grind =]
theorem isOptimalSymmetricalZCCS_iff {K M N : ℕ} {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {Z : ℕ} :
    IsOptimalSymmetricalZCCS C Z ↔ IsSymmetricalZCCS C Z ∧ K = (M * N) / (Z + 1) := by
  rfl

/-- Projection from `IsOptimalSymmetricalZCCS` to `IsSymmetricalZCCS`. -/
theorem IsOptimalSymmetricalZCCS.isSymmetricalZCCS {K M N : ℕ}
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {Z : ℕ} (hC : IsOptimalSymmetricalZCCS C Z) :
    IsSymmetricalZCCS C Z :=
  hC.1

/-- Set-size equality $K = \lfloor MN / (Z + 1) \rfloor$ of an optimal symmetrical ZCCS. -/
theorem IsOptimalSymmetricalZCCS.card_eq {K M N : ℕ} {C : Fin K → Matrix (Fin M) (Fin N) ℂ}
    {Z : ℕ} (hC : IsOptimalSymmetricalZCCS C Z) : K = (M * N) / (Z + 1) :=
  hC.2

/-- A non-degenerate symmetrical $(K, M, N, Z)$-ZCCS is *non-degenerate optimal* if $Z < N$ and
$K = \lfloor MN / (Z + 1) \rfloor$, matching the Tang-Fan-Matsufuji optimality bound. -/
def IsNondegenerateOptimalSymmetricalZCCS {K M N : ℕ}
    (C : Fin K → Matrix (Fin M) (Fin N) ℂ) (Z : ℕ) : Prop :=
  IsNondegenerateSymmetricalZCCS C Z ∧ Z < N ∧ K = (M * N) / (Z + 1)

/-- Definitional formula for
`PaperLib.InformationTheory.IsNondegenerateOptimalSymmetricalZCCS`. -/
theorem isNondegenerateOptimalSymmetricalZCCS_def {K M N : ℕ}
    (C : Fin K → Matrix (Fin M) (Fin N) ℂ) (Z : ℕ) :
    IsNondegenerateOptimalSymmetricalZCCS C Z =
      (IsNondegenerateSymmetricalZCCS C Z ∧ Z < N ∧ K = (M * N) / (Z + 1)) := by
  rfl

/-- Equivalence characterizing
`PaperLib.InformationTheory.IsNondegenerateOptimalSymmetricalZCCS`. -/
@[grind =]
theorem isNondegenerateOptimalSymmetricalZCCS_iff {K M N : ℕ}
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {Z : ℕ} :
    IsNondegenerateOptimalSymmetricalZCCS C Z ↔
      IsNondegenerateSymmetricalZCCS C Z ∧ Z < N ∧ K = (M * N) / (Z + 1) := by
  rfl

/-- Projection from `IsNondegenerateOptimalSymmetricalZCCS` to
`IsNondegenerateSymmetricalZCCS`. -/
theorem IsNondegenerateOptimalSymmetricalZCCS.isNondegenerateSymmetricalZCCS {K M N : ℕ}
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {Z : ℕ}
    (hC : IsNondegenerateOptimalSymmetricalZCCS C Z) :
    IsNondegenerateSymmetricalZCCS C Z :=
  hC.1

/-- Strict zone bound $Z < N$ of a non-degenerate optimal symmetrical ZCCS. -/
theorem IsNondegenerateOptimalSymmetricalZCCS.zone_lt {K M N : ℕ}
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {Z : ℕ}
    (hC : IsNondegenerateOptimalSymmetricalZCCS C Z) : Z < N :=
  hC.2.1

/-- Set-size equality $K = \lfloor MN / (Z + 1) \rfloor$ of a non-degenerate optimal symmetrical
ZCCS. -/
theorem IsNondegenerateOptimalSymmetricalZCCS.card_eq {K M N : ℕ}
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {Z : ℕ}
    (hC : IsNondegenerateOptimalSymmetricalZCCS C Z) : K = (M * N) / (Z + 1) :=
  hC.2.2

/-- Every non-degenerate optimal symmetrical ZCCS is an optimal symmetrical ZCCS. -/
theorem IsNondegenerateOptimalSymmetricalZCCS.isOptimalSymmetricalZCCS {K M N : ℕ}
    {C : Fin K → Matrix (Fin M) (Fin N) ℂ} {Z : ℕ}
    (hC : IsNondegenerateOptimalSymmetricalZCCS C Z) :
    IsOptimalSymmetricalZCCS C Z :=
  ⟨hC.1.isSymmetricalZCCS, hC.2.2⟩

/-- A family `C : Fin M → Matrix (Fin M) (Fin N) ℂ` is an *$(M, N)$-complete complementary code*
(CCC) if $\mathcal{C}(C_{k_1}, C_{k_2})(\tau) = MN$ when $k_1 = k_2$ and $\tau = 0$, and $0$
otherwise. -/
def IsCCC {M N : ℕ} (C : Fin M → Matrix (Fin M) (Fin N) ℂ) : Prop :=
  ∀ k₁ k₂ : Fin M, ∀ τ : ℤ,
    Matrix.aperiodicCrossCorrSum (C k₁) (C k₂) τ =
      if k₁ = k₂ ∧ τ = 0 then (M * N : ℂ) else 0

/-- Definitional formula for `PaperLib.InformationTheory.IsCCC`. -/
theorem isCCC_def {M N : ℕ} (C : Fin M → Matrix (Fin M) (Fin N) ℂ) :
    IsCCC C = (∀ k₁ k₂ : Fin M, ∀ τ : ℤ,
      Matrix.aperiodicCrossCorrSum (C k₁) (C k₂) τ =
        if k₁ = k₂ ∧ τ = 0 then (M * N : ℂ) else 0) := by
  rfl

/-- Equivalence characterizing `PaperLib.InformationTheory.IsCCC`. -/
@[grind =]
theorem isCCC_iff {M N : ℕ} {C : Fin M → Matrix (Fin M) (Fin N) ℂ} :
    IsCCC C ↔ ∀ k₁ k₂ : Fin M, ∀ τ : ℤ,
      Matrix.aperiodicCrossCorrSum (C k₁) (C k₂) τ =
        if k₁ = k₂ ∧ τ = 0 then (M * N : ℂ) else 0 := by
  rfl

/-- Zero-lag autocorrelation of a code in an $(M, N)$-CCC equals `M * N`. -/
theorem IsCCC.aperiodicAutoCorrSum_zero {M N : ℕ} {C : Fin M → Matrix (Fin M) (Fin N) ℂ}
    (hC : IsCCC C) (k : Fin M) :
    Matrix.aperiodicAutoCorrSum (C k) 0 = (M * N : ℂ) := by
  rw [Matrix.aperiodicAutoCorrSum_apply, hC k k 0]
  simp

/-- Non-zero-lag autocorrelation of a code in an $(M, N)$-CCC vanishes. -/
theorem IsCCC.aperiodicAutoCorrSum_eq_zero {M N : ℕ} {C : Fin M → Matrix (Fin M) (Fin N) ℂ}
    (hC : IsCCC C) (k : Fin M) {τ : ℤ} (hτ : τ ≠ 0) :
    Matrix.aperiodicAutoCorrSum (C k) τ = 0 := by
  rw [Matrix.aperiodicAutoCorrSum_apply, hC k k τ]
  simp [hτ]

/-- Cross-correlation between distinct codes in an $(M, N)$-CCC vanishes at all shifts. -/
theorem IsCCC.aperiodicCrossCorrSum_eq_zero {M N : ℕ} {C : Fin M → Matrix (Fin M) (Fin N) ℂ}
    (hC : IsCCC C) {k₁ k₂ : Fin M} (hk : k₁ ≠ k₂) (τ : ℤ) :
    Matrix.aperiodicCrossCorrSum (C k₁) (C k₂) τ = 0 := by
  rw [hC k₁ k₂ τ]
  simp [hk]

/-- Codes in a non-degenerate $(M, N)$-CCC ($M > 0$, $N > 0$) are pairwise distinct. -/
theorem IsCCC.injective {M N : ℕ} {C : Fin M → Matrix (Fin M) (Fin N) ℂ}
    (hC : IsCCC C) (hM : 0 < M) (hN : 0 < N) : Function.Injective C := by
  intro k₁ k₂ heq
  by_contra hne
  have h1 := hC.aperiodicAutoCorrSum_zero k₁
  have h2 := hC.aperiodicCrossCorrSum_eq_zero hne 0
  rw [Matrix.aperiodicAutoCorrSum_apply, heq] at h1
  rw [heq] at h2
  rw [h2] at h1
  have hne0 : (M * N : ℂ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hM hN).ne'
  exact hne0 h1.symm

/-- Any $(M, N)$-CCC with $N > 0$ is a non-degenerate optimal symmetrical
$(M, M, N, N - 1)$-ZCCS. -/
theorem IsCCC.isNondegenerateOptimalSymmetricalZCCS {M N : ℕ}
    {C : Fin M → Matrix (Fin M) (Fin N) ℂ} (hC : IsCCC C) (hN : 0 < N) :
    IsNondegenerateOptimalSymmetricalZCCS C (N - 1) := by
  refine ⟨⟨?_, ?_, ?_⟩, Nat.sub_lt hN Nat.one_pos, ?_⟩
  · intro k
    have hM : 0 < M := Nat.zero_lt_of_lt k.isLt
    rw [hC.aperiodicAutoCorrSum_zero k]
    exact_mod_cast (Nat.mul_pos hM hN).ne'
  · intro k τ hτ
    have hτ0 : τ ≠ 0 := by
      rintro rfl
      simp at hτ
    exact hC.aperiodicAutoCorrSum_eq_zero k hτ0
  · intro k₁ k₂ hk τ _
    exact hC.aperiodicCrossCorrSum_eq_zero hk τ
  · have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN
    rw [hN1, Nat.mul_div_cancel _ hN]

/-- Any non-degenerate $(M, N)$-CCC ($M > 0$, $N > 0$) is an optimal symmetrical
$(M, M, N, N - 1)$-ZCCS. -/
theorem IsCCC.isOptimalSymmetricalZCCS {M N : ℕ} {C : Fin M → Matrix (Fin M) (Fin N) ℂ}
    (hC : IsCCC C) (hM : 0 < M) (hN : 0 < N) :
    IsOptimalSymmetricalZCCS C (N - 1) := by
  refine ⟨⟨hC.injective hM hN, ?_, ?_⟩, ?_⟩
  · intro k τ hτ
    have hτ0 : τ ≠ 0 := by
      intro h0
      subst h0
      simp at hτ
    exact hC.aperiodicAutoCorrSum_eq_zero k hτ0
  · intro k₁ k₂ hk τ _
    exact hC.aperiodicCrossCorrSum_eq_zero hk τ
  · have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN
    rw [hN1, Nat.mul_div_cancel _ hN]

/-- A collection `Cs : Fin K → Fin M → Matrix (Fin M) (Fin N) ℂ` of $K$ $(M, N)$-CCCs is a
*$(K, M, N, Z)$-multiple CCC* (MCCC) if every inter-set cross-correlation
$\mathcal{C}(C_{i,r_1}, C_{j,r_2})(\tau)$ ($i \neq j$) vanishes for all $|\tau| < Z$. -/
def IsMultipleCCC {K M N : ℕ} (Cs : Fin K → Fin M → Matrix (Fin M) (Fin N) ℂ) (Z : ℕ) : Prop :=
  (∀ i : Fin K, IsCCC (Cs i)) ∧
    (∀ i j : Fin K, i ≠ j → ∀ r₁ r₂ : Fin M, ∀ τ : ℤ, τ.natAbs < Z →
      Matrix.aperiodicCrossCorrSum (Cs i r₁) (Cs j r₂) τ = 0)

/-- Definitional formula for `PaperLib.InformationTheory.IsMultipleCCC`. -/
theorem isMultipleCCC_def {K M N : ℕ} (Cs : Fin K → Fin M → Matrix (Fin M) (Fin N) ℂ)
    (Z : ℕ) :
    IsMultipleCCC Cs Z =
      ((∀ i : Fin K, IsCCC (Cs i)) ∧
        (∀ i j : Fin K, i ≠ j → ∀ r₁ r₂ : Fin M, ∀ τ : ℤ, τ.natAbs < Z →
          Matrix.aperiodicCrossCorrSum (Cs i r₁) (Cs j r₂) τ = 0)) := by
  rfl

/-- Equivalence characterizing `PaperLib.InformationTheory.IsMultipleCCC`. -/
@[grind =]
theorem isMultipleCCC_iff {K M N : ℕ} {Cs : Fin K → Fin M → Matrix (Fin M) (Fin N) ℂ}
    {Z : ℕ} :
    IsMultipleCCC Cs Z ↔
      (∀ i : Fin K, IsCCC (Cs i)) ∧
        (∀ i j : Fin K, i ≠ j → ∀ r₁ r₂ : Fin M, ∀ τ : ℤ, τ.natAbs < Z →
          Matrix.aperiodicCrossCorrSum (Cs i r₁) (Cs j r₂) τ = 0) := by
  rfl

/-- Each component code set of a multiple CCC is an $(M, N)$-CCC. -/
theorem IsMultipleCCC.isCCC {K M N : ℕ} {Cs : Fin K → Fin M → Matrix (Fin M) (Fin N) ℂ}
    {Z : ℕ} (hCs : IsMultipleCCC Cs Z) (i : Fin K) : IsCCC (Cs i) :=
  hCs.1 i

/-- Inter-set cross-correlation inside the zone `|τ| < Z` vanishes for a multiple CCC. -/
theorem IsMultipleCCC.interSet_eq_zero {K M N : ℕ}
    {Cs : Fin K → Fin M → Matrix (Fin M) (Fin N) ℂ} {Z : ℕ} (hCs : IsMultipleCCC Cs Z)
    {i j : Fin K} (hij : i ≠ j) (r₁ r₂ : Fin M) {τ : ℤ} (hτ : τ.natAbs < Z) :
    Matrix.aperiodicCrossCorrSum (Cs i r₁) (Cs j r₂) τ = 0 :=
  hCs.2 i j hij r₁ r₂ τ hτ

/-- All $KM$ codes in a non-degenerate $(K, M, N, Z)$-MCCC ($M > 0, N > 0, Z > 0$) are pairwise
distinct. -/
theorem IsMultipleCCC.injective {K M N : ℕ} {Cs : Fin K → Fin M → Matrix (Fin M) (Fin N) ℂ}
    {Z : ℕ} (hCs : IsMultipleCCC Cs Z) (hM : 0 < M) (hN : 0 < N) (hZ : 0 < Z) :
    Function.Injective (Function.uncurry Cs) := by
  rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq
  change Cs i₁ r₁ = Cs i₂ r₂ at heq
  by_cases hi : i₁ = i₂
  · subst hi
    exact Prod.ext rfl ((hCs.isCCC i₁).injective hM hN heq)
  · exfalso
    have h1 := (hCs.isCCC i₁).aperiodicAutoCorrSum_zero r₁
    have h2 := hCs.interSet_eq_zero hi r₁ r₂ (τ := 0) (by simpa using hZ)
    rw [Matrix.aperiodicAutoCorrSum_apply, heq] at h1
    rw [heq] at h2
    rw [h2] at h1
    have hne0 : (M * N : ℂ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hM hN).ne'
    exact hne0 h1.symm

end CodeSetDefs

end PaperLib.InformationTheory

namespace PaperLib.Matrix

/-! ### Kronecker Scalar Scaling, Horizontal Block Concatenation, and Block Correlations -/

section BlockConcat

/-- Scalar Kronecker product $b \otimes C$ of a scalar `b : ℂ` (as a $1 \times 1$ matrix) with
an $M \times N$ matrix `C`, identified back with `Matrix (Fin M) (Fin N) ℂ`. -/
def kroneckerScalar {M N : ℕ} (b : ℂ) (C : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin M) (Fin N) ℂ :=
  ((_root_.Matrix.of fun (_ _ : Fin 1) ↦ b) ⊗ₖ C).submatrix (fun i ↦ (0, i)) (fun j ↦ (0, j))

/-- Definitional formula for `PaperLib.Matrix.kroneckerScalar`. -/
theorem kroneckerScalar_def {M N : ℕ} (b : ℂ) (C : Matrix (Fin M) (Fin N) ℂ) :
    kroneckerScalar b C =
      ((_root_.Matrix.of fun (_ _ : Fin 1) ↦ b) ⊗ₖ C).submatrix
        (fun i ↦ (0, i)) (fun j ↦ (0, j)) := by
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.kroneckerScalar`. -/
@[simp, grind =]
theorem kroneckerScalar_apply {M N : ℕ} (b : ℂ) (C : Matrix (Fin M) (Fin N) ℂ)
    (i : Fin M) (j : Fin N) :
    kroneckerScalar b C i j = b * C i j := by
  rfl

/-- `PaperLib.Matrix.kroneckerScalar b C` equals scalar multiplication `b • C`. -/
@[simp]
theorem kroneckerScalar_eq_smul {M N : ℕ} (b : ℂ) (C : Matrix (Fin M) (Fin N) ℂ) :
    kroneckerScalar b C = b • C := by
  ext i j
  simp

/-- Horizontal concatenation $[A_0 \Vert A_1 \Vert \cdots \Vert A_{P-1}]$ of $P$ matrices of size
$M \times N$ over an arbitrary entry type `α` into an $M \times (PN)$ matrix, indexed via
`finProdFinEquiv : Fin P × Fin N ≃ Fin (P * N)`. -/
def horizConcatMatrix {α : Type*} {P M N : ℕ} (A : Fin P → Matrix (Fin M) (Fin N) α) :
    Matrix (Fin M) (Fin (P * N)) α :=
  _root_.Matrix.of fun i c ↦ A (finProdFinEquiv.symm c).1 i (finProdFinEquiv.symm c).2

/-- Definitional formula for `PaperLib.Matrix.horizConcatMatrix`. -/
theorem horizConcatMatrix_def {α : Type*} {P M N : ℕ} (A : Fin P → Matrix (Fin M) (Fin N) α) :
    horizConcatMatrix A =
      _root_.Matrix.of fun i c ↦ A (finProdFinEquiv.symm c).1 i (finProdFinEquiv.symm c).2 := by
  rfl

/-- Pointwise entry formula for `PaperLib.Matrix.horizConcatMatrix`. -/
@[grind =]
theorem horizConcatMatrix_apply {α : Type*} {P M N : ℕ} (A : Fin P → Matrix (Fin M) (Fin N) α)
    (i : Fin M) (c : Fin (P * N)) :
    horizConcatMatrix A i c = A (finProdFinEquiv.symm c).1 i (finProdFinEquiv.symm c).2 := by
  rfl

/-- Block-coordinate evaluation of `PaperLib.Matrix.horizConcatMatrix` at
`finProdFinEquiv (γ, r)`. -/
@[simp]
theorem horizConcatMatrix_apply_finProdFinEquiv {α : Type*} {P M N : ℕ}
    (A : Fin P → Matrix (Fin M) (Fin N) α) (i : Fin M) (γ : Fin P) (r : Fin N) :
    horizConcatMatrix A i (finProdFinEquiv (γ, r)) = A γ i r := by
  simp [horizConcatMatrix_apply]

/-- Horizontal concatenation $[A_0 \Vert A_1 \Vert \cdots \Vert A_{P-1}]$ of $P$ complex matrices
of size $M \times N$ into an $M \times (PN)$ matrix, indexed via `finProdFinEquiv : Fin P × Fin N ≃
Fin (P * N)` (complex specialization of `PaperLib.Matrix.horizConcatMatrix`). -/
def horizConcatBlocks {P M N : ℕ} (A : Fin P → Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin M) (Fin (P * N)) ℂ :=
  horizConcatMatrix A

/-- `PaperLib.Matrix.horizConcatBlocks` is the complex specialization of
`PaperLib.Matrix.horizConcatMatrix`. -/
theorem horizConcatBlocks_eq_horizConcatMatrix {P M N : ℕ}
    (A : Fin P → Matrix (Fin M) (Fin N) ℂ) :
    horizConcatBlocks A = horizConcatMatrix A := by
  rfl

/-- Definitional formula for `PaperLib.Matrix.horizConcatBlocks`. -/
theorem horizConcatBlocks_def {P M N : ℕ} (A : Fin P → Matrix (Fin M) (Fin N) ℂ) :
    horizConcatBlocks A =
      _root_.Matrix.of fun i c ↦ A (finProdFinEquiv.symm c).1 i (finProdFinEquiv.symm c).2 := by
  rfl

/-- Pointwise entry formula for `PaperLib.Matrix.horizConcatBlocks`. -/
@[grind =]
theorem horizConcatBlocks_apply {P M N : ℕ} (A : Fin P → Matrix (Fin M) (Fin N) ℂ)
    (i : Fin M) (c : Fin (P * N)) :
    horizConcatBlocks A i c = A (finProdFinEquiv.symm c).1 i (finProdFinEquiv.symm c).2 := by
  rfl

/-- Block-coordinate evaluation of `PaperLib.Matrix.horizConcatBlocks` at
`finProdFinEquiv (α, r)`. -/
@[simp]
theorem horizConcatBlocks_apply_finProdFinEquiv {P M N : ℕ}
    (A : Fin P → Matrix (Fin M) (Fin N) ℂ) (i : Fin M) (α : Fin P) (r : Fin N) :
    horizConcatBlocks A i (finProdFinEquiv (α, r)) = A α i r := by
  simp [horizConcatBlocks_apply]

/-- Kronecker-scaled block concatenation
$[b_0 \otimes C_0 \Vert \cdots \Vert b_{P-1} \otimes C_{P-1}]$ of $P$ matrices of size
$M \times N$ with a scalar sequence $b : \mathrm{Fin}\, P \to \mathbb{C}$. -/
def kroneckerConcat {P M N : ℕ} (C : Fin P → Matrix (Fin M) (Fin N) ℂ) (b : Fin P → ℂ) :
    Matrix (Fin M) (Fin (P * N)) ℂ :=
  horizConcatBlocks fun α ↦ kroneckerScalar (b α) (C α)

/-- Definitional formula for `PaperLib.Matrix.kroneckerConcat`. -/
theorem kroneckerConcat_def {P M N : ℕ} (C : Fin P → Matrix (Fin M) (Fin N) ℂ)
    (b : Fin P → ℂ) :
    kroneckerConcat C b = horizConcatBlocks fun α ↦ kroneckerScalar (b α) (C α) := by
  rfl

/-- Pointwise entry formula for `PaperLib.Matrix.kroneckerConcat`. -/
@[grind =]
theorem kroneckerConcat_apply {P M N : ℕ} (C : Fin P → Matrix (Fin M) (Fin N) ℂ)
    (b : Fin P → ℂ) (i : Fin M) (c : Fin (P * N)) :
    kroneckerConcat C b i c =
      b (finProdFinEquiv.symm c).1 *
        C (finProdFinEquiv.symm c).1 i (finProdFinEquiv.symm c).2 := by
  rfl

/-- Block-coordinate evaluation of `PaperLib.Matrix.kroneckerConcat` at
`finProdFinEquiv (α, r)`. -/
@[simp]
theorem kroneckerConcat_apply_finProdFinEquiv {P M N : ℕ}
    (C : Fin P → Matrix (Fin M) (Fin N) ℂ) (b : Fin P → ℂ) (i : Fin M) (α : Fin P) (r : Fin N) :
    kroneckerConcat C b i (finProdFinEquiv (α, r)) = b α * C α i r := by
  simp [kroneckerConcat_apply]

private lemma finProdFinEquiv_shift_iff {P N : ℕ} (α β : Fin P) (r₁ r₂ : Fin N)
    {u v : ℤ} (hv₀ : 0 ≤ v) (hvN : v < N) :
    ((finProdFinEquiv (β, r₂) : ℤ) = (finProdFinEquiv (α, r₁) : ℤ) + (u * N + v)) ↔
      (((β : ℤ) = (α : ℤ) + u ∧ (r₂ : ℤ) = (r₁ : ℤ) + v) ∨
        ((β : ℤ) = (α : ℤ) + u + 1 ∧ (r₂ : ℤ) = (r₁ : ℤ) + (v - N))) := by
  have hr₁ : (0 : ℤ) ≤ (r₁ : ℤ) ∧ (r₁ : ℤ) < N := ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr r₁.isLt⟩
  have hr₂ : (0 : ℤ) ≤ (r₂ : ℤ) ∧ (r₂ : ℤ) < N := ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr r₂.isLt⟩
  have hval : ∀ (γ : Fin P) (r : Fin N),
      (finProdFinEquiv (γ, r) : ℤ) = (r : ℤ) + (N : ℤ) * (γ : ℤ) := fun γ r ↦ by
    change ((r.val + N * γ.val : ℕ) : ℤ) = (r : ℤ) + (N : ℤ) * (γ : ℤ)
    push_cast
    rfl
  rw [hval β r₂, hval α r₁]
  constructor
  · intro h
    have hmul : ((β : ℤ) - (α : ℤ) - u) * (N : ℤ) = (r₁ : ℤ) - (r₂ : ℤ) + v := by linarith
    have hk_lt : ((β : ℤ) - (α : ℤ) - u) * (N : ℤ) < 2 * (N : ℤ) := by linarith
    have hk_gt : -((N : ℤ)) < ((β : ℤ) - (α : ℤ) - u) * (N : ℤ) := by linarith
    have hN_pos : (0 : ℤ) < N := by omega
    have hk_upper : (β : ℤ) - (α : ℤ) - u < 2 := by nlinarith
    have hk_lower : -1 < (β : ℤ) - (α : ℤ) - u := by nlinarith
    have hk_cases : (β : ℤ) - (α : ℤ) - u = 0 ∨ (β : ℤ) - (α : ℤ) - u = 1 := by omega
    rcases hk_cases with hk0 | hk1
    · left
      rw [hk0, zero_mul] at hmul
      omega
    · right
      rw [hk1, one_mul] at hmul
      omega
  · rintro (⟨hβ, hr⟩ | ⟨hβ, hr⟩)
    · rw [hβ, hr]
      ring
    · rw [hβ, hr]
      ring

private lemma sum_fin_rearrange {P N : ℕ} (f : Fin P → Fin N → Fin P → Fin N → ℂ)
    (p : Fin P → Fin P → Prop) (q : Fin N → Fin N → Prop)
    [∀ α β, Decidable (p α β)] [∀ r₁ r₂, Decidable (q r₁ r₂)] :
    (∑ α : Fin P, ∑ r₁ : Fin N, ∑ β : Fin P, ∑ r₂ : Fin N,
      if p α β ∧ q r₁ r₂ then f α r₁ β r₂ else 0) =
      ∑ α : Fin P, ∑ β : Fin P, if p α β then
        ∑ r₁ : Fin N, ∑ r₂ : Fin N, if q r₁ r₂ then f α r₁ β r₂ else 0 else 0 := by
  have h1 : ∀ α : Fin P,
      (∑ r₁ : Fin N, ∑ β : Fin P, ∑ r₂ : Fin N,
        if p α β ∧ q r₁ r₂ then f α r₁ β r₂ else 0) =
      ∑ β : Fin P, if p α β then
        ∑ r₁ : Fin N, ∑ r₂ : Fin N, if q r₁ r₂ then f α r₁ β r₂ else 0 else 0 := by
    intro α
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases hp : p α β
    · simp [hp]
    · simp [hp]
  exact Finset.sum_congr rfl fun α _ ↦ h1 α

/-- Exact block-decomposition identity for the aperiodic cross-correlation of two horizontally
concatenated block matrices at any shift `u * N + v` with `0 ≤ v < N`. -/
theorem aperiodicCrossCorrSum_horizConcatBlocks {P M N : ℕ}
    (A D : Fin P → Matrix (Fin M) (Fin N) ℂ) {u v : ℤ} (hv₀ : 0 ≤ v) (hvN : v < N) :
    aperiodicCrossCorrSum (horizConcatBlocks A) (horizConcatBlocks D) (u * N + v) =
      (∑ α : Fin P, ∑ β : Fin P,
        if (β : ℤ) = (α : ℤ) + u then aperiodicCrossCorrSum (A α) (D β) v else 0) +
      (∑ α : Fin P, ∑ β : Fin P,
        if (β : ℤ) = (α : ℤ) + u + 1 then aperiodicCrossCorrSum (A α) (D β) (v - N) else 0) := by
  rw [aperiodicCrossCorrSum_apply]
  have hrow : ∀ i : Fin M,
      (∑ c₁ : Fin (P * N), ∑ c₂ : Fin (P * N),
        if (c₂ : ℤ) = (c₁ : ℤ) + (u * N + v) then
          horizConcatBlocks A i c₁ * star (horizConcatBlocks D i c₂) else 0) =
      (∑ α : Fin P, ∑ β : Fin P, if (β : ℤ) = (α : ℤ) + u then
        ∑ r₁ : Fin N, ∑ r₂ : Fin N,
          if (r₂ : ℤ) = (r₁ : ℤ) + v then A α i r₁ * star (D β i r₂) else 0 else 0) +
      (∑ α : Fin P, ∑ β : Fin P, if (β : ℤ) = (α : ℤ) + u + 1 then
        ∑ r₁ : Fin N, ∑ r₂ : Fin N,
          if (r₂ : ℤ) = (r₁ : ℤ) + (v - N) then A α i r₁ * star (D β i r₂) else 0 else 0) := by
    intro i
    rw [← Equiv.sum_comp finProdFinEquiv]
    have hinner_eq : ∀ p₁ : Fin P × Fin N,
        (∑ c₂ : Fin (P * N),
          if (c₂ : ℤ) = (finProdFinEquiv p₁ : ℤ) + (u * N + v) then
            horizConcatBlocks A i (finProdFinEquiv p₁) * star (horizConcatBlocks D i c₂) else 0) =
        ∑ p₂ : Fin P × Fin N,
          if (finProdFinEquiv p₂ : ℤ) = (finProdFinEquiv p₁ : ℤ) + (u * N + v) then
            A p₁.1 i p₁.2 * star (D p₂.1 i p₂.2) else 0 := by
      intro p₁
      rw [← Equiv.sum_comp finProdFinEquiv]
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      simp [horizConcatBlocks_apply]
    simp_rw [hinner_eq, Fintype.sum_prod_type]
    have hsplit : ∀ (α : Fin P) (r₁ : Fin N) (β : Fin P) (r₂ : Fin N),
        (if (finProdFinEquiv (β, r₂) : ℤ) =
            (finProdFinEquiv (α, r₁) : ℤ) + (u * N + v) then
          A α i r₁ * star (D β i r₂) else 0) =
        (if (β : ℤ) = (α : ℤ) + u ∧ (r₂ : ℤ) = (r₁ : ℤ) + v then
          A α i r₁ * star (D β i r₂) else 0) +
        (if (β : ℤ) = (α : ℤ) + u + 1 ∧ (r₂ : ℤ) = (r₁ : ℤ) + (v - N) then
          A α i r₁ * star (D β i r₂) else 0) := by
      intro α r₁ β r₂
      simp only [finProdFinEquiv_shift_iff (u := u) α β r₁ r₂ hv₀ hvN]
      split_ifs <;> first | (exfalso; omega) | ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · exact sum_fin_rearrange (fun α r₁ β r₂ ↦ A α i r₁ * star (D β i r₂))
        (fun α β ↦ (β : ℤ) = (α : ℤ) + u) (fun r₁ r₂ ↦ (r₂ : ℤ) = (r₁ : ℤ) + v)
    · exact sum_fin_rearrange (fun α r₁ β r₂ ↦ A α i r₁ * star (D β i r₂))
        (fun α β ↦ (β : ℤ) = (α : ℤ) + u + 1) (fun r₁ r₂ ↦ (r₂ : ℤ) = (r₁ : ℤ) + (v - N))
  simp_rw [hrow, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases hβ : (β : ℤ) = (α : ℤ) + u
    · simp [hβ, aperiodicCrossCorrSum_apply]
    · simp [hβ]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases hβ : (β : ℤ) = (α : ℤ) + u + 1
    · simp [hβ, aperiodicCrossCorrSum_apply]
    · simp [hβ]

private lemma sum_fin_pair_shift_nat {P : ℕ} (f : Fin P → Fin P → ℂ) (d : ℕ) :
    (∑ α : Fin P, ∑ β : Fin P, if (β : ℤ) = (α : ℤ) + (d : ℤ) then f α β else 0) =
      ∑ α : Fin (P - d), f ⟨α.val, by omega⟩ ⟨α.val + d, by omega⟩ := by
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter (p := fun p : Fin P × Fin P ↦
    (p.2 : ℤ) = (p.1 : ℤ) + (d : ℤ))]
  refine (Finset.sum_bij
    (fun (α : Fin (P - d)) _ ↦
      ((⟨α.val, by omega⟩ : Fin P), (⟨α.val + d, by omega⟩ : Fin P)))
    ?_ ?_ ?_ ?_).symm
  · intro α _
    simp [Finset.mem_filter]
  · intro α₁ _ α₂ _ heq
    ext
    exact congrArg (fun p : Fin P × Fin P ↦ p.1.val) heq
  · intro p hp
    rw [Finset.mem_filter] at hp
    have hp1 : p.1.val < P - d := by omega
    refine ⟨⟨p.1.val, hp1⟩, Finset.mem_univ _, ?_⟩
    refine Prod.ext (Fin.ext rfl) (Fin.ext ?_)
    dsimp
    omega
  · intro α _
    rfl

/-- Non-negative block-shift form (`0 ≤ u`) of
`PaperLib.Matrix.aperiodicCrossCorrSum_horizConcatBlocks`. -/
theorem aperiodicCrossCorrSum_horizConcatBlocks_of_nonneg {P M N : ℕ}
    (A D : Fin P → Matrix (Fin M) (Fin N) ℂ) {u v : ℤ} (hu : 0 ≤ u) (hv₀ : 0 ≤ v)
    (hvN : v < N) :
    aperiodicCrossCorrSum (horizConcatBlocks A) (horizConcatBlocks D) (u * N + v) =
      (∑ α : Fin (P - u.toNat),
        aperiodicCrossCorrSum (A ⟨α.val, by omega⟩) (D ⟨α.val + u.toNat, by omega⟩) v) +
      (∑ α : Fin (P - (u.toNat + 1)),
        aperiodicCrossCorrSum (A ⟨α.val, by omega⟩) (D ⟨α.val + (u.toNat + 1), by omega⟩)
          (v - N)) := by
  have hu_eq : (u.toNat : ℤ) = u := Int.toNat_of_nonneg hu
  have h1 : ∀ α β : Fin P,
      ((β : ℤ) = (α : ℤ) + u) = ((β : ℤ) = (α : ℤ) + (u.toNat : ℤ)) := by
    intro α β; rw [hu_eq]
  have h2 : ∀ α β : Fin P,
      ((β : ℤ) = (α : ℤ) + u + 1) = ((β : ℤ) = (α : ℤ) + ((u.toNat + 1 : ℕ) : ℤ)) := by
    intro α β; push_cast; rw [hu_eq, add_assoc]
  rw [aperiodicCrossCorrSum_horizConcatBlocks A D hv₀ hvN]
  simp_rw [h1, h2, sum_fin_pair_shift_nat]

/-- Block-decomposition identity for the aperiodic cross-correlation of two Kronecker-concatenated
matrices `kroneckerConcat C₁ b₁` and `kroneckerConcat C₂ b₂` at shift `u * N + v` (`0 ≤ v < N`). -/
theorem aperiodicCrossCorrSum_kroneckerConcat {P M N : ℕ}
    (C₁ C₂ : Fin P → Matrix (Fin M) (Fin N) ℂ) (b₁ b₂ : Fin P → ℂ) {u v : ℤ} (hv₀ : 0 ≤ v)
    (hvN : v < N) :
    aperiodicCrossCorrSum (kroneckerConcat C₁ b₁) (kroneckerConcat C₂ b₂) (u * N + v) =
      (∑ α : Fin P, ∑ β : Fin P,
        if (β : ℤ) = (α : ℤ) + u then
          b₁ α * star (b₂ β) * aperiodicCrossCorrSum (C₁ α) (C₂ β) v
        else 0) +
      (∑ α : Fin P, ∑ β : Fin P,
        if (β : ℤ) = (α : ℤ) + u + 1 then
          b₁ α * star (b₂ β) * aperiodicCrossCorrSum (C₁ α) (C₂ β) (v - N)
        else 0) := by
  rw [kroneckerConcat_def, kroneckerConcat_def,
    aperiodicCrossCorrSum_horizConcatBlocks _ _ hv₀ hvN]
  simp_rw [kroneckerScalar_eq_smul, aperiodicCrossCorrSum_smul_left,
    aperiodicCrossCorrSum_smul_right, mul_assoc]

/-- Non-negative block-shift form (`0 ≤ u`) of
`PaperLib.Matrix.aperiodicCrossCorrSum_kroneckerConcat`. -/
theorem aperiodicCrossCorrSum_kroneckerConcat_of_nonneg {P M N : ℕ}
    (C₁ C₂ : Fin P → Matrix (Fin M) (Fin N) ℂ) (b₁ b₂ : Fin P → ℂ) {u v : ℤ} (hu : 0 ≤ u)
    (hv₀ : 0 ≤ v) (hvN : v < N) :
    aperiodicCrossCorrSum (kroneckerConcat C₁ b₁) (kroneckerConcat C₂ b₂) (u * N + v) =
      (∑ α : Fin (P - u.toNat),
        b₁ ⟨α.val, by omega⟩ * star (b₂ ⟨α.val + u.toNat, by omega⟩) *
          aperiodicCrossCorrSum (C₁ ⟨α.val, by omega⟩) (C₂ ⟨α.val + u.toNat, by omega⟩) v) +
      (∑ α : Fin (P - (u.toNat + 1)),
        b₁ ⟨α.val, by omega⟩ * star (b₂ ⟨α.val + (u.toNat + 1), by omega⟩) *
          aperiodicCrossCorrSum (C₁ ⟨α.val, by omega⟩)
            (C₂ ⟨α.val + (u.toNat + 1), by omega⟩) (v - N)) := by
  rw [kroneckerConcat_def, kroneckerConcat_def,
    aperiodicCrossCorrSum_horizConcatBlocks_of_nonneg _ _ hu hv₀ hvN]
  simp_rw [kroneckerScalar_eq_smul, aperiodicCrossCorrSum_smul_left,
    aperiodicCrossCorrSum_smul_right, mul_assoc]

end BlockConcat

end PaperLib.Matrix

namespace PaperLib.InformationTheory

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Standard `(2, 2)` Golay complementary code pair
$C_0 = \begin{bmatrix} 1 & 1 \\ 1 & -1 \end{bmatrix}$ and
$C_1 = \begin{bmatrix} 1 & -1 \\ 1 & 1 \end{bmatrix}$. -/
def golayTwoByTwo : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun k ↦ _root_.Matrix.of fun i j ↦
    if k = 0 then (if i = 1 ∧ j = 1 then -1 else 1)
    else (if i = 0 ∧ j = 1 then -1 else 1)

/-- `PaperLib.InformationTheory.golayTwoByTwo` is a `(2, 2)`-CCC. -/
theorem isCCC_golayTwoByTwo : IsCCC golayTwoByTwo := by
  intro k₁ k₂ τ
  by_cases hτ : (2 : ℤ) ≤ |τ|
  · have hzero := Matrix.aperiodicCrossCorrSum_eq_zero_of_le
      (golayTwoByTwo k₁) (golayTwoByTwo k₂) hτ
    have hτne : τ ≠ 0 := by
      rcases le_total 0 τ with h | h
      · rw [abs_of_nonneg h] at hτ; omega
      · rw [abs_of_nonpos h] at hτ; omega
    simp [hzero, hτne]
  · have hsmall : τ = -1 ∨ τ = 0 ∨ τ = 1 := by
      rcases le_total 0 τ with h | h
      · rw [abs_of_nonneg h] at hτ; omega
      · rw [abs_of_nonpos h] at hτ; omega
    fin_cases k₁ <;> fin_cases k₂ <;> rcases hsmall with rfl | rfl | rfl <;>
      simp [Matrix.aperiodicCrossCorrSum_apply, golayTwoByTwo, Fin.sum_univ_two] <;> norm_num

/-- `PaperLib.InformationTheory.golayTwoByTwo` is a non-degenerate optimal symmetrical
`(2, 2, 2, 1)`-ZCCS. -/
theorem isNondegenerateOptimalSymmetricalZCCS_golayTwoByTwo :
    IsNondegenerateOptimalSymmetricalZCCS golayTwoByTwo 1 :=
  isCCC_golayTwoByTwo.isNondegenerateOptimalSymmetricalZCCS (by decide)

/-- `PaperLib.InformationTheory.golayTwoByTwo` is an optimal symmetrical `(2, 2, 2, 1)`-ZCCS. -/
theorem isOptimalSymmetricalZCCS_golayTwoByTwo :
    IsOptimalSymmetricalZCCS golayTwoByTwo 1 :=
  isNondegenerateOptimalSymmetricalZCCS_golayTwoByTwo.isOptimalSymmetricalZCCS

/-- Negative witness: the constant all-ones family of two `2 × 2` matrices is not a
`(2, 2)`-CCC. -/
theorem not_isCCC_constOneTwoByTwo :
    ¬ IsCCC (fun (_ : Fin 2) ↦ _root_.Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℂ)) := by
  intro hC
  have h := hC 0 1 0
  have hsum : Matrix.aperiodicCrossCorrSum
      (_root_.Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℂ))
      (_root_.Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℂ)) 0 = 4 := by
    rw [Matrix.aperiodicCrossCorrSum_zero]
    simp
    norm_num
  rw [hsum] at h
  norm_num at h

/-- Negative witness: the constant all-ones family of two `2 × 2` matrices is not a
symmetrical ZCCS. -/
theorem not_isSymmetricalZCCS_constOneTwoByTwo :
    ¬ IsSymmetricalZCCS (fun (_ : Fin 2) ↦ _root_.Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℂ)) 1 := by
  intro hC
  have h := hC.injective (a₁ := (0 : Fin 2)) (a₂ := (1 : Fin 2)) rfl
  exact absurd h (by decide)

/-- Negative witness: any non-empty family of zero matrices fails
`PaperLib.InformationTheory.IsNondegenerateSymmetricalZCCS`. -/
theorem not_isNondegenerateSymmetricalZCCS_zero {K M N Z : ℕ} (hK : 0 < K) :
    ¬ IsNondegenerateSymmetricalZCCS
      (fun (_ : Fin K) ↦ (0 : Matrix (Fin M) (Fin N) ℂ)) Z := by
  intro hC
  exact hC.aperiodicAutoCorrSum_zero_ne_zero ⟨0, hK⟩
    (by simp [Matrix.aperiodicAutoCorrSum_apply])

end Witnesses

end PaperLib.InformationTheory
