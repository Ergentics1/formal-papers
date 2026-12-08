module

public import PaperLib.Probability.EmpiricalProcess.Chaining

import PaperLib.Probability.GenericChaining.UniformConvexity
import PaperLib.Statistics.HighDimensional.SubgaussianProcess

/-!
# Complex Sparse Covering Numbers, Maurey Empirical Nets, and Row-Profile Chaining

Euclidean sparsity and restricted isometry theory over $\mathbb{C}$, volumetric and Maurey
empirical covering bounds in the row-maximum seminorm, the countable dense-net reduction of the
complex restricted isometry property, and multiscale Dudley metric entropy bounds for empirical
Rademacher complexities of row-squared magnitude profiles, with standard Lean axioms `Fin 2`
witnesses.

## Main declarations

- `Matrix.complexSparseSupport`, `Matrix.IsComplexSparseVec`, `Matrix.complexSparseUnitBall`,
  `Matrix.IsComplexRestrictedIsometry`, `Matrix.rowMaxSeminorm`, `Matrix.rowSqProfile`,
  `Matrix.rowSampleMatrix`.
- `Matrix.exists_internal_cover_of_external_half`,
  `Matrix.exists_volumetric_finset_cover_complexSparseUnitBall`,
  `Matrix.exists_volumetric_internal_cover_rowMaxSeminorm`,
  `Matrix.exists_maurey_internal_cover_rowMaxSeminorm`.
- `Matrix.complexSparseDenseFinset`, `Matrix.complexSparseDenseNet`,
  `Matrix.countable_complexSparseDenseNet`,
  `Matrix.isComplexRestrictedIsometry_iff_forall_complexSparseDenseNet`.
- `Matrix.empiricalL2Dist_rowSqProfile_le`,
  `Matrix.absEmpiricalRademacherComplexity_rowSqProfile_image_le`,
  `Matrix.absEmpiricalRademacherComplexity_rowSqProfile_le`,
  `Matrix.isComplexRestrictedIsometry_one`, `Matrix.not_isComplexRestrictedIsometry_zero`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Matrix

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg a]
private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine le_of_sq_le_sq_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)) ?_
  rw [Real.sq_sqrt (add_nonneg ha hb)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
private lemma exp_half_lt_two : Real.exp (1 / 2) < 2 := by
  have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2)) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
  have h2 : Real.exp (-(1 / 2)) * Real.exp (1 / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (1 / 2)]
private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  simpa using Real.log_lt_log (Real.exp_pos (1 / 2)) exp_half_lt_two
private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have h : Real.exp 1 = Real.exp (1 / 2) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  nlinarith [exp_half_lt_two, Real.exp_pos (1 / 2)]

/-! ### 1. Complex Sparse Vectors, Restricted Isometry, and Row-Maximum Seminorms -/

section SparseCarriers
variable {m_idx n : Type*}
/-- Nonzero coordinate support $\{j \in n : x_j \ne 0\}$ of a complex vector $x : n \to \mathbb{C}$
as a `Finset`. -/
noncomputable def complexSparseSupport [Fintype n] (x : n → ℂ) : Finset n :=
  (Set.toFinite (Function.support x)).toFinset
lemma complexSparseSupport_def [Fintype n] (x : n → ℂ) :
    complexSparseSupport x = (Set.toFinite (Function.support x)).toFinset := rfl
@[simp, grind =] theorem mem_complexSparseSupport_iff [Fintype n] {x : n → ℂ} {j : n} :
    j ∈ complexSparseSupport x ↔ x j ≠ 0 := by simp [complexSparseSupport_def]
@[simp, grind =] theorem complexSparseSupport_zero [Fintype n] :
    complexSparseSupport (0 : n → ℂ) = ∅ := by ext j; simp
@[simp, grind =] theorem complexSparseSupport_neg [Fintype n] (x : n → ℂ) :
    complexSparseSupport (-x) = complexSparseSupport x := by ext j; simp
/-- Support inclusion `complexSparseSupport x ⊆ T` holds iff `x` vanishes outside `T`. -/
theorem complexSparseSupport_subset_iff [Fintype n] {x : n → ℂ} {T : Finset n} :
    complexSparseSupport x ⊆ T ↔ ∀ j ∉ T, x j = 0 :=
  ⟨fun h j hj ↦ not_not.mp fun hne ↦ hj (h (mem_complexSparseSupport_iff.mpr hne)),
    fun h j hj ↦ by by_contra hjT; exact (mem_complexSparseSupport_iff.mp hj) (h j hjT)⟩
/-- A vector $x : n \to \mathbb{C}$ is $S$-sparse if $|\mathrm{supp}(x)| \le S$. -/
def IsComplexSparseVec [Fintype n] (S : ℕ) (x : n → ℂ) : Prop :=
  (complexSparseSupport x).card ≤ S
lemma isComplexSparseVec_def [Fintype n] (S : ℕ) (x : n → ℂ) :
    IsComplexSparseVec S x = ((complexSparseSupport x).card ≤ S) := rfl
@[simp, grind =] theorem isComplexSparseVec_iff [Fintype n] {S : ℕ} {x : n → ℂ} :
    IsComplexSparseVec S x ↔ (complexSparseSupport x).card ≤ S := Iff.rfl
/-- Monotonicity of `IsComplexSparseVec` in the sparsity level $S_1 \le S_2$. -/
theorem IsComplexSparseVec.mono [Fintype n] {S₁ S₂ : ℕ} {x : n → ℂ}
    (h : IsComplexSparseVec S₁ x) (hS : S₁ ≤ S₂) : IsComplexSparseVec S₂ x := h.trans hS
/-- The zero vector is $S$-sparse for every $S \in \mathbb{N}$. -/
theorem isComplexSparseVec_zero [Fintype n] (S : ℕ) : IsComplexSparseVec S (0 : n → ℂ) := by simp
/-- Scalar multiplication preserves $S$-sparsity. -/
theorem IsComplexSparseVec.smul [Fintype n] {𝕜 : Type*} [SMulZeroClass 𝕜 ℂ] {S : ℕ} {x : n → ℂ}
    (h : IsComplexSparseVec S x) (c : 𝕜) : IsComplexSparseVec S (c • x) :=
  (Finset.card_le_card fun _ hj ↦ mem_complexSparseSupport_iff.mpr fun hx0 ↦
    (mem_complexSparseSupport_iff.mp hj) (by simp [Pi.smul_apply, hx0])).trans h
/-- Negation preserves $S$-sparsity. -/
theorem IsComplexSparseVec.neg [Fintype n] {S : ℕ} {x : n → ℂ}
    (h : IsComplexSparseVec S x) : IsComplexSparseVec S (-x) := by simpa using h
/-- Any vector whose support is contained in a `Finset` of size at most $S$ is $S$-sparse. -/
theorem isComplexSparseVec_of_support_subset [Fintype n] {S : ℕ} {x : n → ℂ} {T : Finset n}
    (hsub : complexSparseSupport x ⊆ T) (hT : T.card ≤ S) : IsComplexSparseVec S x :=
  (Finset.card_le_card hsub).trans hT
/-- The complex $S$-sparse Euclidean closed unit ball
$D_{S, n} = \{x \in \mathbb{C}^n : |\mathrm{supp}(x)| \le S \text{ and } \|x\|_2 \le 1\}$. -/
def complexSparseUnitBall (S : ℕ) (n : Type*) [Fintype n] : Set (n → ℂ) :=
  {x : n → ℂ | IsComplexSparseVec S x ∧ ‖WithLp.toLp 2 x‖ ≤ 1}
lemma complexSparseUnitBall_def (S : ℕ) (n : Type*) [Fintype n] :
    complexSparseUnitBall S n = {x : n → ℂ | IsComplexSparseVec S x ∧ ‖WithLp.toLp 2 x‖ ≤ 1} := rfl
@[simp, grind =] theorem mem_complexSparseUnitBall_iff [Fintype n] {S : ℕ} {x : n → ℂ} :
    x ∈ complexSparseUnitBall S n ↔ IsComplexSparseVec S x ∧ ‖WithLp.toLp 2 x‖ ≤ 1 := Iff.rfl
/-- The zero vector belongs to `complexSparseUnitBall S n` for all $S$ and $n$. -/
theorem zero_mem_complexSparseUnitBall [Fintype n] {S : ℕ} :
    (0 : n → ℂ) ∈ complexSparseUnitBall S n := by simp
/-- Truncating the sparsity order $S$ at `Fintype.card n` leaves `complexSparseUnitBall`
unchanged. -/
theorem complexSparseUnitBall_eq_min (S : ℕ) (n : Type*) [Fintype n] :
    complexSparseUnitBall S n = complexSparseUnitBall (min S (Fintype.card n)) n := by
  ext x; simp only [mem_complexSparseUnitBall_iff, isComplexSparseVec_iff, le_min_iff,
    Finset.card_le_univ, and_true]
/-- Complex restricted isometry property of order $S$ with constant $\delta$: $\delta \ge 0$ and
$(1 - \delta)\|x\|_2^2 \le \|M x\|_2^2 \le (1 + \delta)\|x\|_2^2$ for all $S$-sparse $x$. -/
def IsComplexRestrictedIsometry [Fintype m_idx] [Fintype n] (M : Matrix m_idx n ℂ) (S : ℕ)
    (δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ x : n → ℂ, IsComplexSparseVec S x →
    (1 - δ) * ‖WithLp.toLp 2 x‖ ^ 2 ≤ ‖WithLp.toLp 2 (M.mulVec x)‖ ^ 2 ∧
      ‖WithLp.toLp 2 (M.mulVec x)‖ ^ 2 ≤ (1 + δ) * ‖WithLp.toLp 2 x‖ ^ 2
lemma isComplexRestrictedIsometry_def [Fintype m_idx] [Fintype n] (M : Matrix m_idx n ℂ) (S : ℕ)
    (δ : ℝ) :
    IsComplexRestrictedIsometry M S δ = (0 ≤ δ ∧ ∀ x : n → ℂ, IsComplexSparseVec S x →
      (1 - δ) * ‖WithLp.toLp 2 x‖ ^ 2 ≤ ‖WithLp.toLp 2 (M.mulVec x)‖ ^ 2 ∧
        ‖WithLp.toLp 2 (M.mulVec x)‖ ^ 2 ≤ (1 + δ) * ‖WithLp.toLp 2 x‖ ^ 2) := rfl
@[simp, grind =] theorem isComplexRestrictedIsometry_iff [Fintype m_idx] [Fintype n]
    {M : Matrix m_idx n ℂ} {S : ℕ} {δ : ℝ} :
    IsComplexRestrictedIsometry M S δ ↔ 0 ≤ δ ∧ ∀ x : n → ℂ, IsComplexSparseVec S x →
      (1 - δ) * ‖WithLp.toLp 2 x‖ ^ 2 ≤ ‖WithLp.toLp 2 (M.mulVec x)‖ ^ 2 ∧
        ‖WithLp.toLp 2 (M.mulVec x)‖ ^ 2 ≤ (1 + δ) * ‖WithLp.toLp 2 x‖ ^ 2 := Iff.rfl
/-- Nonnegativity of the constant $\delta$ in `IsComplexRestrictedIsometry`. -/
theorem IsComplexRestrictedIsometry.delta_nonneg [Fintype m_idx] [Fintype n]
    {M : Matrix m_idx n ℂ} {S : ℕ} {δ : ℝ} (h : IsComplexRestrictedIsometry M S δ) : 0 ≤ δ := h.1
/-- Decreasing the sparsity order $S_1 \le S_2$ preserves `IsComplexRestrictedIsometry`. -/
theorem IsComplexRestrictedIsometry.mono_sparsity [Fintype m_idx] [Fintype n]
    {M : Matrix m_idx n ℂ} {S₁ S₂ : ℕ} {δ : ℝ} (h : IsComplexRestrictedIsometry M S₂ δ)
    (hS : S₁ ≤ S₂) : IsComplexRestrictedIsometry M S₁ δ :=
  ⟨h.1, fun x hx ↦ h.2 x (hx.mono hS)⟩
/-- Increasing the constant $\delta_1 \le \delta_2$ preserves `IsComplexRestrictedIsometry`. -/
theorem IsComplexRestrictedIsometry.mono_delta [Fintype m_idx] [Fintype n]
    {M : Matrix m_idx n ℂ} {S : ℕ} {δ₁ δ₂ : ℝ} (h : IsComplexRestrictedIsometry M S δ₁)
    (hδ : δ₁ ≤ δ₂) : IsComplexRestrictedIsometry M S δ₂ :=
  ⟨h.1.trans hδ, fun x hx ↦ ⟨(mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans
    (h.2 x hx).1, (h.2 x hx).2.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩⟩
/-- Row-maximum seminorm $\|z\|_B = \|B z\|_\infty = \sup_k \|(B z)_k\|$ ($0$ when
$m_{\mathrm{idx}}$ is empty). -/
noncomputable def rowMaxSeminorm [Fintype m_idx] [Fintype n] (B : Matrix m_idx n ℂ)
    (z : n → ℂ) : ℝ := ‖B.mulVec z‖
lemma rowMaxSeminorm_def [Fintype m_idx] [Fintype n] (B : Matrix m_idx n ℂ) (z : n → ℂ) :
    rowMaxSeminorm B z = ‖B.mulVec z‖ := rfl
/-- Nonnegativity of `rowMaxSeminorm`. -/
theorem rowMaxSeminorm_nonneg [Fintype m_idx] [Fintype n] (B : Matrix m_idx n ℂ) (z : n → ℂ) :
    0 ≤ rowMaxSeminorm B z := norm_nonneg _
@[simp, grind =] theorem rowMaxSeminorm_zero [Fintype m_idx] [Fintype n] (B : Matrix m_idx n ℂ) :
    rowMaxSeminorm B 0 = 0 := by simp [rowMaxSeminorm_def]
@[simp, grind =] theorem rowMaxSeminorm_neg [Fintype m_idx] [Fintype n] (B : Matrix m_idx n ℂ)
    (z : n → ℂ) : rowMaxSeminorm B (-z) = rowMaxSeminorm B z := by
  rw [rowMaxSeminorm_def, rowMaxSeminorm_def, mulVec_neg, norm_neg]
/-- Subadditivity of `rowMaxSeminorm`. -/
theorem rowMaxSeminorm_add_le [Fintype m_idx] [Fintype n] (B : Matrix m_idx n ℂ) (x y : n → ℂ) :
    rowMaxSeminorm B (x + y) ≤ rowMaxSeminorm B x + rowMaxSeminorm B y := by
  rw [rowMaxSeminorm_def, mulVec_add]; exact norm_add_le _ _
/-- Difference subadditivity of `rowMaxSeminorm`. -/
theorem rowMaxSeminorm_sub_le [Fintype m_idx] [Fintype n] (B : Matrix m_idx n ℂ) (x y : n → ℂ) :
    rowMaxSeminorm B (x - y) ≤ rowMaxSeminorm B x + rowMaxSeminorm B y := by
  rw [sub_eq_add_neg]; exact (rowMaxSeminorm_add_le B x (-y)).trans_eq (by rw [rowMaxSeminorm_neg])
/-- Symmetry of `rowMaxSeminorm` on differences. -/
theorem rowMaxSeminorm_sub_comm [Fintype m_idx] [Fintype n] (B : Matrix m_idx n ℂ) (x y : n → ℂ) :
    rowMaxSeminorm B (x - y) = rowMaxSeminorm B (y - x) := by
  rw [← neg_sub y x, rowMaxSeminorm_neg]
private lemma norm_toLp_two_sq [Fintype n] (z : n → ℂ) :
    ‖WithLp.toLp 2 z‖ ^ 2 = ∑ j : n, ‖z j‖ ^ 2 := by
  simpa using PiLp.norm_sq_eq_of_L2 (fun _ : n ↦ ℂ) (WithLp.toLp 2 z)
private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    have h0 : 0 ≤ ∑ i ∈ s, ((s.card : ℝ) * f i - ∑ j ∈ s, f j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ i ∈ s, ((s.card : ℝ) * f i - ∑ j ∈ s, f j) ^ 2 =
        (s.card : ℝ) * ((s.card : ℝ) * ∑ i ∈ s, f i ^ 2 - (∑ j ∈ s, f j) ^ 2) := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_pow,
        ← Finset.mul_sum, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
        nsmul_eq_mul]
      ring
    nlinarith
private lemma sum_norm_le_sqrt_mul_norm_toLp [Fintype n] {S : ℕ} {z : n → ℂ}
    (hz : IsComplexSparseVec S z) :
    ∑ j : n, ‖z j‖ ≤ Real.sqrt S * ‖WithLp.toLp 2 z‖ := by
  have hsupp : ∑ j : n, ‖z j‖ = ∑ j ∈ complexSparseSupport z, ‖z j‖ :=
    (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
      rw [mem_complexSparseSupport_iff, not_not] at hj; simp [hj]).symm
  refine le_of_sq_le_sq_nonneg (by positivity) ?_
  rw [hsupp, mul_pow, Real.sq_sqrt (Nat.cast_nonneg S), norm_toLp_two_sq]
  exact (sq_sum_le_card_mul_sum_sq _ _).trans (mul_le_mul (Nat.cast_le.mpr hz)
    (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg S))
/-- Pointwise $\ell_\infty$ bound $\|z\|_B \le K \sqrt{S}\,\|z\|_2$ for an $S$-sparse complex
vector $z$ when all entries of $B$ have modulus at most $K \ge 0$. -/
theorem rowMaxSeminorm_le_of_isComplexSparseVec [Fintype m_idx] [Fintype n]
    {B : Matrix m_idx n ℂ} {K : ℝ} (hK : 0 ≤ K) (hB : ∀ k j, ‖B k j‖ ≤ K) {S : ℕ} {z : n → ℂ}
    (hz : IsComplexSparseVec S z) :
    rowMaxSeminorm B z ≤ K * Real.sqrt S * ‖WithLp.toLp 2 z‖ := by
  rw [rowMaxSeminorm_def]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ ?_
  calc ‖(B.mulVec z) k‖
    _ ≤ ∑ j : n, ‖B k j * z j‖ := norm_sum_le _ _
    _ ≤ ∑ j : n, K * ‖z j‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hB k j) (norm_nonneg _)
    _ = K * ∑ j : n, ‖z j‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ K * Real.sqrt S * ‖WithLp.toLp 2 z‖ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (sum_norm_le_sqrt_mul_norm_toLp hz) hK
/-- Envelope bound $\|x\|_B \le K \sqrt{\min(S, |n|)}$ for $x \in D_{S, n}$ under entrywise modulus
bound $K \ge 0$. -/
theorem rowMaxSeminorm_le_of_mem_complexSparseUnitBall [Fintype m_idx] [Fintype n]
    {B : Matrix m_idx n ℂ} {K : ℝ} (hK : 0 ≤ K) (hB : ∀ k j, ‖B k j‖ ≤ K) {S : ℕ} {x : n → ℂ}
    (hx : x ∈ complexSparseUnitBall S n) :
    rowMaxSeminorm B x ≤ K * Real.sqrt (min S (Fintype.card n)) := by
  rw [complexSparseUnitBall_eq_min] at hx; rw [← Nat.cast_min]
  exact (rowMaxSeminorm_le_of_isComplexSparseVec hK hB hx.1).trans
    (mul_le_of_le_one_right (mul_nonneg hK (Real.sqrt_nonneg _)) hx.2)
/-- Row-squared magnitude profile $g_x(i) = \|(\Phi_0 x)_i\|^2$ associated to $\Phi_0$ and $x$. -/
noncomputable def rowSqProfile [Fintype n] (Φ₀ : Matrix n n ℂ) (x : n → ℂ) : n → ℝ :=
  fun i ↦ ‖(Φ₀.mulVec x) i‖ ^ 2
lemma rowSqProfile_def [Fintype n] (Φ₀ : Matrix n n ℂ) (x : n → ℂ) :
    rowSqProfile Φ₀ x = fun i ↦ ‖(Φ₀.mulVec x) i‖ ^ 2 := rfl
@[simp, grind =] theorem rowSqProfile_apply [Fintype n] (Φ₀ : Matrix n n ℂ) (x : n → ℂ) (i : n) :
    rowSqProfile Φ₀ x i = ‖(Φ₀.mulVec x) i‖ ^ 2 := rfl
@[simp, grind =] theorem rowSqProfile_zero [Fintype n] (Φ₀ : Matrix n n ℂ) :
    rowSqProfile Φ₀ 0 = 0 := by ext i; simp
/-- Nonnegativity of `rowSqProfile`. -/
theorem rowSqProfile_nonneg [Fintype n] (Φ₀ : Matrix n n ℂ) (x : n → ℂ) (i : n) :
    0 ≤ rowSqProfile Φ₀ x i := sq_nonneg _
/-- Truncated pointwise envelope $|g_x(i)| \le K^2 \min(S, |n|)$ for $x \in D_{S, n}$. -/
theorem abs_rowSqProfile_le_min_of_mem_complexSparseUnitBall [Fintype n]
    {Φ₀ : Matrix n n ℂ} {K : ℝ} (hK : 0 ≤ K) (hΦ₀ : ∀ i j, ‖Φ₀ i j‖ ≤ K) {S : ℕ} {x : n → ℂ}
    (hx : x ∈ complexSparseUnitBall S n) (i : n) :
    |rowSqProfile Φ₀ x i| ≤ K ^ 2 * (min S (Fintype.card n) : ℝ) := by
  rw [abs_of_nonneg (rowSqProfile_nonneg Φ₀ x i), rowSqProfile_apply, ← Nat.cast_min]
  have hi : ‖(Φ₀.mulVec x) i‖ ≤ K * Real.sqrt ((min S (Fintype.card n) : ℕ) : ℝ) := by
    simpa only [Nat.cast_min] using (norm_le_pi_norm (Φ₀.mulVec x) i).trans
      (rowMaxSeminorm_le_of_mem_complexSparseUnitBall hK hΦ₀ hx)
  exact (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans_eq
    (by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)])
/-- Pointwise envelope $|g_x(i)| \le K^2 S$ for $x \in D_{S, n}$ under entrywise modulus bound
$K \ge 0$. -/
theorem abs_rowSqProfile_le_of_mem_complexSparseUnitBall [Fintype n]
    {Φ₀ : Matrix n n ℂ} {K : ℝ} (hK : 0 ≤ K) (hΦ₀ : ∀ i j, ‖Φ₀ i j‖ ≤ K) {S : ℕ} {x : n → ℂ}
    (hx : x ∈ complexSparseUnitBall S n) (i : n) :
    |rowSqProfile Φ₀ x i| ≤ K ^ 2 * (S : ℝ) :=
  (abs_rowSqProfile_le_min_of_mem_complexSparseUnitBall hK hΦ₀ hx i).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg K))
/-- Row-subsampled complex matrix $B_{k, j} = (\Phi_0)_{t(k), j}$ along a sample map
$t : m_{\mathrm{idx}} \to n$. -/
def rowSampleMatrix (Φ₀ : Matrix n n ℂ) (t : m_idx → n) : Matrix m_idx n ℂ := fun k j ↦ Φ₀ (t k) j
lemma rowSampleMatrix_def (Φ₀ : Matrix n n ℂ) (t : m_idx → n) :
    rowSampleMatrix Φ₀ t = fun k j ↦ Φ₀ (t k) j := rfl
@[simp, grind =] theorem rowSampleMatrix_apply (Φ₀ : Matrix n n ℂ) (t : m_idx → n) (k : m_idx)
    (j : n) : rowSampleMatrix Φ₀ t k j = Φ₀ (t k) j := rfl
/-- Entrywise modulus bound inherited by `rowSampleMatrix Φ₀ t` from $\Phi_0$. -/
theorem norm_rowSubmatrix_le {Φ₀ : Matrix n n ℂ} {K : ℝ} (hΦ₀ : ∀ i j, ‖Φ₀ i j‖ ≤ K)
    (t : m_idx → n) (k : m_idx) (j : n) : ‖rowSampleMatrix Φ₀ t k j‖ ≤ K := hΦ₀ (t k) j

end SparseCarriers

/-! ### 2. Volumetric Covering, Maurey Empirical Covering, and Countable Dense Nets -/

section CoveringAndDenseNets
variable {m_idx n : Type*}
/-- External-to-internal subset transfer for `rowMaxSeminorm`: any finite external $(u / 2)$-cover
$C_{\mathrm{ext}}$ of $A$ ($u \ge 0$) yields an internal $u$-cover $F \subseteq A$ with
$|F| \le |C_{\mathrm{ext}}|$. -/
theorem exists_internal_cover_of_external_half [Fintype m_idx] [Fintype n] (B : Matrix m_idx n ℂ)
    {A : Set (n → ℂ)} {C_ext : Finset (n → ℂ)} {u : ℝ} (hu : 0 ≤ u)
    (hc : ∀ x ∈ A, ∃ z ∈ C_ext, rowMaxSeminorm B (x - z) ≤ u / 2) :
    ∃ F : Finset (n → ℂ), (F : Set (n → ℂ)) ⊆ A ∧ F.card ≤ C_ext.card ∧
      ∀ x ∈ A, ∃ y ∈ F, rowMaxSeminorm B (x - y) ≤ u := by
  classical
  set r : ℝ := (Real.toNNReal (u / 2) : ℝ)
  have hr_eq : r = u / 2 := Real.coe_toNNReal (u / 2) (div_nonneg hu zero_le_two)
  let C' : Finset (n → ℂ) := C_ext.filter fun z ↦ ∃ y ∈ A, rowMaxSeminorm B (y - z) ≤ r
  let pick : (z : n → ℂ) → z ∈ C' → (n → ℂ) := fun z hz ↦
    Classical.choose (Finset.mem_filter.mp hz).2
  have hpick : ∀ z (hz : z ∈ C'), pick z hz ∈ A ∧ rowMaxSeminorm B (pick z hz - z) ≤ r :=
    fun z hz ↦ Classical.choose_spec (Finset.mem_filter.mp hz).2
  refine ⟨C'.attach.image fun z ↦ pick z.1 z.2, fun y hy ↦ ?_,
    Finset.card_image_le.trans (Finset.card_attach.trans_le (Finset.card_filter_le _ _)),
    fun x hx ↦ ?_⟩
  · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy); exact (hpick z.1 z.2).1
  · obtain ⟨z, hz_mem, hxz⟩ := hc x hx
    have hxz_r : rowMaxSeminorm B (x - z) ≤ r := hr_eq.symm ▸ hxz
    have hzC' : z ∈ C' := Finset.mem_filter.mpr ⟨hz_mem, ⟨x, hx, hxz_r⟩⟩
    refine ⟨pick z hzC', Finset.mem_image.mpr ⟨⟨z, hzC'⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩
    have htri := (by simpa only [sub_sub_sub_cancel_right] using
      rowMaxSeminorm_sub_le B (x - z) (pick z hzC' - z) :
      rowMaxSeminorm B (x - pick z hzC') ≤
        rowMaxSeminorm B (x - z) + rowMaxSeminorm B (pick z hzC' - z))
    linarith [htri, hxz_r, (hpick z hzC').2, hr_eq]
private noncomputable def toRealSubspace (T : Finset n) (x : n → ℂ) :
    EuclideanSpace ℝ (↥T × Bool) :=
  WithLp.toLp 2 (fun p : ↥T × Bool ↦ if p.2 then (x p.1.1).im else (x p.1.1).re)
private noncomputable def ofRealSubspace [DecidableEq n] (T : Finset n)
    (u : EuclideanSpace ℝ (↥T × Bool)) : n → ℂ :=
  fun j ↦ if hj : j ∈ T then ⟨u.ofLp (⟨j, hj⟩, false), u.ofLp (⟨j, hj⟩, true)⟩ else 0
private lemma ofRealSubspace_sub [DecidableEq n] (T : Finset n)
    (u v : EuclideanSpace ℝ (↥T × Bool)) :
    ofRealSubspace T u - ofRealSubspace T v = ofRealSubspace T (u - v) := by
  ext j; by_cases hj : j ∈ T <;> apply Complex.ext <;> simp [ofRealSubspace, hj]
private lemma ofRealSubspace_toRealSubspace [Fintype n] [DecidableEq n] {T : Finset n}
    {x : n → ℂ} (hx : complexSparseSupport x ⊆ T) :
    ofRealSubspace T (toRealSubspace T x) = x := by
  ext j; by_cases hj : j ∈ T
  · simp [ofRealSubspace, toRealSubspace, hj]
  · simp [ofRealSubspace, hj, complexSparseSupport_subset_iff.mp hx j hj]
private lemma norm_ofRealSubspace [Fintype n] [DecidableEq n] (T : Finset n)
    (u : EuclideanSpace ℝ (↥T × Bool)) :
    ‖WithLp.toLp 2 (ofRealSubspace T u)‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toLp_two_sq, EuclideanSpace.norm_sq_eq]
  have hsum_T : ∑ j : n, ‖ofRealSubspace T u j‖ ^ 2 = ∑ j ∈ T, ‖ofRealSubspace T u j‖ ^ 2 :=
    (Finset.sum_subset (Finset.subset_univ T) fun j _ hj ↦ by simp [ofRealSubspace, hj]).symm
  rw [hsum_T, ← Finset.sum_coe_sort T, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun jt _ ↦ ?_
  have hjt : ofRealSubspace T u jt.1 = ⟨u.ofLp (jt, false), u.ofLp (jt, true)⟩ := by
    simp [ofRealSubspace, jt.2]
  rw [Fintype.sum_bool, hjt, Complex.sq_norm, Complex.normSq_mk,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
private lemma nat_choose_le_pow (N k : ℕ) : Nat.choose N k ≤ N ^ k :=
  (Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)).trans
    ((Nat.descFactorial_eq_factorial_mul_choose N k).symm.le.trans (Nat.descFactorial_le_pow N k))
/-- Volumetric Euclidean cover of `complexSparseUnitBall S n`: for $1 \le |n|$,
$1 \le S' = \min(S, |n|)$, and $\eta \in (0, 1]$, constructs a finite subset $G \subseteq D_{S, n}$
containing $0$ of size at most $1 + |n|^{S'} (3 / \eta)^{2 S'}$ such that every $x \in D_{S, n}$
has a $G$-approximant $y$ with $|\mathrm{supp}(x - y)| \le S'$ and $\|x - y\|_2 \le \eta$. -/
theorem exists_volumetric_finset_cover_complexSparseUnitBall [Fintype n]
    (hn : 1 ≤ Fintype.card n) {S : ℕ} (hS' : 1 ≤ min S (Fintype.card n)) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ G : Finset (n → ℂ), 0 ∈ G ∧ (G : Set (n → ℂ)) ⊆ complexSparseUnitBall S n ∧
      (G.card : ℝ) ≤ 1 + (Fintype.card n : ℝ) ^ min S (Fintype.card n) *
        (3 / η) ^ (2 * min S (Fintype.card n)) ∧
      ∀ x ∈ complexSparseUnitBall S n, ∃ y ∈ G,
        IsComplexSparseVec (min S (Fintype.card n)) (x - y) ∧ ‖WithLp.toLp 2 (x - y)‖ ≤ η := by
  classical
  set S' : ℕ := min S (Fintype.card n)
  let P : Finset (Finset n) := Finset.powersetCard S' (Finset.univ : Finset n)
  choose FT hFT_sub hFT_cov hFT_card using fun T : Finset n ↦
    ProbabilityTheory.exists_finset_cover_euclideanClosedBall (ι := ↥T × Bool) hη0 hη1
  let G : Finset (n → ℂ) := insert 0 (P.biUnion fun T ↦ (FT T).image (ofRealSubspace T))
  refine ⟨G, Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hy'
    · exact zero_mem_complexSparseUnitBall
    · obtain ⟨T, hTP, hyT⟩ := Finset.mem_biUnion.mp hy'
      obtain ⟨u, huFT, rfl⟩ := Finset.mem_image.mp hyT
      exact ⟨isComplexSparseVec_of_support_subset
        (complexSparseSupport_subset_iff.mpr fun j hj ↦ by simp [ofRealSubspace, hj])
        ((Finset.mem_powersetCard.mp hTP).2.le.trans (min_le_left S (Fintype.card n))),
        (norm_ofRealSubspace T u).trans_le
          (by simpa [Metric.mem_closedBall, dist_zero_right] using hFT_sub T huFT)⟩
  · have hcard_nat : G.card ≤ 1 + ∑ T ∈ P, (FT T).card :=
      (Finset.card_insert_le _ _).trans ((add_comm _ 1).le.trans
        (Nat.add_le_add_left (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun T _ ↦ Finset.card_image_le)) 1))
    have hFT_le : ∀ T ∈ P, ((FT T).card : ℝ) ≤ (3 / η) ^ (2 * S') := fun T hTP ↦
      (hFT_card T).trans_eq (by
        rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool,
          (Finset.mem_powersetCard.mp hTP).2, mul_comm])
    have hP_card : (P.card : ℝ) ≤ (Fintype.card n : ℝ) ^ S' := by
      rw [Finset.card_powersetCard, Finset.card_univ]
      exact_mod_cast nat_choose_le_pow (Fintype.card n) S'
    have hN_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr hn
    calc (G.card : ℝ)
      _ ≤ 1 + ∑ T ∈ P, ((FT T).card : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ 1 + (P.card : ℝ) * (3 / η) ^ (2 * S') := by
          simpa [Finset.sum_const, nsmul_eq_mul] using
            add_le_add_right (Finset.sum_le_sum hFT_le) (1 : ℝ)
      _ ≤ 1 + (Fintype.card n : ℝ) ^ S' * (3 / η) ^ (2 * S') := add_le_add_right
          (mul_le_mul hP_card le_rfl (pow_nonneg (by positivity) _) (pow_pos hN_pos S').le) 1
  · intro x hx
    rw [complexSparseUnitBall_eq_min] at hx
    have hS'_pos : 0 < S' := hS'
    obtain ⟨T, hsuppT, hTcard⟩ :=
      Finset.exists_superset_card_eq hx.1 (min_le_right S (Fintype.card n))
    have hx_eq : ofRealSubspace T (toRealSubspace T x) = x := ofRealSubspace_toRealSubspace hsuppT
    obtain ⟨v, hvFT, hv_dist⟩ := hFT_cov T (toRealSubspace T x)
      (by rw [Metric.mem_closedBall, dist_zero_right, ← norm_ofRealSubspace T, hx_eq]; exact hx.2)
    refine ⟨ofRealSubspace T v, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩,
        Finset.mem_image_of_mem _ hvFT⟩),
      isComplexSparseVec_of_support_subset (T := T)
        (complexSparseSupport_subset_iff.mpr fun j hj ↦ ?_) hTcard.le, ?_⟩
    · simp [Pi.sub_apply, complexSparseSupport_subset_iff.mp hsuppT j hj, ofRealSubspace, hj]
    · rw [← hx_eq, ofRealSubspace_sub, norm_ofRealSubspace]; exact hv_dist
/-- Volumetric internal cover of $A \subseteq D_{S, n}$ under `rowMaxSeminorm B` at radius
$u \in (0, 2 K \sqrt{S'}]$ ($K > 0$, $S' = \min(S, |n|) \ge 1$): constructs $F \subseteq A$ with
$|F| \le 2 (36 K^2 S' |n| / u^2)^{S'}$. -/
theorem exists_volumetric_internal_cover_rowMaxSeminorm [Fintype m_idx] [Fintype n]
    (hn : 1 ≤ Fintype.card n) {S : ℕ} (hS' : 1 ≤ min S (Fintype.card n)) {B : Matrix m_idx n ℂ}
    {K : ℝ} (hK : 0 < K) (hB : ∀ k j, ‖B k j‖ ≤ K) {A : Set (n → ℂ)}
    (hA : A ⊆ complexSparseUnitBall S n) {u : ℝ} (hu0 : 0 < u)
    (hu : u ≤ 2 * K * Real.sqrt (min S (Fintype.card n))) :
    ∃ F : Finset (n → ℂ), (F : Set (n → ℂ)) ⊆ A ∧
      (F.card : ℝ) ≤ 2 *
        (36 * K ^ 2 * (min S (Fintype.card n) : ℝ) * Fintype.card n / u ^ 2) ^
          min S (Fintype.card n) ∧
      ∀ x ∈ A, ∃ y ∈ F, rowMaxSeminorm B (x - y) ≤ u := by
  rw [← Nat.cast_min] at hu; rw [← Nat.cast_min]
  set S' : ℕ := min S (Fintype.card n)
  have hS'_pos : (0 : ℝ) < S' := Nat.cast_pos.mpr hS'
  have hsqrt_pos : 0 < Real.sqrt S' := Real.sqrt_pos.mpr hS'_pos
  set η : ℝ := u / (2 * K * Real.sqrt S')
  obtain ⟨G, _, _, hG_card, hG_cov⟩ := exists_volumetric_finset_cover_complexSparseUnitBall
    hn hS' (div_pos hu0 (by positivity)) (div_le_one_of_le₀ hu (by positivity))
  have hext : ∀ x ∈ A, ∃ z ∈ G, rowMaxSeminorm B (x - z) ≤ u / 2 := fun x hx ↦ by
    obtain ⟨z, hzG, hz_sp, hz_l2⟩ := hG_cov x (hA hx)
    refine ⟨z, hzG, (rowMaxSeminorm_le_of_isComplexSparseVec hK.le hB hz_sp).trans ?_⟩
    refine (mul_le_mul_of_nonneg_left hz_l2 (by positivity)).trans_eq ?_
    change K * Real.sqrt S' * (u / (2 * K * Real.sqrt S')) = u / 2
    field_simp [hK.ne', hsqrt_pos.ne']
  obtain ⟨F, hFA, hFG, hF_cov⟩ := exists_internal_cover_of_external_half B hu0.le hext
  refine ⟨F, hFA, ?_, hF_cov⟩
  set X : ℝ := 36 * K ^ 2 * (S' : ℝ) * (Fintype.card n : ℝ) / u ^ 2
  have hX_eq : (Fintype.card n : ℝ) ^ S' * (3 / η) ^ (2 * S') = X ^ S' := by
    rw [pow_mul, ← mul_pow]; congr 1
    dsimp only [η, X]; field_simp [hu0.ne', hK.ne', hsqrt_pos.ne']
    rw [Real.sq_sqrt hS'_pos.le]; ring
  have h1_le_X : 1 ≤ X := by
    have hu_sq : u ^ 2 ≤ 4 * K ^ 2 * (S' : ℝ) := (pow_le_pow_left₀ hu0.le hu 2).trans_eq
      (by rw [mul_pow, mul_pow, Real.sq_sqrt hS'_pos.le]; ring)
    have hN1 : (1 : ℝ) ≤ Fintype.card n := Nat.one_le_cast.mpr hn
    rw [le_div_iff₀ (sq_pos_of_pos hu0), one_mul]
    nlinarith [mul_pos (sq_pos_of_pos hK) hS'_pos]
  calc (F.card : ℝ)
    _ ≤ 1 + X ^ S' := (Nat.cast_le.mpr hFG).trans (hG_card.trans_eq (by rw [hX_eq]))
    _ ≤ X ^ S' + X ^ S' := add_le_add_left (one_le_pow₀ h1_le_X) (X ^ S')
    _ = 2 * X ^ S' := (two_mul _).symm
private def complexCoord (β : Bool) (z : ℂ) : ℝ := if β then z.im else z.re
private lemma abs_complexCoord_le_norm (β : Bool) (z : ℂ) : |complexCoord β z| ≤ ‖z‖ := by
  cases β; exacts [Complex.abs_re_le_norm z, Complex.abs_im_le_norm z]
private lemma norm_complex_le_sqrt_two_mul_max (z : ℂ) :
    ‖z‖ ≤ Real.sqrt 2 * max |complexCoord false z| |complexCoord true z| := by
  set m : ℝ := max |complexCoord false z| |complexCoord true z|
  have hm_nn : 0 ≤ m := le_trans (abs_nonneg _) (le_max_left _ _)
  refine le_of_sq_le_sq_nonneg (by positivity) ?_
  rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt zero_le_two]
  have hre : z.re ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have him : z.im ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  linarith [sq z.re, sq z.im]
private lemma sum_abs_re_add_im_le [Fintype n] {S : ℕ} {x : n → ℂ}
    (hx : x ∈ complexSparseUnitBall S n) :
    ∑ j : n, (|(x j).re| + |(x j).im|) ≤ Real.sqrt (2 * ((min S (Fintype.card n) : ℕ) : ℝ)) := by
  rw [complexSparseUnitBall_eq_min] at hx
  have hpt : ∀ z : ℂ, |z.re| + |z.im| ≤ Real.sqrt 2 * ‖z‖ := fun z ↦ by
    refine le_of_sq_le_sq_nonneg (by positivity) ?_
    rw [mul_pow, Complex.sq_norm, Complex.normSq_apply, Real.sq_sqrt zero_le_two]
    nlinarith [sq_abs z.re, sq_abs z.im, sq_nonneg (|z.re| - |z.im|)]
  calc ∑ j : n, (|(x j).re| + |(x j).im|)
    _ ≤ Real.sqrt 2 * ∑ j : n, ‖x j‖ :=
        (Finset.sum_le_sum fun j _ ↦ hpt (x j)).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ Real.sqrt 2 * (Real.sqrt ((min S (Fintype.card n) : ℕ) : ℝ) * 1) :=
        mul_le_mul_of_nonneg_left ((sum_norm_le_sqrt_mul_norm_toLp hx.1).trans
          (mul_le_mul_of_nonneg_left hx.2 (Real.sqrt_nonneg _))) (Real.sqrt_nonneg 2)
    _ = Real.sqrt (2 * ((min S (Fintype.card n) : ℕ) : ℝ)) := by
        rw [mul_one, ← Real.sqrt_mul zero_le_two]
private noncomputable def maureyAtom [DecidableEq n] (M : ℝ) (q : Fin 4 × n) : n → ℂ :=
  match q.1 with
  | ⟨0, _⟩ => Pi.single q.2 (M : ℂ)
  | ⟨1, _⟩ => Pi.single q.2 (-(M : ℂ))
  | ⟨2, _⟩ => Pi.single q.2 ((M : ℂ) * Complex.I)
  | ⟨3, _⟩ => Pi.single q.2 (-((M : ℂ) * Complex.I))
private lemma norm_mulVec_maureyAtom_le [Fintype n] [DecidableEq n] {B : Matrix m_idx n ℂ}
    {K M : ℝ} (hM : 0 ≤ M) (hB : ∀ k j, ‖B k j‖ ≤ K) (q : Fin 4 × n) (i : m_idx) :
    ‖(B.mulVec (maureyAtom M q)) i‖ ≤ K * M := by
  have hsingle : ∀ (j : n) (c : ℂ), (B.mulVec (Pi.single j c)) i = B i j * c :=
    fun _ _ ↦ by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hnorm_M : ‖(M : ℂ)‖ = M := by rw [Complex.norm_real, Real.norm_of_nonneg hM]
  rcases q with ⟨⟨r, hr⟩, j⟩
  interval_cases r <;>
    simp only [maureyAtom, hsingle, norm_mul, norm_neg, Complex.norm_I, mul_one, hnorm_M] <;>
    exact mul_le_mul_of_nonneg_right (hB i j) hM
private lemma exists_maurey_weights [Fintype n] [DecidableEq n] (j₀ : n) {M : ℝ} (hM : 0 < M)
    {x : n → ℂ} (hL : ∑ j : n, (|(x j).re| + |(x j).im|) ≤ M) :
    ∃ w : Fin 4 × n → ℝ, (∀ q, 0 ≤ w q) ∧ (∑ q, w q = 1) ∧
      ∑ q : Fin 4 × n, (w q : ℂ) • maureyAtom M q = x := by
  set L : ℝ := ∑ j : n, (|(x j).re| + |(x j).im|)
  set s : ℝ := (M - L) / (2 * M)
  have hs_nn : 0 ≤ s := div_nonneg (sub_nonneg.mpr hL) (by positivity)
  let w : Fin 4 × n → ℝ := fun q ↦ match q.1 with
    | ⟨0, _⟩ => max (x q.2).re 0 / M + if q.2 = j₀ then s else 0
    | ⟨1, _⟩ => max (-(x q.2).re) 0 / M + if q.2 = j₀ then s else 0
    | ⟨2, _⟩ => max (x q.2).im 0 / M
    | ⟨3, _⟩ => max (-(x q.2).im) 0 / M
  have hmax_add : ∀ a : ℝ, max a 0 + max (-a) 0 = |a| := fun a ↦ by
    rcases le_total 0 a with ha | ha
    · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha), abs_of_nonneg ha, add_zero]
    · rw [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha), abs_of_nonpos ha, zero_add]
  have hmax_sub : ∀ a δ : ℝ,
      (((max a 0 / M + δ : ℝ) : ℂ) * (M : ℂ) + ((max (-a) 0 / M + δ : ℝ) : ℂ) * -(M : ℂ)) =
        (a : ℂ) := fun a δ ↦ by
    have hsub : max a 0 - max (-a) 0 = a := by
      rcases le_total 0 a with ha | ha
      · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha), sub_zero]
      · rw [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha), zero_sub, neg_neg]
    have hMc : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM.ne'
    calc (((max a 0 / M + δ : ℝ) : ℂ) * (M : ℂ) + ((max (-a) 0 / M + δ : ℝ) : ℂ) * -(M : ℂ))
      _ = (((max a 0 - max (-a) 0 : ℝ) : ℂ) / (M : ℂ)) * (M : ℂ) := by push_cast; ring
      _ = (a : ℂ) := by rw [hsub, div_mul_cancel₀ _ hMc]
  refine ⟨w, ?_, ?_, ?_⟩
  · rintro ⟨⟨r, hr⟩, j⟩
    interval_cases r <;> dsimp only [w] <;>
      first | exact div_nonneg (le_max_right _ _) hM.le
            | exact add_nonneg (div_nonneg (le_max_right _ _) hM.le) (by split_ifs <;> positivity)
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hrow : ∀ j : n, ∑ a : Fin 4, w (a, j) =
        (|(x j).re| + |(x j).im|) / M + if j = j₀ then 2 * s else 0 := fun j ↦ by
      rw [Fin.sum_univ_four]; dsimp only [w]
      have hre : max (x j).re 0 / M + max (-(x j).re) 0 / M = |(x j).re| / M := by
        rw [← add_div, hmax_add]
      have him : max (x j).im 0 / M + max (-(x j).im) 0 / M = |(x j).im| / M := by
        rw [← add_div, hmax_add]
      split_ifs <;> linarith [add_div |(x j).re| |(x j).im| M]
    rw [Finset.sum_congr rfl fun j _ ↦ hrow j, Finset.sum_add_distrib, ← Finset.sum_div]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    dsimp only [s, L]; field_simp [hM.ne']; ring
  · ext i; rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_comm]
    have hcoord : ∀ j : n, (∑ a : Fin 4, ((w (a, j) : ℂ) • maureyAtom M (a, j)) i) =
        if j = i then x i else 0 := fun j ↦ by
      rw [Fin.sum_univ_four]
      by_cases hji : j = i
      · subst hji
        simp only [maureyAtom, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, w, ↓reduceIte]
        set δ : ℝ := if j = j₀ then s else 0
        have hre := hmax_sub (x j).re δ; have him := hmax_sub (x j).im 0
        simp only [add_zero] at him
        calc ((max (x j).re 0 / M + δ : ℝ) : ℂ) * M +
              ((max (-(x j).re) 0 / M + δ : ℝ) : ℂ) * -M +
              ((max (x j).im 0 / M : ℝ) : ℂ) * (M * Complex.I) +
              ((max (-(x j).im) 0 / M : ℝ) : ℂ) * -(M * Complex.I)
          _ = (((max (x j).re 0 / M + δ : ℝ) : ℂ) * M +
                ((max (-(x j).re) 0 / M + δ : ℝ) : ℂ) * -M) +
              (((max (x j).im 0 / M : ℝ) : ℂ) * M +
                ((max (-(x j).im) 0 / M : ℝ) : ℂ) * -M) * Complex.I := by ring
          _ = x j := by rw [hre, him, Complex.re_add_im]
      · simp [maureyAtom, Pi.smul_apply, hji]
    rw [Finset.sum_congr rfl fun j _ ↦ hcoord j]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
private lemma exists_maurey_barycenter [Fintype m_idx] [Fintype n] [DecidableEq n]
    (hn : 1 ≤ Fintype.card n) (hm : 1 ≤ Fintype.card m_idx) {S : ℕ}
    (hS' : 1 ≤ min S (Fintype.card n)) {B : Matrix m_idx n ℂ} {K : ℝ} (hK : 0 < K)
    (hB : ∀ k j, ‖B k j‖ ≤ K) {k : ℕ} (hk : 1 ≤ k) {x : n → ℂ}
    (hx : x ∈ complexSparseUnitBall S n) :
    let M : ℝ := Real.sqrt (2 * ((min S (Fintype.card n) : ℕ) : ℝ))
    ∃ ω : Fin k → Fin 4 × n,
      rowMaxSeminorm B (x - (k : ℝ)⁻¹ • ∑ r : Fin k, maureyAtom M (ω r)) ≤
        3 * K * Real.sqrt (((min S (Fintype.card n) : ℕ) : ℝ) *
          Real.log (4 * (Fintype.card m_idx : ℝ))) / Real.sqrt k := by
  set S' : ℕ := min S (Fintype.card n)
  set M : ℝ := Real.sqrt (2 * (S' : ℝ))
  have hS'_pos : (0 : ℝ) < S' := Nat.cast_pos.mpr hS'
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (by positivity)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  obtain ⟨j₀⟩ : Nonempty n := Fintype.card_pos_iff.mp hn
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := exists_maurey_weights j₀ hM_pos (sum_abs_re_add_im_le hx)
  let Q := Fin 4 × n
  let mQ : MeasurableSpace Q := ⊤
  have hdiscQ : DiscreteMeasurableSpace Q := ⟨fun _ ↦ trivial⟩
  let μw : Measure Q := ∑ q : Q, ENNReal.ofReal (w q) • Measure.dirac q
  have hprob_μw : IsProbabilityMeasure μw := ⟨by
    suffices ∑ q : Q, ENNReal.ofReal (w q) = 1 by simpa [μw]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦ hw_nn q), hw_sum, ENNReal.ofReal_one]⟩
  have hint_μw : ∀ g : Q → ℝ, ∫ q, g q ∂μw = ∑ q : Q, w q * g q := fun g ↦ by
    rw [integral_finsetSum_measure (fun q _ ↦
      (integrable_dirac (by simp [eNorm_lt_top])).smul_measure ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hw_nn q)]
  let Ω := Fin k → Q
  let P_pi : Measure Ω := Measure.pi (fun _ : Fin k ↦ μw)
  let barZ : Ω → (n → ℂ) := fun ω ↦ (k : ℝ)⁻¹ • ∑ r : Fin k, maureyAtom M (ω r)
  let fp : m_idx × Bool → Q → ℝ := fun p q ↦
    complexCoord p.2 ((B.mulVec (maureyAtom M q)) p.1 - (B.mulVec x) p.1)
  let X : m_idx × Bool → Ω → ℝ := fun p ω ↦ (k : ℝ)⁻¹ * ∑ r : Fin k, fp p (ω r)
  set c_k : ℝ≥0 := ⟨2 * K ^ 2 * (S' : ℝ) / k, by positivity⟩
  have hX_subg : ∀ p : m_idx × Bool, HasSubgaussianMGF (X p) c_k P_pi := fun p ↦ by
    let Y : Fin k → Ω → ℝ := fun r ω ↦ fp p (ω r)
    have hindep : iIndepFun Y P_pi :=
      iIndepFun_pi fun _ ↦ (measurable_of_countable (fp p)).aemeasurable
    set μp : ℝ := complexCoord p.2 ((B.mulVec x) p.1)
    set c0 : ℝ≥0 := (‖(K * M - μp) - (-K * M - μp)‖₊ / 2) ^ 2
    have hY_subg : ∀ r ∈ (Finset.univ : Finset (Fin k)), HasSubgaussianMGF (Y r) c0 P_pi := by
      intro r _
      refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
        ((measurable_of_countable (fp p)).comp (measurable_pi_apply r)).aemeasurable
        (ae_of_all _ fun ω ↦ ?_) ?_
      · have hb_atom : |complexCoord p.2 ((B.mulVec (maureyAtom M (ω r))) p.1)| ≤ K * M :=
          (abs_complexCoord_le_norm p.2 _).trans (norm_mulVec_maureyAtom_le hM_pos.le hB (ω r) p.1)
        have hlin : fp p (ω r) = complexCoord p.2 ((B.mulVec (maureyAtom M (ω r))) p.1) - μp := by
          cases hβ : p.2 <;> simp [fp, μp, complexCoord, hβ]
        dsimp only [Y]; rw [hlin]
        exact ⟨by linarith [(abs_le.mp hb_atom).1], by linarith [(abs_le.mp hb_atom).2]⟩
      · have heval : ∫ ω, Y r ω ∂P_pi = ∫ q, fp p q ∂μw := by
          rw [← (MeasureTheory.measurePreserving_eval (fun _ : Fin k ↦ μw) r).map_eq,
            integral_map (measurable_pi_apply r).aemeasurable
              (measurable_of_countable (fp p)).aestronglyMeasurable]
        rw [heval, hint_μw]
        have hlin_sum : ∑ q : Q, w q * fp p q =
            complexCoord p.2 ((B.mulVec (∑ q : Q, (w q : ℂ) • maureyAtom M q)) p.1) -
              (∑ q : Q, w q) * complexCoord p.2 ((B.mulVec x) p.1) := by
          rw [mulVec_sum]
          cases hβ : p.2 <;> simp [fp, complexCoord, hβ, Finset.sum_apply, mulVec_smul,
            Complex.real_smul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [hlin_sum, hw_eq, hw_sum, one_mul, sub_self]
    have hc_eq : ⟨((k : ℝ)⁻¹) ^ 2, sq_nonneg _⟩ * (∑ _r : Fin k, c0) = c_k := by
      refine Subtype.ext ?_
      have hc0 : (c0 : ℝ) = 2 * K ^ 2 * (S' : ℝ) := by
        dsimp only [c0]; push_cast
        rw [show K * M - μp - (-K * M - μp) = 2 * (K * M) by ring,
          Real.norm_of_nonneg (by positivity)]
        have hKM : (K * M) ^ 2 = 2 * K ^ 2 * (S' : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
        linarith
      change ((k : ℝ)⁻¹) ^ 2 * (∑ _r : Fin k, c0 : ℝ≥0) = 2 * K ^ 2 * (S' : ℝ) / k
      rw [NNReal.coe_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc0]
      field_simp [hk_pos.ne']
    exact hc_eq ▸ (HasSubgaussianMGF.sum_of_iIndepFun hindep hY_subg).const_mul (k : ℝ)⁻¹
  obtain ⟨i₀⟩ : Nonempty m_idx := Fintype.card_pos_iff.mp hm
  let J : Finset (m_idx × Bool) := Finset.univ
  have hJ_ne : J.Nonempty := ⟨(i₀, false), Finset.mem_univ _⟩
  let Msup : Ω → ℝ := fun ω ↦ J.sup' hJ_ne (fun p ↦ |X p ω|)
  obtain ⟨ω₀, _, hω₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset Ω) Msup
    (Finset.univ_nonempty_iff.mpr ⟨fun _ ↦ (0, j₀)⟩)
  have hMsup_le : Msup ω₀ ≤ Real.sqrt (2 * (c_k : ℝ) * Real.log (2 * J.card)) :=
    (by simp : Msup ω₀ = ∫ _ : Ω, Msup ω₀ ∂P_pi).trans_le
      ((integral_mono (integrable_const _)
        (integrable_sup'_abs_of_hasSubgaussianMGF hJ_ne fun p _ ↦ hX_subg p)
        fun ω ↦ hω₀_min ω (Finset.mem_univ ω)).trans
        (integral_sup'_abs_le_sqrt_of_hasSubgaussianMGF hJ_ne fun p _ ↦ hX_subg p))
  refine ⟨ω₀, ?_⟩
  have hX_eq : ∀ (i : m_idx) (β : Bool),
      X (i, β) ω₀ = complexCoord β ((B.mulVec (barZ ω₀ - x)) i) := fun i β ↦ by
    have hx_decomp : (B.mulVec (barZ ω₀ - x)) i =
        (k : ℝ)⁻¹ • ∑ r : Fin k, ((B.mulVec (maureyAtom M (ω₀ r))) i - (B.mulVec x) i) := by
      rw [mulVec_sub, Pi.sub_apply, mulVec_smul, Pi.smul_apply, mulVec_sum, Finset.sum_apply,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hk_pos.ne', one_smul]
    rw [hx_decomp]; cases β <;> simp [X, fp, complexCoord, Complex.real_smul]
  have hrow_le : rowMaxSeminorm B (x - barZ ω₀) ≤ Real.sqrt 2 * Msup ω₀ := by
    rw [rowMaxSeminorm_sub_comm, rowMaxSeminorm_def]
    have hMsup_nn : 0 ≤ Msup ω₀ :=
      le_trans (abs_nonneg _) (Finset.le_sup' (fun p ↦ |X p ω₀|) (Finset.mem_univ (i₀, false)))
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    refine (norm_complex_le_sqrt_two_mul_max _).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2))
    rw [← hX_eq i false, ← hX_eq i true]
    exact max_le (Finset.le_sup' (fun p ↦ |X p ω₀|) (Finset.mem_univ (i, false)))
      (Finset.le_sup' (fun p ↦ |X p ω₀|) (Finset.mem_univ (i, true)))
  have hJcard : (2 : ℝ) * J.card = 4 * Fintype.card m_idx := by
    simp [J, Fintype.card_prod, Fintype.card_bool]; ring
  have hlog_nn : 0 ≤ Real.log (4 * (Fintype.card m_idx : ℝ)) :=
    Real.log_nonneg (by have : (1 : ℝ) ≤ Fintype.card m_idx := Nat.one_le_cast.mpr hm; linarith)
  have hc_k_coe : (c_k : ℝ) = 2 * K ^ 2 * (S' : ℝ) / k := rfl
  refine hrow_le.trans ((mul_le_mul_of_nonneg_left hMsup_le (Real.sqrt_nonneg 2)).trans
    (le_of_sq_le_sq_nonneg (by positivity) ?_))
  rw [hJcard, hc_k_coe, mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt hk_pos.le,
    show 2 * (2 * (2 * K ^ 2 * (S' : ℝ) / k) * Real.log (4 * Fintype.card m_idx)) =
      8 * (K ^ 2 * ((S' : ℝ) * Real.log (4 * Fintype.card m_idx)) / k) by ring,
    show 3 ^ 2 * K ^ 2 * ((S' : ℝ) * Real.log (4 * Fintype.card m_idx)) / k =
      9 * (K ^ 2 * ((S' : ℝ) * Real.log (4 * Fintype.card m_idx)) / k) by ring]
  have hquot_nn : 0 ≤ K ^ 2 * ((S' : ℝ) * Real.log (4 * Fintype.card m_idx)) / k := by positivity
  linarith
/-- Maurey empirical internal cover of $A \subseteq D_{S, n}$ under `rowMaxSeminorm B` at radius
$u \in (0, K \sqrt{S'}]$ ($S' = \min(S, |n|) \ge 1$, $|m_{\mathrm{idx}}| \ge 1$, $K > 0$):
constructs $F \subseteq A$ satisfying
$\log(2 |F|) \le 38 K^2 S' \log(4 |m_{\mathrm{idx}}|) \log(4 |n|) / u^2$. -/
theorem exists_maurey_internal_cover_rowMaxSeminorm [Fintype m_idx] [Fintype n]
    (hn : 1 ≤ Fintype.card n) (hm : 1 ≤ Fintype.card m_idx) {S : ℕ}
    (hS' : 1 ≤ min S (Fintype.card n)) {B : Matrix m_idx n ℂ} {K : ℝ} (hK : 0 < K)
    (hB : ∀ k j, ‖B k j‖ ≤ K) {A : Set (n → ℂ)} (hA : A ⊆ complexSparseUnitBall S n) {u : ℝ}
    (hu0 : 0 < u) (hu : u ≤ K * Real.sqrt (min S (Fintype.card n))) :
    ∃ F : Finset (n → ℂ), (F : Set (n → ℂ)) ⊆ A ∧
      (∀ x ∈ A, ∃ y ∈ F, rowMaxSeminorm B (x - y) ≤ u) ∧
      Real.log (2 * (F.card : ℝ)) ≤
        38 * (K ^ 2 * (min S (Fintype.card n) : ℝ) * Real.log (4 * Fintype.card m_idx) *
          Real.log (4 * Fintype.card n) / u ^ 2) := by
  classical
  rw [← Nat.cast_min] at hu; rw [← Nat.cast_min]
  set S' : ℕ := min S (Fintype.card n)
  have hS'_pos : (0 : ℝ) < S' := Nat.cast_pos.mpr hS'
  have hm1 : (1 : ℝ) ≤ Fintype.card m_idx := Nat.one_le_cast.mpr hm
  have hn1 : (1 : ℝ) ≤ Fintype.card n := Nat.one_le_cast.mpr hn
  have hlog_m_gt1 : 1 < Real.log (4 * (Fintype.card m_idx : ℝ)) := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith [exp_one_lt_four])
  set R : ℝ := K ^ 2 * (S' : ℝ) * Real.log (4 * (Fintype.card m_idx : ℝ)) / u ^ 2
  have hR_gt1 : 1 < R := by
    have hu_sq : u ^ 2 ≤ K ^ 2 * (S' : ℝ) :=
      (pow_le_pow_left₀ hu0.le hu 2).trans_eq (by rw [mul_pow, Real.sq_sqrt hS'_pos.le])
    rw [lt_div_iff₀ (sq_pos_of_pos hu0), one_mul]
    nlinarith [mul_pos (sq_pos_of_pos hK) hS'_pos]
  set k : ℕ := Nat.ceil (36 * R)
  have hk_ge1 : 1 ≤ k := Nat.ceil_pos.mpr (by linarith)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_ge1
  have h36R_le_k : 36 * R ≤ (k : ℝ) := Nat.le_ceil (36 * R)
  have hk_le_37R : (k : ℝ) ≤ 37 * R := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 36 * R), hR_gt1]
  set M : ℝ := Real.sqrt (2 * (S' : ℝ))
  let barZ : (Fin k → Fin 4 × n) → (n → ℂ) := fun ω ↦ (k : ℝ)⁻¹ • ∑ r : Fin k, maureyAtom M (ω r)
  let C_ext : Finset (n → ℂ) := (Finset.univ : Finset (Fin k → Fin 4 × n)).image barZ
  have hext : ∀ x ∈ A, ∃ z ∈ C_ext, rowMaxSeminorm B (x - z) ≤ u / 2 := fun x hx ↦ by
    obtain ⟨ω, hω⟩ := exists_maurey_barycenter hn hm hS' hK hB hk_ge1 (hA hx)
    refine ⟨barZ ω, Finset.mem_image_of_mem _ (Finset.mem_univ ω),
      hω.trans (le_of_sq_le_sq_nonneg (by positivity) ?_)⟩
    change (3 * K * Real.sqrt ((S' : ℝ) * Real.log (4 * (Fintype.card m_idx : ℝ))) /
      Real.sqrt k) ^ 2 ≤ (u / 2) ^ 2
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hk_pos.le,
      div_le_iff₀ hk_pos, show 3 ^ 2 * K ^ 2 * ((S' : ℝ) * Real.log (4 * (Fintype.card m_idx : ℝ)))
        = (u / 2) ^ 2 * (36 * R) by dsimp only [R]; field_simp [hu0.ne']; ring]
    exact mul_le_mul_of_nonneg_left h36R_le_k (sq_nonneg _)
  obtain ⟨F, hFA, hFC, hF_cov⟩ := exists_internal_cover_of_external_half B hu0.le hext
  refine ⟨F, hFA, hF_cov, ?_⟩
  have hlog_n_pos : 0 < Real.log (4 * (Fintype.card n : ℝ)) := Real.log_pos (by linarith)
  rw [show 38 * (K ^ 2 * (S' : ℝ) * Real.log (4 * Fintype.card m_idx) *
      Real.log (4 * Fintype.card n) / u ^ 2) = 38 * R * Real.log (4 * (Fintype.card n : ℝ)) by
    dsimp only [R]; ring]
  rcases Nat.eq_zero_or_pos F.card with hF0 | hFpos
  · rw [hF0, Nat.cast_zero, mul_zero, Real.log_zero]; positivity
  · have hF_le_pow : (F.card : ℝ) ≤ (4 * (Fintype.card n : ℝ)) ^ k := by
      have hC_card : C_ext.card ≤ (4 * Fintype.card n) ^ k := Finset.card_image_le.trans_eq
        (by simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin])
      exact_mod_cast hFC.trans hC_card
    have hlog2_le : Real.log 2 ≤ R * Real.log (4 * (Fintype.card n : ℝ)) :=
      (Real.log_le_log zero_lt_two (by linarith)).trans
        (le_mul_of_one_le_left hlog_n_pos.le hR_gt1.le)
    calc Real.log (2 * (F.card : ℝ))
      _ ≤ Real.log (2 * (4 * (Fintype.card n : ℝ)) ^ k) :=
          Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hF_le_pow zero_le_two)
      _ = Real.log 2 + (k : ℝ) * Real.log (4 * (Fintype.card n : ℝ)) := by
          rw [Real.log_mul two_ne_zero (pow_ne_zero k (by positivity)), Real.log_pow]
      _ ≤ 38 * R * Real.log (4 * (Fintype.card n : ℝ)) := by
          linarith [mul_le_mul_of_nonneg_right hk_le_37R hlog_n_pos.le]
/-- Monotone finite $(q + 1)^{-1}$-dense net inside `complexSparseUnitBall S n`. -/
noncomputable def complexSparseDenseFinset (S : ℕ) (n : Type*) [Fintype n] (q : ℕ) :
    Finset (n → ℂ) := by
  classical
  exact (Finset.range (q + 1)).biUnion fun r ↦
    if h : 1 ≤ Fintype.card n ∧ 1 ≤ min S (Fintype.card n) then
      Classical.choose (exists_volumetric_finset_cover_complexSparseUnitBall h.1 h.2
        (inv_pos.mpr (Nat.cast_add_one_pos r))
        (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 r)))
    else {0}
private lemma complexSparseDenseFinset_step_spec (S : ℕ) (n : Type*) [Fintype n] (q : ℕ) :
    (0 : n → ℂ) ∈ complexSparseDenseFinset S n q ∧
      (complexSparseDenseFinset S n q : Set (n → ℂ)) ⊆ complexSparseUnitBall S n ∧
      ∀ x ∈ complexSparseUnitBall S n,
        ∃ y ∈ complexSparseDenseFinset S n q, ‖WithLp.toLp 2 (x - y)‖ ≤ ((q : ℝ) + 1)⁻¹ := by
  classical
  refine ⟨Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ q), ?_⟩,
    fun z hz ↦ ?_, fun x hx ↦ ?_⟩
  · split_ifs with h
    · exact (Classical.choose_spec (exists_volumetric_finset_cover_complexSparseUnitBall h.1 h.2
        (inv_pos.mpr (Nat.cast_add_one_pos 0))
        (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 0)))).1
    · exact Finset.mem_singleton_self 0
  · obtain ⟨r, _, hzr⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hz)
    split_ifs at hzr with h
    · exact (Classical.choose_spec (exists_volumetric_finset_cover_complexSparseUnitBall h.1 h.2
        (inv_pos.mpr (Nat.cast_add_one_pos r))
        (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 r)))).2.1 hzr
    · rw [Finset.mem_singleton] at hzr; exact hzr ▸ zero_mem_complexSparseUnitBall
  · by_cases h : 1 ≤ Fintype.card n ∧ 1 ≤ min S (Fintype.card n)
    · obtain ⟨y, hy, _, hd⟩ := (Classical.choose_spec
        (exists_volumetric_finset_cover_complexSparseUnitBall h.1 h.2
          (inv_pos.mpr (Nat.cast_add_one_pos q))
          (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.le_add_left 1 q)))).2.2.2 x hx
      refine ⟨y, Finset.mem_biUnion.mpr ⟨q, Finset.mem_range.mpr (Nat.lt_succ_self q), ?_⟩, hd⟩
      simpa [h] using hy
    · have hmin0 : min S (Fintype.card n) = 0 := by omega
      rw [complexSparseUnitBall_eq_min, hmin0] at hx
      have hx0 : x = 0 := by
        ext j; by_contra hne
        have hpos := Finset.card_pos.mpr ⟨j, mem_complexSparseSupport_iff.mpr hne⟩
        have hle : (complexSparseSupport x).card ≤ 0 := hx.1
        omega
      refine ⟨0, Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ q), ?_⟩,
        by rw [hx0, sub_self, WithLp.toLp_zero, norm_zero]; positivity⟩
      split_ifs; exact Finset.mem_singleton_self 0
/-- Countable Euclidean-dense subset $\mathcal{D}_\infty = \bigcup_{q \in \mathbb{N}} \mathcal{N}_q$
of `complexSparseUnitBall S n`. -/
noncomputable def complexSparseDenseNet (S : ℕ) (n : Type*) [Fintype n] : Set (n → ℂ) :=
  ⋃ q : ℕ, (complexSparseDenseFinset S n q : Set (n → ℂ))
/-- Every finite stage `complexSparseDenseFinset S n q` contains $0$. -/
theorem zero_mem_complexSparseDenseFinset (S : ℕ) (n : Type*) [Fintype n] (q : ℕ) :
    (0 : n → ℂ) ∈ complexSparseDenseFinset S n q :=
  (complexSparseDenseFinset_step_spec S n q).1
/-- Monotonicity of `complexSparseDenseFinset S n` in the resolution index $q$. -/
theorem monotone_complexSparseDenseFinset (S : ℕ) (n : Type*) [Fintype n] :
    Monotone (complexSparseDenseFinset S n) := fun _ _ hq z hz ↦ by
  classical
  obtain ⟨r, hr, hzr⟩ := Finset.mem_biUnion.mp hz
  exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr
    ((Finset.mem_range.mp hr).trans_le (Nat.add_le_add_right hq 1)), hzr⟩
/-- Every finite stage `complexSparseDenseFinset S n q` is contained in
`complexSparseUnitBall S n`. -/
theorem complexSparseDenseFinset_subset_complexSparseUnitBall (S : ℕ) (n : Type*) [Fintype n]
    (q : ℕ) :
    (complexSparseDenseFinset S n q : Set (n → ℂ)) ⊆ complexSparseUnitBall S n :=
  (complexSparseDenseFinset_step_spec S n q).2.1
/-- Definitional union expansion of `complexSparseDenseNet`. -/
theorem complexSparseDenseNet_eq_iUnion (S : ℕ) (n : Type*) [Fintype n] :
    complexSparseDenseNet S n = ⋃ q : ℕ, (complexSparseDenseFinset S n q : Set (n → ℂ)) := rfl
/-- The countable dense net `complexSparseDenseNet S n` contains $0$. -/
theorem zero_mem_complexSparseDenseNet (S : ℕ) (n : Type*) [Fintype n] :
    (0 : n → ℂ) ∈ complexSparseDenseNet S n :=
  Set.mem_iUnion.mpr ⟨0, zero_mem_complexSparseDenseFinset S n 0⟩
/-- Countability of `complexSparseDenseNet S n`. -/
theorem countable_complexSparseDenseNet (S : ℕ) (n : Type*) [Fintype n] :
    (complexSparseDenseNet S n).Countable :=
  Set.countable_iUnion fun q ↦ (complexSparseDenseFinset S n q).countable_toSet
/-- Inclusion `complexSparseDenseNet S n ⊆ complexSparseUnitBall S n`. -/
theorem complexSparseDenseNet_subset_complexSparseUnitBall (S : ℕ) (n : Type*) [Fintype n] :
    complexSparseDenseNet S n ⊆ complexSparseUnitBall S n :=
  Set.iUnion_subset (complexSparseDenseFinset_subset_complexSparseUnitBall S n)
private lemma norm_mulVec_toLp_le [Fintype m_idx] [Fintype n] (M : Matrix m_idx n ℂ)
    (z : n → ℂ) :
    ‖WithLp.toLp 2 (M.mulVec z)‖ ≤
      Real.sqrt (∑ k : m_idx, (∑ j : n, ‖M k j‖) ^ 2) * ‖WithLp.toLp 2 z‖ := by
  have hcoord : ∀ j : n, ‖z j‖ ≤ ‖WithLp.toLp 2 z‖ := fun j ↦
    le_of_sq_le_sq_nonneg (norm_nonneg _) (by
      rw [norm_toLp_two_sq]
      exact Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖z i‖) (Finset.mem_univ j))
  have hrow : ∀ k : m_idx, ‖(M.mulVec z) k‖ ≤ (∑ j : n, ‖M k j‖) * ‖WithLp.toLp 2 z‖ := fun k ↦
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hcoord j) (norm_nonneg _)).trans_eq
      (Finset.sum_mul _ _ _).symm)
  refine le_of_sq_le_sq_nonneg (by positivity) ?_
  rw [norm_toLp_two_sq, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ ↦ (pow_le_pow_left₀ (norm_nonneg _) (hrow k) 2).trans_eq
    (mul_pow _ _ 2)
/-- Countable dense-net equivalence for `IsComplexRestrictedIsometry`: for $\delta \ge 0$, $M$
satisfies the complex $(S, \delta)$-restricted isometry property if and only if
$|\|M x\|_2^2 - \|x\|_2^2| \le \delta$ for all $x \in \mathcal{D}_\infty$. -/
theorem isComplexRestrictedIsometry_iff_forall_complexSparseDenseNet [Fintype m_idx] [Fintype n]
    (M : Matrix m_idx n ℂ) (S : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsComplexRestrictedIsometry M S δ ↔
      ∀ x ∈ complexSparseDenseNet S n,
        |‖WithLp.toLp 2 (M.mulVec x)‖ ^ 2 - ‖WithLp.toLp 2 x‖ ^ 2| ≤ δ := by
  refine ⟨fun hM x hx ↦ ?_, fun hdense ↦ ⟨hδ, fun x hx ↦ ?_⟩⟩
  · have hx_ball := complexSparseDenseNet_subset_complexSparseUnitBall S n hx
    obtain ⟨hl, hu⟩ := hM.2 x hx_ball.1
    have hδx : δ * ‖WithLp.toLp 2 x‖ ^ 2 ≤ δ :=
      (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) hx_ball.2 2).trans_eq
        (one_pow 2)) hδ).trans_eq (mul_one δ)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · rcases eq_or_lt_of_le (norm_nonneg (WithLp.toLp 2 x)) with hx0 | hx_pos
    · have hx_zero : x = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp hx0.symm)
      simp [hx_zero]
    · classical
      set r : ℝ := ‖WithLp.toLp 2 x‖
      set u : n → ℂ := r⁻¹ • x
      have hu_norm : ‖WithLp.toLp 2 u‖ = 1 := by
        change ‖r⁻¹ • WithLp.toLp 2 x‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      have hu_ball : u ∈ complexSparseUnitBall S n := ⟨hx.smul r⁻¹, hu_norm.le⟩
      have hex_seq : ∀ q : ℕ, ∃ y ∈ complexSparseDenseNet S n,
          ‖WithLp.toLp 2 (u - y)‖ ≤ ((q : ℝ) + 1)⁻¹ := fun q ↦ by
        obtain ⟨y, hy, hdist⟩ := (complexSparseDenseFinset_step_spec S n q).2.2 u hu_ball
        exact ⟨y, Set.mem_iUnion.mpr ⟨q, hy⟩, hdist⟩
      choose y hy_mem hy_dist using hex_seq
      have htend_inv : Tendsto (fun q : ℕ ↦ ((q : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have htend_u : Tendsto (fun q : ℕ ↦ ‖WithLp.toLp 2 (y q)‖) atTop
          (nhds ‖WithLp.toLp 2 u‖) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) htend_inv
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact (abs_norm_sub_norm_le (WithLp.toLp 2 u) (WithLp.toLp 2 (y q))).trans (hy_dist q)
      set LM : ℝ := Real.sqrt (∑ k : m_idx, (∑ j : n, ‖M k j‖) ^ 2)
      have htend_LM : Tendsto (fun q : ℕ ↦ LM * ((q : ℝ) + 1)⁻¹) atTop (nhds 0) := by
        simpa only [mul_zero] using htend_inv.const_mul LM
      have htend_Mu : Tendsto (fun q : ℕ ↦ ‖WithLp.toLp 2 (M.mulVec (y q))‖) atTop
          (nhds ‖WithLp.toLp 2 (M.mulVec u)‖) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) htend_LM
        rw [Real.norm_eq_abs, abs_sub_comm]
        have hsub_le : ‖WithLp.toLp 2 (M.mulVec u - M.mulVec (y q))‖ ≤ LM * ((q : ℝ) + 1)⁻¹ := by
          rw [← mulVec_sub]
          exact (norm_mulVec_toLp_le M (u - y q)).trans
            (mul_le_mul_of_nonneg_left (hy_dist q) (Real.sqrt_nonneg _))
        exact (abs_norm_sub_norm_le (WithLp.toLp 2 (M.mulVec u))
          (WithLp.toLp 2 (M.mulVec (y q)))).trans hsub_le
      have hu_disc : |‖WithLp.toLp 2 (M.mulVec u)‖ ^ 2 - ‖WithLp.toLp 2 u‖ ^ 2| ≤ δ :=
        le_of_tendsto (((htend_Mu.pow 2).sub (htend_u.pow 2)).abs)
          (Eventually.of_forall fun q ↦ hdense (y q) (hy_mem q))
      rw [hu_norm, one_pow] at hu_disc
      have hx_u : x = r • u := by
        ext j; simp [u, Complex.real_smul,
          mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hx_pos.ne')]
      have hMx_sq : ‖WithLp.toLp 2 (M.mulVec x)‖ ^ 2 =
          r ^ 2 * ‖WithLp.toLp 2 (M.mulVec u)‖ ^ 2 := by
        rw [hx_u, mulVec_smul]
        change ‖r • WithLp.toLp 2 (M.mulVec u)‖ ^ 2 = _
        rw [norm_smul, Real.norm_of_nonneg hx_pos.le, mul_pow]
      obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp hu_disc
      rw [hMx_sq]; exact ⟨by nlinarith [sq_nonneg r], by nlinarith [sq_nonneg r]⟩

end CoveringAndDenseNets

/-! ### 3. Multiscale Dudley Bound for Sparse Row-Squared Profiles -/

section DudleyRowProfile
variable {n : Type*}
/-- Empirical $L^2(\hat{P}_t)$ Lipschitz comparison for row-squared magnitude profiles: when
$m^{-1/2} \|B z\|_2 \le \beta$ for all $z \in N$ ($B = \mathrm{rowSampleMatrix}(\Phi_0, t)$,
$m > 0$, $\beta \ge 0$), every pair $x, y \in N$ satisfies
$d_{2, t}(g_x, g_y) \le 2 \beta \|x - y\|_B$. -/
theorem empiricalL2Dist_rowSqProfile_le [Fintype n] {m : ℕ} (hm : 0 < m) (Φ₀ : Matrix n n ℂ)
    (t : Fin m → n) {N : Finset (n → ℂ)} {β : ℝ} (hβ : 0 ≤ β)
    (hN_norm : ∀ z ∈ N,
      (Real.sqrt m)⁻¹ * ‖WithLp.toLp 2 ((rowSampleMatrix Φ₀ t).mulVec z)‖ ≤ β)
    {x y : n → ℂ} (hx : x ∈ N) (hy : y ∈ N) :
    ProbabilityTheory.empiricalL2Dist t (rowSqProfile Φ₀ x) (rowSqProfile Φ₀ y) ≤
      2 * β * rowMaxSeminorm (rowSampleMatrix Φ₀ t) (x - y) := by
  set B : Matrix (Fin m) n ℂ := rowSampleMatrix Φ₀ t
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrt_m : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hnorm_sq : ∀ z ∈ N, ∑ k : Fin m, ‖(B.mulVec z) k‖ ^ 2 ≤ β ^ 2 * m := fun z hz ↦ by
    have hz1 : ‖WithLp.toLp 2 (B.mulVec z)‖ ≤ β * Real.sqrt m := by
      have h := mul_le_mul_of_nonneg_left (hN_norm z hz) hsqrt_m.le
      rwa [← mul_assoc, mul_inv_cancel₀ hsqrt_m.ne', one_mul, mul_comm] at h
    simpa only [norm_toLp_two_sq, mul_pow, Real.sq_sqrt hm_pos.le] using
      pow_le_pow_left₀ (norm_nonneg _) hz1 2
  have hpt : ∀ k : Fin m, (rowSqProfile Φ₀ x (t k) - rowSqProfile Φ₀ y (t k)) ^ 2 ≤
      rowMaxSeminorm B (x - y) ^ 2 * (2 * (‖(B.mulVec x) k‖ ^ 2 + ‖(B.mulVec y) k‖ ^ 2)) := by
    intro k
    change (‖(B.mulVec x) k‖ ^ 2 - ‖(B.mulVec y) k‖ ^ 2) ^ 2 ≤ _
    set uk : ℂ := (B.mulVec x) k; set vk : ℂ := (B.mulVec y) k
    have hdiff_le : |‖uk‖ ^ 2 - ‖vk‖ ^ 2| ≤ rowMaxSeminorm B (x - y) * (‖uk‖ + ‖vk‖) := by
      rw [show ‖uk‖ ^ 2 - ‖vk‖ ^ 2 = (‖uk‖ - ‖vk‖) * (‖uk‖ + ‖vk‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg uk) (norm_nonneg vk))]
      refine mul_le_mul_of_nonneg_right ((abs_norm_sub_norm_le uk vk).trans ?_)
        (add_nonneg (norm_nonneg uk) (norm_nonneg vk))
      rw [show uk - vk = (B.mulVec (x - y)) k by simp [uk, vk, mulVec_sub], rowMaxSeminorm_def]
      exact norm_le_pi_norm (B.mulVec (x - y)) k
    have hsq1 : (‖uk‖ ^ 2 - ‖vk‖ ^ 2) ^ 2 ≤ (rowMaxSeminorm B (x - y) * (‖uk‖ + ‖vk‖)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
    exact hsq1.trans (by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖uk‖ - ‖vk‖)])
        (sq_nonneg _))
  refine le_of_sq_le_sq_nonneg
    (mul_nonneg (mul_nonneg zero_le_two hβ) (rowMaxSeminorm_nonneg B _)) ?_
  rw [ProbabilityTheory.empiricalL2Dist_sq, ProbabilityTheory.empiricalExpectation_def,
    Fintype.card_fin]
  calc ((m : ℝ)⁻¹ * ∑ k : Fin m, (rowSqProfile Φ₀ x (t k) - rowSqProfile Φ₀ y (t k)) ^ 2)
    _ ≤ (m : ℝ)⁻¹ * ∑ k : Fin m, rowMaxSeminorm B (x - y) ^ 2 *
          (2 * (‖(B.mulVec x) k‖ ^ 2 + ‖(B.mulVec y) k‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpt k) (inv_nonneg.mpr hm_pos.le)
    _ = rowMaxSeminorm B (x - y) ^ 2 * (2 * (m : ℝ)⁻¹ *
          ((∑ k : Fin m, ‖(B.mulVec x) k‖ ^ 2) + ∑ k : Fin m, ‖(B.mulVec y) k‖ ^ 2)) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
    _ ≤ rowMaxSeminorm B (x - y) ^ 2 * (2 * (m : ℝ)⁻¹ * (β ^ 2 * m + β ^ 2 * m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add (hnorm_sq x hx) (hnorm_sq y hy)) (by positivity)) (sq_nonneg _)
    _ = (2 * β * rowMaxSeminorm B (x - y)) ^ 2 := by field_simp [hm_pos.ne']; ring
private noncomputable abbrev rowSqIntegrand [Fintype n] {m : ℕ} (Φ₀ : Matrix n n ℂ)
    (t : Fin m → n) (N : Finset (n → ℂ)) (ε : ℝ) : ℝ :=
  Real.sqrt (Real.log (2 * ((Metric.coveringNumber (Real.toNNReal ε)
    (ProbabilityTheory.toEmpiricalL2 t '' (rowSqProfile Φ₀ '' (N : Set (n → ℂ))))).toNat : ℝ)))
private lemma intervalIntegrable_rowSqIntegrand [Fintype n] {m : ℕ} (Φ₀ : Matrix n n ℂ)
    (t : Fin m → n) (N : Finset (n → ℂ)) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (rowSqIntegrand Φ₀ t N) volume u v :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
    ((ProbabilityTheory.integrableOn_absDudleyEntropyIntegrand_of_finite
      ((N.finite_toSet.image _).image _) v).mono_set (Set.Ioc_subset_Ioc_left hu))
private lemma coveringNumber_rowSqProfile_le [Fintype n] {m : ℕ} (hm : 0 < m)
    (Φ₀ : Matrix n n ℂ) (t : Fin m → n) {N : Finset (n → ℂ)} {β : ℝ} (hβ : 0 < β)
    (hN_norm : ∀ z ∈ N,
      (Real.sqrt m)⁻¹ * ‖WithLp.toLp 2 ((rowSampleMatrix Φ₀ t).mulVec z)‖ ≤ β)
    {ε : ℝ} (hε : 0 < ε) {F : Finset (n → ℂ)} (hFN : (F : Set (n → ℂ)) ⊆ (N : Set (n → ℂ)))
    (hcov : ∀ x ∈ (N : Set (n → ℂ)), ∃ y ∈ F,
      rowMaxSeminorm (rowSampleMatrix Φ₀ t) (x - y) ≤ ε / (2 * β)) :
    (Metric.coveringNumber (Real.toNNReal ε)
      (ProbabilityTheory.toEmpiricalL2 t '' (rowSqProfile Φ₀ '' (N : Set (n → ℂ))))).toNat ≤
        F.card := by
  classical
  let S_emp := ProbabilityTheory.toEmpiricalL2 t '' (rowSqProfile Φ₀ '' (N : Set (n → ℂ)))
  let C : Finset (ProbabilityTheory.EmpiricalL2 t) :=
    F.image fun y ↦ ProbabilityTheory.toEmpiricalL2 t (rowSqProfile Φ₀ y)
  have hC_sub : (C : Set (ProbabilityTheory.EmpiricalL2 t)) ⊆ S_emp := fun v hv ↦ by
    obtain ⟨y, hyF, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact ⟨rowSqProfile Φ₀ y, ⟨y, hFN hyF, rfl⟩, rfl⟩
  have hC_cov : Metric.IsCover (Real.toNNReal ε) S_emp (C : Set _) := fun u hu ↦ by
    obtain ⟨_, ⟨x, hxN, rfl⟩, rfl⟩ := hu
    obtain ⟨y, hyF, hxy⟩ := hcov x hxN
    refine ⟨ProbabilityTheory.toEmpiricalL2 t (rowSqProfile Φ₀ y),
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hyF), ?_⟩
    change edist (ProbabilityTheory.toEmpiricalL2 t (rowSqProfile Φ₀ x))
      (ProbabilityTheory.toEmpiricalL2 t (rowSqProfile Φ₀ y)) ≤ Real.toNNReal ε
    rw [edist_dist, ProbabilityTheory.dist_toEmpiricalL2,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal ε hε.le]
    exact ENNReal.ofReal_le_ofReal
      ((empiricalL2Dist_rowSqProfile_le hm Φ₀ t hβ.le hN_norm hxN (hFN hyF)).trans
        ((mul_le_mul_of_nonneg_left hxy (by positivity)).trans_eq
          (mul_div_cancel₀ ε (by positivity))))
  exact ENat.toNat_le_of_le_natCast ((hC_cov.coveringNumber_le_encard hC_sub).trans
    (Set.encard_coe_eq_coe_finsetCard C ▸ Nat.cast_le.mpr Finset.card_image_le))
private lemma dudley_piece_one_le [Fintype n] (hn : 2 ≤ Fintype.card n) {m S : ℕ}
    (hm : 0 < m) (hS : 2 ≤ S) {Φ₀ : Matrix n n ℂ} {K : ℝ} (hK : 0 < K)
    (hΦ₀ : ∀ i j, ‖Φ₀ i j‖ ≤ K) (t : Fin m → n) {N : Finset (n → ℂ)}
    (hN : (N : Set (n → ℂ)) ⊆ complexSparseUnitBall S n) {β : ℝ} (hβ : 0 < β)
    (hN_norm : ∀ z ∈ N,
      (Real.sqrt m)⁻¹ * ‖WithLp.toLp 2 ((rowSampleMatrix Φ₀ t).mulVec z)‖ ≤ β) :
    let S' : ℕ := min S (Fintype.card n)
    (∫ ε in (0 : ℝ)..(2 * β * K), rowSqIntegrand Φ₀ t N ε) ≤
      2 * Real.sqrt 10 * β * K * Real.sqrt ((S' : ℝ) * Real.log (Fintype.card n)) +
        4 * Real.sqrt 2 * β * K * Real.sqrt S' := by
  set S' : ℕ := min S (Fintype.card n)
  set a : ℝ := 2 * β * K
  have hS'2 : 2 ≤ S' := le_min hS hn
  have ha_pos : 0 < a := by positivity
  have hg_int := intervalIntegrable_rowSqIntegrand Φ₀ t N le_rfl ha_pos.le
  set C1 : ℝ := Real.sqrt (10 * (S' : ℝ) * Real.log (Fintype.card n))
  set C2 : ℝ := Real.sqrt (2 * (S' : ℝ) * a)
  let maj : ℝ → ℝ := fun ε ↦ C1 + C2 * ε ^ (-(1 / 2 : ℝ))
  have hmaj_int : IntervalIntegrable maj volume 0 a := intervalIntegrable_const.add
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul C2)
  have hpt : ∀ ε ∈ Set.Ioc (0 : ℝ) a, rowSqIntegrand Φ₀ t N ε ≤ maj ε := fun ε hε ↦ by
    have hε0 : 0 < ε := hε.1
    set u : ℝ := ε / (2 * β)
    have hu0 : 0 < u := div_pos hε0 (by positivity)
    have hS'1 : 1 ≤ Real.sqrt S' := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ S'))
    have hu_le : u ≤ 2 * K * Real.sqrt (min S (Fintype.card n)) := by
      rw [← Nat.cast_min]
      have huK : u ≤ K := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * β)]
        linarith [hε.2, show a = K * (2 * β) by dsimp only [a]; ring]
      nlinarith
    obtain ⟨F, hFN, hF_card, hF_cov⟩ := exists_volumetric_internal_cover_rowMaxSeminorm
      (by omega : 1 ≤ Fintype.card n) (by omega : 1 ≤ S') hK (norm_rowSubmatrix_le hΦ₀ t)
      hN hu0 hu_le
    rw [← Nat.cast_min] at hF_card
    set nc : ℕ := (Metric.coveringNumber (Real.toNNReal ε)
      (ProbabilityTheory.toEmpiricalL2 t '' (rowSqProfile Φ₀ '' (N : Set (n → ℂ))))).toNat
    have hcov_le : (nc : ℝ) ≤ F.card :=
      Nat.cast_le.mpr (coveringNumber_rowSqProfile_le hm Φ₀ t hβ hN_norm hε0 hFN hF_cov)
    change Real.sqrt (Real.log (2 * (nc : ℝ))) ≤ maj ε
    rcases Nat.eq_zero_or_pos nc with h0c | hpc
    · rw [h0c, Nat.cast_zero, mul_zero, Real.log_zero, Real.sqrt_zero]
      exact add_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hε0.le _))
    · have hbase : 36 * K ^ 2 * (S' : ℝ) * (Fintype.card n : ℝ) / u ^ 2 ≤
          (6 * (Fintype.card n : ℝ) * (a / ε)) ^ 2 := by
        have hS'_le_N : (S' : ℝ) ≤ Fintype.card n := Nat.cast_le.mpr (min_le_right _ _)
        rw [show 36 * K ^ 2 * (S' : ℝ) * (Fintype.card n : ℝ) / u ^ 2 =
            36 * (S' : ℝ) * (Fintype.card n : ℝ) * (a / ε) ^ 2 by
              dsimp only [u, a]; field_simp [hε0.ne', hβ.ne'],
          show (6 * (Fintype.card n : ℝ) * (a / ε)) ^ 2 =
            36 * (Fintype.card n : ℝ) * (Fintype.card n : ℝ) * (a / ε) ^ 2 by ring]
        gcongr
      have h4_le : (4 : ℝ) ≤ (3 / 2 : ℝ) ^ (2 * S') :=
        (by norm_num : (4 : ℝ) ≤ (3 / 2) ^ 4).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      have h2N_le : 2 * (nc : ℝ) ≤ (9 * (Fintype.card n : ℝ) * (a / ε)) ^ (2 * S') := by
        calc 2 * (nc : ℝ)
          _ ≤ 4 * ((6 * (Fintype.card n : ℝ) * (a / ε)) ^ 2) ^ S' := by
              linarith [hcov_le.trans hF_card, pow_le_pow_left₀ (by positivity) hbase S']
          _ = 4 * (6 * (Fintype.card n : ℝ) * (a / ε)) ^ (2 * S') := by rw [← pow_mul]
          _ ≤ (3 / 2 : ℝ) ^ (2 * S') * (6 * (Fintype.card n : ℝ) * (a / ε)) ^ (2 * S') :=
              mul_le_mul_of_nonneg_right h4_le (by positivity)
          _ = (9 * (Fintype.card n : ℝ) * (a / ε)) ^ (2 * S') := by rw [← mul_pow]; ring
      have hN2 : (2 : ℝ) ≤ Fintype.card n := Nat.ofNat_le_cast.mpr hn
      have hlog_9N : Real.log (9 * (Fintype.card n : ℝ)) ≤ 5 * Real.log (Fintype.card n) := by
        have h16 : (9 : ℝ) ≤ (Fintype.card n : ℝ) ^ 4 :=
          (by norm_num : (9 : ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ zero_le_two hN2 4)
        exact (Real.log_le_log (by positivity) (by nlinarith :
          9 * (Fintype.card n : ℝ) ≤ (Fintype.card n : ℝ) ^ 5)).trans_eq
          (by rw [Real.log_pow]; norm_num)
      have hlog_bound : Real.log (2 * (nc : ℝ)) ≤
          10 * (S' : ℝ) * Real.log (Fintype.card n) + 2 * (S' : ℝ) * a / ε := by
        have hpos_lhs : 0 < 2 * (nc : ℝ) := by
          have : (1 : ℝ) ≤ nc := Nat.one_le_cast.mpr hpc; linarith
        calc Real.log (2 * (nc : ℝ))
          _ ≤ Real.log ((9 * (Fintype.card n : ℝ) * (a / ε)) ^ (2 * S')) :=
              Real.log_le_log hpos_lhs h2N_le
          _ = (2 * (S' : ℝ)) * (Real.log (9 * (Fintype.card n : ℝ)) + Real.log (a / ε)) := by
              rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat,
                Real.log_mul (by positivity) (div_pos ha_pos hε0).ne']
          _ ≤ (2 * (S' : ℝ)) * (5 * Real.log (Fintype.card n) + a / ε) :=
              mul_le_mul_of_nonneg_left (add_le_add hlog_9N
                ((Real.log_le_sub_one_of_pos (div_pos ha_pos hε0)).trans (by linarith)))
                (by positivity)
          _ = 10 * (S' : ℝ) * Real.log (Fintype.card n) + 2 * (S' : ℝ) * a / ε := by ring
      have hlogN_nn : 0 ≤ Real.log (Fintype.card n) := Real.log_nonneg (by linarith)
      have hterm2 : Real.sqrt (2 * (S' : ℝ) * a / ε) = C2 * ε ^ (-(1 / 2 : ℝ)) := by
        dsimp only [C2]; rw [div_eq_mul_inv, Real.sqrt_mul (by positivity)]
        congr 1; rw [Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hε0.le]
      exact (Real.sqrt_le_sqrt hlog_bound).trans
        ((sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)).trans_eq
          (by dsimp only [maj, C1]; rw [hterm2]))
  have hint_le : ∫ ε in (0 : ℝ)..a, rowSqIntegrand Φ₀ t N ε ≤ ∫ ε in (0 : ℝ)..a, maj ε := by
    rw [intervalIntegral.integral_of_le ha_pos.le, intervalIntegral.integral_of_le ha_pos.le]
    exact setIntegral_mono_on hg_int.1 hmaj_int.1 measurableSet_Ioc hpt
  refine hint_le.trans_eq ?_
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul C2),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2))),
    show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num,
    Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero, sub_zero, smul_eq_mul,
    ← Real.sqrt_eq_rpow]
  have hC1 : a * C1 =
      2 * Real.sqrt 10 * β * K * Real.sqrt ((S' : ℝ) * Real.log (Fintype.card n)) := by
    dsimp only [a, C1]
    rw [show 10 * (S' : ℝ) * Real.log (Fintype.card n) =
      10 * ((S' : ℝ) * Real.log (Fintype.card n)) by ring, Real.sqrt_mul (by norm_num)]
    ring
  have hC2 : C2 * (Real.sqrt a / (1 / 2)) = 4 * Real.sqrt 2 * β * K * Real.sqrt S' := by
    dsimp only [C2]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two,
      mul_assoc (Real.sqrt 2 * Real.sqrt S'), div_eq_mul_inv, ← mul_assoc (Real.sqrt a),
      Real.mul_self_sqrt ha_pos.le]
    dsimp only [a]; ring
  rw [hC1, hC2]
private lemma dudley_piece_two_le [Fintype n] (hn : 2 ≤ Fintype.card n) {m S : ℕ}
    (hm : 2 ≤ m) (hS : 2 ≤ S) {Φ₀ : Matrix n n ℂ} {K : ℝ} (hK : 0 < K)
    (hΦ₀ : ∀ i j, ‖Φ₀ i j‖ ≤ K) (t : Fin m → n) {N : Finset (n → ℂ)}
    (hN : (N : Set (n → ℂ)) ⊆ complexSparseUnitBall S n) {β : ℝ} (hβ : 0 < β)
    (hN_norm : ∀ z ∈ N,
      (Real.sqrt m)⁻¹ * ‖WithLp.toLp 2 ((rowSampleMatrix Φ₀ t).mulVec z)‖ ≤ β) :
    let S' : ℕ := min S (Fintype.card n)
    (∫ ε in (2 * β * K)..(2 * β * K * Real.sqrt S'), rowSqIntegrand Φ₀ t N ε) ≤
      19 * β * K * Real.sqrt S' * Real.log S' *
        Real.sqrt (Real.log (Fintype.card n) * Real.log m) := by
  set S' : ℕ := min S (Fintype.card n)
  set a : ℝ := 2 * β * K
  set b : ℝ := 2 * β * K * Real.sqrt S'
  have hS'2 : 2 ≤ S' := le_min hS hn
  have hS'_pos : (0 : ℝ) < S' := Nat.cast_pos.mpr (by omega)
  have hsqrtS' : 1 ≤ Real.sqrt S' := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ S'))
  have ha_pos : 0 < a := by positivity
  have hab : a ≤ b := le_mul_of_one_le_right ha_pos.le hsqrtS'
  have hb_pos : 0 < b := ha_pos.trans_le hab
  have hg_int := intervalIntegrable_rowSqIntegrand Φ₀ t N ha_pos.le hab
  set C : ℝ := 38 * β * K * Real.sqrt S' * Real.sqrt (Real.log (Fintype.card n) * Real.log m)
  have hmaj_int : IntervalIntegrable (fun ε ↦ C * ε⁻¹) volume a b :=
    (intervalIntegral.intervalIntegrable_inv (fun x hx ↦ by
      rw [Set.uIcc_of_le hab] at hx; exact (ha_pos.trans_le hx.1).ne') continuousOn_id).const_mul C
  have hlog4 : ∀ q : ℕ, 2 ≤ q → Real.log (4 * (q : ℝ)) ≤ 3 * Real.log q := fun q hq ↦ by
    have hq2 : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hq
    have hpow : 4 * (q : ℝ) ≤ (q : ℝ) ^ 3 :=
      (by norm_num : 4 * (q : ℝ) = 2 ^ 2 * (q : ℝ)).le.trans
        ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_two hq2 2)
          (by positivity)).trans_eq (by ring))
    exact (Real.log_le_log (by positivity) hpow).trans_eq (by rw [Real.log_pow]; norm_num)
  have hpt : ∀ ε ∈ Set.Ioc a b, rowSqIntegrand Φ₀ t N ε ≤ C * ε⁻¹ := fun ε hε ↦ by
    have hε0 : 0 < ε := ha_pos.trans hε.1
    set u : ℝ := ε / (2 * β)
    have hu0 : 0 < u := div_pos hε0 (by positivity)
    have hu_le : u ≤ K * Real.sqrt (min S (Fintype.card n)) := by
      rw [← Nat.cast_min, div_le_iff₀ (by positivity : 0 < 2 * β)]
      linarith [hε.2, show b = K * Real.sqrt S' * (2 * β) by dsimp only [b]; ring]
    obtain ⟨F, hFN, hF_cov, hF_log⟩ := exists_maurey_internal_cover_rowMaxSeminorm
      (m_idx := Fin m) (by omega) (by simpa using (by omega : 1 ≤ m)) (by omega) hK
      (norm_rowSubmatrix_le hΦ₀ t) hN hu0 hu_le
    rw [Fintype.card_fin, ← Nat.cast_min] at hF_log
    set nc : ℕ := (Metric.coveringNumber (Real.toNNReal ε)
      (ProbabilityTheory.toEmpiricalL2 t '' (rowSqProfile Φ₀ '' (N : Set (n → ℂ))))).toNat
    have hcov_le : (nc : ℝ) ≤ F.card :=
      Nat.cast_le.mpr (coveringNumber_rowSqProfile_le (by omega) Φ₀ t hβ hN_norm hε0 hFN hF_cov)
    change Real.sqrt (Real.log (2 * (nc : ℝ))) ≤ C * ε⁻¹
    rcases Nat.eq_zero_or_pos nc with h0c | hpc
    · rw [h0c, Nat.cast_zero, mul_zero, Real.log_zero, Real.sqrt_zero]
      exact mul_nonneg (by positivity) (inv_nonneg.mpr hε0.le)
    · have hN2 : (2 : ℝ) ≤ Fintype.card n := Nat.ofNat_le_cast.mpr hn
      have hm2 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
      have hlogN_nn : 0 ≤ Real.log (Fintype.card n) := Real.log_nonneg (by linarith)
      have hlogm_nn : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
      have hlog_prod : Real.log (4 * (m : ℝ)) * Real.log (4 * (Fintype.card n : ℝ)) ≤
          (3 * Real.log m) * (3 * Real.log (Fintype.card n)) :=
        mul_le_mul (hlog4 m hm) (hlog4 (Fintype.card n) hn)
          (Real.log_nonneg (by linarith)) (by positivity)
      have hpos_lhs : 0 < 2 * (nc : ℝ) := by
        have : (1 : ℝ) ≤ nc := Nat.one_le_cast.mpr hpc; linarith
      have hlog_le : Real.log (2 * (nc : ℝ)) ≤ (C * ε⁻¹) ^ 2 := by
        calc Real.log (2 * (nc : ℝ))
          _ ≤ Real.log (2 * (F.card : ℝ)) :=
              Real.log_le_log hpos_lhs (mul_le_mul_of_nonneg_left hcov_le zero_le_two)
          _ ≤ 38 * (K ^ 2 * (S' : ℝ) * (Real.log (4 * m) *
                Real.log (4 * Fintype.card n)) / u ^ 2) := by
              simpa only [mul_assoc] using hF_log
          _ ≤ 38 * (K ^ 2 * (S' : ℝ) * ((3 * Real.log m) *
                (3 * Real.log (Fintype.card n))) / u ^ 2) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlog_prod (by positivity)) (sq_nonneg u)) (by norm_num)
          _ = 1368 * β ^ 2 * K ^ 2 * (S' : ℝ) * (Real.log (Fintype.card n) * Real.log m) *
                (ε⁻¹) ^ 2 := by dsimp only [u]; field_simp [hε0.ne', hβ.ne']; ring
          _ ≤ (C * ε⁻¹) ^ 2 := by
              dsimp only [C]
              rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hS'_pos.le,
                Real.sq_sqrt (mul_nonneg hlogN_nn hlogm_nn)]
              nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg β) (sq_nonneg K))
                hS'_pos.le) (mul_nonneg hlogN_nn hlogm_nn), sq_nonneg ε⁻¹]
      exact (Real.sqrt_le_sqrt hlog_le).trans_eq
        (Real.sqrt_sq (mul_nonneg (by positivity) (inv_nonneg.mpr hε0.le)))
  have hint_le : ∫ ε in a..b, rowSqIntegrand Φ₀ t N ε ≤ ∫ ε in a..b, C * ε⁻¹ := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact setIntegral_mono_on hg_int.1 hmaj_int.1 measurableSet_Ioc hpt
  exact hint_le.trans_eq (by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha_pos hb_pos,
      show b / a = Real.sqrt S' by dsimp only [a, b]; field_simp [ha_pos.ne'],
      Real.log_sqrt hS'_pos.le]
    dsimp only [C]; ring)
private lemma dudley_piece_three_le [Fintype n] {m S : ℕ} (hm : 0 < m)
    {Φ₀ : Matrix n n ℂ} {K : ℝ} (hK : 0 < K) (hΦ₀ : ∀ i j, ‖Φ₀ i j‖ ≤ K) (t : Fin m → n)
    {N : Finset (n → ℂ)} (h0 : 0 ∈ N) (hN : (N : Set (n → ℂ)) ⊆ complexSparseUnitBall S n)
    {β : ℝ} (hβ : 0 < β) (hN_norm : ∀ z ∈ N,
      (Real.sqrt m)⁻¹ * ‖WithLp.toLp 2 ((rowSampleMatrix Φ₀ t).mulVec z)‖ ≤ β) :
    let S' : ℕ := min S (Fintype.card n)
    (∫ ε in (2 * β * K * Real.sqrt S')..(4 * β * K * Real.sqrt S'),
        rowSqIntegrand Φ₀ t N ε) ≤
      2 * β * K * Real.sqrt S' := by
  set S' : ℕ := min S (Fintype.card n)
  set b : ℝ := 2 * β * K * Real.sqrt S'
  set D : ℝ := 4 * β * K * Real.sqrt S'
  have hb_nn : 0 ≤ b := by positivity
  have hbD : b ≤ D := by dsimp only [b, D]; linarith [hb_nn]
  have hg_int := intervalIntegrable_rowSqIntegrand Φ₀ t N hb_nn hbD
  have hpt : ∀ ε ∈ Set.Ioc b D, rowSqIntegrand Φ₀ t N ε ≤ 1 := fun ε hε ↦ by
    have hε0 : 0 < ε := lt_of_le_of_lt hb_nn hε.1
    have h0_sub : (({0} : Finset (n → ℂ)) : Set (n → ℂ)) ⊆ (N : Set (n → ℂ)) := by simpa using h0
    have h0_cov : ∀ x ∈ (N : Set (n → ℂ)), ∃ y ∈ ({0} : Finset (n → ℂ)),
        rowMaxSeminorm (rowSampleMatrix Φ₀ t) (x - y) ≤ ε / (2 * β) := fun x hx ↦ by
      refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      have hx_b := rowMaxSeminorm_le_of_mem_complexSparseUnitBall hK.le
        (norm_rowSubmatrix_le hΦ₀ t) (hN hx)
      rw [← Nat.cast_min] at hx_b; rw [sub_zero]
      refine hx_b.trans ?_
      rw [le_div_iff₀ (by positivity : 0 < 2 * β)]
      linarith [hε.1, show b = K * Real.sqrt S' * (2 * β) by dsimp only [b]; ring]
    set nc : ℕ := (Metric.coveringNumber (Real.toNNReal ε)
      (ProbabilityTheory.toEmpiricalL2 t '' (rowSqProfile Φ₀ '' (N : Set (n → ℂ))))).toNat
    have hcov1 : nc ≤ 1 := by
      simpa [nc] using coveringNumber_rowSqProfile_le hm Φ₀ t hβ hN_norm hε0 h0_sub h0_cov
    rcases Nat.eq_zero_or_pos nc with h0c | hpc
    · simp [rowSqIntegrand, nc, h0c]
    · have hc1 : nc = 1 := by omega
      simpa [rowSqIntegrand, nc, hc1] using Real.sqrt_le_one.mpr
        ((Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num))
  have hint_le : ∫ ε in b..D, rowSqIntegrand Φ₀ t N ε ≤ ∫ _ in b..D, (1 : ℝ) := by
    rw [intervalIntegral.integral_of_le hbD, intervalIntegral.integral_of_le hbD]
    exact setIntegral_mono_on hg_int.1 intervalIntegrable_const.1 measurableSet_Ioc hpt
  exact hint_le.trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; dsimp [b, D]; ring)
/-- Multiscale Dudley bound for `absEmpiricalRademacherComplexity` on `rowSqProfile Φ₀ '' N`
(set-image form, requiring no `DecidableEq` on `n → ℝ`). -/
theorem absEmpiricalRademacherComplexity_rowSqProfile_image_le [Fintype n]
    (hn : 2 ≤ Fintype.card n) {m S : ℕ} (hm : 2 ≤ m) (hS : 2 ≤ S) {Φ₀ : Matrix n n ℂ}
    {K : ℝ} (hK : 0 ≤ K) (hΦ₀ : ∀ i j, ‖Φ₀ i j‖ ≤ K) (t : Fin m → n) {N : Finset (n → ℂ)}
    (h0 : 0 ∈ N) (hN : (N : Set (n → ℂ)) ⊆ complexSparseUnitBall S n) {β : ℝ} (hβ : 0 < β)
    (hN_norm : ∀ z ∈ N,
      (Real.sqrt m)⁻¹ * ‖WithLp.toLp 2 ((rowSampleMatrix Φ₀ t).mulVec z)‖ ≤ β) :
    ProbabilityTheory.absEmpiricalRademacherComplexity
        (rowSqProfile Φ₀ '' (N : Set (n → ℂ))) t ≤
      1000 * β * (K * Real.sqrt S * Real.log S *
        Real.sqrt (Real.log (Fintype.card n) * Real.log m) / Real.sqrt m) := by
  classical
  rcases eq_or_lt_of_le hK with rfl | hK_pos
  · have hΦ₀_zero : Φ₀ = 0 := by ext i j; exact norm_le_zero_iff.mp (hΦ₀ i j)
    have himg : rowSqProfile Φ₀ '' (N : Set (n → ℂ)) = {(0 : n → ℝ)} := by
      ext f; simp only [Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, _, hfx⟩ ↦ by rw [← hfx, hΦ₀_zero]; ext i; simp,
        fun hf ↦ ⟨0, h0, by rw [hf, rowSqProfile_zero]⟩⟩
    rw [himg, ProbabilityTheory.absEmpiricalRademacherComplexity_def]; simp
  · set S' : ℕ := min S (Fintype.card n)
    set a : ℝ := 2 * β * K
    set b : ℝ := 2 * β * K * Real.sqrt S'
    set D : ℝ := 4 * β * K * Real.sqrt S'
    have h0a : 0 ≤ a := by positivity
    have hS'1 : 1 ≤ Real.sqrt S' := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ min S (Fintype.card n)))
    have hab : a ≤ b := le_mul_of_one_le_right h0a hS'1
    have hbD : b ≤ D := by dsimp only [b, D]; linarith [show 0 ≤ b by positivity]
    have h0D : 0 ≤ D := h0a.trans (hab.trans hbD)
    let ℱ : Finset (n → ℝ) := N.image (rowSqProfile Φ₀)
    have hℱ_coe : (ℱ : Set (n → ℝ)) = rowSqProfile Φ₀ '' (N : Set (n → ℂ)) := Finset.coe_image
    have h0_ℱ : (0 : n → ℝ) ∈ ℱ := by
      simpa only [rowSqProfile_zero] using Finset.mem_image_of_mem (rowSqProfile Φ₀) h0
    have hdiam : ∀ f ∈ ℱ, ∀ g ∈ ℱ, ProbabilityTheory.empiricalL2Dist t f g ≤ D := by
      intro f hf g hg
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hg
      refine (empiricalL2Dist_rowSqProfile_le (by omega) Φ₀ t hβ.le hN_norm hx hy).trans ?_
      have hx_b := rowMaxSeminorm_le_of_mem_complexSparseUnitBall hK_pos.le
        (norm_rowSubmatrix_le hΦ₀ t) (hN hx)
      have hy_b := rowMaxSeminorm_le_of_mem_complexSparseUnitBall hK_pos.le
        (norm_rowSubmatrix_le hΦ₀ t) (hN hy)
      rw [← Nat.cast_min] at hx_b hy_b
      have hxy : rowMaxSeminorm (rowSampleMatrix Φ₀ t) (x - y) ≤ 2 * K * Real.sqrt S' :=
        (rowMaxSeminorm_sub_le _ x y).trans (by linarith)
      exact (mul_le_mul_of_nonneg_left hxy (by positivity)).trans_eq (by dsimp only [D]; ring)
    have hne_m : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
    have hchain :=
      ProbabilityTheory.absEmpiricalRademacherComplexity_finset_le_absDudleyEntropyIntegral
        t h0_ℱ h0D hdiam
    rw [hℱ_coe, Fintype.card_fin,
      ProbabilityTheory.absDudleyEntropyIntegral_eq_intervalIntegral h0D] at hchain
    have hg0a := intervalIntegrable_rowSqIntegrand Φ₀ t N le_rfl h0a
    have hgab := intervalIntegrable_rowSqIntegrand Φ₀ t N h0a hab
    have hgbD := intervalIntegrable_rowSqIntegrand Φ₀ t N (h0a.trans hab) hbD
    have hsplit : ∫ ε in (0 : ℝ)..D, rowSqIntegrand Φ₀ t N ε =
        (∫ ε in (0 : ℝ)..a, rowSqIntegrand Φ₀ t N ε) +
          (∫ ε in a..b, rowSqIntegrand Φ₀ t N ε) +
          ∫ ε in b..D, rowSqIntegrand Φ₀ t N ε := by
      linarith [intervalIntegral.integral_add_adjacent_intervals hg0a hgab,
        intervalIntegral.integral_add_adjacent_intervals (hg0a.trans hgab) hgbD]
    have hp1 := dudley_piece_one_le hn (by omega) hS hK_pos hΦ₀ t hN hβ hN_norm
    have hp2 := dudley_piece_two_le hn hm hS hK_pos hΦ₀ t hN hβ hN_norm
    have hp3 := dudley_piece_three_le (by omega) hK_pos hΦ₀ t h0 hN hβ hN_norm
    have hhalf_S : (1 / 2 : ℝ) ≤ Real.log S :=
      half_lt_log_two.le.trans (Real.log_le_log zero_lt_two (Nat.ofNat_le_cast.mpr hS))
    have hhalf_N : (1 / 2 : ℝ) ≤ Real.log (Fintype.card n) :=
      half_lt_log_two.le.trans (Real.log_le_log zero_lt_two (Nat.ofNat_le_cast.mpr hn))
    have hhalf_m : (1 / 2 : ℝ) ≤ Real.log m :=
      half_lt_log_two.le.trans (Real.log_le_log zero_lt_two (Nat.ofNat_le_cast.mpr hm))
    have h1_logS : 1 ≤ 2 * Real.log S := by linarith
    have h1_sqrtNm : 1 ≤ 2 * Real.sqrt (Real.log (Fintype.card n) * Real.log m) := by
      have hsq := le_of_sq_le_sq_nonneg (Real.sqrt_nonneg _)
        ((by nlinarith : (1 / 2 : ℝ) ^ 2 ≤ Real.log (Fintype.card n) * Real.log m).trans_eq
          (Real.sq_sqrt (by positivity)).symm)
      linarith
    have hsqrtN_le : Real.sqrt (Real.log (Fintype.card n)) ≤
        Real.sqrt 2 * Real.sqrt (Real.log (Fintype.card n) * Real.log m) :=
      (Real.sqrt_le_sqrt (by nlinarith : Real.log (Fintype.card n) ≤
        2 * (Real.log (Fintype.card n) * Real.log m))).trans_eq (Real.sqrt_mul zero_le_two _)
    have hsqrtS'_le : Real.sqrt S' ≤ Real.sqrt S :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (min_le_left _ _))
    have hlogS'_le : Real.log S' ≤ Real.log S :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < S')) (Nat.cast_le.mpr (min_le_left _ _))
    set Λ : ℝ := β * K * Real.sqrt S * Real.log S *
      Real.sqrt (Real.log (Fintype.card n) * Real.log m)
    have hbase : β * K * Real.sqrt S' ≤ 4 * Λ := by
      calc β * K * Real.sqrt S'
        _ ≤ β * K * Real.sqrt S := by gcongr
        _ ≤ β * K * Real.sqrt S * (2 * Real.log S) :=
            le_mul_of_one_le_right (by positivity) h1_logS
        _ ≤ β * K * Real.sqrt S * (2 * Real.log S) *
              (2 * Real.sqrt (Real.log (Fintype.card n) * Real.log m)) :=
            le_mul_of_one_le_right (by positivity) h1_sqrtNm
        _ = 4 * Λ := by dsimp only [Λ]; ring
    have hb1a : 2 * Real.sqrt 10 * β * K * Real.sqrt ((S' : ℝ) * Real.log (Fintype.card n)) ≤
        20 * Λ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg S')]
      have h20 : Real.sqrt 10 * Real.sqrt 2 ≤ 5 := by
        rw [← Real.sqrt_mul (by norm_num), show (10 : ℝ) * 2 = 20 by norm_num]
        exact le_of_sq_le_sq_nonneg (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
      have hlogNm_pos : 0 ≤ 2 * Real.sqrt 10 * β * K * Real.sqrt S *
          (Real.sqrt 2 * Real.sqrt (Real.log (Fintype.card n) * Real.log m)) := by positivity
      calc 2 * Real.sqrt 10 * β * K * (Real.sqrt S' * Real.sqrt (Real.log (Fintype.card n)))
        _ ≤ 2 * Real.sqrt 10 * β * K *
              (Real.sqrt S * (Real.sqrt 2 * Real.sqrt (Real.log (Fintype.card n) * Real.log m))) :=
            by gcongr
        _ ≤ 2 * Real.sqrt 10 * β * K *
              (Real.sqrt S * (2 * Real.log S) *
                (Real.sqrt 2 * Real.sqrt (Real.log (Fintype.card n) * Real.log m))) := by
            linarith [le_mul_of_one_le_right hlogNm_pos h1_logS,
              show 2 * Real.sqrt 10 * β * K * Real.sqrt S *
                  (Real.sqrt 2 * Real.sqrt (Real.log (Fintype.card n) * Real.log m)) *
                  (2 * Real.log S) =
                2 * Real.sqrt 10 * β * K * (Real.sqrt S * (2 * Real.log S) *
                  (Real.sqrt 2 * Real.sqrt (Real.log (Fintype.card n) * Real.log m))) by ring]
        _ = 4 * (Real.sqrt 10 * Real.sqrt 2) * Λ := by dsimp only [Λ]; ring
        _ ≤ 20 * Λ := by nlinarith [show 0 ≤ Λ by positivity]
    have hb1b : 4 * Real.sqrt 2 * β * K * Real.sqrt S' ≤ 24 * Λ := by
      have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 :=
        le_of_sq_le_sq_nonneg (by norm_num) (by rw [Real.sq_sqrt zero_le_two]; norm_num)
      nlinarith [hbase, Real.sqrt_nonneg 2, show 0 ≤ Λ by positivity]
    have hb2 : 19 * β * K * Real.sqrt S' * Real.log S' *
        Real.sqrt (Real.log (Fintype.card n) * Real.log m) ≤ 19 * Λ := by
      have hlogS'_nn : 0 ≤ Real.log S' :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ S'))
      have hsub : Real.sqrt S' * Real.log S' ≤ Real.sqrt S * Real.log S :=
        mul_le_mul hsqrtS'_le hlogS'_le hlogS'_nn (Real.sqrt_nonneg S)
      calc 19 * β * K * Real.sqrt S' * Real.log S' *
            Real.sqrt (Real.log (Fintype.card n) * Real.log m)
        _ = 19 * β * K * Real.sqrt (Real.log (Fintype.card n) * Real.log m) *
              (Real.sqrt S' * Real.log S') := by ring
        _ ≤ 19 * β * K * Real.sqrt (Real.log (Fintype.card n) * Real.log m) *
              (Real.sqrt S * Real.log S) := mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = 19 * Λ := by dsimp only [Λ]; ring
    have htot : ∫ ε in (0 : ℝ)..D, rowSqIntegrand Φ₀ t N ε ≤ 71 * Λ := by
      linarith [hsplit, hp1, hp2, hp3, hb1a, hb1b, hb2, hbase]
    have hsqrt_m_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    calc ProbabilityTheory.absEmpiricalRademacherComplexity
          (rowSqProfile Φ₀ '' (N : Set (n → ℂ))) t
      _ ≤ 12 / Real.sqrt m * ∫ ε in (0 : ℝ)..D, rowSqIntegrand Φ₀ t N ε := hchain
      _ ≤ 12 / Real.sqrt m * (71 * Λ) := mul_le_mul_of_nonneg_left htot (by positivity)
      _ ≤ 1000 * Λ / Real.sqrt m := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by linarith [show 0 ≤ Λ by positivity]) hsqrt_m_pos.le
      _ = 1000 * β * (K * Real.sqrt S * Real.log S *
            Real.sqrt (Real.log (Fintype.card n) * Real.log m) / Real.sqrt m) := by
          dsimp only [Λ]; ring
/-- Multiscale Dudley bound for `absEmpiricalRademacherComplexity` on `N.image (rowSqProfile Φ₀)`:
when $|n| \ge 2$, $m \ge 2$, $S \ge 2$, $\max_{i, j} \|\Phi_0(i, j)\| \le K$, $0 \in N \subseteq
D_{S, n}$, and $m^{-1/2} \|B z\|_2 \le \beta$ ($\beta > 0$) on $N$, the absolute empirical
Rademacher complexity is at most
$1000 \beta K \sqrt{S} \log(S) \sqrt{\log |n| \log m} / \sqrt{m}$. -/
theorem absEmpiricalRademacherComplexity_rowSqProfile_le [Fintype n] [DecidableEq (n → ℝ)]
    (hn : 2 ≤ Fintype.card n) {m S : ℕ} (hm : 2 ≤ m) (hS : 2 ≤ S) {Φ₀ : Matrix n n ℂ}
    {K : ℝ} (hK : 0 ≤ K) (hΦ₀ : ∀ i j, ‖Φ₀ i j‖ ≤ K) (t : Fin m → n) {N : Finset (n → ℂ)}
    (h0 : 0 ∈ N) (hN : (N : Set (n → ℂ)) ⊆ complexSparseUnitBall S n) {β : ℝ} (hβ : 0 < β)
    (hN_norm : ∀ z ∈ N,
      (Real.sqrt m)⁻¹ * ‖WithLp.toLp 2 ((rowSampleMatrix Φ₀ t).mulVec z)‖ ≤ β) :
    ProbabilityTheory.absEmpiricalRademacherComplexity
        ((N.image (rowSqProfile Φ₀) : Finset (n → ℝ)) : Set (n → ℝ)) t ≤
      1000 * β * (K * Real.sqrt S * Real.log S *
        Real.sqrt (Real.log (Fintype.card n) * Real.log m) / Real.sqrt m) := by
  rw [Finset.coe_image]
  exact absEmpiricalRademacherComplexity_rowSqProfile_image_le hn hm hS hK hΦ₀ t h0 hN hβ hN_norm

end DudleyRowProfile

/-! ### 4. Concrete Witnesses (under standard Lean axioms) -/

section Witnesses

/-- Positive witness (under standard Lean axioms): the $2 \times 2$ complex identity matrix
  satisfies
`IsComplexRestrictedIsometry` of every sparsity order $S$ with exact constant $\delta = 0$. -/
theorem isComplexRestrictedIsometry_one (S : ℕ) :
    IsComplexRestrictedIsometry (1 : Matrix (Fin 2) (Fin 2) ℂ) S 0 :=
  ⟨le_rfl, fun x _ ↦ by simp [one_mulVec]⟩
/-- Negative witness (under standard Lean axioms): the $2 \times 2$ zero matrix fails
  `IsComplexRestrictedIsometry` of
order $1$ at $\delta = 1 / 2$. -/
theorem not_isComplexRestrictedIsometry_zero :
    ¬ IsComplexRestrictedIsometry (0 : Matrix (Fin 2) (Fin 2) ℂ) 1 (1 / 2) := by
  intro h
  let e₀ : Fin 2 → ℂ := ![1, 0]
  have he₀_sp : IsComplexSparseVec 1 e₀ :=
    isComplexSparseVec_of_support_subset
      (complexSparseSupport_subset_iff.mpr fun j hj ↦ by
        fin_cases j
        · exact False.elim (hj (Finset.mem_singleton_self 0))
        · rfl) (by simp)
  have he₀_norm : ‖WithLp.toLp 2 e₀‖ ^ 2 = 1 := by
    rw [norm_toLp_two_sq, Fin.sum_univ_two]; simp [e₀]
  have h1 := (h.2 e₀ he₀_sp).1
  rw [zero_mulVec, WithLp.toLp_zero, norm_zero, he₀_norm] at h1
  norm_num at h1

end Witnesses

end Matrix
