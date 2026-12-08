module

public import PaperLib.Algebra.ClusterScattering.PolynomialExp
public import PaperLib.Algebra.ClusterScattering.ScatteringLift
public import Mathlib.Algebra.Order.Sub.Prod
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Multi-Index Convolutions and Truncated Weight-0 Operators `TruncOp1`

This file defines:
1. Multi-index degree `expDeg`, integer embedding `toIntVec`, coordinate box
   finsets `boxFinset`, degree-bounded finsets `degFinset`, and associative
   box-convolution reindexing (`sum_boxFinset_assoc`, `sum_boxFinset_symm`).
2. The `ℚ`-algebra `TruncOp1 B₀ L` of weight-0 formal operators truncated at
   degree `L`, together with nontriviality, nilpotency, `TruncOp1.exp`,
   `TruncOp1.log`, and their inversion, additivity, and conjugation identities.

## Main declarations

- `TauCeti.expDeg`, `TauCeti.toIntVec`, `TauCeti.boxFinset`, `TauCeti.degFinset`,
  `TauCeti.sum_boxFinset_assoc`, `TauCeti.sum_boxFinset_symm`
- `TauCeti.TruncOp1`, `TauCeti.TruncOp1.instZero`, `TauCeti.TruncOp1.instAdd`,
  `TauCeti.TruncOp1.instNeg`, `TauCeti.TruncOp1.instSub`, `TauCeti.TruncOp1.instSMul`,
  `TauCeti.TruncOp1.instOne`, `TauCeti.TruncOp1.instMul`, `TauCeti.TruncOp1.instAddCommGroup`,
  `TauCeti.TruncOp1.instRing`, `TauCeti.TruncOp1.instAlgebra`, `TauCeti.TruncOp1.instNontrivial`
- `TauCeti.TruncOp1.pow_apply_eq_zero_of_lt`, `TauCeti.TruncOp1.pow_succ_eq_zero`,
  `TauCeti.TruncOp1.exp`, `TauCeti.TruncOp1.log`, `TauCeti.TruncOp1.log_exp`,
  `TauCeti.TruncOp1.exp_log`, `TauCeti.TruncOp1.exp_add_of_commute`,
  `TauCeti.TruncOp1.log_conj`, `TauCeti.TruncOp1.exp_conj`
-/

@[expose] public section

namespace TauCeti

/-! ### Section 1: Multi-Index Degree, Box Finsets, and Associative Convolutions -/

section MultiIndex

/-- Total `ℕ`-degree `∑ i, n i` of an exponent vector `n : I → ℕ`. -/
def expDeg {I : Type*} [Fintype I] (n : I → ℕ) : ℕ :=
  ∑ i : I, n i

/-- Embed `I → ℕ` into `I → ℤ` coordinatewise. -/
def toIntVec {I : Type*} (n : I → ℕ) : I → ℤ :=
  fun i ↦ (n i : ℤ)

/-- Coordinatewise box `{a : I → ℕ | a ≤ n}`. -/
def boxFinset {I : Type*} [Fintype I] [DecidableEq I] (n : I → ℕ) : Finset (I → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (n i + 1)

/-- All exponent vectors `n : I → ℕ` with `expDeg n ≤ L`. -/
def degFinset {I : Type*} [Fintype I] [DecidableEq I] (L : ℕ) : Finset (I → ℕ) :=
  (Fintype.piFinset fun _ : I ↦ Finset.range (L + 1)).filter fun n ↦ expDeg n ≤ L

/-- Definitional expansion of `expDeg`. -/
theorem expDeg_def {I : Type*} [Fintype I] (n : I → ℕ) : expDeg n = ∑ i : I, n i := rfl

theorem natVec_sub_self {I : Type*} (n : I → ℕ) : n - n = 0 := by
  ext i; exact Nat.sub_self (n i)

theorem natVec_sub_zero {I : Type*} (n : I → ℕ) : n - 0 = n := by
  ext i; exact Nat.sub_zero (n i)

/-- Every `ℕ`-valued exponent vector is coordinatewise nonnegative. -/
theorem natVec_zero_le {I : Type*} (n : I → ℕ) : (0 : I → ℕ) ≤ n :=
  fun i ↦ Nat.zero_le (n i)

/-- Adding `a` and `n - a` recovers `n` whenever `a ≤ n` coordinatewise. -/
theorem natVec_add_sub_cancel {I : Type*} {a n : I → ℕ} (h : a ≤ n) : a + (n - a) = n := by
  ext i; exact Nat.add_sub_of_le (h i)

/-- Left cancellation of addition by coordinatewise `ℕ`-subtraction. -/
theorem natVec_add_sub_cancel_left {I : Type*} (a b : I → ℕ) : a + b - a = b := by
  ext i; exact Nat.add_sub_cancel_left (a i) (b i)

@[simp] theorem toIntVec_apply {I : Type*} (n : I → ℕ) (i : I) :
    toIntVec n i = (n i : ℤ) := rfl

@[simp] theorem toIntVec_zero {I : Type*} : toIntVec (0 : I → ℕ) = 0 := by
  ext i; simp

@[simp] theorem toIntVec_add {I : Type*} (a b : I → ℕ) :
    toIntVec (a + b) = toIntVec a + toIntVec b := by
  ext i; simp

/-- `toIntVec` preserves coordinatewise subtraction whenever `a ≤ n`. -/
theorem toIntVec_sub {I : Type*} {a n : I → ℕ} (h : a ≤ n) :
    toIntVec (n - a) = toIntVec n - toIntVec a := by
  ext i
  simp [Int.ofNat_sub (h i)]

@[simp] theorem toIntVec_single {I : Type*} [DecidableEq I] (k : I) (r : ℕ) :
    toIntVec (Pi.single k r) = Pi.single k (r : ℤ) := by
  ext i; by_cases h : i = k <;> simp [h]

/-- `toIntVec` commutes with `ℕ`-scalar multiplication. -/
theorem toIntVec_nsmul {I : Type*} (r : ℕ) (n : I → ℕ) :
    toIntVec (r • n) = (r : ℤ) • toIntVec n := by
  ext i; simp

@[simp] theorem expDeg_zero {I : Type*} [Fintype I] : expDeg (0 : I → ℕ) = 0 := by
  simp [expDeg_def]

@[simp] theorem expDeg_add {I : Type*} [Fintype I] (a b : I → ℕ) :
    expDeg (a + b) = expDeg a + expDeg b := by
  simp [expDeg_def, Finset.sum_add_distrib]

@[simp] theorem expDeg_single {I : Type*} [Fintype I] [DecidableEq I] (k : I) (r : ℕ) :
    expDeg (Pi.single k r) = r := by
  simp [expDeg_def, Pi.single_apply]

/-- `expDeg` scales linearly under `ℕ`-scalar multiplication. -/
theorem expDeg_nsmul {I : Type*} [Fintype I] (r : ℕ) (n : I → ℕ) :
    expDeg (r • n) = r * expDeg n := by
  simp [expDeg_def, Finset.mul_sum]

@[simp] theorem expDeg_eq_zero_iff {I : Type*} [Fintype I] {n : I → ℕ} :
    expDeg n = 0 ↔ n = 0 := by
  simp only [expDeg_def, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
  exact ⟨fun h ↦ funext h, fun h i ↦ by rw [h]; rfl⟩

/-- `expDeg n` is strictly positive if and only if `n ≠ 0`. -/
theorem expDeg_pos_iff {I : Type*} [Fintype I] {n : I → ℕ} :
    0 < expDeg n ↔ n ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, expDeg_eq_zero_iff]

/-- Monotonicity of `expDeg` with respect to coordinatewise order. -/
theorem expDeg_le_of_le {I : Type*} [Fintype I] {a n : I → ℕ} (h : a ≤ n) :
    expDeg a ≤ expDeg n :=
  Finset.sum_le_sum fun i _ ↦ h i

/-- Additivity `expDeg a + expDeg (n - a) = expDeg n` whenever `a ≤ n`. -/
theorem expDeg_add_sub {I : Type*} [Fintype I] {a n : I → ℕ} (h : a ≤ n) :
    expDeg a + expDeg (n - a) = expDeg n := by
  rw [← expDeg_add, natVec_add_sub_cancel h]

/-- Degree of a coordinatewise difference `n - a` when `a ≤ n`. -/
theorem expDeg_sub_of_le {I : Type*} [Fintype I] {a n : I → ℕ} (h : a ≤ n) :
    expDeg (n - a) = expDeg n - expDeg a := by
  have := expDeg_add_sub h
  omega

/-- For `a ≤ n`, the truncated difference `n - a` vanishes if and only if `a = n`. -/
theorem tsub_eq_zero_iff_eq_of_le {I : Type*} {a n : I → ℕ} (h : a ≤ n) :
    n - a = 0 ↔ a = n := by
  constructor
  · intro h0
    ext i
    have hi := congr_fun h0 i
    have hle : a i ≤ n i := h i
    simp only [Pi.sub_apply, Pi.zero_apply] at hi
    omega
  · rintro rfl; simp

@[simp] theorem mem_boxFinset {I : Type*} [Fintype I] [DecidableEq I] {a n : I → ℕ} :
    a ∈ boxFinset n ↔ a ≤ n := by
  simp only [boxFinset, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
  rfl

@[simp] theorem boxFinset_zero {I : Type*} [Fintype I] [DecidableEq I] :
    boxFinset (0 : I → ℕ) = {0} := by
  ext a
  simp only [mem_boxFinset, Finset.mem_singleton]
  constructor
  · intro h; ext i; exact Nat.le_zero.mp (h i)
  · rintro rfl; exact le_refl 0

@[simp] theorem mem_degFinset {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ} {n : I → ℕ} :
    n ∈ degFinset L ↔ expDeg n ≤ L := by
  simp only [degFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff, and_iff_right_iff_imp]
  intro hL i
  exact le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) hL

/-- Associative reindexing of iterated box sums on `I → ℕ`. -/
theorem sum_boxFinset_assoc {I : Type*} [Fintype I] [DecidableEq I]
    {M : Type*} [AddCommMonoid M] (n : I → ℕ)
    (F : (I → ℕ) → (I → ℕ) → (I → ℕ) → M) :
    ∑ a ∈ boxFinset n, ∑ b ∈ boxFinset (n - a), F a b (n - a - b) =
      ∑ c ∈ boxFinset n, ∑ a ∈ boxFinset c, F a (c - a) (n - c) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun s _ ↦ ⟨s.1 + s.2, s.1⟩) ?_ ?_ ?_ ?_
  · intro ⟨a, b⟩ hs
    simp only [Finset.mem_sigma, mem_boxFinset] at hs ⊢
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have h1 : a i ≤ n i := hs.1 i
      have h2 : b i ≤ n i - a i := hs.2 i
      simp only [Pi.add_apply]; omega
    · simp only [Pi.add_apply]; omega
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨hadd, ha⟩ := heq
    subst ha
    have hb : b₁ = b₂ := by
      ext i
      have := congr_fun hadd i
      simp only [Pi.add_apply] at this
      omega
    subst hb; rfl
  · intro ⟨c, a⟩ hca
    simp only [Finset.mem_sigma, mem_boxFinset] at hca
    refine ⟨⟨a, c - a⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, mem_boxFinset]
      refine ⟨le_trans hca.2 hca.1, fun i ↦ ?_⟩
      have h1 : c i ≤ n i := hca.1 i
      have h2 : a i ≤ c i := hca.2 i
      simp only [Pi.sub_apply]; omega
    · simp [natVec_add_sub_cancel hca.2]
  · intro ⟨a, b⟩ _
    have h1 : a + b - a = b := natVec_add_sub_cancel_left a b
    have h2 : n - a - b = n - (a + b) := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply]; exact Nat.sub_sub (n i) (a i) (b i)
    dsimp only
    rw [h1, h2]

/-- Complementary reindexing `a ↦ n - a` on `boxFinset n`. -/
theorem sum_boxFinset_symm {I : Type*} [Fintype I] [DecidableEq I]
    {M : Type*} [AddCommMonoid M] (n : I → ℕ) (F : (I → ℕ) → (I → ℕ) → M) :
    ∑ a ∈ boxFinset n, F a (n - a) = ∑ a ∈ boxFinset n, F (n - a) a := by
  refine Finset.sum_bij (fun a _ ↦ n - a) ?_ ?_ ?_ ?_
  · intro a _
    rw [mem_boxFinset]
    intro i; simp
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [mem_boxFinset] at ha₁ ha₂
    ext i
    have h1 : a₁ i ≤ n i := ha₁ i
    have h2 : a₂ i ≤ n i := ha₂ i
    have h3 := congr_fun heq i
    simp only [Pi.sub_apply] at h3
    omega
  · intro b hb
    rw [mem_boxFinset] at hb
    refine ⟨n - b, ?_, ?_⟩
    · rw [mem_boxFinset]; intro i; simp
    · ext i; have h1 : b i ≤ n i := hb i; simp only [Pi.sub_apply]; omega
  · intro a ha
    rw [mem_boxFinset] at ha
    have hsub : n - (n - a) = a := by
      ext i; have h1 : a i ≤ n i := ha i; simp only [Pi.sub_apply]; omega
    rw [hsub]

end MultiIndex

/-! ### Section 2: Weight-0 Truncated Formal Operators `TruncOp1` -/

section TruncOp1Section

/-- Weight-0 formal operators truncated at degree `L`, representing linear maps
`z^m ↦ ∑_{|n| ≤ L} A(n, m) z^{m + p*(n)} t^n`. -/
@[ext]
structure TruncOp1 {I : Type*} [Fintype I] (B₀ : Matrix I I ℤ) (L : ℕ) where
  /-- Coefficient function `A(n, m)` of `z^{m + p*(n)} t^n` in `A(z^m)`. -/
  toFun : (I → ℕ) → (I → ℤ) → ℚ
  /-- Truncation invariant: all coefficients at exponent degree strictly greater than `L` vanish. -/
  zero_of_gt : ∀ n m, L < expDeg n → toFun n m = 0

namespace TruncOp1

open PaperLib.Algebra.ClusterScattering

variable {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ}

/-- Zero operator in `TruncOp1 B₀ L`, with identically zero coefficients. -/
instance instZero : Zero (TruncOp1 B₀ L) :=
  ⟨⟨fun _ _ ↦ 0, fun _ _ _ ↦ rfl⟩⟩

/-- Pointwise addition of truncated formal operators in `TruncOp1 B₀ L`. -/
instance instAdd : Add (TruncOp1 B₀ L) :=
  ⟨fun A B ↦ ⟨fun n m ↦ A.toFun n m + B.toFun n m,
    fun n m h ↦ by rw [A.zero_of_gt n m h, B.zero_of_gt n m h, add_zero]⟩⟩

/-- Pointwise negation of truncated formal operators in `TruncOp1 B₀ L`. -/
instance instNeg : Neg (TruncOp1 B₀ L) :=
  ⟨fun A ↦ ⟨fun n m ↦ -A.toFun n m, fun n m h ↦ by rw [A.zero_of_gt n m h, neg_zero]⟩⟩

/-- Pointwise subtraction of truncated formal operators in `TruncOp1 B₀ L`. -/
instance instSub : Sub (TruncOp1 B₀ L) :=
  ⟨fun A B ↦ ⟨fun n m ↦ A.toFun n m - B.toFun n m,
    fun n m h ↦ by rw [A.zero_of_gt n m h, B.zero_of_gt n m h, sub_zero]⟩⟩

/-- Pointwise `ℚ`-scalar multiplication on `TruncOp1 B₀ L`. -/
instance instSMul : SMul ℚ (TruncOp1 B₀ L) :=
  ⟨fun q A ↦ ⟨fun n m ↦ q * A.toFun n m, fun n m h ↦ by rw [A.zero_of_gt n m h, mul_zero]⟩⟩

/-- Identity operator `1` in `TruncOp1 B₀ L`, equal to `1` at exponent `0` and `0` elsewhere. -/
instance instOne : One (TruncOp1 B₀ L) :=
  ⟨⟨fun n _ ↦ if n = 0 then 1 else 0, fun n _ h ↦ by
    have hn : n ≠ 0 := expDeg_pos_iff.mp (by omega)
    simp [hn]⟩⟩

/-- Composition `(A * B)(z^m) = A(B(z^m))` in `TruncOp1 B₀ L`. -/
instance instMul [DecidableEq I] : Mul (TruncOp1 B₀ L) :=
  ⟨fun A B ↦ ⟨fun n m ↦
      if expDeg n ≤ L then
        ∑ a ∈ boxFinset n, B.toFun a m * A.toFun (n - a) (m + pStar B₀ (toIntVec a))
      else 0,
    fun n _ h ↦ by simp [not_le.mpr h]⟩⟩

@[simp] theorem zero_apply (n : I → ℕ) (m : I → ℤ) :
    (0 : TruncOp1 B₀ L).toFun n m = 0 := rfl

@[simp] theorem add_apply (A B : TruncOp1 B₀ L) (n : I → ℕ) (m : I → ℤ) :
    (A + B).toFun n m = A.toFun n m + B.toFun n m := rfl

@[simp] theorem neg_apply (A : TruncOp1 B₀ L) (n : I → ℕ) (m : I → ℤ) :
    (-A).toFun n m = -A.toFun n m := rfl

@[simp] theorem sub_apply (A B : TruncOp1 B₀ L) (n : I → ℕ) (m : I → ℤ) :
    (A - B).toFun n m = A.toFun n m - B.toFun n m := rfl

@[simp] theorem smul_apply (q : ℚ) (A : TruncOp1 B₀ L) (n : I → ℕ) (m : I → ℤ) :
    (q • A).toFun n m = q * A.toFun n m := rfl

@[simp] theorem one_apply (n : I → ℕ) (m : I → ℤ) :
    (1 : TruncOp1 B₀ L).toFun n m = if n = 0 then 1 else 0 := rfl

@[simp] theorem mul_apply [DecidableEq I] (A B : TruncOp1 B₀ L) (n : I → ℕ) (m : I → ℤ) :
    (A * B).toFun n m =
      if expDeg n ≤ L then
        ∑ a ∈ boxFinset n, B.toFun a m * A.toFun (n - a) (m + pStar B₀ (toIntVec a))
      else 0 := rfl

/-- Pointwise additive commutative group structure on `TruncOp1 B₀ L`. -/
instance instAddCommGroup : AddCommGroup (TruncOp1 B₀ L) where
  add_assoc A B C := by ext n m; exact add_assoc _ _ _
  zero_add A := by ext n m; exact zero_add _
  add_zero A := by ext n m; exact add_zero _
  add_comm A B := by ext n m; exact add_comm _ _
  neg_add_cancel A := by ext n m; exact neg_add_cancel _
  sub_eq_add_neg A B := by ext n m; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Associative unital ring structure on `TruncOp1 B₀ L` under truncated operator composition. -/
instance instRing [DecidableEq I] : Ring (TruncOp1 B₀ L) where
  mul_assoc A B C := by
    ext n m
    by_cases hL : expDeg n ≤ L
    · simp only [mul_apply, hL, ↓reduceIte]
      have hLHS : ∑ a ∈ boxFinset n, C.toFun a m *
          (if expDeg (n - a) ≤ L then
            ∑ b ∈ boxFinset (n - a), B.toFun b (m + pStar B₀ (toIntVec a)) *
              A.toFun (n - a - b) (m + pStar B₀ (toIntVec a) + pStar B₀ (toIntVec b))
          else 0) =
          ∑ a ∈ boxFinset n, ∑ b ∈ boxFinset (n - a),
            C.toFun a m * B.toFun b (m + pStar B₀ (toIntVec a)) *
              A.toFun (n - a - b) (m + pStar B₀ (toIntVec (a + b))) := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have han : a ≤ n := mem_boxFinset.mp ha
        have hsub : expDeg (n - a) ≤ L := le_trans (by rw [expDeg_sub_of_le han]; omega) hL
        simp only [hsub, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [toIntVec_add, pStar_add, add_assoc, mul_assoc]
      have hRHS : ∑ c ∈ boxFinset n,
          (if expDeg c ≤ L then
            ∑ a ∈ boxFinset c, C.toFun a m * B.toFun (c - a) (m + pStar B₀ (toIntVec a))
          else 0) * A.toFun (n - c) (m + pStar B₀ (toIntVec c)) =
          ∑ c ∈ boxFinset n, ∑ a ∈ boxFinset c,
            C.toFun a m * B.toFun (c - a) (m + pStar B₀ (toIntVec a)) *
              A.toFun (n - c) (m + pStar B₀ (toIntVec c)) := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hcL : expDeg c ≤ L := le_trans (expDeg_le_of_le (mem_boxFinset.mp hc)) hL
        simp only [hcL, ↓reduceIte, Finset.sum_mul]
      rw [hLHS, hRHS]
      have h := sum_boxFinset_assoc n (fun a b d ↦
        C.toFun a m * B.toFun b (m + pStar B₀ (toIntVec a)) *
          A.toFun d (m + pStar B₀ (toIntVec (a + b))))
      rw [h]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_
      rw [natVec_add_sub_cancel (mem_boxFinset.mp ha)]
    · simp [hL]
  one_mul A := by
    ext n m
    by_cases hL : expDeg n ≤ L
    · simp only [mul_apply, one_apply, hL, ↓reduceIte]
      rw [Finset.sum_eq_single n]
      · simp
      · intro a ha han
        have hne : n - a ≠ 0 := mt (tsub_eq_zero_iff_eq_of_le (mem_boxFinset.mp ha)).mp han
        simp [hne]
      · intro h; exact absurd (mem_boxFinset.mpr (le_refl n)) h
    · simp [hL, A.zero_of_gt n m (Nat.lt_of_not_ge hL)]
  mul_one A := by
    ext n m
    by_cases hL : expDeg n ≤ L
    · simp only [mul_apply, one_apply, hL, ↓reduceIte]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro a _ ha0; simp [ha0]
      · intro h; exact absurd (mem_boxFinset.mpr (natVec_zero_le n)) h
    · simp [hL, A.zero_of_gt n m (Nat.lt_of_not_ge hL)]
  left_distrib A B C := by
    ext n m
    by_cases hL : expDeg n ≤ L
    · simp only [mul_apply, add_apply, hL, ↓reduceIte, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    · simp [hL]
  right_distrib A B C := by
    ext n m
    by_cases hL : expDeg n ≤ L
    · simp only [mul_apply, add_apply, hL, ↓reduceIte, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    · simp [hL]
  zero_mul A := by ext n m; simp
  mul_zero A := by ext n m; simp

/-- `ℚ`-algebra structure on `TruncOp1 B₀ L` via scalar multiples of the identity operator. -/
instance instAlgebra [DecidableEq I] : Algebra ℚ (TruncOp1 B₀ L) where
  algebraMap :=
    { toFun := fun q ↦ q • (1 : TruncOp1 B₀ L)
      map_one' := by ext n m; simp
      map_mul' := fun q₁ q₂ ↦ by
        ext n m
        by_cases hn : n = 0
        · subst hn; simp [mul_comm]
        · by_cases hL : expDeg n ≤ L
          · simp only [mul_apply, smul_apply, one_apply, hn, hL, ↓reduceIte, mul_zero]
            symm
            refine Finset.sum_eq_zero fun a _ ↦ ?_
            by_cases ha0 : a = 0
            · subst ha0; simp [hn]
            · simp [ha0]
          · simp [hL, hn]
      map_zero' := by ext n m; simp
      map_add' := fun q₁ q₂ ↦ by
        ext n m
        by_cases hn : n = 0 <;> simp [hn] }
  commutes' q A := by
    ext n m
    by_cases hL : expDeg n ≤ L
    · simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_apply, smul_apply,
        one_apply, hL, ↓reduceIte]
      rw [Finset.sum_eq_single n, Finset.sum_eq_single 0]
      · simp [mul_comm]
      · intro a _ ha0; simp [ha0]
      · intro h; exact absurd (mem_boxFinset.mpr (natVec_zero_le n)) h
      · intro a ha han
        have hne : n - a ≠ 0 := mt (tsub_eq_zero_iff_eq_of_le (mem_boxFinset.mp ha)).mp han
        simp [hne]
      · intro h; exact absurd (mem_boxFinset.mpr (le_refl n)) h
    · simp [hL]
  smul_def' q A := by
    ext n m
    by_cases hL : expDeg n ≤ L
    · simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_apply, smul_apply,
        one_apply, hL, ↓reduceIte]
      rw [Finset.sum_eq_single n]
      · simp [mul_comm]
      · intro a ha han
        have hne : n - a ≠ 0 := mt (tsub_eq_zero_iff_eq_of_le (mem_boxFinset.mp ha)).mp han
        simp [hne]
      · intro h; exact absurd (mem_boxFinset.mpr (le_refl n)) h
    · simp [hL, A.zero_of_gt n m (Nat.lt_of_not_ge hL)]

/-- `TruncOp1 B₀ L` is nontrivial: `1 ≠ 0` since their degree-`0` coefficients at `m = 0` are
`1` and `0` in `ℚ`. -/
instance instNontrivial : Nontrivial (TruncOp1 B₀ L) :=
  ⟨⟨1, 0, fun h ↦ by
    have h0 := congrArg (fun A : TruncOp1 B₀ L ↦ A.toFun 0 0) h
    simp at h0⟩⟩

@[simp] theorem sum_apply {α : Type*} (s : Finset α) (f : α → TruncOp1 B₀ L)
    (n : I → ℕ) (m : I → ℤ) :
    (∑ x ∈ s, f x).toFun n m = ∑ x ∈ s, (f x).toFun n m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- If `A` has zero degree-`0` term, then `(A ^ r).toFun n m = 0` whenever `expDeg n < r`. -/
theorem pow_apply_eq_zero_of_lt [DecidableEq I] {A : TruncOp1 B₀ L}
    (h0 : ∀ m, A.toFun 0 m = 0) :
    ∀ r n m, expDeg n < r → (A ^ r).toFun n m = 0 := by
  intro r
  induction r with
  | zero => intro n _ h; omega
  | succ r ih =>
    intro n m hlt
    rw [pow_succ, mul_apply]
    split_ifs with hL
    · refine Finset.sum_eq_zero fun a ha ↦ ?_
      have han : a ≤ n := mem_boxFinset.mp ha
      by_cases ha0 : a = 0
      · subst ha0; rw [h0 m, zero_mul]
      · have hpos : 0 < expDeg a := expDeg_pos_iff.mpr ha0
        have hsub : expDeg (n - a) < r := by
          have := expDeg_add_sub han; omega
        rw [ih (n - a) _ hsub, mul_zero]
    · rfl

/-- Any operator `A : TruncOp1 B₀ L` vanishing at exponent `0` is nilpotent of order `L + 1`. -/
theorem pow_succ_eq_zero [DecidableEq I] {A : TruncOp1 B₀ L} (h0 : ∀ m, A.toFun 0 m = 0) :
    A ^ (L + 1) = 0 := by
  ext n m
  by_cases hL : expDeg n ≤ L
  · exact pow_apply_eq_zero_of_lt h0 (L + 1) n m (by omega)
  · exact (A ^ (L + 1)).zero_of_gt n m (Nat.lt_of_not_ge hL)

/-- Degree-`0` coefficient of a product `A * B` in `TruncOp1 B₀ L`. -/
theorem mul_apply_zero [DecidableEq I] (A B : TruncOp1 B₀ L) (m : I → ℤ) :
    (A * B).toFun 0 m = B.toFun 0 m * A.toFun 0 m := by
  simp

/-- Positive powers of an operator vanishing at exponent `0` also vanish at exponent `0`. -/
theorem pow_apply_zero [DecidableEq I] {A : TruncOp1 B₀ L} (h0 : ∀ m, A.toFun 0 m = 0)
    {r : ℕ} (hr : 1 ≤ r) (m : I → ℤ) :
    (A ^ r).toFun 0 m = 0 :=
  pow_apply_eq_zero_of_lt h0 r 0 m (by simp; omega)

/-- Truncated exponential on `TruncOp1 B₀ L`. -/
noncomputable def exp [DecidableEq I] (A : TruncOp1 B₀ L) : TruncOp1 B₀ L :=
  Polynomial.aeval A (expPoly L)

/-- Truncated logarithm `log(1 + (A - 1))` on `TruncOp1 B₀ L`. -/
noncomputable def log [DecidableEq I] (A : TruncOp1 B₀ L) : TruncOp1 B₀ L :=
  Polynomial.aeval (A - 1) (logPoly L)

/-- Definitional expansion of `TruncOp1.exp`. -/
theorem exp_def [DecidableEq I] (A : TruncOp1 B₀ L) :
    exp A = Polynomial.aeval A (expPoly L) := rfl

/-- Definitional expansion of `TruncOp1.log`. -/
theorem log_def [DecidableEq I] (A : TruncOp1 B₀ L) :
    log A = Polynomial.aeval (A - 1) (logPoly L) := rfl

@[simp] theorem exp_zero [DecidableEq I] : exp (0 : TruncOp1 B₀ L) = 1 := by
  simp only [exp_def, expPoly_def, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro r _ hr0
    rw [zero_pow hr0, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos L)) h

@[simp] theorem log_one [DecidableEq I] : log (1 : TruncOp1 B₀ L) = 0 := by
  simp only [log_def, sub_self, logPoly_def, map_sum, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X_pow]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hr0 : r ≠ 0 := by have := (Finset.mem_Ico.mp hr).1; omega
  rw [zero_pow hr0, mul_zero]

/-- If `A` vanishes at exponent `0`, then `exp A` has constant term `1`. -/
theorem exp_apply_zero [DecidableEq I] {A : TruncOp1 B₀ L}
    (h0 : ∀ m, A.toFun 0 m = 0) (m : I → ℤ) :
    (exp A).toFun 0 m = 1 := by
  simp only [exp_def, expPoly_def, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
    ← Algebra.smul_def, sum_apply, smul_apply]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro r _ hr0
    rw [pow_apply_zero h0 (Nat.pos_of_ne_zero hr0) m, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos L)) h

/-- If `A` has constant term `1`, then `log A` vanishes at exponent `0`. -/
theorem log_apply_zero [DecidableEq I] {A : TruncOp1 B₀ L}
    (h1 : ∀ m, A.toFun 0 m = 1) (m : I → ℤ) :
    (log A).toFun 0 m = 0 := by
  have h0 : ∀ m', (A - 1).toFun 0 m' = 0 := fun m' ↦ by simp [h1 m']
  simp only [log_def, logPoly_def, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
    ← Algebra.smul_def, sum_apply, smul_apply]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  rw [pow_apply_zero h0 (Finset.mem_Ico.mp hr).1 m, mul_zero]

/-- `log` is a left inverse to `exp` on operators vanishing at exponent `0`. -/
theorem log_exp [DecidableEq I] {A : TruncOp1 B₀ L} (h0 : ∀ m, A.toFun 0 m = 0) :
    log (exp A) = A := by
  rw [log_def, exp_def]
  have hcomp : Polynomial.aeval (Polynomial.aeval A (expPoly L) - 1) (logPoly L) =
      Polynomial.aeval A ((logPoly L).comp (expPoly L - 1)) := by
    rw [Polynomial.aeval_comp]; simp
  rw [hcomp, aeval_eq_of_polyModEq (pow_succ_eq_zero h0) (logPoly_comp_expPoly_sub_one L),
    Polynomial.aeval_X]

/-- `exp` is a left inverse to `log` on unipotent operators (constant term `1`). -/
theorem exp_log [DecidableEq I] {A : TruncOp1 B₀ L} (h1 : ∀ m, A.toFun 0 m = 1) :
    exp (log A) = A := by
  have h0 : ∀ m, (A - 1).toFun 0 m = 0 := fun m ↦ by simp [h1 m]
  rw [exp_def, log_def, ← Polynomial.aeval_comp,
    aeval_eq_of_polyModEq (pow_succ_eq_zero h0) (expPoly_comp_logPoly L)]
  simp

/-- Exponential homomorphism law `exp (A + B) = exp A * exp B` for commuting operators
vanishing at exponent `0`. -/
theorem exp_add_of_commute [DecidableEq I] {A B : TruncOp1 B₀ L}
    (hA : ∀ m, A.toFun 0 m = 0) (hB : ∀ m, B.toFun 0 m = 0) (hcomm : Commute A B) :
    exp (A + B) = exp A * exp B := by
  refine aeval_expPoly_add hcomm fun a b hab ↦ ?_
  ext n m
  by_cases hL : expDeg n ≤ L
  · simp only [mul_apply, zero_apply, hL, ↓reduceIte]
    refine Finset.sum_eq_zero fun c hc ↦ ?_
    have hcn : c ≤ n := mem_boxFinset.mp hc
    have hsum := expDeg_add_sub hcn
    by_cases h1 : expDeg c < b
    · rw [pow_apply_eq_zero_of_lt hB b c m h1, zero_mul]
    · have h2 : expDeg (n - c) < a := by omega
      rw [pow_apply_eq_zero_of_lt hA a (n - c) _ h2, mul_zero]
  · simp [hL]

/-- Conjugation by an invertible operator commutes with `TruncOp1.log`. -/
theorem log_conj [DecidableEq I] {g gInv A : TruncOp1 B₀ L}
    (h1 : g * gInv = 1) (h2 : gInv * g = 1) :
    log (g * A * gInv) = g * log A * gInv := by
  have hsub : g * A * gInv - 1 = g * (A - 1) * gInv := by
    calc
      g * A * gInv - 1 = g * A * gInv - g * gInv := by rw [h1]
      _ = g * (A - 1) * gInv := by rw [mul_sub, mul_one, sub_mul]
  rw [log_def, log_def, hsub, aeval_conj h1 h2]

/-- Conjugation by an invertible operator commutes with `TruncOp1.exp`. -/
theorem exp_conj [DecidableEq I] {g gInv A : TruncOp1 B₀ L}
    (h1 : g * gInv = 1) (h2 : gInv * g = 1) :
    exp (g * A * gInv) = g * exp A * gInv :=
  aeval_conj h1 h2 A (expPoly L)

end TruncOp1

end TruncOp1Section

end TauCeti
