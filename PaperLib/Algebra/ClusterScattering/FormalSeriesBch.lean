module

public import PaperLib.Algebra.ClusterScattering.TruncatedOperator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Power Series BCH Closure in `TruncOp1`

This module develops noncommutative formal power series `FpsOp B₀ L` with coefficients in the
truncated nilpotent operator algebra `TruncOp1 B₀ L`, proves the formal Duhamel derivative
identity for `exp(Z(t))`, and deduces the Baker–Campbell–Hausdorff closure theorem
`truncOp1_bch_mem`: if `imgL ⊆ TruncOp1 B₀ L` is a `ℚ`-submodule closed under commutator
`U * V - V * U`, and `A, B ∈ imgL` vanish at exponent `0`, then
`TruncOp1.log (TruncOp1.exp A * TruncOp1.exp B) ∈ imgL`.

## Main declarations

- `TauCeti.truncOp1_bch_mem`: Baker–Campbell–Hausdorff closure for commutator-closed
  `ℚ`-submodules of `TruncOp1 B₀ L` on elements vanishing at exponent `0`.
-/

@[expose] public section

namespace TauCeti

open PaperLib.Algebra.ClusterScattering

section FormalSeriesBchSection

private structure FpsOp {I : Type*} [Fintype I] (B₀ : Matrix I I ℤ) (L : ℕ) where
  coeff : ℕ → TruncOp1 B₀ L

private theorem FpsOp.ext {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ}
    {f g : FpsOp B₀ L} (h : ∀ k, f.coeff k = g.coeff k) : f = g := by
  cases f; cases g; congr; exact funext h

private instance instZeroFpsOp {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ} :
    Zero (FpsOp B₀ L) :=
  ⟨⟨fun _ ↦ 0⟩⟩

private instance instAddFpsOp {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ} :
    Add (FpsOp B₀ L) :=
  ⟨fun f g ↦ ⟨fun k ↦ f.coeff k + g.coeff k⟩⟩

private instance instNegFpsOp {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ} :
    Neg (FpsOp B₀ L) :=
  ⟨fun f ↦ ⟨fun k ↦ -f.coeff k⟩⟩

private instance instSubFpsOp {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ} :
    Sub (FpsOp B₀ L) :=
  ⟨fun f g ↦ ⟨fun k ↦ f.coeff k - g.coeff k⟩⟩

private instance instSMulFpsOp {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ} :
    SMul ℚ (FpsOp B₀ L) :=
  ⟨fun q f ↦ ⟨fun k ↦ q • f.coeff k⟩⟩

private instance instOneFpsOp {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ} :
    One (FpsOp B₀ L) :=
  ⟨⟨fun k ↦ if k = 0 then 1 else 0⟩⟩

private instance instMulFpsOp {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ} :
    Mul (FpsOp B₀ L) :=
  ⟨fun f g ↦ ⟨fun k ↦ ∑ i ∈ Finset.range (k + 1), f.coeff i * g.coeff (k - i)⟩⟩

@[simp] private theorem fps_zero_coeff {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (k : ℕ) : (0 : FpsOp B₀ L).coeff k = 0 := rfl

@[simp] private theorem fps_add_coeff {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (f g : FpsOp B₀ L) (k : ℕ) : (f + g).coeff k = f.coeff k + g.coeff k := rfl

@[simp] private theorem fps_neg_coeff {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (f : FpsOp B₀ L) (k : ℕ) : (-f).coeff k = -f.coeff k := rfl

@[simp] private theorem fps_sub_coeff {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (f g : FpsOp B₀ L) (k : ℕ) : (f - g).coeff k = f.coeff k - g.coeff k := rfl

@[simp] private theorem fps_smul_coeff {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (q : ℚ) (f : FpsOp B₀ L) (k : ℕ) : (q • f).coeff k = q • f.coeff k := rfl

@[simp] private theorem fps_one_coeff {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (k : ℕ) : (1 : FpsOp B₀ L).coeff k = if k = 0 then 1 else 0 := rfl

private theorem fps_mul_coeff {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (f g : FpsOp B₀ L) (k : ℕ) :
    (f * g).coeff k = ∑ i ∈ Finset.range (k + 1), f.coeff i * g.coeff (k - i) := rfl

private instance instAddCommGroupFpsOp {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ} :
    AddCommGroup (FpsOp B₀ L) where
  add_assoc _ _ _ := FpsOp.ext fun _ ↦ add_assoc _ _ _
  zero_add _ := FpsOp.ext fun _ ↦ zero_add _
  add_zero _ := FpsOp.ext fun _ ↦ add_zero _
  add_comm _ _ := FpsOp.ext fun _ ↦ add_comm _ _
  neg_add_cancel _ := FpsOp.ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := FpsOp.ext fun _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

private instance instRingFpsOp {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ} :
    Ring (FpsOp B₀ L) where
  mul_assoc f g h := FpsOp.ext fun k ↦ by
    simp only [fps_mul_coeff]
    have hL : ∑ i ∈ Finset.range (k + 1),
        (∑ j ∈ Finset.range (i + 1), f.coeff j * g.coeff (i - j)) * h.coeff (k - i) =
        ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (i + 1),
          f.coeff j * g.coeff (i - j) * h.coeff (k - i) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
    have hR : ∑ a ∈ Finset.range (k + 1),
        f.coeff a * (∑ b ∈ Finset.range (k - a + 1), g.coeff b * h.coeff (k - a - b)) =
        ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k - a + 1),
          f.coeff a * g.coeff b * h.coeff (k - a - b) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ ↦ (mul_assoc _ _ _).symm
    rw [hL, hR, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun s _ ↦ ⟨s.2, s.1 - s.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hs
      simp only [Finset.mem_sigma, Finset.mem_range] at hs ⊢; omega
    · intro ⟨i₁, j₁⟩ hs₁ ⟨i₂, j₂⟩ hs₂ heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hs₁ hs₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨rfl, hsub⟩
      have : i₁ = i₂ := by omega
      subst this; rfl
    · intro ⟨a, b⟩ ht
      simp only [Finset.mem_sigma, Finset.mem_range] at ht
      refine ⟨⟨a + b, a⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · simp
    · intro ⟨i, j⟩ hs
      simp only [Finset.mem_sigma, Finset.mem_range] at hs
      have hsub : k - j - (i - j) = k - i := by omega
      dsimp only
      rw [hsub]
  one_mul f := FpsOp.ext fun k ↦ by
    rw [fps_mul_coeff, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0; simp [hi0]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
  mul_one f := FpsOp.ext fun k ↦ by
    rw [fps_mul_coeff, Finset.sum_eq_single k]
    · simp
    · intro i hi hne
      have hsub : k - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
      simp [hsub]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h
  left_distrib f g h := FpsOp.ext fun k ↦ by
    simp only [fps_mul_coeff, fps_add_coeff, mul_add, Finset.sum_add_distrib]
  right_distrib f g h := FpsOp.ext fun k ↦ by
    simp only [fps_mul_coeff, fps_add_coeff, add_mul, Finset.sum_add_distrib]
  zero_mul f := FpsOp.ext fun k ↦ by simp [fps_mul_coeff]
  mul_zero f := FpsOp.ext fun k ↦ by simp [fps_mul_coeff]

private instance instAlgebraFpsOp {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ}
    {L : ℕ} : Algebra ℚ (FpsOp B₀ L) where
  algebraMap :=
    { toFun := fun q ↦ q • (1 : FpsOp B₀ L)
      map_one' := FpsOp.ext fun k ↦ by by_cases hk : k = 0 <;> simp [hk]
      map_mul' := fun q₁ q₂ ↦ FpsOp.ext fun k ↦ by
        rw [fps_smul_coeff, fps_one_coeff, fps_mul_coeff]
        by_cases hk : k = 0
        · subst hk
          simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, ↓reduceIte,
            fps_smul_coeff, fps_one_coeff, smul_mul_smul_comm, mul_one]
        · simp only [hk, ↓reduceIte, smul_zero]
          symm
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hi : i = 0
          · subst hi; simp [hk]
          · simp [hi]
      map_zero' := FpsOp.ext fun k ↦ by simp
      map_add' := fun q₁ q₂ ↦ FpsOp.ext fun k ↦ by by_cases hk : k = 0 <;> simp [hk, add_smul] }
  commutes' q f := FpsOp.ext fun k ↦ by
    rw [fps_mul_coeff, fps_mul_coeff, Finset.sum_eq_single 0, Finset.sum_eq_single k]
    · simp
    · intro i hi hne
      have hsub : k - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
      simp [hsub]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h
    · intro i _ hi0; simp [hi0]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h
  smul_def' q f := FpsOp.ext fun k ↦ by
    rw [fps_smul_coeff, fps_mul_coeff, Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0; simp [hi0]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h

private def fpsConst {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (A : TruncOp1 B₀ L) : FpsOp B₀ L :=
  ⟨fun k ↦ if k = 0 then A else 0⟩

private def fpsMon1 {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (A : TruncOp1 B₀ L) : FpsOp B₀ L :=
  ⟨fun k ↦ if k = 1 then A else 0⟩

private def fpsDeriv {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (f : FpsOp B₀ L) : FpsOp B₀ L :=
  ⟨fun k ↦ ((k + 1 : ℕ) : ℚ) • f.coeff (k + 1)⟩

private theorem fps_sum_coeff {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ} {α : Type*}
    (s : Finset α) (f : α → FpsOp B₀ L) (k : ℕ) :
    (∑ x ∈ s, f x).coeff k = ∑ x ∈ s, (f x).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, fps_add_coeff, ih]

private theorem fpsDeriv_add {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (f g : FpsOp B₀ L) : fpsDeriv (f + g) = fpsDeriv f + fpsDeriv g :=
  FpsOp.ext fun _ ↦ by ext _ _; simp [fpsDeriv, mul_add]

private theorem fpsDeriv_smul {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (q : ℚ) (f : FpsOp B₀ L) : fpsDeriv (q • f) = q • fpsDeriv f :=
  FpsOp.ext fun _ ↦ by ext _ _; simp [fpsDeriv, mul_left_comm]

private theorem fpsDeriv_sum {I : Type*} [Fintype I] {B₀ : Matrix I I ℤ} {L : ℕ}
    {α : Type*} (s : Finset α) (f : α → FpsOp B₀ L) :
    fpsDeriv (∑ x ∈ s, f x) = ∑ x ∈ s, fpsDeriv (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact FpsOp.ext fun _ ↦ by ext _ _; simp [fpsDeriv]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fpsDeriv_add, ih]

private theorem fpsDeriv_mul {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (f g : FpsOp B₀ L) :
    fpsDeriv (f * g) = fpsDeriv f * g + f * fpsDeriv g := by
  refine FpsOp.ext fun k ↦ ?_
  change ((k + 1 : ℕ) : ℚ) • (∑ i ∈ Finset.range (k + 2), f.coeff i * g.coeff (k + 1 - i)) =
    (∑ j ∈ Finset.range (k + 1), (((j + 1 : ℕ) : ℚ) • f.coeff (j + 1)) * g.coeff (k - j)) +
      ∑ i ∈ Finset.range (k + 1), f.coeff i * (((k - i + 1 : ℕ) : ℚ) • g.coeff (k - i + 1))
  rw [Finset.smul_sum]
  have hsplit : ∀ i ∈ Finset.range (k + 2),
      ((k + 1 : ℕ) : ℚ) • (f.coeff i * g.coeff (k + 1 - i)) =
        ((i : ℕ) : ℚ) • (f.coeff i * g.coeff (k + 1 - i)) +
          ((k + 1 - i : ℕ) : ℚ) • (f.coeff i * g.coeff (k + 1 - i)) := by
    intro i hi
    have hle : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hadd : ((k + 1 : ℕ) : ℚ) = (i : ℚ) + ((k + 1 - i : ℕ) : ℚ) := by
      exact_mod_cast (Nat.add_sub_of_le hle).symm
    rw [hadd, add_smul]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_assoc, Nat.add_sub_add_right]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hle : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : k + 1 - i = k - i + 1 := by omega
    rw [hsub, mul_smul_comm]

private theorem fpsDeriv_pow {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (Z : FpsOp B₀ L) (n : ℕ) :
    fpsDeriv (Z ^ n) = ∑ j ∈ Finset.range n, Z ^ j * fpsDeriv Z * Z ^ (n - 1 - j) := by
  induction n with
  | zero =>
    refine FpsOp.ext fun k ↦ ?_
    change ((k + 1 : ℕ) : ℚ) • (if k + 1 = 0 then (1 : TruncOp1 B₀ L) else 0) = 0
    simp
  | succ n ih =>
    rw [pow_succ, fpsDeriv_mul, ih, Finset.sum_mul, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < n := Finset.mem_range.mp hj
    have hsub : n - j = (n - 1 - j) + 1 := by omega
    rw [hsub, pow_succ, mul_assoc]

private theorem fps_deg_mul {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    {f g : FpsOp B₀ L} {a b : ℕ}
    (hf : ∀ k n m, expDeg n < a → (f.coeff k).toFun n m = 0)
    (hg : ∀ k n m, expDeg n < b → (g.coeff k).toFun n m = 0) :
    ∀ k n m, expDeg n < a + b → ((f * g).coeff k).toFun n m = 0 := by
  intro k n m hlt
  rw [fps_mul_coeff, TruncOp1.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [TruncOp1.mul_apply]
  split_ifs with hL
  · refine Finset.sum_eq_zero fun c hc ↦ ?_
    have hcn : c ≤ n := mem_boxFinset.mp hc
    have hsum := expDeg_add_sub hcn
    by_cases h1 : expDeg c < b
    · rw [hg (k - i) c m h1, zero_mul]
    · have h2 : expDeg (n - c) < a := by omega
      rw [hf i (n - c) _ h2, mul_zero]
  · rfl

private theorem fps_deg_pow {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    {Z : FpsOp B₀ L} (h0 : ∀ k m, (Z.coeff k).toFun 0 m = 0) :
    ∀ r k n m, expDeg n < r → ((Z ^ r).coeff k).toFun n m = 0 := by
  intro r
  induction r with
  | zero => intro _ _ _ h; omega
  | succ r ih =>
    have h1 : ∀ k n m, expDeg n < 1 → (Z.coeff k).toFun n m = 0 := by
      intro k n m hlt
      have hn0 : n = 0 := expDeg_eq_zero_iff.mp (by omega)
      subst hn0; exact h0 k m
    rw [pow_succ]
    exact fps_deg_mul ih h1

private theorem fps_pow_succ_eq_zero {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {L : ℕ} {Z : FpsOp B₀ L}
    (h0 : ∀ k m, (Z.coeff k).toFun 0 m = 0) : Z ^ (L + 1) = 0 := by
  refine FpsOp.ext fun k ↦ ?_
  ext n m
  by_cases hL : expDeg n ≤ L
  · exact fps_deg_pow h0 (L + 1) k n m (by omega)
  · exact ((Z ^ (L + 1)).coeff k).zero_of_gt n m (Nat.lt_of_not_ge hL)

private theorem fps_ad_iter {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (Z : FpsOp B₀ L) :
    ∀ k (W : FpsOp B₀ L),
      (fun U ↦ Z * U - U * Z)^[k] W =
        ∑ c ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ c * (Nat.choose k c : ℚ)) • (Z ^ (k - c) * W * Z ^ c) := by
  intro k
  induction k with
  | zero => intro W; simp
  | succ k ih =>
    intro W
    rw [Function.iterate_succ_apply', ih W]
    have hL : Z * (∑ c ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ c * (Nat.choose k c : ℚ)) • (Z ^ (k - c) * W * Z ^ c)) =
        ∑ c ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ c * (Nat.choose k c : ℚ)) • (Z ^ (k + 1 - c) * W * Z ^ c) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hcle : c ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      have hsub : k + 1 - c = (k - c) + 1 := by omega
      rw [mul_smul_comm, hsub, pow_succ', ← mul_assoc, ← mul_assoc]
    have hR : (∑ c ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ c * (Nat.choose k c : ℚ)) • (Z ^ (k - c) * W * Z ^ c)) * Z =
        ∑ c ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ c * (Nat.choose k c : ℚ)) • (Z ^ (k - c) * W * Z ^ (c + 1)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [smul_mul_assoc, mul_assoc, ← pow_succ]
    rw [hL, hR]
    have hsplit1 : ∑ c ∈ Finset.range (k + 2),
        ((-1 : ℚ) ^ c * (Nat.choose (k + 1) c : ℚ)) • (Z ^ (k + 1 - c) * W * Z ^ c) =
        Z ^ (k + 1) * W +
          ∑ j ∈ Finset.range k,
            ((-1 : ℚ) ^ (j + 1) * ((Nat.choose k j : ℚ) + (Nat.choose k (j + 1) : ℚ))) •
              (Z ^ (k - j) * W * Z ^ (j + 1)) +
          ((-1 : ℚ) ^ (k + 1)) • (W * Z ^ (k + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
        Nat.sub_self, Nat.choose_self, one_mul]
      have hmid : ∑ j ∈ Finset.range k,
            ((-1 : ℚ) ^ (j + 1) * (Nat.choose (k + 1) (j + 1) : ℚ)) •
              (Z ^ (k + 1 - (j + 1)) * W * Z ^ (j + 1)) =
          ∑ j ∈ Finset.range k,
            ((-1 : ℚ) ^ (j + 1) * ((Nat.choose k j : ℚ) + (Nat.choose k (j + 1) : ℚ))) •
              (Z ^ (k - j) * W * Z ^ (j + 1)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
      rw [hmid]; abel
    rw [hsplit1]
    have hL' : ∑ c ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ c * (Nat.choose k c : ℚ)) • (Z ^ (k + 1 - c) * W * Z ^ c) =
        Z ^ (k + 1) * W +
          ∑ j ∈ Finset.range k,
            ((-1 : ℚ) ^ (j + 1) * (Nat.choose k (j + 1) : ℚ)) •
              (Z ^ (k - j) * W * Z ^ (j + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul,
        Nat.add_sub_add_right]
      rw [add_comm]
    have hR' : ∑ c ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ c * (Nat.choose k c : ℚ)) • (Z ^ (k - c) * W * Z ^ (c + 1)) =
        (∑ j ∈ Finset.range k,
            ((-1 : ℚ) ^ j * (Nat.choose k j : ℚ)) • (Z ^ (k - j) * W * Z ^ (j + 1))) +
          ((-1 : ℚ) ^ k) • (W * Z ^ (k + 1)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one, mul_one]
    rw [hL', hR']
    have hmid2 :
        (∑ j ∈ Finset.range k,
            ((-1 : ℚ) ^ (j + 1) * (Nat.choose k (j + 1) : ℚ)) •
              (Z ^ (k - j) * W * Z ^ (j + 1))) -
          (∑ j ∈ Finset.range k,
            ((-1 : ℚ) ^ j * (Nat.choose k j : ℚ)) • (Z ^ (k - j) * W * Z ^ (j + 1))) =
        ∑ j ∈ Finset.range k,
          ((-1 : ℚ) ^ (j + 1) * ((Nat.choose k j : ℚ) + (Nat.choose k (j + 1) : ℚ))) •
            (Z ^ (k - j) * W * Z ^ (j + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sub_smul]
      congr 1
      rw [pow_succ]; ring
    have hlast : -(((-1 : ℚ) ^ k) • (W * Z ^ (k + 1))) =
        ((-1 : ℚ) ^ (k + 1)) • (W * Z ^ (k + 1)) := by
      rw [← neg_smul, pow_succ]; congr 1; ring
    calc
      Z ^ (k + 1) * W + (∑ j ∈ Finset.range k,
            ((-1 : ℚ) ^ (j + 1) * (Nat.choose k (j + 1) : ℚ)) •
              (Z ^ (k - j) * W * Z ^ (j + 1))) -
          ((∑ j ∈ Finset.range k,
            ((-1 : ℚ) ^ j * (Nat.choose k j : ℚ)) • (Z ^ (k - j) * W * Z ^ (j + 1))) +
            ((-1 : ℚ) ^ k) • (W * Z ^ (k + 1)))
          = Z ^ (k + 1) * W +
              ((∑ j ∈ Finset.range k,
                ((-1 : ℚ) ^ (j + 1) * (Nat.choose k (j + 1) : ℚ)) •
                  (Z ^ (k - j) * W * Z ^ (j + 1))) -
              (∑ j ∈ Finset.range k,
                ((-1 : ℚ) ^ j * (Nat.choose k j : ℚ)) • (Z ^ (k - j) * W * Z ^ (j + 1)))) +
              -((-1 : ℚ) ^ k • (W * Z ^ (k + 1))) := by abel
      _ = _ := by rw [hmid2, hlast]

private theorem alt_choose_sum (k c : ℕ) (hc : c ≤ k) :
    ∑ r ∈ Finset.range (c + 1), (-1 : ℚ) ^ r * (Nat.choose (k + 1) r : ℚ) =
      (-1 : ℚ) ^ c * (Nat.choose k c : ℚ) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, ih (by omega), Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

private theorem fps_duhamel {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    {Z : FpsOp B₀ L} (h0 : ∀ k m, (Z.coeff k).toFun 0 m = 0) :
    fpsDeriv (Polynomial.aeval Z (expPoly L)) * Polynomial.aeval (-Z) (expPoly L) =
      ∑ k ∈ Finset.range (L + 1),
        (((Nat.factorial (k + 1) : ℚ))⁻¹) • (fun U ↦ Z * U - U * Z)^[k] (fpsDeriv Z) := by
  have hZ'0 : ∀ k n m, expDeg n < 1 → ((fpsDeriv Z).coeff k).toFun n m = 0 := by
    intro k n m hlt
    have hn0 : n = 0 := expDeg_eq_zero_iff.mp (by omega)
    subst hn0
    change (((k + 1 : ℕ) : ℚ) • Z.coeff (k + 1)).toFun 0 m = 0
    simp [h0 (k + 1) m]
  have hvan : ∀ a c : ℕ, L ≤ a + c → Z ^ a * fpsDeriv Z * Z ^ c = 0 := by
    intro a c hac
    refine FpsOp.ext fun k ↦ ?_
    ext n m
    by_cases hL : expDeg n ≤ L
    · have h1 := fps_deg_mul (fps_deg_pow h0 a) hZ'0
      have h2 := fps_deg_mul h1 (fps_deg_pow h0 c)
      exact h2 k n m (by omega)
    · exact ((Z ^ a * fpsDeriv Z * Z ^ c).coeff k).zero_of_gt n m (Nat.lt_of_not_ge hL)
  have hLHS1 : fpsDeriv (Polynomial.aeval Z (expPoly L)) =
      ∑ m ∈ Finset.range L,
        ((Nat.factorial (m + 1) : ℚ)⁻¹) •
          ∑ j ∈ Finset.range (m + 1), Z ^ j * fpsDeriv Z * Z ^ (m - j) := by
    rw [expPoly_def, map_sum, fpsDeriv_sum, Finset.sum_range_succ']
    have h0' : fpsDeriv ((Polynomial.aeval Z) ((Polynomial.C ((Nat.factorial 0 : ℚ)⁻¹)) *
        Polynomial.X ^ 0)) = 0 := by
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, map_one]
      refine FpsOp.ext fun k ↦ ?_
      change ((k + 1 : ℕ) : ℚ) • (if k + 1 = 0 then (1 : TruncOp1 B₀ L) else 0) = 0
      simp
    rw [h0', add_zero]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, ← Algebra.smul_def,
      fpsDeriv_smul, fpsDeriv_pow, Nat.add_sub_cancel]
  have hExpNeg : Polynomial.aeval (-Z) (expPoly L) =
      ∑ r ∈ Finset.range (L + 1), ((-1 : ℚ) ^ r * (Nat.factorial r : ℚ)⁻¹) • Z ^ r := by
    simp only [expPoly_def, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      ← Algebra.smul_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hneg : (-Z) ^ r = (-1 : ℚ) ^ r • Z ^ r := by
      rw [← neg_one_smul ℚ Z, smul_pow]
    rw [hneg, smul_smul, mul_comm]
  rw [hLHS1, hExpNeg]
  have hLHS2 :
      (∑ m ∈ Finset.range L, ((Nat.factorial (m + 1) : ℚ)⁻¹) •
          ∑ j ∈ Finset.range (m + 1), Z ^ j * fpsDeriv Z * Z ^ (m - j)) *
        (∑ r ∈ Finset.range (L + 1), ((-1 : ℚ) ^ r * (Nat.factorial r : ℚ)⁻¹) • Z ^ r) =
      ∑ m ∈ Finset.range L, ∑ j ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (L - m),
        ((Nat.factorial (m + 1) : ℚ)⁻¹ * ((-1 : ℚ) ^ r * (Nat.factorial r : ℚ)⁻¹)) •
          (Z ^ j * fpsDeriv Z * Z ^ (m - j + r)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.smul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mul_sum]
    have hsplit : Finset.range (L + 1) =
        Finset.range (L - m) ∪ Finset.Ico (L - m) (L + 1) := by
      have hmL : m < L := Finset.mem_range.mp hm
      ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (L - m)) (Finset.Ico (L - m) (L + 1)) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      have := Finset.mem_range.mp hr1; have := (Finset.mem_Ico.mp hr2).1; omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : ∑ r ∈ Finset.Ico (L - m) (L + 1),
        (((Nat.factorial (m + 1) : ℚ)⁻¹) • (Z ^ j * fpsDeriv Z * Z ^ (m - j))) *
          (((-1 : ℚ) ^ r * (Nat.factorial r : ℚ)⁻¹) • Z ^ r) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [smul_mul_smul_comm, mul_assoc, ← pow_add]
      have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hrge : L - m ≤ r := (Finset.mem_Ico.mp hr).1
      rw [hvan j (m - j + r) (by omega), smul_zero]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_mul_smul_comm, mul_assoc, ← pow_add]
  have hRHS1 : ∑ k ∈ Finset.range (L + 1),
        (((Nat.factorial (k + 1) : ℚ))⁻¹) • (fun U ↦ Z * U - U * Z)^[k] (fpsDeriv Z) =
      ∑ k ∈ Finset.range L, ∑ c ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (c + 1),
        ((Nat.factorial (k - r + 1) : ℚ)⁻¹ * ((-1 : ℚ) ^ r * (Nat.factorial r : ℚ)⁻¹)) •
          (Z ^ (k - c) * fpsDeriv Z * Z ^ c) := by
    rw [Finset.sum_range_succ]
    have hlast : (((Nat.factorial (L + 1) : ℚ))⁻¹) •
        (fun U ↦ Z * U - U * Z)^[L] (fpsDeriv Z) = 0 := by
      rw [fps_ad_iter]
      have h0sum : ∑ c ∈ Finset.range (L + 1),
          ((-1 : ℚ) ^ c * (Nat.choose L c : ℚ)) • (Z ^ (L - c) * fpsDeriv Z * Z ^ c) = 0 := by
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hcle : c ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
        rw [hvan (L - c) c (by omega), smul_zero]
      rw [h0sum, smul_zero]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fps_ad_iter, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hcle : c ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    rw [smul_smul, ← Finset.sum_smul]
    congr 1
    have hterm : ∀ r ∈ Finset.range (c + 1),
        (Nat.factorial (k - r + 1) : ℚ)⁻¹ * ((-1 : ℚ) ^ r * (Nat.factorial r : ℚ)⁻¹) =
          (Nat.factorial (k + 1) : ℚ)⁻¹ * ((-1 : ℚ) ^ r * (Nat.choose (k + 1) r : ℚ)) := by
      intro r hr
      have hrk : r ≤ k := by have := Finset.mem_range.mp hr; omega
      have hrle : r ≤ k + 1 := by omega
      have hsub : k + 1 - r = k - r + 1 := by omega
      have hfac := Nat.choose_mul_factorial_mul_factorial hrle
      rw [hsub] at hfac
      have hfacQ : (Nat.choose (k + 1) r : ℚ) * (Nat.factorial r : ℚ) *
          (Nat.factorial (k - r + 1) : ℚ) = (Nat.factorial (k + 1) : ℚ) := by
        exact_mod_cast hfac
      have hf1 : (Nat.factorial (k + 1) : ℚ) ≠ 0 := by positivity
      have hf2 : (Nat.factorial r : ℚ) ≠ 0 := by positivity
      have hf3 : (Nat.factorial (k - r + 1) : ℚ) ≠ 0 := by positivity
      field_simp
      linarith [hfacQ]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, alt_choose_sum k c hcle]
  rw [hLHS2, hRHS1, Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun s _ ↦ ⟨⟨s.1.1 + s.2, s.1.1 - s.1.2 + s.2⟩, s.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨⟨m, j⟩, r⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_range] at hs ⊢; omega
  · intro ⟨⟨m₁, j₁⟩, r₁⟩ hs₁ ⟨⟨m₂, j₂⟩, r₂⟩ hs₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hs₁ hs₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨⟨hm, hc⟩, rfl⟩
    have h1 : m₁ = m₂ := by omega
    subst h1
    have h2 : j₁ = j₂ := by omega
    subst h2; rfl
  · intro ⟨⟨k, c⟩, r⟩ ht
    simp only [Finset.mem_sigma, Finset.mem_range] at ht
    refine ⟨⟨⟨k - r, k - c⟩, r⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp only [Sigma.mk.inj_iff, heq_eq_eq]
      exact ⟨⟨by omega, by omega⟩, trivial⟩
  · intro ⟨⟨m, j⟩, r⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_range] at hs
    have h1 : m + r - r = m := by omega
    have h2 : m + r - (m - j + r) = j := by omega
    dsimp only
    rw [h1, h2]

/-- Baker–Campbell–Hausdorff closure in `TruncOp1 B₀ L`: if `imgL` is a `ℚ`-submodule of
`TruncOp1 B₀ L` closed under commutator `U * V - V * U`, and `A, B ∈ imgL` vanish at exponent `0`,
then `TruncOp1.log (TruncOp1.exp A * TruncOp1.exp B) ∈ imgL`. -/
theorem truncOp1_bch_mem {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {L : ℕ}
    (imgL : Submodule ℚ (TruncOp1 B₀ L))
    (hbr : ∀ U ∈ imgL, ∀ V ∈ imgL, U * V - V * U ∈ imgL)
    {A B : TruncOp1 B₀ L} (hA0 : ∀ m, A.toFun 0 m = 0) (hB0 : ∀ m, B.toFun 0 m = 0)
    (hA : A ∈ imgL) (hB : B ∈ imgL) :
    TruncOp1.log (TruncOp1.exp A * TruncOp1.exp B) ∈ imgL := by
  set tA := fpsMon1 A
  set cB := fpsConst B
  have htA0 : ∀ k m, (tA.coeff k).toFun 0 m = 0 := fun k m ↦ by
    by_cases hk : k = 1 <;> simp [tA, fpsMon1, hk, hA0 m]
  have hcB0 : ∀ k m, (cB.coeff k).toFun 0 m = 0 := fun k m ↦ by
    by_cases hk : k = 0 <;> simp [cB, fpsConst, hk, hB0 m]
  set E1 := Polynomial.aeval tA (expPoly L)
  set E2 := Polynomial.aeval cB (expPoly L)
  set P := E1 * E2
  set Z := Polynomial.aeval (P - 1) (logPoly L)
  have hP0 : ∀ k m, ((P - 1).coeff k).toFun 0 m = 0 := by
    have hE10 : ∀ k m, (E1.coeff k).toFun 0 m = if k = 0 then 1 else 0 := by
      intro k m
      simp only [E1, expPoly_def, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
        ← Algebra.smul_def, fps_sum_coeff, TruncOp1.sum_apply]
      rw [Finset.sum_eq_single 0]
      · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, fps_one_coeff]
        by_cases hk : k = 0 <;> simp [hk]
      · intro r _ hr0
        rw [fps_smul_coeff, TruncOp1.smul_apply, fps_deg_pow htA0 r k 0 m (by simp; omega),
          mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos L)) h
    have hE20 : ∀ k m, (E2.coeff k).toFun 0 m = if k = 0 then 1 else 0 := by
      intro k m
      simp only [E2, expPoly_def, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
        ← Algebra.smul_def, fps_sum_coeff, TruncOp1.sum_apply]
      rw [Finset.sum_eq_single 0]
      · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, fps_one_coeff]
        by_cases hk : k = 0 <;> simp [hk]
      · intro r _ hr0
        rw [fps_smul_coeff, TruncOp1.smul_apply, fps_deg_pow hcB0 r k 0 m (by simp; omega),
          mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos L)) h
    intro k m
    rw [fps_sub_coeff, TruncOp1.sub_apply, fps_one_coeff]
    have hPm : (P.coeff k).toFun 0 m = if k = 0 then 1 else 0 := by
      rw [fps_mul_coeff, TruncOp1.sum_apply]
      by_cases hk : k = 0
      · subst hk; simp [hE10, hE20]
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [TruncOp1.mul_apply_zero, hE10, hE20]
        by_cases hi : i = 0
        · subst hi; simp [hk]
        · simp [hi]
    rw [hPm]
    by_cases hk : k = 0 <;> simp [hk]
  have hZ0 : ∀ k m, (Z.coeff k).toFun 0 m = 0 := by
    intro k m
    simp only [Z, logPoly_def, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      ← Algebra.smul_def, fps_sum_coeff, TruncOp1.sum_apply]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    rw [fps_smul_coeff, TruncOp1.smul_apply, fps_deg_pow hP0 r k 0 m (by simp; omega), mul_zero]
  have hexpZ : Polynomial.aeval Z (expPoly L) = P := by
    rw [← Polynomial.aeval_comp,
      aeval_eq_of_polyModEq (fps_pow_succ_eq_zero hP0) (expPoly_comp_logPoly L)]
    simp
  have hexpZ_inv : Polynomial.aeval Z (expPoly L) * Polynomial.aeval (-Z) (expPoly L) = 1 := by
    have hcomm : Commute Z (-Z) := (Commute.refl Z).neg_right
    have hnil : ∀ a b, L < a + b → Z ^ a * (-Z) ^ b = 0 := by
      intro a b hab
      have hneg0 : ∀ k m, ((-Z).coeff k).toFun 0 m = 0 := fun k m ↦ by
        rw [fps_neg_coeff, TruncOp1.neg_apply, hZ0 k m, neg_zero]
      refine FpsOp.ext fun k ↦ ?_
      ext n m
      by_cases hL : expDeg n ≤ L
      · exact fps_deg_mul (fps_deg_pow hZ0 a) (fps_deg_pow hneg0 b) k n m (by omega)
      · exact ((Z ^ a * (-Z) ^ b).coeff k).zero_of_gt n m (Nat.lt_of_not_ge hL)
    rw [← aeval_expPoly_add hcomm hnil, add_neg_cancel]
    simp only [expPoly_def, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro r _ hr0; rw [zero_pow hr0, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos L)) h
  have hderivE1 : fpsDeriv E1 = fpsConst A * E1 := by
    have hcommA : Commute (fpsConst A) tA := by
      refine FpsOp.ext fun k ↦ ?_
      rw [fps_mul_coeff, fps_mul_coeff]
      by_cases hk : k = 1
      · subst hk; simp [fpsConst, tA, fpsMon1, Finset.sum_range_succ]
      · have hL : ∑ i ∈ Finset.range (k + 1), (fpsConst A).coeff i * tA.coeff (k - i) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hi : i = 0
          · subst hi; simp [fpsConst, tA, fpsMon1, hk]
          · simp [fpsConst, hi]
        have hR : ∑ i ∈ Finset.range (k + 1), tA.coeff i * (fpsConst A).coeff (k - i) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hle : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          by_cases hik : k - i = 0
          · have : i = k := by omega
            subst this; simp [fpsConst, tA, fpsMon1, hk]
          · simp [fpsConst, hik]
        rw [hL, hR]
    have hdtA : fpsDeriv tA = fpsConst A := by
      refine FpsOp.ext fun k ↦ ?_
      by_cases hk : k = 0
      · subst hk; simp [fpsDeriv, tA, fpsMon1, fpsConst]
      · simp [fpsDeriv, tA, fpsMon1, fpsConst, hk]
    have hdpow : ∀ m : ℕ, fpsDeriv (tA ^ (m + 1)) = ((m + 1 : ℕ) : ℚ) • (fpsConst A * tA ^ m) := by
      intro m
      rw [fpsDeriv_pow, hdtA]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          tA ^ j * fpsConst A * tA ^ (m + 1 - 1 - j) = fpsConst A * tA ^ m := by
        intro j hj
        have hjle : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 : tA ^ j * fpsConst A = fpsConst A * tA ^ j := (hcommA.pow_right j).symm.eq
        rw [h1, mul_assoc, ← pow_add]
        congr 2; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℚ]
    have hcA0 : ∀ k n m, expDeg n < 1 → ((fpsConst A).coeff k).toFun n m = 0 := by
      intro k n m hlt
      have hn0 : n = 0 := expDeg_eq_zero_iff.mp (by omega)
      subst hn0
      by_cases hk : k = 0 <;> simp [fpsConst, hk, hA0 m]
    have htop : fpsConst A * tA ^ L = 0 := by
      refine FpsOp.ext fun k ↦ ?_
      ext n m
      by_cases hL : expDeg n ≤ L
      · exact fps_deg_mul hcA0 (fps_deg_pow htA0 L) k n m (by omega)
      · exact ((fpsConst A * tA ^ L).coeff k).zero_of_gt n m (Nat.lt_of_not_ge hL)
    simp only [E1, expPoly_def, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      ← Algebra.smul_def, fpsDeriv_sum, fpsDeriv_smul, Finset.mul_sum]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h0' : fpsDeriv (1 : FpsOp B₀ L) = 0 := by
      refine FpsOp.ext fun k ↦ ?_
      change ((k + 1 : ℕ) : ℚ) • (if k + 1 = 0 then (1 : TruncOp1 B₀ L) else 0) = 0
      simp
    simp only [pow_zero, h0', smul_zero, add_zero, mul_smul_comm, htop]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hdpow m, smul_smul, Nat.factorial_succ, Nat.cast_mul]
    congr 1
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp
  have hderivE2 : fpsDeriv E2 = 0 := by
    have hdcB : fpsDeriv cB = 0 := by
      refine FpsOp.ext fun k ↦ ?_
      change ((k + 1 : ℕ) : ℚ) • (if k + 1 = 0 then B else 0) = 0
      simp
    simp only [E2, expPoly_def, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      ← Algebra.smul_def, fpsDeriv_sum, fpsDeriv_smul]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [fpsDeriv_pow, hdcB]
    simp
  have hderivP : fpsDeriv P = fpsConst A * P := by
    rw [fpsDeriv_mul, hderivE1, hderivE2, mul_zero, add_zero, mul_assoc]
  have hdiff : ∑ k ∈ Finset.range (L + 1),
      (((Nat.factorial (k + 1) : ℚ))⁻¹) • (fun U ↦ Z * U - U * Z)^[k] (fpsDeriv Z) =
      fpsConst A := by
    rw [← fps_duhamel hZ0, hexpZ, hderivP, mul_assoc, ← hexpZ, hexpZ_inv, mul_one]
  set Nop : FpsOp B₀ L → FpsOp B₀ L := fun W ↦
    ∑ k ∈ Finset.Ico 1 (L + 1),
      (((Nat.factorial (k + 1) : ℚ))⁻¹) • (fun U ↦ Z * U - U * Z)^[k] W
  have hN_eq : fpsDeriv Z + Nop (fpsDeriv Z) = fpsConst A := by
    rw [← hdiff]
    have hsplit : Finset.range (L + 1) = insert 0 (Finset.Ico 1 (L + 1)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0not : (0 : ℕ) ∉ Finset.Ico 1 (L + 1) := by simp
    rw [hsplit, Finset.sum_insert h0not]
    simp [Nop]
  have hN_add : ∀ U V, Nop (U + V) = Nop U + Nop V := by
    have had_add : ∀ k U V,
        (fun W ↦ Z * W - W * Z)^[k] (U + V) =
          (fun W ↦ Z * W - W * Z)^[k] U + (fun W ↦ Z * W - W * Z)^[k] V := by
      intro k
      induction k with
      | zero => intro U V; rfl
      | succ k ih =>
        intro U V
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih, mul_add, add_mul]
        abel
    intro U V
    simp only [Nop, had_add, smul_add, Finset.sum_add_distrib]
  have hN_deg : ∀ d₀ W, (∀ k n m, expDeg n < d₀ → (W.coeff k).toFun n m = 0) →
      ∀ k n m, expDeg n < d₀ + 1 → ((Nop W).coeff k).toFun n m = 0 := by
    have hZ1 : ∀ k n m, expDeg n < 1 → (Z.coeff k).toFun n m = 0 := fun k n m hlt ↦ by
      have hn0 : n = 0 := expDeg_eq_zero_iff.mp (by omega)
      subst hn0; exact hZ0 k m
    have had_deg : ∀ r d₀ W, (∀ k n m, expDeg n < d₀ → (W.coeff k).toFun n m = 0) →
        ∀ k n m, expDeg n < d₀ + r →
          (((fun U ↦ Z * U - U * Z)^[r] W).coeff k).toFun n m = 0 := by
      intro r
      induction r with
      | zero => intro d₀ W hW k n m hlt; exact hW k n m hlt
      | succ r ih =>
        intro d₀ W hW k n m hlt
        rw [Function.iterate_succ_apply']
        have hprev := ih d₀ W hW
        have h1 := fps_deg_mul hZ1 hprev k n m (by omega)
        have h2 := fps_deg_mul hprev hZ1 k n m (by omega)
        rw [fps_sub_coeff, TruncOp1.sub_apply, h1, h2, sub_self]
    intro d₀ W hW k n m hlt
    simp only [Nop, fps_sum_coeff, TruncOp1.sum_apply]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
    rw [fps_smul_coeff, TruncOp1.smul_apply, had_deg r d₀ W hW k n m (by omega), mul_zero]
  have hN_iter_deg : ∀ j W, ∀ k n m, expDeg n < j → ((Nop^[j] W).coeff k).toFun n m = 0 := by
    intro j
    induction j with
    | zero => intro _ _ _ _ h; omega
    | succ j ih =>
      intro W
      rw [Function.iterate_succ_apply']
      exact hN_deg j (Nop^[j] W) (ih W)
  have hN_nil : Nop^[L + 1] (fpsDeriv Z) = 0 := by
    refine FpsOp.ext fun k ↦ ?_
    ext n m
    by_cases hL : expDeg n ≤ L
    · exact hN_iter_deg (L + 1) (fpsDeriv Z) k n m (by omega)
    · exact ((Nop^[L + 1] (fpsDeriv Z)).coeff k).zero_of_gt n m (Nat.lt_of_not_ge hL)
  have hderiv_sol : fpsDeriv Z =
      ∑ j ∈ Finset.range (L + 1), (-1 : ℚ) ^ j • Nop^[j] (fpsConst A) := by
    have hstep : ∀ j, Nop^[j] (fpsConst A) = Nop^[j] (fpsDeriv Z) + Nop^[j + 1] (fpsDeriv Z) := by
      intro j
      induction j with
      | zero => simpa using hN_eq.symm
      | succ j ih =>
        rw [Function.iterate_succ_apply' Nop j, ih, hN_add,
          ← Function.iterate_succ_apply' Nop j, ← Function.iterate_succ_apply' Nop (j + 1)]
    have htele : ∀ M : ℕ,
        ∑ j ∈ Finset.range M, (-1 : ℚ) ^ j • (Nop^[j] (fpsDeriv Z) + Nop^[j + 1] (fpsDeriv Z)) =
          fpsDeriv Z - (-1 : ℚ) ^ M • Nop^[M] (fpsDeriv Z) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, smul_add, pow_succ]
        have hneg : (-1 : ℚ) ^ M * (-1 : ℚ) = -((-1 : ℚ) ^ M) := by ring
        rw [hneg, neg_smul]
        abel
    have h := htele (L + 1)
    rw [hN_nil, smul_zero, sub_zero] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg ((-1 : ℚ) ^ j • ·) (hstep j).symm
  have hZ_mem : ∀ k : ℕ, Z.coeff k ∈ imgL := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        have hP0_coeff : P.coeff 0 = TruncOp1.exp B := by
          have hE1_0 : E1.coeff 0 = 1 := by
            simp only [E1, expPoly_def, map_sum, map_mul, Polynomial.aeval_C,
              Polynomial.aeval_X_pow, ← Algebra.smul_def, fps_sum_coeff]
            rw [Finset.sum_eq_single 0]
            · simp
            · intro r _ hr0
              have htA_pow : ((tA ^ r).coeff 0) = 0 := by
                cases r with
                | zero => contradiction
                | succ r' =>
                  rw [pow_succ, fps_mul_coeff]
                  simp [tA, fpsMon1]
              rw [fps_smul_coeff, htA_pow, smul_zero]
            · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos L)) h
          have hE2_0 : E2.coeff 0 = TruncOp1.exp B := by
            have hpow : ∀ r : ℕ, (cB ^ r).coeff 0 = B ^ r := by
              intro r
              induction r with
              | zero => rfl
              | succ r ih' =>
                rw [pow_succ, pow_succ, fps_mul_coeff, Finset.range_one, Finset.sum_singleton,
                  Nat.sub_self, ih']
                simp [cB, fpsConst]
            simp only [E2, TruncOp1.exp_def, expPoly_def, map_sum, map_mul, Polynomial.aeval_C,
              Polynomial.aeval_X_pow, ← Algebra.smul_def, fps_sum_coeff]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [fps_smul_coeff, hpow r]
          rw [fps_mul_coeff]
          simp [hE1_0, hE2_0]
        have hZ_0 : Z.coeff 0 = B := by
          have hpow : ∀ r : ℕ, ((P - 1) ^ r).coeff 0 = (TruncOp1.exp B - 1) ^ r := by
            intro r
            induction r with
            | zero => rfl
            | succ r ih' =>
              rw [pow_succ, pow_succ, fps_mul_coeff]
              have hsub : (P - 1).coeff 0 = TruncOp1.exp B - 1 := by
                simp [hP0_coeff]
              simp [ih', hsub]
          have hlog : Z.coeff 0 = TruncOp1.log (TruncOp1.exp B) := by
            simp only [Z, TruncOp1.log_def, logPoly_def, map_sum, map_mul, Polynomial.aeval_C,
              Polynomial.aeval_X_pow, ← Algebra.smul_def, fps_sum_coeff]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [fps_smul_coeff, hpow r]
          rw [hlog, TruncOp1.log_exp hB0]
        rw [hZ_0]
        exact hB
      | succ k =>
        have hle_mem : ∀ m ≤ k, Z.coeff m ∈ imgL := fun m hm ↦ ih m (Nat.lt_succ_of_le hm)
        have had_mem : ∀ r (W : FpsOp B₀ L), (∀ m ≤ k, W.coeff m ∈ imgL) →
            ∀ m ≤ k, ((fun U ↦ Z * U - U * Z)^[r] W).coeff m ∈ imgL := by
          intro r
          induction r with
          | zero => intro W hW m hm; exact hW m hm
          | succ r ih' =>
            intro W hW m hm
            rw [Function.iterate_succ_apply']
            have hprev := ih' W hW
            set V := (fun U ↦ Z * U - U * Z)^[r] W
            rw [fps_sub_coeff, fps_mul_coeff, fps_mul_coeff]
            have hrefl : ∑ i ∈ Finset.range (m + 1), V.coeff i * Z.coeff (m - i) =
                ∑ i ∈ Finset.range (m + 1), V.coeff (m - i) * Z.coeff i := by
              rw [← Finset.sum_range_reflect (fun i ↦ V.coeff i * Z.coeff (m - i)) (m + 1)]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have h1 : m + 1 - 1 - i = m - i := by omega
              have h2 : m - (m - i) = i := by omega
              rw [h1, h2]
            rw [hrefl, ← Finset.sum_sub_distrib]
            refine imgL.sum_mem fun i hi ↦ ?_
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            exact hbr _ (hle_mem i (by omega)) _ (hprev (m - i) (by omega))
        have hN_mem : ∀ j (W : FpsOp B₀ L), (∀ m ≤ k, W.coeff m ∈ imgL) →
            ∀ m ≤ k, ((Nop^[j] W).coeff m) ∈ imgL := by
          intro j
          induction j with
          | zero => intro W hW m hm; exact hW m hm
          | succ j ih' =>
            intro W hW m hm
            rw [Function.iterate_succ_apply']
            simp only [Nop, fps_sum_coeff]
            refine imgL.sum_mem fun r _ ↦ ?_
            rw [fps_smul_coeff]
            exact imgL.smul_mem _ (had_mem r _ (ih' W hW) m hm)
        have hcA_mem : ∀ m ≤ k, (fpsConst A).coeff m ∈ imgL := fun m _ ↦ by
          by_cases hm0 : m = 0
          · subst hm0; exact hA
          · simp [fpsConst, hm0]
        have hdk : (fpsDeriv Z).coeff k ∈ imgL := by
          rw [hderiv_sol, fps_sum_coeff]
          refine imgL.sum_mem fun j _ ↦ ?_
          rw [fps_smul_coeff]
          exact imgL.smul_mem _ (hN_mem j _ hcA_mem k (le_refl k))
        have hinv : (((k + 1 : ℕ) : ℚ)⁻¹) • (fpsDeriv Z).coeff k = Z.coeff (k + 1) := by
          change (((k + 1 : ℕ) : ℚ)⁻¹) • (((k + 1 : ℕ) : ℚ) • Z.coeff (k + 1)) = Z.coeff (k + 1)
          rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
        rw [← hinv]
        exact imgL.smul_mem _ hdk
  have hsupp_tA : ∀ r k, r < k → (tA ^ r).coeff k = 0 := by
    intro r
    induction r with
    | zero =>
      intro k hk
      rw [pow_zero, fps_one_coeff]
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
    | succ r ih =>
      intro k hk
      rw [pow_succ, fps_mul_coeff]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases h1 : k - i = 1
      · rw [ih i (by omega), zero_mul]
      · simp [tA, fpsMon1, h1]
  have hsupp_cB : ∀ r k, 0 < k → (cB ^ r).coeff k = 0 := by
    intro r
    induction r with
    | zero =>
      intro k hk
      rw [pow_zero, fps_one_coeff]
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
    | succ r ih =>
      intro k hk
      rw [pow_succ, fps_mul_coeff]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases h0' : k - i = 0
      · have hik' : i = k := by omega
        subst hik'; rw [ih i hk, zero_mul]
      · simp [cB, fpsConst, h0']
  have hsupp_mul : ∀ {M₁ M₂} {f g : FpsOp B₀ L},
      (∀ k, M₁ < k → f.coeff k = 0) → (∀ k, M₂ < k → g.coeff k = 0) →
      ∀ k, M₁ + M₂ < k → (f * g).coeff k = 0 := by
    intro M₁ M₂ f g hf hg k hk
    rw [fps_mul_coeff]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases h1 : M₁ < i
    · rw [hf i h1, zero_mul]
    · rw [hg (k - i) (by omega), mul_zero]
  have heval_mul : ∀ {M₁ M₂} {f g : FpsOp B₀ L},
      (∀ k, M₁ < k → f.coeff k = 0) → (∀ k, M₂ < k → g.coeff k = 0) →
      ∑ k ∈ Finset.range (M₁ + M₂ + 1), (f * g).coeff k =
        (∑ i ∈ Finset.range (M₁ + 1), f.coeff i) * ∑ j ∈ Finset.range (M₂ + 1), g.coeff j := by
    intro M₁ M₂ f g hf hg
    have hsum : ∑ k ∈ Finset.range (M₁ + M₂ + 1), (f * g).coeff k =
        ∑ i ∈ Finset.range (M₁ + 1), ∑ j ∈ Finset.range (M₂ + 1), f.coeff i * g.coeff j := by
      have hL : ∑ k ∈ Finset.range (M₁ + M₂ + 1), (f * g).coeff k =
          ∑ k ∈ Finset.range (M₁ + M₂ + 1),
            ∑ i ∈ Finset.range (k + 1), f.coeff i * g.coeff (k - i) := rfl
      rw [hL, Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij_ne_zero (fun s _ _ ↦ ⟨s.2, s.1 - s.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨k, i⟩ hs hne
        simp only [Finset.mem_sigma, Finset.mem_range] at hs ⊢
        have h1 : i ≤ M₁ := by
          by_contra h; exact hne (by rw [hf i (by omega), zero_mul])
        have h2 : k - i ≤ M₂ := by
          by_contra h; exact hne (by rw [hg (k - i) (by omega), mul_zero])
        omega
      · intro ⟨k₁, i₁⟩ hs₁ _ ⟨k₂, i₂⟩ hs₂ _ heq
        simp only [Finset.mem_sigma, Finset.mem_range] at hs₁ hs₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨rfl, hsub⟩
        have : k₁ = k₂ := by omega
        subst this; rfl
      · intro ⟨i, j⟩ ht _
        simp only [Finset.mem_sigma, Finset.mem_range] at ht
        refine ⟨⟨i + j, i⟩, ?_, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · intro h; simp only [Nat.add_sub_cancel_left] at h; exact absurd h ‹_›
        · simp
      · intro ⟨k, i⟩ _ _; rfl
    rw [hsum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  have heval_extend : ∀ {M₁ M₂} {f : FpsOp B₀ L},
      M₁ ≤ M₂ → (∀ k, M₁ < k → f.coeff k = 0) →
      ∑ k ∈ Finset.range (M₂ + 1), f.coeff k = ∑ k ∈ Finset.range (M₁ + 1), f.coeff k := by
    intro M₁ M₂ f hle hf
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hle)) fun k _ hk ↦ ?_
    exact hf k (by have := mt Finset.mem_range.mpr hk; omega)
  have hsupp_E1 : ∀ k, L < k → E1.coeff k = 0 := by
    intro k hk
    simp only [E1, expPoly_def, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      ← Algebra.smul_def, fps_sum_coeff]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrle : r ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [fps_smul_coeff, hsupp_tA r k (by omega), smul_zero]
  have hsupp_E2 : ∀ k, 0 < k → E2.coeff k = 0 := by
    intro k hk
    simp only [E2, expPoly_def, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
      ← Algebra.smul_def, fps_sum_coeff]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [fps_smul_coeff, hsupp_cB r k hk, smul_zero]
  have hsupp_P1 : ∀ k, L < k → (P - 1).coeff k = 0 := by
    intro k hk
    have hPk : P.coeff k = 0 := hsupp_mul hsupp_E1 hsupp_E2 k (by omega)
    have hk0 : k ≠ 0 := by omega
    rw [fps_sub_coeff, fps_one_coeff]
    simp [hPk, hk0]
  have heval_E1 : ∑ k ∈ Finset.range (L + 1), E1.coeff k = TruncOp1.exp A := by
    have hpow_eval : ∀ r ≤ L, ∑ k ∈ Finset.range (L + 1), (tA ^ r).coeff k = A ^ r := by
      intro r hr
      have hpow_single : ∀ r k, (tA ^ r).coeff k = if k = r then A ^ r else 0 := by
        intro r
        induction r with
        | zero => intro k; rfl
        | succ r ih =>
          intro k
          rw [pow_succ, pow_succ, fps_mul_coeff]
          by_cases hk : k = r + 1
          · subst hk
            rw [Finset.sum_eq_single r]
            · rw [ih r]
              simp only [↓reduceIte]
              have hsub : r + 1 - r = 1 := by omega
              rw [hsub]
              simp [tA, fpsMon1]
            · intro i _ hne; simp [ih, hne]
            · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
          · simp only [hk, ↓reduceIte]
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            by_cases hir : i = r
            · subst hir
              have h1 : k - i ≠ 1 := by have := Finset.mem_range.mp hi; omega
              simp [tA, fpsMon1, h1]
            · simp [ih, hir]
      simp only [hpow_single]
      rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    simp only [E1, TruncOp1.exp_def, expPoly_def, map_sum, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X_pow, ← Algebra.smul_def, fps_sum_coeff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrle : r ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp only [fps_smul_coeff, ← Finset.smul_sum, hpow_eval r hrle]
  have heval_E2 : ∑ k ∈ Finset.range 1, E2.coeff k = TruncOp1.exp B := by
    have hpow : ∀ r : ℕ, (cB ^ r).coeff 0 = B ^ r := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [pow_succ, pow_succ, fps_mul_coeff, Finset.range_one, Finset.sum_singleton,
          Nat.sub_self, ih]
        simp [cB, fpsConst]
    simp only [Finset.sum_range_one, E2, TruncOp1.exp_def, expPoly_def, map_sum, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_X_pow, ← Algebra.smul_def, fps_sum_coeff]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [fps_smul_coeff, hpow r]
  have heval_P1 : ∑ k ∈ Finset.range (L + 1), (P - 1).coeff k =
      TruncOp1.exp A * TruncOp1.exp B - 1 := by
    have hP_eval : ∑ k ∈ Finset.range (L + 1), P.coeff k = TruncOp1.exp A * TruncOp1.exp B := by
      have hmul := heval_mul hsupp_E1 hsupp_E2
      simp only [add_zero] at hmul
      rw [heval_E1, heval_E2] at hmul
      exact hmul
    have h1_eval : ∑ k ∈ Finset.range (L + 1), (1 : FpsOp B₀ L).coeff k = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0; simp [hk0]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos L)) h
    simp only [fps_sub_coeff, Finset.sum_sub_distrib, hP_eval, h1_eval]
  have hsupp_P1_pow : ∀ r k, r * L < k → ((P - 1) ^ r).coeff k = 0 := by
    intro r
    induction r with
    | zero =>
      intro k hk
      rw [pow_zero, fps_one_coeff]
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
    | succ r ih =>
      intro k hk
      rw [pow_succ]
      exact hsupp_mul ih hsupp_P1 k (by nlinarith)
  have heval_P1_pow : ∀ r, ∑ k ∈ Finset.range (r * L + 1), ((P - 1) ^ r).coeff k =
      (TruncOp1.exp A * TruncOp1.exp B - 1) ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, pow_succ]
      have hmul := heval_mul (hsupp_P1_pow r) hsupp_P1
      rw [ih, heval_P1] at hmul
      simpa [Nat.succ_mul] using hmul
  have heval_Z : ∑ k ∈ Finset.range (L * L + 1), Z.coeff k =
      TruncOp1.log (TruncOp1.exp A * TruncOp1.exp B) := by
    simp only [Z, TruncOp1.log_def, logPoly_def, map_sum, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X_pow, ← Algebra.smul_def, fps_sum_coeff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrle : r ≤ L := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hr).2
    simp only [fps_smul_coeff, ← Finset.smul_sum,
      heval_extend (Nat.mul_le_mul_right L hrle) (hsupp_P1_pow r), heval_P1_pow r]
  rw [← heval_Z]
  exact imgL.sum_mem fun k _ ↦ hZ_mem k

end FormalSeriesBchSection

end TauCeti
