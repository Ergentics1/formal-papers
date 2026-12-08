module

public import PaperLib.Algebra.Vertex.Hasse
public import Mathlib.Algebra.Polynomial.Derivation
public import TauCeti.Algebra.Vertex.Commutative

import TauCeti.Algebra.Vertex.Dong
import TauCeti.Data.Nat.Choose.Sum

/-!
# Locality Closure, Dong's Lemma, and Locality-Order Separation

Linear and Hasse-derivative closure of mutual locality (`VertexOperator.IsLocalOfOrder`), Dong's
Lemma with sharp piecewise locality bounds for all $n$-th field products over arbitrary commutative
rings, and the polynomial / Heisenberg locality-separation witnesses over arbitrary nontrivial
commutative rings.

## Main declarations

- `VertexOperator.IsLocalOfOrder.add_left`, `VertexOperator.IsLocalOfOrder.smul_left`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsLocalOfOrder.hasseDeriv_left`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsLocalOfOrder.hasseDeriv`
- `VertexOperator.IsLocalOfOrder.hasseDeriv_normalOrder_left`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsLocalOfOrder.normalOrder_left`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsLocalOfOrder.nthProduct_left`,
  `PaperLib.Algebra.Vertex.VertexOperator.IsLocalOfOrder.nthProduct_right`
- `VertexOperator.isLocalOfOrder_zero_derivation_polynomial_rat`,
  `VertexOperator.heisPolyField`, `VertexOperator.comm_heisPolyField`,
  `VertexOperator.isLocalOfOrder_two_heisPolyField`,
  `VertexOperator.polyNonLocalFieldA`, `VertexOperator.polyNonLocalFieldB`,
  `VertexOperator.not_isLocalOfOrder_polyNonLocalField`
-/

public section

noncomputable section

open Finset PaperLib.Algebra.Vertex.VertexOperator
open scoped VertexOperator

namespace VertexOperator
/-! ### 5. Locality closure and Dong's Lemma -/

section LocalityAndDong
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
private theorem sum_antidiagonal_choose_mul_choose {M : Type*} [AddCommMonoid M]
    (f : ℕ → ℕ → M) (M₀ r : ℕ) :
    ∑ ij ∈ antidiagonal (M₀ + r), ((M₀ + r).choose ij.1 * ij.1.choose r) • f ij.1 ij.2 =
      (M₀ + r).choose r • ∑ ij ∈ antidiagonal M₀, M₀.choose ij.1 • f (ij.1 + r) ij.2 := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ ((M₀ + r).choose i * i.choose r) • f i j),
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ M₀.choose i • f (i + r) j),
    Nat.succ_eq_add_one, Nat.succ_eq_add_one, show M₀ + r + 1 = r + (M₀ + 1) by omega,
    sum_range_add, sum_eq_zero fun i hi ↦ by
      rw [Nat.choose_eq_zero_of_lt (mem_range.mp hi), mul_zero, zero_smul], zero_add, smul_sum]
  exact sum_congr rfl fun i _ ↦ by
    rw [show M₀ + r - (r + i) = M₀ - i by omega, add_comm r i,
      Nat.choose_mul (Nat.le_add_left r i), Nat.add_sub_cancel, Nat.add_sub_cancel, mul_smul]

private abbrev Dist3 (M : Type*) := ℤ → ℤ → ℤ → M

private def diffOp {M : Type*} [AddCommGroup M] (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) :
    AddMonoid.End (Dist3 M) where
  toFun f m n p := f (m + a₁) (n + b₁) (p + c₁) - f (m + a₂) (n + b₂) (p + c₂)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp; abel

private abbrev delta12 {M : Type*} [AddCommGroup M] : AddMonoid.End (Dist3 M) :=
  diffOp 1 0 0 0 1 0

private abbrev delta13 {M : Type*} [AddCommGroup M] : AddMonoid.End (Dist3 M) :=
  diffOp 1 0 0 0 0 1

private abbrev delta23 {M : Type*} [AddCommGroup M] : AddMonoid.End (Dist3 M) :=
  diffOp 0 1 0 0 0 1

@[simp]
private theorem diffOp_apply {M : Type*} [AddCommGroup M]
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) (f : Dist3 M) (m n p : ℤ) :
    diffOp a₁ b₁ c₁ a₂ b₂ c₂ f m n p =
      f (m + a₁) (n + b₁) (p + c₁) - f (m + a₂) (n + b₂) (p + c₂) := rfl

private theorem diffOp_pow_apply {M : Type*} [AddCommGroup M]
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) (N : ℕ) (f : Dist3 M) (m n p : ℤ) :
    ((diffOp a₁ b₁ c₁ a₂ b₂ c₂ : AddMonoid.End (Dist3 M)) ^ N) f m n p =
      ∑ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        f (m + ij.1 * a₁ + ij.2 * a₂) (n + ij.1 * b₁ + ij.2 * b₂)
          (p + ij.1 * c₁ + ij.2 * c₂) := by
  induction N generalizing m n p with
  | zero => simp [HasAntidiagonal.antidiagonal_zero]
  | succ N ih =>
    rw [pow_succ', AddMonoid.End.coe_mul, Function.comp_apply, diffOp_apply, ih, ih]
    let term (i j : ℕ) : M := (-1 : ℤ) ^ j •
      f (m + i * a₁ + j * a₂) (n + i * b₁ + j * b₂) (p + i * c₁ + j * c₂)
    have h1 : ∑ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
          f (m + a₁ + ij.1 * a₁ + ij.2 * a₂) (n + b₁ + ij.1 * b₁ + ij.2 * b₂)
            (p + c₁ + ij.1 * c₁ + ij.2 * c₂) =
        ∑ ij ∈ antidiagonal N, N.choose ij.2 • term (ij.1 + 1) ij.2 :=
      sum_congr rfl fun ij hij ↦ by
        rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm]
        dsimp only [term]; congr 2; congr 1 <;> push_cast <;> ring
    have h2 : -(∑ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
          f (m + a₂ + ij.1 * a₁ + ij.2 * a₂) (n + b₂ + ij.1 * b₁ + ij.2 * b₂)
            (p + c₂ + ij.1 * c₁ + ij.2 * c₂)) =
        ∑ ij ∈ antidiagonal N, N.choose ij.1 • term ij.1 (ij.2 + 1) := by
      rw [← sum_neg_distrib]; refine sum_congr rfl fun ij _ ↦ ?_
      dsimp only [term]; rw [pow_succ]
      have harg : f (m + a₂ + ij.1 * a₁ + ij.2 * a₂) (n + b₂ + ij.1 * b₁ + ij.2 * b₂)
            (p + c₂ + ij.1 * c₁ + ij.2 * c₂) =
          f (m + ij.1 * a₁ + ↑(ij.2 + 1) * a₂) (n + ij.1 * b₁ + ↑(ij.2 + 1) * b₂)
            (p + ij.1 * c₁ + ↑(ij.2 + 1) * c₂) := by congr 1 <;> push_cast <;> ring
      rw [harg]; module
    rw [sub_eq_add_neg, h1, h2, add_comm, ← sum_antidiagonal_choose_succ_nsmul term N]

private theorem delta12_pow_apply {M : Type*} [AddCommGroup M] (N : ℕ) (f : Dist3 M) (m n p : ℤ) :
    ((delta12 : AddMonoid.End (Dist3 M)) ^ N) f m n p =
      ∑ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 • f (m + ij.1) (n + ij.2) p := by
  simpa [delta12] using diffOp_pow_apply 1 0 0 0 1 0 N f m n p

private theorem delta13_pow_apply {M : Type*} [AddCommGroup M] (N : ℕ) (f : Dist3 M) (m n p : ℤ) :
    ((delta13 : AddMonoid.End (Dist3 M)) ^ N) f m n p =
      ∑ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 • f (m + ij.1) n (p + ij.2) := by
  simpa [delta13] using diffOp_pow_apply 1 0 0 0 0 1 N f m n p

private theorem delta23_pow_apply {M : Type*} [AddCommGroup M] (N : ℕ) (f : Dist3 M) (m n p : ℤ) :
    ((delta23 : AddMonoid.End (Dist3 M)) ^ N) f m n p =
      ∑ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 • f m (n + ij.1) (p + ij.2) := by
  simpa [delta23] using diffOp_pow_apply 0 1 0 0 0 1 N f m n p

private theorem commute_diffOp {M : Type*} [AddCommGroup M]
    (a₁ b₁ c₁ a₂ b₂ c₂ d₁ e₁ k₁ d₂ e₂ k₂ : ℤ) :
    Commute (diffOp a₁ b₁ c₁ a₂ b₂ c₂ : AddMonoid.End (Dist3 M))
      (diffOp d₁ e₁ k₁ d₂ e₂ k₂) := by
  ext f m n p; simp only [AddMonoid.End.coe_mul, Function.comp_apply, diffOp_apply,
    add_right_comm m, add_right_comm n, add_right_comm p]
  abel

private theorem end_pow_apply_eq_zero_of_le {M : Type*} [AddCommGroup M]
    {D : AddMonoid.End M} {f : M} {N k : ℕ} (h : (D ^ N) f = 0) (hk : N ≤ k) :
    (D ^ k) f = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm, pow_add, AddMonoid.End.coe_mul, Function.comp_apply, h, map_zero]

private theorem delta23_pow_eq_zero_of_delta12_of_delta13_mul_delta23
    {M : Type*} [AddCommGroup M] {g : Dist3 M} {K N₂ N₃ : ℕ}
    (h12 : ((delta12 : AddMonoid.End (Dist3 M)) ^ K) g = 0)
    (h1323 : (((delta13 : AddMonoid.End (Dist3 M)) ^ N₂ * delta23 ^ N₃ :
      AddMonoid.End (Dist3 M))) g = 0) :
    ((delta23 : AddMonoid.End (Dist3 M)) ^ (K + N₂ + N₃)) g = 0 := by
  have hcomm : Commute (delta13 : AddMonoid.End (Dist3 M)) (-delta12) :=
    (commute_diffOp (M := M) 1 0 0 0 0 1 1 0 0 0 1 0).neg_right
  have hsub : (delta23 : AddMonoid.End (Dist3 M)) = delta13 - delta12 := by
    ext f m n p; change delta23 f m n p = delta13 f m n p - delta12 f m n p
    simp only [delta23, delta13, delta12, diffOp_apply, add_zero]; abel
  have hexp := hcomm.add_pow' (K + N₂)
  rw [← sub_eq_add_neg, ← hsub] at hexp
  have hop : ((delta23 : AddMonoid.End (Dist3 M)) ^ (K + N₂ + N₃)) = ∑ ij ∈ antidiagonal (K + N₂),
        (K + N₂).choose ij.1 • (delta13 ^ ij.1 * (-delta12) ^ ij.2 * delta23 ^ N₃) := by
    rw [pow_add, hexp, sum_mul]; exact sum_congr rfl fun _ _ ↦ smul_mul_assoc _ _ _
  let ev : AddMonoid.End (Dist3 M) →+ Dist3 M := AddMonoidHom.eval g
  change ev (delta23 ^ (K + N₂ + N₃)) = 0
  rw [hop, map_sum]; refine sum_eq_zero fun ij hij ↦ ?_; rw [map_nsmul]
  change (K + N₂).choose ij.1 •
    ((((delta13 : AddMonoid.End (Dist3 M)) ^ ij.1 * (-delta12) ^ ij.2 * delta23 ^ N₃ :
      AddMonoid.End (Dist3 M))) g) = 0
  have hij_eq : ij.1 + ij.2 = K + N₂ := mem_antidiagonal.mp hij
  by_cases hge : K ≤ ij.2
  · have hc23 := (commute_diffOp (M := M) 1 0 0 0 1 0 0 1 0 0 0 1).neg_left.pow_pow ij.2 N₃
    have hneg : (((-delta12 : AddMonoid.End (Dist3 M)) ^ ij.2)) g = 0 := by
      rw [neg_pow (R := AddMonoid.End (Dist3 M)), AddMonoid.End.coe_mul,
        Function.comp_apply, end_pow_apply_eq_zero_of_le h12 hge, map_zero]
    rw [mul_assoc, hc23.eq, ← mul_assoc, AddMonoid.End.coe_mul, Function.comp_apply,
      hneg, map_zero, smul_zero]
  · obtain ⟨r, hr⟩ : ∃ r, ij.1 = r + N₂ := ⟨ij.1 - N₂, by omega⟩
    rw [hr, pow_add, mul_assoc (delta13 ^ r), (hcomm.pow_pow N₂ ij.2).eq,
      ← mul_assoc (delta13 ^ r), mul_assoc _ (delta13 ^ N₂) (delta23 ^ N₃),
      AddMonoid.End.coe_mul, Function.comp_apply, h1323, map_zero, smul_zero]

private def swap12 {M : Type*} (F : Dist3 M) : Dist3 M := fun m n p ↦ F n m p

private def dongI {M : Type*} [AddCommGroup M] (k : ℕ) (F : Dist3 M) : Dist3 M :=
  fun m n p ↦ ∑ᶠ j : ℕ, (j + k).choose k • F (m - j - k - 1) (n + j) p

private theorem dongI_eq_sum {M : Type*} [AddCommGroup M] (k : ℕ) (F : Dist3 M)
    (m n p : ℤ) {P : ℕ} (hP : ∀ j : ℕ, P ≤ j → F (m - j - k - 1) (n + j) p = 0) :
    dongI k F m n p = ∑ j ∈ range P, (j + k).choose k • F (m - j - k - 1) (n + j) p :=
  finsum_eq_sum_of_support_subset _ fun j hj ↦ by
    rw [mem_coe, mem_range]; by_contra! hge; exact hj (by dsimp only; rw [hP j hge, smul_zero])

private def HasRightTrunc {M : Type*} [AddCommGroup M] (F : Dist3 M) : Prop :=
  ∀ p : ℤ, ∃ N : ℕ, ∀ a b : ℤ, (N : ℤ) ≤ b → F a b p = 0

private theorem HasRightTrunc.sub {M : Type*} [AddCommGroup M] {F₁ F₂ : Dist3 M}
    (h₁ : HasRightTrunc F₁) (h₂ : HasRightTrunc F₂) :
    HasRightTrunc (F₁ - F₂) := fun p ↦ by
  obtain ⟨N₁, hN₁⟩ := h₁ p; obtain ⟨N₂, hN₂⟩ := h₂ p
  exact ⟨N₁ + N₂, fun _ _ _ ↦ by
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
      hN₁ _ _ (by omega), hN₂ _ _ (by omega), sub_zero]⟩

private theorem dongI_sub {M : Type*} [AddCommGroup M] (k : ℕ) {F₁ F₂ : Dist3 M}
    (h₁ : HasRightTrunc F₁) (h₂ : HasRightTrunc F₂) :
    dongI k (F₁ - F₂) = dongI k F₁ - dongI k F₂ := by
  ext m n p; obtain ⟨N₁, hN₁⟩ := h₁ p; obtain ⟨N₂, hN₂⟩ := h₂ p
  let P := N₁ + N₂ + n.natAbs + 1; rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
    dongI_eq_sum k (F₁ - F₂) m n p (P := P) (fun _ _ ↦ by
      rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hN₁ _ _ (by omega), hN₂ _ _ (by omega),
        sub_zero]), dongI_eq_sum k F₁ m n p (P := P) (fun _ _ ↦ hN₁ _ _ (by omega)),
    dongI_eq_sum k F₂ m n p (P := P) (fun _ _ ↦ hN₂ _ _ (by omega)), ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ smul_sub _ _ _

private theorem delta12_pow_dongI {M : Type*} [AddCommGroup M] (k : ℕ) {F : Dist3 M}
    (hF : HasRightTrunc F) :
    ((delta12 : AddMonoid.End (Dist3 M)) ^ (k + 1)) (dongI k F) = F := by
  induction k with
  | zero =>
    rw [pow_one]; ext m n p; obtain ⟨N, hN⟩ := hF p; let P := N + n.natAbs + 1
    simp only [delta12, diffOp_apply, add_zero]
    rw [dongI_eq_sum 0 F (m + 1) n p (P := P + 1) (fun _ _ ↦ hN _ _ (by omega)),
      dongI_eq_sum 0 F m (n + 1) p (P := P) (fun _ _ ↦ hN _ _ (by omega)), sum_range_succ']
    simp only [add_zero, Nat.choose_zero_right, one_smul, Nat.cast_zero, sub_zero]
    rw [sum_congr rfl (s₁ := range P) (fun r _ ↦ show
      F (m + 1 - ↑(r + 1) - 1) (n + ↑(r + 1)) p = F (m - r - 1) (n + 1 + r) p by
      congr 1 <;> omega), show m + 1 - 1 = m by omega]; abel
  | succ k ih =>
    have hstep : delta12 (dongI (k + 1) F) = dongI k F := by
      ext m n p; obtain ⟨N, hN⟩ := hF p; let P := N + n.natAbs + 1
      simp only [delta12, diffOp_apply, add_zero]
      rw [dongI_eq_sum (k + 1) F (m + 1) n p (P := P + 1) (fun _ _ ↦ hN _ _ (by omega)),
        dongI_eq_sum (k + 1) F m (n + 1) p (P := P) (fun _ _ ↦ hN _ _ (by omega)),
        dongI_eq_sum k F m n p (P := P + 1) (fun _ _ ↦ hN _ _ (by omega)), sum_range_succ' _ P,
        sum_range_succ' (fun j ↦ (j + k).choose k • F (m - j - k - 1) (n + j) p) P]
      simp only [zero_add, Nat.choose_self, one_smul, Nat.cast_zero, sub_zero, add_zero]
      have hsum : ∑ r ∈ range P, (r + 1 + (k + 1)).choose (k + 1) •
              F (m + 1 - ↑(r + 1) - ↑(k + 1) - 1) (n + ↑(r + 1)) p -
          ∑ j ∈ range P, (j + (k + 1)).choose (k + 1) • F (m - j - ↑(k + 1) - 1) (n + 1 + j) p =
          ∑ r ∈ range P, (r + 1 + k).choose k • F (m - ↑(r + 1) - k - 1) (n + ↑(r + 1)) p := by
        rw [← sum_sub_distrib]; refine sum_congr rfl fun r _ ↦ ?_
        have hbin : (r + 1 + (k + 1)).choose (k + 1) =
            (r + (k + 1)).choose (k + 1) + (r + 1 + k).choose k := by
          rw [show r + 1 + (k + 1) = (r + k + 1) + 1 by omega,
            show r + (k + 1) = r + k + 1 by omega, show r + 1 + k = r + k + 1 by omega,
            Nat.choose_succ_succ, add_comm]
        rw [show m + 1 - ↑(r + 1) - ↑(k + 1) - 1 = m - ↑(r + 1) - k - 1 by omega,
          show m - (r : ℤ) - ↑(k + 1) - 1 = m - ↑(r + 1) - k - 1 by omega,
          show n + 1 + (r : ℤ) = n + ↑(r + 1) by omega, hbin, add_nsmul]; abel
      rw [show m + 1 - ↑(k + 1) - 1 = m - k - 1 by omega, ← hsum]; abel
    rw [pow_succ, AddMonoid.End.coe_mul, Function.comp_apply, hstep, ih]

private theorem delta12_pow_swap12 {M : Type*} [AddCommGroup M] (N : ℕ) (F : Dist3 M) :
    ((delta12 : AddMonoid.End (Dist3 M)) ^ N) (swap12 F) =
      (-1 : ℤ) ^ N • swap12 (((delta12 : AddMonoid.End (Dist3 M)) ^ N) F) := by
  induction N generalizing F with
  | zero => ext; simp [swap12]
  | succ N ih =>
    have hstep : delta12 (swap12 F) = -swap12 (delta12 F) := by
      ext; simp only [delta12, diffOp_apply, swap12, Pi.neg_apply]; abel
    change (delta12 ^ N) (delta12 (swap12 F)) =
      (-1 : ℤ) ^ (N + 1) • swap12 ((delta12 ^ N) (delta12 F))
    rw [hstep, map_neg, ih]; ext; simp only [Pi.neg_apply, Pi.smul_apply, swap12, pow_succ]; module

private theorem diffOp_pow_dongI {M : Type*} [AddCommGroup M]
    (a b : ℤ) (hb : 0 ≤ b) (k N : ℕ) {F : Dist3 M} (hF : HasRightTrunc F) :
    ((diffOp a b 0 0 0 1 : AddMonoid.End (Dist3 M)) ^ N) (dongI k F) =
      dongI k (((diffOp a b 0 0 0 1 : AddMonoid.End (Dist3 M)) ^ N) F) := by
  induction N generalizing F with
  | zero => rfl
  | succ _ ih =>
    have hDF : HasRightTrunc (diffOp a b 0 0 0 1 F) := fun p ↦ by
      obtain ⟨N₁, h₁⟩ := hF p; obtain ⟨N₂, h₂⟩ := hF (p + 1)
      exact ⟨N₁ + N₂, fun _ _ _ ↦ by
        simp only [diffOp_apply, add_zero]; rw [h₁ _ _ (by omega), h₂ _ _ (by omega), sub_zero]⟩
    have hstep : diffOp a b 0 0 0 1 (dongI k F) = dongI k (diffOp a b 0 0 0 1 F) := by
      ext m n p; obtain ⟨N₁, h₁⟩ := hF p; obtain ⟨N₂, h₂⟩ := hF (p + 1)
      let P := N₁ + N₂ + n.natAbs + b.natAbs + 1; simp only [diffOp_apply, add_zero]
      rw [dongI_eq_sum k F (m + a) (n + b) p (P := P) (fun _ _ ↦ h₁ _ _ (by omega)),
        dongI_eq_sum k F m n (p + 1) (P := P) (fun _ _ ↦ h₂ _ _ (by omega)),
        dongI_eq_sum k _ m n p (P := P) (fun _ _ ↦ by
          simp only [diffOp_apply, add_zero]
          rw [h₁ _ _ (by omega), h₂ _ _ (by omega), sub_zero]), ← sum_sub_distrib]
      exact sum_congr rfl fun j _ ↦ by
        simp only [diffOp_apply, add_zero, smul_sub]
        rw [show m + a - (j : ℤ) - k - 1 = m - j - k - 1 + a by omega,
          show n + b + (j : ℤ) = n + j + b by omega]
    change (diffOp a b 0 0 0 1 ^ _) (diffOp a b 0 0 0 1 (dongI k F)) =
      dongI k ((diffOp a b 0 0 0 1 ^ _) (diffOp a b 0 0 0 1 F))
    rw [hstep, ih hDF]

private theorem delta13_pow_swap12 {M : Type*} [AddCommGroup M] (N : ℕ) (F : Dist3 M) :
    ((delta13 : AddMonoid.End (Dist3 M)) ^ N) (swap12 F) =
      swap12 (((delta23 : AddMonoid.End (Dist3 M)) ^ N) F) := by
  induction N generalizing F with
  | zero => rfl
  | succ _ ih =>
    change (delta13 ^ _) (delta13 (swap12 F)) = swap12 ((delta23 ^ _) (delta23 F))
    rw [show delta13 (swap12 F) = swap12 (delta23 F) from rfl, ih]

private theorem delta23_pow_swap12 {M : Type*} [AddCommGroup M] (N : ℕ) (F : Dist3 M) :
    ((delta23 : AddMonoid.End (Dist3 M)) ^ N) (swap12 F) =
      swap12 (((delta13 : AddMonoid.End (Dist3 M)) ^ N) F) := by
  induction N generalizing F with
  | zero => rfl
  | succ _ ih =>
    change (delta23 ^ _) (delta23 (swap12 F)) = swap12 ((delta13 ^ _) (delta13 F))
    rw [show delta23 (swap12 F) = swap12 (delta13 F) from rfl, ih]

private theorem delta1323_dongI_sub_eq_zero {M : Type*} [AddCommGroup M]
    (k N₂ N₃ : ℕ) {F₁ M₁ F₂ : Dist3 M}
    (hF₁ : HasRightTrunc F₁) (hM₁ : HasRightTrunc M₁) (hF₂ : HasRightTrunc F₂)
    (h23 : ((delta23 : AddMonoid.End (Dist3 M)) ^ N₃) (F₁ - M₁) = 0)
    (h13 : ((delta13 : AddMonoid.End (Dist3 M)) ^ N₂) (M₁ - F₂) = 0) :
    (((delta13 : AddMonoid.End (Dist3 M)) ^ N₂ * delta23 ^ N₃ :
      AddMonoid.End (Dist3 M))) (dongI k F₁ - dongI k F₂) = 0 := by
  have hsplit : dongI k F₁ - dongI k F₂ = dongI k (F₁ - M₁) + dongI k (M₁ - F₂) := by
    rw [dongI_sub k hF₁ hM₁, dongI_sub k hM₁ hF₂]; abel
  have hz : dongI k (0 : Dist3 M) = 0 := by ext; simp [dongI]
  have h1 : (((delta13 : AddMonoid.End (Dist3 M)) ^ N₂ * delta23 ^ N₃ :
      AddMonoid.End (Dist3 M))) (dongI k (F₁ - M₁)) = 0 := by
    rw [AddMonoid.End.coe_mul, Function.comp_apply,
      diffOp_pow_dongI 0 1 (by omega) k N₃ (hF₁.sub hM₁), h23, hz, map_zero]
  have h2 : (((delta13 : AddMonoid.End (Dist3 M)) ^ N₂ * delta23 ^ N₃ :
      AddMonoid.End (Dist3 M))) (dongI k (M₁ - F₂)) = 0 := by
    rw [((commute_diffOp (M := M) 1 0 0 0 0 1 0 1 0 0 0 1).pow_pow N₂ N₃).eq,
      AddMonoid.End.coe_mul, Function.comp_apply,
      diffOp_pow_dongI 1 0 (by omega) k N₂ (hM₁.sub hF₂), h13, hz, map_zero]
  rw [hsplit, map_add, h1, h2, add_zero]

private theorem sum_antidiagonal_comm_apply_eq_zero {X Y : VertexOperator R V} {N : ℕ}
    (h : X.IsLocalOfOrder Y N) (L : V →+ V) (w : V) (a b : ℤ) :
    (∑ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
      (L ((X[[a + ij.1]]) ((Y[[b + ij.2]]) w)) -
        L ((Y[[b + ij.2]]) ((X[[a + ij.1]]) w)))) = 0 := by
  have heq : ∀ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        (L ((X[[a + ij.1]]) ((Y[[b + ij.2]]) w)) - L ((Y[[b + ij.2]]) ((X[[a + ij.1]]) w))) =
      L ((N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        (X[[a + ij.1]] * Y[[b + ij.2]] - Y[[b + ij.2]] * X[[a + ij.1]])) w) := fun _ _ ↦ by
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
      map_sub, map_nsmul, map_zsmul]
  rw [sum_congr rfl heq, ← map_sum, ← LinearMap.sum_apply,
    isLocalOfOrder_iff.mp h a b, LinearMap.zero_apply, map_zero]

private theorem map_dongI_apply {k : ℕ} (L : Module.End R V) {Y : VertexOperator R V}
    {w : V} (X : ℤ → Module.End R V) (m n p : ℤ) :
    dongI k (fun a c _ ↦ L ((X a) ((Y[[c]]) w))) m n p =
      L (∑ᶠ j : ℕ, (j + k).choose k • (X (m - j - k - 1)) ((Y[[n + j]]) w)) := by
  obtain ⟨P, hP⟩ := Y.exists_forall_ncoeff_apply_eq_zero w; let P' := P + n.natAbs
  rw [dongI_eq_sum k _ m n p (P := P') (fun _ _ ↦ by rw [hP _ (by omega), map_zero, map_zero]),
    finsum_eq_sum_of_support_subset _ (s := range P') (fun _ hj ↦ by
      rw [mem_coe, mem_range]; by_contra! hge
      exact hj (by dsimp only; rw [hP _ (by omega), map_zero, smul_zero])), map_sum]
  exact sum_congr rfl fun _ _ ↦ by simp only [map_nsmul]

namespace IsLocalOfOrder
/-- The zero field is mutually local of every order `N` on the left with any field. -/
@[simp]
theorem zero_left (B : VertexOperator R V) (N : ℕ) :
    (0 : VertexOperator R V).IsLocalOfOrder B N := isLocalOfOrder_iff.mpr fun _ _ ↦ by simp

/-- The zero field is mutually local of every order `N` on the right with any field. -/
@[simp]
theorem zero_right (A : VertexOperator R V) (N : ℕ) :
    A.IsLocalOfOrder (0 : VertexOperator R V) N := isLocalOfOrder_iff.mpr fun _ _ ↦ by simp

/-- Mutual locality of order `N` is closed under addition in the first argument. -/
theorem add_left {A₁ A₂ B : VertexOperator R V} {N : ℕ}
    (h₁ : A₁.IsLocalOfOrder B N) (h₂ : A₂.IsLocalOfOrder B N) :
    (A₁ + A₂).IsLocalOfOrder B N := by
  rw [isLocalOfOrder_iff]; intro m n
  have heq : ∀ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        ((A₁ + A₂)[[m + ij.1]] * B[[n + ij.2]] - B[[n + ij.2]] * (A₁ + A₂)[[m + ij.1]]) =
      N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        (A₁[[m + ij.1]] * B[[n + ij.2]] - B[[n + ij.2]] * A₁[[m + ij.1]]) +
      N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        (A₂[[m + ij.1]] * B[[n + ij.2]] - B[[n + ij.2]] * A₂[[m + ij.1]]) := by
    intro _ _; simp only [map_add, Pi.add_apply, add_mul, mul_add]
    rw [← smul_add, ← smul_add]; congr 2; abel
  rw [sum_congr rfl heq, sum_add_distrib, isLocalOfOrder_iff.mp h₁ m n,
    isLocalOfOrder_iff.mp h₂ m n, add_zero]

/-- Mutual locality of order `N` is closed under addition in the second argument. -/
theorem add_right {A B₁ B₂ : VertexOperator R V} {N : ℕ}
    (h₁ : A.IsLocalOfOrder B₁ N) (h₂ : A.IsLocalOfOrder B₂ N) :
    A.IsLocalOfOrder (B₁ + B₂) N := (h₁.symm.add_left h₂.symm).symm

/-- Mutual locality of order `N` is closed under `R`-scalar multiplication on the left. -/
theorem smul_left {A B : VertexOperator R V} {N : ℕ} (r : R) (h : A.IsLocalOfOrder B N) :
    (r • A).IsLocalOfOrder B N := by
  rw [isLocalOfOrder_iff]; intro m n
  have heq : ∀ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        ((r • A)[[m + ij.1]] * B[[n + ij.2]] - B[[n + ij.2]] * (r • A)[[m + ij.1]]) =
      r • (N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        (A[[m + ij.1]] * B[[n + ij.2]] - B[[n + ij.2]] * A[[m + ij.1]])) := by
    intro _ _; simp only [map_smul, Pi.smul_apply, smul_mul_assoc, mul_smul_comm, ← smul_sub]
    rw [smul_comm r, smul_comm r]
  rw [sum_congr rfl heq, ← smul_sum, isLocalOfOrder_iff.mp h m n, smul_zero]

/-- Mutual locality of order `N` is closed under `R`-scalar multiplication on the right. -/
theorem smul_right {A B : VertexOperator R V} {N : ℕ} (r : R) (h : A.IsLocalOfOrder B N) :
    A.IsLocalOfOrder (r • B) N := (h.symm.smul_left r).symm

/-- Mutual locality of order `N` is closed under negation on the left. -/
theorem neg_left {A B : VertexOperator R V} {N : ℕ} (h : A.IsLocalOfOrder B N) :
    (-A).IsLocalOfOrder B N := by
  have hn : -A = (-1 : R) • A := (neg_one_smul R A).symm
  rw [isLocalOfOrder_iff, hn]; exact isLocalOfOrder_iff.mp (h.smul_left (-1 : R))

/-- Mutual locality of order `N` is closed under negation on the right. -/
theorem neg_right {A B : VertexOperator R V} {N : ℕ} (h : A.IsLocalOfOrder B N) :
    A.IsLocalOfOrder (-B) N := h.symm.neg_left.symm

/-- Mutual locality of order `N` is closed under subtraction on the left. -/
theorem sub_left {A₁ A₂ B : VertexOperator R V} {N : ℕ}
    (h₁ : A₁.IsLocalOfOrder B N) (h₂ : A₂.IsLocalOfOrder B N) :
    (A₁ - A₂).IsLocalOfOrder B N := by
  have hsub : A₁ - A₂ = A₁ + -A₂ := sub_eq_add_neg A₁ A₂
  rw [isLocalOfOrder_iff, hsub]; exact isLocalOfOrder_iff.mp (h₁.add_left h₂.neg_left)

/-- Mutual locality of order `N` is closed under subtraction on the right. -/
theorem sub_right {A B₁ B₂ : VertexOperator R V} {N : ℕ}
    (h₁ : A.IsLocalOfOrder B₁ N) (h₂ : A.IsLocalOfOrder B₂ N) :
    A.IsLocalOfOrder (B₁ - B₂) N := (h₁.symm.sub_left h₂.symm).symm

/-- Mutual locality of order `N` is closed under finite sums on the left. -/
theorem sum_left {ι : Type*} (s : Finset ι) {A : ι → VertexOperator R V}
    {B : VertexOperator R V} {N : ℕ} (h : ∀ i ∈ s, (A i).IsLocalOfOrder B N) :
    (∑ i ∈ s, A i).IsLocalOfOrder B N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self i s)).add_left (ih fun j hj ↦ h j (mem_insert_of_mem hj))

/-- Mutual locality of order `N` is closed under finite sums on the right. -/
theorem sum_right {ι : Type*} {A : VertexOperator R V} (s : Finset ι)
    {B : ι → VertexOperator R V} {N : ℕ} (h : ∀ i ∈ s, A.IsLocalOfOrder (B i) N) :
    A.IsLocalOfOrder (∑ i ∈ s, B i) N := (sum_left s fun i hi ↦ (h i hi).symm).symm

/-- **Dong's Lemma for Hasse-derivative normal-ordered products (left).** -/
theorem hasseDeriv_normalOrder_left {A B C : VertexOperator R V} {N₁ N₂ N₃ : ℕ}
    (h12 : A.IsLocalOfOrder B N₁) (h13 : A.IsLocalOfOrder C N₂) (h23 : B.IsLocalOfOrder C N₃)
    (k : ℕ) :
    (VertexOperator.normalOrder
      (PaperLib.Algebra.Vertex.VertexOperator.hasseDeriv k A) B).IsLocalOfOrder C
      (N₁ + N₂ + N₃ + k + 1) := by
  rw [isLocalOfOrder_iff]; intro n₀ p₀; ext v
  let F₁ : Dist3 V := fun m n p ↦ (A[[m]]) ((B[[n]]) ((C[[p]]) v))
  let F₂ : Dist3 V := fun m n p ↦ (C[[p]]) ((A[[m]]) ((B[[n]]) v))
  let G₁ : Dist3 V := fun m n p ↦ (B[[n]]) ((A[[m]]) ((C[[p]]) v))
  let G₂ : Dist3 V := fun m n p ↦ (C[[p]]) ((B[[n]]) ((A[[m]]) v))
  have hF₁ : HasRightTrunc F₁ := fun p ↦ by
    obtain ⟨N, hN⟩ := B.exists_forall_ncoeff_apply_eq_zero ((C[[p]]) v)
    exact ⟨N, fun _ b hb ↦ by dsimp only [F₁]; rw [hN b hb, map_zero]⟩
  have hF₂ : HasRightTrunc F₂ := fun _ ↦ by
    obtain ⟨N, hN⟩ := B.exists_forall_ncoeff_apply_eq_zero v
    exact ⟨N, fun _ b hb ↦ by dsimp only [F₂]; rw [hN b hb, map_zero, map_zero]⟩
  have hG₁ : HasRightTrunc (swap12 G₁) := fun p ↦ by
    obtain ⟨N, hN⟩ := A.exists_forall_ncoeff_apply_eq_zero ((C[[p]]) v)
    exact ⟨N, fun _ b hb ↦ by dsimp only [swap12, G₁]; rw [hN b hb, map_zero]⟩
  have hG₂ : HasRightTrunc (swap12 G₂) := fun _ ↦ by
    obtain ⟨N, hN⟩ := A.exists_forall_ncoeff_apply_eq_zero v
    exact ⟨N, fun _ b hb ↦ by dsimp only [swap12, G₂]; rw [hN b hb, map_zero, map_zero]⟩
  let g : Dist3 V := (dongI k F₁ - dongI k F₂) +
    (-1 : ℤ) ^ k • swap12 (dongI k (swap12 G₁) - dongI k (swap12 G₂))
  have hg12 : ((delta12 : AddMonoid.End (Dist3 V)) ^ (N₁ + (k + 1))) g = 0 := by
    rw [pow_add, AddMonoid.End.coe_mul, Function.comp_apply]
    have hk12 : ((delta12 : AddMonoid.End (Dist3 V)) ^ (k + 1)) g = (F₁ - G₁) - (F₂ - G₂) := by
      simp only [g, map_add, map_sub, map_zsmul, delta12_pow_swap12,
        delta12_pow_dongI k hF₁, delta12_pow_dongI k hF₂,
        delta12_pow_dongI k hG₁, delta12_pow_dongI k hG₂]
      ext; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, swap12, smul_sub, smul_smul]
      rw [← pow_add, show k + (k + 1) = 2 * k + 1 by omega, pow_succ,
        even_two_mul k |>.neg_one_pow, one_mul, neg_one_smul]; abel
    rw [hk12, map_sub]; ext m n p
    rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, delta12_pow_apply, delta12_pow_apply]
    change (∑ ij ∈ antidiagonal N₁, N₁.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        ((AddMonoidHom.id V) ((A[[m + ij.1]]) ((B[[n + ij.2]]) ((C[[p]]) v))) -
          (AddMonoidHom.id V) ((B[[n + ij.2]]) ((A[[m + ij.1]]) ((C[[p]]) v))))) -
      (∑ ij ∈ antidiagonal N₁, N₁.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        ((C[[p]]).toAddMonoidHom ((A[[m + ij.1]]) ((B[[n + ij.2]]) v)) -
          (C[[p]]).toAddMonoidHom ((B[[n + ij.2]]) ((A[[m + ij.1]]) v)))) = 0
    rw [sum_antidiagonal_comm_apply_eq_zero h12 (AddMonoidHom.id V) ((C[[p]]) v) m n,
      sum_antidiagonal_comm_apply_eq_zero h12 (C[[p]]).toAddMonoidHom v m n, sub_zero]
  have hg1323 : (((delta13 : AddMonoid.End (Dist3 V)) ^ N₂ * delta23 ^ N₃ :
      AddMonoid.End (Dist3 V))) g = 0 := by
    let M₁ : Dist3 V := fun m n p ↦ (A[[m]]) ((C[[p]]) ((B[[n]]) v))
    let M₂ : Dist3 V := fun m n p ↦ (B[[n]]) ((C[[p]]) ((A[[m]]) v))
    have hM₁ : HasRightTrunc M₁ := fun _ ↦ by
      obtain ⟨N, hN⟩ := B.exists_forall_ncoeff_apply_eq_zero v
      exact ⟨N, fun _ b hb ↦ by dsimp only [M₁]; rw [hN b hb, map_zero, map_zero]⟩
    have hM₂ : HasRightTrunc (swap12 M₂) := fun _ ↦ by
      obtain ⟨N, hN⟩ := A.exists_forall_ncoeff_apply_eq_zero v
      exact ⟨N, fun _ b hb ↦ by dsimp only [swap12, M₂]; rw [hN b hb, map_zero, map_zero]⟩
    have hF1M1 : ((delta23 : AddMonoid.End (Dist3 V)) ^ N₃) (F₁ - M₁) = 0 := by
      ext m n p; rw [delta23_pow_apply]
      exact sum_antidiagonal_comm_apply_eq_zero h23 (A[[m]]).toAddMonoidHom v n p
    have hM1F2 : ((delta13 : AddMonoid.End (Dist3 V)) ^ N₂) (M₁ - F₂) = 0 := by
      ext m n p; rw [delta13_pow_apply]
      exact sum_antidiagonal_comm_apply_eq_zero h13 (AddMonoidHom.id V) ((B[[n]]) v) m p
    have hG1M2 : ((delta23 : AddMonoid.End (Dist3 V)) ^ N₂) (swap12 G₁ - swap12 M₂) = 0 := by
      change ((delta23 : AddMonoid.End (Dist3 V)) ^ N₂) (swap12 (G₁ - M₂)) = 0
      rw [delta23_pow_swap12]; congr 1; ext m n p; rw [delta13_pow_apply]
      exact sum_antidiagonal_comm_apply_eq_zero h13 (B[[n]]).toAddMonoidHom v m p
    have hM2G2 : ((delta13 : AddMonoid.End (Dist3 V)) ^ N₃) (swap12 M₂ - swap12 G₂) = 0 := by
      change ((delta13 : AddMonoid.End (Dist3 V)) ^ N₃) (swap12 (M₂ - G₂)) = 0
      rw [delta13_pow_swap12]; congr 1; ext m n p; rw [delta23_pow_apply]
      exact sum_antidiagonal_comm_apply_eq_zero h23 (AddMonoidHom.id V) ((A[[m]]) v) n p
    have hJ : (((delta13 : AddMonoid.End (Dist3 V)) ^ N₂ * delta23 ^ N₃ :
        AddMonoid.End (Dist3 V)))
        (swap12 (dongI k (swap12 G₁) - dongI k (swap12 G₂))) = 0 := by
      rw [AddMonoid.End.coe_mul, Function.comp_apply, delta23_pow_swap12, delta13_pow_swap12,
        ← Function.comp_apply (f := ⇑(delta23 ^ N₂)), ← AddMonoid.End.coe_mul,
        ((commute_diffOp (M := V) 1 0 0 0 0 1 0 1 0 0 0 1).symm.pow_pow N₂ N₃).eq,
        delta1323_dongI_sub_eq_zero k N₃ N₂ hG₁ hM₂ hG₂ hG1M2 hM2G2]
      ext; simp [swap12]
    simp only [g, map_add, map_zsmul,
      delta1323_dongI_sub_eq_zero k N₂ N₃ hF₁ hM₁ hF₂ hF1M1 hM1F2, hJ, smul_zero, add_zero]
  have hbound : ((delta23 : AddMonoid.End (Dist3 V)) ^ (N₁ + N₂ + N₃ + k + 1)) g = 0 := by
    have h := delta23_pow_eq_zero_of_delta12_of_delta13_mul_delta23 hg12 hg1323
    rwa [show N₁ + (k + 1) + N₂ + N₃ = N₁ + N₂ + N₃ + k + 1 by omega] at h
  have heval := congrFun (congrFun (congrFun hbound 0) n₀) p₀; rw [delta23_pow_apply] at heval
  have hg0 : ∀ b q : ℤ, g 0 b q =
      (((VertexOperator.normalOrder
          (PaperLib.Algebra.Vertex.VertexOperator.hasseDeriv k A) B)[[b]] * C[[q]] -
        C[[q]] * (VertexOperator.normalOrder
          (PaperLib.Algebra.Vertex.VertexOperator.hasseDeriv k A) B)[[b]]) v) := by
    intro b q
    simp only [g, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, swap12, LinearMap.sub_apply,
      mul_apply_eq_comp, normalOrder_hasseDeriv_apply]
    have hI1 := map_dongI_apply (k := k) (LinearMap.id (R := R) (M := V)) (Y := B)
      (w := (C[[q]]) v) (fun a ↦ A[[a]]) 0 b q
    have hI2 := map_dongI_apply (k := k) (C[[q]]) (Y := B) (w := v) (fun a ↦ A[[a]]) 0 b q
    have hJ1 := map_dongI_apply (k := k) (LinearMap.id (R := R) (M := V)) (Y := A)
      (w := (C[[q]]) v) (fun c ↦ B[[c]]) b 0 q
    have hJ2 := map_dongI_apply (k := k) (C[[q]]) (Y := A) (w := v) (fun c ↦ B[[c]]) b 0 q
    dsimp only [F₁, F₂, G₁, G₂, swap12]
    change dongI k (fun a c _ ↦
        (LinearMap.id (R := R) (M := V)) ((A[[a]]) ((B[[c]]) ((C[[q]]) v)))) 0 b q -
      dongI k (fun a c _ ↦ (C[[q]]) ((A[[a]]) ((B[[c]]) v))) 0 b q + (-1 : ℤ) ^ k •
        (dongI k (fun c a _ ↦
            (LinearMap.id (R := R) (M := V)) ((B[[c]]) ((A[[a]]) ((C[[q]]) v)))) b 0 q -
          dongI k (fun c a _ ↦ (C[[q]]) ((B[[c]]) ((A[[a]]) v))) b 0 q) = _
    rw [hI1, hI2, hJ1, hJ2, LinearMap.id_apply, LinearMap.id_apply, map_add, smul_sub,
      ← map_zsmul]
    simp only [zero_sub]
    obtain ⟨Q, hQ⟩ := A.exists_forall_ncoeff_apply_eq_zero v
    obtain ⟨Q₁, hQ₁⟩ := A.exists_forall_ncoeff_apply_eq_zero ((C[[q]]) v)
    have hs (u : V) (N : ℕ) (hN : ∀ m : ℤ, (N : ℤ) ≤ m → (A[[m]]) u = 0) :
        (-1 : ℤ) ^ k • ∑ᶠ j : ℕ, (j + k).choose k • (B[[b - j - k - 1]]) ((A[[0 + j]]) u) =
        ∑ᶠ j : ℕ, (-1 : ℤ) ^ k • (j + k).choose k • (B[[b - j - k - 1]]) ((A[[(j : ℤ)]]) u) := by
      rw [finsum_eq_sum_of_support_subset _ (s := range N) (fun _ hj ↦ by
          rw [mem_coe, mem_range]; by_contra! hge
          exact hj (by dsimp only; rw [zero_add, hN _ (by omega), map_zero, smul_zero])),
        finsum_eq_sum_of_support_subset _ (s := range N) (fun _ hj ↦ by
          rw [mem_coe, mem_range]; by_contra! hge
          exact hj (by dsimp only; rw [hN _ (by omega), map_zero, smul_zero, smul_zero])),
        smul_sum]
      exact sum_congr rfl fun j _ ↦ by rw [zero_add]
    rw [hs ((C[[q]]) v) Q₁ hQ₁, hs v Q hQ]; abel
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply]
  simpa only [Pi.zero_apply, hg0] using heval

end IsLocalOfOrder
end LocalityAndDong
end VertexOperator

namespace PaperLib.Algebra.Vertex.VertexOperator.IsLocalOfOrder

section SharpLocalityAndDong
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Applying `hasseDeriv k` to the left field increases a locality bound by `k`. -/
theorem hasseDeriv_left {A B : VertexOperator R V} {N : ℕ} (h : A.IsLocalOfOrder B N) (k : ℕ) :
    (hasseDeriv k A).IsLocalOfOrder B (N + k) := by
  rw [VertexOperator.isLocalOfOrder_iff]; intro m n
  have hterm : ∀ ij ∈ antidiagonal (N + k), (N + k).choose ij.1 • (-1 : ℤ) ^ ij.2 •
        ((hasseDeriv k A)[[m + ij.1]] * B[[n + ij.2]] -
          B[[n + ij.2]] * (hasseDeriv k A)[[m + ij.1]]) =
      ∑ uv ∈ antidiagonal k, ((-1 : ℤ) ^ k * Ring.choose m uv.1) •
        (((N + k).choose ij.1 * ij.1.choose uv.2) • (-1 : ℤ) ^ ij.2 •
          (A[[m + ij.1 - k]] * B[[n + ij.2]] - B[[n + ij.2]] * A[[m + ij.1 - k]])) := by
    intro ij _; have hcomm : (hasseDeriv k A)[[m + ij.1]] * B[[n + ij.2]] -
          B[[n + ij.2]] * (hasseDeriv k A)[[m + ij.1]] =
        (-1 : ℤ) ^ k • Ring.choose (m + ij.1) k •
          (A[[m + ij.1 - k]] * B[[n + ij.2]] - B[[n + ij.2]] * A[[m + ij.1 - k]]) := by
      rw [ncoeff_hasseDeriv]; simp only [smul_mul_assoc, mul_smul_comm]; module
    rw [hcomm, Ring.add_choose_eq k (Commute.all m (ij.1 : ℤ))]
    simp_rw [Ring.choose_natCast]; rw [sum_smul, smul_sum, smul_sum, smul_sum]
    exact sum_congr rfl fun _ _ ↦ by
      simp only [← natCast_zsmul (G := Module.End R V), smul_smul]; congr 1; push_cast; ring
  rw [sum_congr rfl hterm, sum_comm]; refine sum_eq_zero fun uv huv ↦ ?_; rw [← smul_sum]
  have huv_eq : k = uv.1 + uv.2 := (mem_antidiagonal.mp huv).symm
  have hN : N + k = (N + uv.1) + uv.2 := by omega
  have hinner : ∑ ij ∈ antidiagonal (N + k),
      ((N + k).choose ij.1 * ij.1.choose uv.2) • (-1 : ℤ) ^ ij.2 •
        (A[[m + ij.1 - k]] * B[[n + ij.2]] - B[[n + ij.2]] * A[[m + ij.1 - k]]) =
      ((N + uv.1) + uv.2).choose uv.2 • ∑ ij ∈ antidiagonal (N + uv.1),
        (N + uv.1).choose ij.1 • (-1 : ℤ) ^ ij.2 • (A[[(m - uv.1) + ij.1]] * B[[n + ij.2]] -
            B[[n + ij.2]] * A[[(m - uv.1) + ij.1]]) := by
    rw [hN, VertexOperator.sum_antidiagonal_choose_mul_choose
      (fun i j ↦ (-1 : ℤ) ^ j • (A[[m + i - k]] * B[[n + j]] - B[[n + j]] * A[[m + i - k]]))
      (N + uv.1) uv.2]
    congr 1; exact sum_congr rfl fun ij _ ↦ by
      rw [show m + ↑(ij.1 + uv.2) - (k : ℤ) = m - uv.1 + ij.1 by omega]
  rw [hinner, VertexOperator.isLocalOfOrder_iff.mp (h.mono (Nat.le_add_right N uv.1)) (m - uv.1) n,
    smul_zero, smul_zero]

/-- Applying `hasseDeriv k` to the right field increases a locality bound by `k`. -/
theorem hasseDeriv_right {A B : VertexOperator R V} {N : ℕ} (h : A.IsLocalOfOrder B N) (k : ℕ) :
    A.IsLocalOfOrder (hasseDeriv k B) (N + k) := (hasseDeriv_left h.symm k).symm

/-- Applying `hasseDeriv k` and `hasseDeriv l` raises a locality bound from `N` to `N + k + l`. -/
theorem hasseDeriv {A B : VertexOperator R V} {N : ℕ} (h : A.IsLocalOfOrder B N) (k l : ℕ) :
    (PaperLib.Algebra.Vertex.VertexOperator.hasseDeriv k A).IsLocalOfOrder
      (PaperLib.Algebra.Vertex.VertexOperator.hasseDeriv l B) (N + k + l) :=
  hasseDeriv_right (hasseDeriv_left h k) l

/-- **Dong's Lemma for normal-ordered products (left).** -/
theorem normalOrder_left {A B C : VertexOperator R V} {N₁ N₂ N₃ : ℕ}
    (h12 : A.IsLocalOfOrder B N₁) (h13 : A.IsLocalOfOrder C N₂)
    (h23 : B.IsLocalOfOrder C N₃) :
    (VertexOperator.normalOrder A B).IsLocalOfOrder C (N₁ + N₂ + N₃ + 1) := by
  simpa using VertexOperator.IsLocalOfOrder.hasseDeriv_normalOrder_left h12 h13 h23 0

/-- **Dong's Lemma for normal-ordered products (right).** -/
theorem normalOrder_right {A B C : VertexOperator R V} {N₁ N₂ N₃ : ℕ}
    (h12 : B.IsLocalOfOrder C N₁) (h13 : A.IsLocalOfOrder B N₂)
    (h23 : A.IsLocalOfOrder C N₃) :
    A.IsLocalOfOrder (VertexOperator.normalOrder B C) (N₁ + N₂ + N₃ + 1) :=
  (normalOrder_left h12 h13.symm h23.symm).symm

/-- **Dong's Lemma for unified `ℤ`-indexed field products (left)**: `(A_{(n)} B, C)` is local of
order `N₁ + N₂ + N₃` when `n ≥ 0` and `N₁ + N₂ + N₃ + k + 1` when `n = -k - 1` (`k : ℕ`). -/
theorem nthProduct_left {A B C : VertexOperator R V} {N₁ N₂ N₃ : ℕ}
    (h12 : A.IsLocalOfOrder B N₁) (h13 : A.IsLocalOfOrder C N₂) (h23 : B.IsLocalOfOrder C N₃)
    (n : ℤ) :
    (nthProduct n A B).IsLocalOfOrder C (N₁ + N₂ + N₃ + (-n).toNat) := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, Int.toNat_of_nonpos (by omega : -(k : ℤ) ≤ 0), add_zero,
      nthProduct_natCast]
    exact VertexOperator.IsLocalOfOrder.nonnegResidueProduct_left h12 h13 h23 k
  | negSucc k =>
    have htoNat : (-Int.negSucc k).toNat = k + 1 := rfl
    rw [htoNat, ← add_assoc, show Int.negSucc k = -(k : ℤ) - 1 by omega, nthProduct_neg_succ]
    exact VertexOperator.IsLocalOfOrder.hasseDeriv_normalOrder_left h12 h13 h23 k

/-- **Dong's Lemma for unified `ℤ`-indexed field products (right)**: `(A, B_{(n)} C)` is local of
order `N₁ + N₂ + N₃` when `n ≥ 0` and `N₁ + N₂ + N₃ + k + 1` when `n = -k - 1` (`k : ℕ`). -/
theorem nthProduct_right {A B C : VertexOperator R V} {N₁ N₂ N₃ : ℕ}
    (h12 : B.IsLocalOfOrder C N₁) (h13 : A.IsLocalOfOrder B N₂) (h23 : A.IsLocalOfOrder C N₃)
    (n : ℤ) :
    A.IsLocalOfOrder (nthProduct n B C) (N₁ + N₂ + N₃ + (-n).toNat) :=
  (nthProduct_left h12 h13.symm h23.symm n).symm

end SharpLocalityAndDong

end PaperLib.Algebra.Vertex.VertexOperator.IsLocalOfOrder

namespace VertexOperator

/-! ### 2. Locality-order separation and non-locality witnesses -/

section Witnesses
open scoped Polynomial

/-- Order-`0` locality regime: in `(ℚ[X], d/dX)`, all state fields are mutually local of order `0`,
and the generating field of `X` is nonzero. -/
theorem isLocalOfOrder_zero_derivation_polynomial_rat :
    let A := Derivation.formalVertexAxioms (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X])
    A.field Polynomial.X ≠ 0 ∧ ∀ p q : ℚ[X], (A.field p).IsLocalOfOrder (A.field q) 0 := by
  intro A
  refine ⟨fun h0 ↦ Polynomial.X_ne_zero (by
      have h := A.ncoeff_neg_one_field_apply_vacuum Polynomial.X
      rwa [h0, map_zero, Pi.zero_apply, LinearMap.zero_apply, eq_comm] at h),
    fun p q ↦ isLocalOfOrder_iff.mpr fun m n ↦ ?_⟩
  simp only [HasAntidiagonal.antidiagonal_zero, sum_singleton, Nat.choose_self, pow_zero, one_smul,
    Nat.cast_zero, add_zero]
  cases m with
  | ofNat i =>
    simp [A, Int.ofNat_eq_natCast,
      Derivation.ncoeff_formalVertexAxioms_field_of_nonneg _ _ (Nat.cast_nonneg i)]
  | negSucc i =>
    cases n with
    | ofNat j =>
      simp [A, Int.ofNat_eq_natCast,
        Derivation.ncoeff_formalVertexAxioms_field_of_nonneg _ _ (Nat.cast_nonneg j)]
    | negSucc j =>
      refine LinearMap.ext fun r ↦ ?_
      simp only [A, show Int.negSucc i = -(i : ℤ) - 1 by omega,
        show Int.negSucc j = -(j : ℤ) - 1 by omega,
        Derivation.ncoeff_formalVertexAxioms_field_neg, LinearMap.sub_apply, mul_apply_eq_comp,
        LinearMap.mulLeft_apply, LinearMap.zero_apply]; ring

private def heisPolyMode (R : Type*) [CommRing R] : ℤ → Module.End R (MvPolynomial ℕ R)
  | (0 : ℕ) => 0
  | (k + 1 : ℕ) => (k + 1) • (MvPolynomial.pderiv k).toLinearMap
  | Int.negSucc k => LinearMap.mulLeft R (MvPolynomial.X k)

private theorem bddBelow_heisPolyMode (R : Type*) [CommRing R] (p : MvPolynomial ℕ R) :
    BddBelow (Function.support fun k : ℤ ↦ heisPolyMode R (-k - 1) p) := by
  let M : ℕ := p.vars.sup id + 2
  refine ⟨-(M : ℤ), fun k hk ↦ ?_⟩; by_contra! hlt; apply hk; dsimp only
  obtain ⟨j, hj⟩ : ∃ j : ℕ, -k - 1 = ↑(j + 1) := ⟨(-k - 2).toNat, by omega⟩
  have hnot : j ∉ p.vars := fun hmem ↦ by
    have hle : j ≤ p.vars.sup id := Finset.le_sup (f := id) hmem; omega
  rw [hj]; change (j + 1) • MvPolynomial.pderiv j p = 0
  rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot, smul_zero]

/-- The Heisenberg formal field $J(z)$ on $R[x_1, x_2, \dots]$ (`MvPolynomial ℕ R` with
$x_{k+1} = X_k$), acting by $J_{(-k-1)} = X_k \cdot$, $J_{(0)} = 0$, and
$J_{(k+1)} = (k + 1) \partial / \partial X_k$. -/
def heisPolyField (R : Type*) [CommRing R] : VertexOperator R (MvPolynomial ℕ R) :=
  of_coeff (fun k ↦ heisPolyMode R (-k - 1)) (bddBelow_heisPolyMode R)

/-- Mode formula for the Heisenberg formal field `heisPolyField R`. -/
theorem heisPolyField_def (R : Type*) [CommRing R] (m : ℤ) :
    (heisPolyField R)[[m]] = match m with
      | (0 : ℕ) => 0
      | (k + 1 : ℕ) => (k + 1) • (MvPolynomial.pderiv k).toLinearMap
      | Int.negSucc k => LinearMap.mulLeft R (MvPolynomial.X k) := by
  simp only [heisPolyField, ncoeff_of_coeff, show -(-m - 1) - 1 = m by omega]; rfl

/-- Heisenberg mode commutator $[J_{(m)}, J_{(n)}] = m \delta_{m + n, 0}\,\mathrm{id}$ on
`MvPolynomial ℕ R` over any commutative ring `R`. -/
theorem comm_heisPolyField (R : Type*) [CommRing R] (m n : ℤ) :
    (heisPolyField R)[[m]] * (heisPolyField R)[[n]] -
      (heisPolyField R)[[n]] * (heisPolyField R)[[m]] =
      if m + n = 0 then m • (1 : Module.End R (MvPolynomial ℕ R)) else 0 := by
  simp only [heisPolyField, ncoeff_of_coeff,
    show -(-m - 1) - 1 = m by omega, show -(-n - 1) - 1 = n by omega]
  refine LinearMap.ext fun p ↦ ?_
  cases m with
  | ofNat i =>
    cases i with
    | zero => simp [heisPolyMode]
    | succ i =>
      rw [Int.ofNat_eq_natCast]
      cases n with
      | ofNat j =>
        rw [Int.ofNat_eq_natCast,
          ite_eq_right_iff.mpr fun h : ((i + 1 : ℕ) : ℤ) + j = 0 ↦ by omega]
        cases j with
        | zero => simp [heisPolyMode]
        | succ j =>
          change (i + 1) • MvPolynomial.pderiv i ((j + 1) • MvPolynomial.pderiv j p) -
            (j + 1) • MvPolynomial.pderiv j ((i + 1) • MvPolynomial.pderiv i p) = 0
          rw [map_nsmul, map_nsmul, smul_comm (i + 1) (j + 1), MvPolynomial.pderiv_comm, sub_self]
      | negSucc j =>
        by_cases hij : i = j
        · subst hij; rw [ite_eq_left_iff.mpr fun h ↦
            absurd (by omega : ((i + 1 : ℕ) : ℤ) + Int.negSucc i = 0) h]
          change (i + 1) • MvPolynomial.pderiv i (MvPolynomial.X i * p) -
            MvPolynomial.X i * ((i + 1) • MvPolynomial.pderiv i p) = ((i + 1 : ℕ) : ℤ) • p
          rw [Derivation.leibniz, MvPolynomial.pderiv_X_self]
          simp only [smul_eq_mul, mul_one, smul_add, mul_smul_comm, add_sub_cancel_left,
            natCast_zsmul]
        · rw [ite_eq_right_iff.mpr fun h : ((i + 1 : ℕ) : ℤ) + Int.negSucc j = 0 ↦
            absurd (by omega : i = j) hij]
          change (i + 1) • MvPolynomial.pderiv i (MvPolynomial.X j * p) -
            MvPolynomial.X j * ((i + 1) • MvPolynomial.pderiv i p) = 0
          rw [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne (Ne.symm hij)]
          simp only [smul_eq_mul, mul_zero, add_zero, mul_smul_comm, sub_self]
  | negSucc i =>
    cases n with
    | ofNat j =>
      rw [Int.ofNat_eq_natCast]
      cases j with
      | zero =>
        rw [ite_eq_right_iff.mpr fun h : Int.negSucc i + (0 : ℕ) = 0 ↦ by omega]
        simp [heisPolyMode]
      | succ j =>
        by_cases hij : i = j
        · subst hij; rw [ite_eq_left_iff.mpr fun h ↦
            absurd (by omega : Int.negSucc i + ((i + 1 : ℕ) : ℤ) = 0) h]
          change MvPolynomial.X i * ((i + 1) • MvPolynomial.pderiv i p) -
            (i + 1) • MvPolynomial.pderiv i (MvPolynomial.X i * p) = (Int.negSucc i) • p
          rw [Derivation.leibniz, MvPolynomial.pderiv_X_self]
          simp only [smul_eq_mul, mul_one, smul_add, mul_smul_comm,
            show Int.negSucc i = -((i + 1 : ℕ) : ℤ) by omega, neg_zsmul, natCast_zsmul]; abel
        · rw [ite_eq_right_iff.mpr fun h : Int.negSucc i + ((j + 1 : ℕ) : ℤ) = 0 ↦
            absurd (by omega : i = j) hij]
          change MvPolynomial.X i * ((j + 1) • MvPolynomial.pderiv j p) -
            (j + 1) • MvPolynomial.pderiv j (MvPolynomial.X i * p) = 0
          rw [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne hij]
          simp only [smul_eq_mul, mul_zero, add_zero, mul_smul_comm, sub_self]
    | negSucc j =>
      rw [ite_eq_right_iff.mpr fun h : Int.negSucc i + Int.negSucc j = 0 ↦ by omega]
      simp only [heisPolyMode, LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.mulLeft_apply,
        LinearMap.zero_apply]
      rw [← mul_assoc, ← mul_assoc, mul_comm (MvPolynomial.X i) (MvPolynomial.X j), sub_self]

/-- Over any nontrivial commutative ring `R`, the Heisenberg field `heisPolyField R` on
`MvPolynomial ℕ R` is mutually local with itself of order `2`, but neither of order `0` nor of
order `1`. -/
theorem isLocalOfOrder_two_heisPolyField (R : Type*) [CommRing R] [Nontrivial R] :
    (heisPolyField R).IsLocalOfOrder (heisPolyField R) 2 ∧
      ¬ (heisPolyField R).IsLocalOfOrder (heisPolyField R) 0 ∧
      ¬ (heisPolyField R).IsLocalOfOrder (heisPolyField R) 1 := by
  refine ⟨isLocalOfOrder_iff.mpr fun m n ↦ ?_, fun h0 ↦ ?_, fun h1 ↦ ?_⟩
  · simp only [Nat.sum_antidiagonal_succ, HasAntidiagonal.antidiagonal_zero, sum_singleton,
      comm_heisPolyField, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
      show m + 2 + (n + 0) = m + n + 2 by omega, show m + 1 + (n + 1) = m + n + 2 by omega,
      show m + 0 + (n + 2) = m + n + 2 by omega]
    split_ifs
    · module
    · simp
  · have hev := LinearMap.congr_fun (isLocalOfOrder_iff.mp h0 1 (-1)) (1 : MvPolynomial ℕ R)
    simp [HasAntidiagonal.antidiagonal_zero, comm_heisPolyField] at hev
  · have hev := LinearMap.congr_fun (isLocalOfOrder_iff.mp h1 0 (-1)) (1 : MvPolynomial ℕ R)
    simp [Nat.sum_antidiagonal_succ, comm_heisPolyField] at hev

private def polyNonLocalModeA (R : Type*) [CommRing R] : ℤ → Module.End R R[X]
  | (_ : ℕ) => 0
  | Int.negSucc k => (Polynomial.monomial k).comp (Polynomial.lcoeff R 0)

private def polyNonLocalModeB (R : Type*) [CommRing R] : ℤ → Module.End R R[X]
  | (n : ℕ) => (Polynomial.monomial 0).comp (Polynomial.lcoeff R n)
  | Int.negSucc _ => 0

private theorem bddBelow_polyNonLocalModeA (R : Type*) [CommRing R] (p : R[X]) :
    BddBelow (Function.support fun k : ℤ ↦ polyNonLocalModeA R (-k - 1) p) :=
  ⟨0, fun k hk ↦ not_lt.mp fun hlt ↦ hk <| by
    dsimp only; obtain ⟨n, hn⟩ : ∃ n : ℕ, -k - 1 = (n : ℤ) := ⟨(-k - 1).toNat, by omega⟩
    rw [hn]; rfl⟩

private theorem bddBelow_polyNonLocalModeB (R : Type*) [CommRing R] (p : R[X]) :
    BddBelow (Function.support fun k : ℤ ↦ polyNonLocalModeB R (-k - 1) p) := by
  refine ⟨-(p.natDegree : ℤ) - 2, fun k hk ↦ ?_⟩
  by_contra! hlt; apply hk; dsimp only
  obtain ⟨n, hn⟩ : ∃ n : ℕ, -k - 1 = (n : ℤ) := ⟨(-k - 1).toNat, by omega⟩
  rw [hn]; change Polynomial.monomial 0 (p.coeff n) = 0
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

/-- Formal field $A(z)$ on $R[t]$ (`R[X]`) with $A_{(-k-1)}(p) = p(0) t^k$ (`k : ℕ`) and
$A_{(n)} = 0$ for $n \ge 0$. -/
def polyNonLocalFieldA (R : Type*) [CommRing R] : VertexOperator R R[X] :=
  of_coeff (fun k ↦ polyNonLocalModeA R (-k - 1)) (bddBelow_polyNonLocalModeA R)

/-- Mode formula for the non-local witness field `polyNonLocalFieldA R`. -/
theorem polyNonLocalFieldA_def (R : Type*) [CommRing R] (m : ℤ) :
    (polyNonLocalFieldA R)[[m]] = match m with
      | (_ : ℕ) => 0
      | Int.negSucc k => (Polynomial.monomial k).comp (Polynomial.lcoeff R 0) := by
  simp only [polyNonLocalFieldA, ncoeff_of_coeff, show -(-m - 1) - 1 = m by omega]; rfl

/-- Formal field $B(w)$ on $R[t]$ (`R[X]`) with $B_{(n)}(p) = \mathrm{coeff}_n(p)$ (`n : ℕ`) and
$B_{(n)} = 0$ for $n < 0$. -/
def polyNonLocalFieldB (R : Type*) [CommRing R] : VertexOperator R R[X] :=
  of_coeff (fun k ↦ polyNonLocalModeB R (-k - 1)) (bddBelow_polyNonLocalModeB R)

/-- Mode formula for the non-local witness field `polyNonLocalFieldB R`. -/
theorem polyNonLocalFieldB_def (R : Type*) [CommRing R] (m : ℤ) :
    (polyNonLocalFieldB R)[[m]] = match m with
      | (n : ℕ) => (Polynomial.monomial 0).comp (Polynomial.lcoeff R n)
      | Int.negSucc _ => 0 := by
  simp only [polyNonLocalFieldB, ncoeff_of_coeff, show -(-m - 1) - 1 = m by omega]; rfl

/-- Over any nontrivial commutative ring `R`, `(polyNonLocalFieldA R, polyNonLocalFieldB R)` on
`R[X]` is not mutually local of any order `N : ℕ`. -/
theorem not_isLocalOfOrder_polyNonLocalField (R : Type*) [CommRing R] [Nontrivial R] (N : ℕ) :
    ¬ (polyNonLocalFieldA R).IsLocalOfOrder (polyNonLocalFieldB R) N := by
  intro hN; cases N with
  | zero =>
    have h0 := LinearMap.congr_fun (isLocalOfOrder_iff.mp hN (-2) 1) Polynomial.X
    simp only [HasAntidiagonal.antidiagonal_zero, sum_singleton, Nat.choose_self, pow_zero,
      one_smul, Nat.cast_zero, add_zero, polyNonLocalFieldA, polyNonLocalFieldB, ncoeff_of_coeff,
      LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.zero_apply] at h0
    change polyNonLocalModeA R (-2) (polyNonLocalModeB R 1 Polynomial.X) -
      polyNonLocalModeB R 1 (polyNonLocalModeA R (-2) Polynomial.X) = 0 at h0
    have h1 : polyNonLocalModeB R 1 (Polynomial.X : R[X]) = 1 := by simp [polyNonLocalModeB]
    have h2 : polyNonLocalModeA R (-2) (1 : R[X]) = Polynomial.X := by
      change Polynomial.monomial 1 ((1 : R[X]).coeff 0) = Polynomial.X; simp [Polynomial.X]
    have h3 : polyNonLocalModeA R (-2) (Polynomial.X : R[X]) = 0 := by
      change Polynomial.monomial 1 ((Polynomial.X : R[X]).coeff 0) = 0; simp
    rw [h1, h2, h3, map_zero, sub_zero] at h0; exact Polynomial.X_ne_zero h0
  | succ N =>
    have h := LinearMap.congr_fun (isLocalOfOrder_iff.mp hN (-(N + 1 : ℤ) - 1) 0) (1 : R[X])
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      mul_apply_eq_comp, LinearMap.zero_apply, polyNonLocalFieldA, polyNonLocalFieldB,
      ncoeff_of_coeff, show ∀ m : ℤ, -(-m - 1) - 1 = m by intro m; omega] at h
    have hterm : ∀ ij ∈ antidiagonal (N + 1), (N + 1).choose ij.1 • (-1 : ℤ) ^ ij.2 •
          (polyNonLocalModeA R (-(N + 1 : ℤ) - 1 + ij.1) (polyNonLocalModeB R (0 + ij.2) 1) -
            polyNonLocalModeB R (0 + ij.2)
              (polyNonLocalModeA R (-(N + 1 : ℤ) - 1 + ij.1) 1)) =
        (if ij = (N + 1, 0) then (1 : R[X]) else 0) -
          (N + 1).choose ij.1 • (-1 : ℤ) ^ ij.2 • (1 : R[X]) := by
      intro ij hij; have hij_sum : ij.1 + ij.2 = N + 1 := mem_antidiagonal.mp hij
      have hb1 : polyNonLocalModeB R (ij.2 : ℤ) (polyNonLocalModeA R (Int.negSucc ij.2) 1) = 1 := by
        change Polynomial.monomial 0 ((Polynomial.monomial ij.2 ((1 : R[X]).coeff 0)).coeff ij.2) =
          1; simp
      rw [show -(N + 1 : ℤ) - 1 + ij.1 = Int.negSucc ij.2 by omega,
        show (0 : ℤ) + ij.2 = (ij.2 : ℤ) by omega, hb1, smul_sub, smul_sub]; congr 1
      by_cases hj0 : ij.2 = 0
      · have hij_eq : ij = (N + 1, 0) := Prod.ext (by omega) hj0
        rw [hij_eq, ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0]
        simp [polyNonLocalModeA, polyNonLocalModeB]
      · have hij_ne : ij ≠ (N + 1, 0) := fun heq ↦ hj0 (congrArg Prod.snd heq)
        rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hij_ne]
        have hb0 : polyNonLocalModeB R (ij.2 : ℤ) (1 : R[X]) = 0 := by
          change Polynomial.monomial 0 ((1 : R[X]).coeff ij.2) = 0
          rw [Polynomial.coeff_one, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hj0, map_zero]
        rw [hb0, map_zero, smul_zero, smul_zero]
    rw [sum_congr rfl hterm, sum_sub_distrib, sum_ite_eq' _ (N + 1, 0),
      ite_eq_left_iff.mpr fun h0 ↦ absurd (mem_antidiagonal.mpr (add_zero (N + 1))) h0] at h
    have hbinom : (∑ ij ∈ antidiagonal (N + 1),
        (N + 1).choose ij.1 • (-1 : ℤ) ^ ij.2 • (1 : R[X])) = 0 := by
      have h0 : ∑ i ∈ range (N + 1 + 1), ((N + 1).choose i : ℤ) * (-1 : ℤ) ^ (N + 1 - i) = 0 := by
        have hp : ((1 : ℤ) + (-1 : ℤ)) ^ (N + 1) = 0 := by simp
        rw [add_pow] at hp; rw [← hp]; exact sum_congr rfl fun _ _ ↦ by ring
      rw [Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ (N + 1).choose i • (-1 : ℤ) ^ j • (1 : R[X])),
        sum_congr rfl (fun i (_ : i ∈ range (N + 1).succ) ↦ show
          (N + 1).choose i • (-1 : ℤ) ^ (N + 1 - i) • (1 : R[X]) =
          (((N + 1).choose i : ℤ) * (-1 : ℤ) ^ (N + 1 - i)) • (1 : R[X]) by
          rw [← natCast_zsmul (G := R[X]), smul_smul]),
        ← sum_smul, Nat.succ_eq_add_one, h0, zero_smul]
    rw [hbinom, sub_zero] at h; exact one_ne_zero h
end Witnesses
end VertexOperator
