module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Generators
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Pieri

/-!
# Stable Pieri Rules, Alternating Vertical Strips, and Cycle-Matroid $Z$-Polynomials

This module builds on the horizontal- and vertical-strip Pieri rules from
`TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Pieri`, provides decidable predicates and
Schur-basis coordinate formulas, introduces the canonical partition families
`TauCeti.Nat.Partition.twoRowTail` ($(a, 2^k)$ for $a \ge 2$) and `TauCeti.Nat.Partition.twoOne`
($(2^k, 1^m)$), proves the Gao–Li–Xie alternating vertical-strip Pieri identity
$\sum_{j=0}^m (-1)^j e_{m-j} s_{(j+2, 2^k)} = s_{(2^{k+1}, 1^m)}$, and proves the palindromicity
of the cycle-matroid Kazhdan–Lusztig and $Z$-polynomial symmetric functions.

## Main declarations

- `YoungDiagram.decidableInterlacedBy`, `YoungDiagram.decidableIsVerticalStrip`
- `TauCeti.stableSchurBasis_repr_stableSchur_mul_stableHsymm`,
  `TauCeti.stableSchurBasis_repr_stableSchur_mul_stableEsymm`,
  `TauCeti.stableSchurBasis_repr_of_stableHsymm_mul_of_stableSchur`,
  `TauCeti.stableSchurBasis_repr_of_stableEsymm_mul_of_stableSchur`
- `TauCeti.Nat.Partition.twoRowTail`, `TauCeti.Nat.Partition.twoOne`
- `TauCeti.SymmetricFunction.sum_alternating_stableEsymm_mul_stableSchur_twoRowTail`,
  `TauCeti.SymmetricFunction.sum_alternating_stableEsymm_mul_stableSchur_twoRowTail_of_one_le`
- `TauCeti.SymmetricFunction.cycleKLSym`, `TauCeti.SymmetricFunction.cycleZSym`,
  `TauCeti.SymmetricFunction.coeff_cycleKLSym_eq_zero_of_le`,
  `TauCeti.SymmetricFunction.coeff_cycleZSym_eq_zero_of_lt`,
  `TauCeti.SymmetricFunction.isPalindromic_cycleZSym`
-/

public section

namespace YoungDiagram
/-- Bounded row-length decidability of horizontal-strip interlacing `μ.InterlacedBy ν`. -/
instance decidableInterlacedBy (μ ν : YoungDiagram) : Decidable (μ.InterlacedBy ν) :=
  decidable_of_iff
    (∀ i ∈ Finset.range (max (μ.colLen 0) (ν.colLen 0)),
      μ.rowLen (i + 1) ≤ ν.rowLen i ∧ ν.rowLen i ≤ μ.rowLen i)
    ⟨fun h ↦ interlacedBy_iff.mpr fun i ↦ by
      by_cases hi : i < max (μ.colLen 0) (ν.colLen 0)
      · exact h i (Finset.mem_range.mpr hi)
      · have hμ : μ.colLen 0 ≤ i := (le_max_left _ _).trans (not_lt.mp hi)
        have hν : ν.colLen 0 ≤ i := (le_max_right _ _).trans (not_lt.mp hi)
        rw [rowLen_eq_zero_of_colLen_le (hμ.trans (Nat.le_succ i)),
          rowLen_eq_zero_of_colLen_le hν, rowLen_eq_zero_of_colLen_le hμ]
        exact ⟨le_rfl, le_rfl⟩,
     fun h i _ ↦ interlacedBy_iff.mp h i⟩

/-- Bounded row-length decidability of vertical-strip containment `μ.IsVerticalStrip ν`. -/
instance decidableIsVerticalStrip (μ ν : YoungDiagram) : Decidable (μ.IsVerticalStrip ν) :=
  decidable_of_iff
    (∀ i ∈ Finset.range (max (μ.colLen 0) (ν.colLen 0)),
      ν.rowLen i ≤ μ.rowLen i ∧ μ.rowLen i ≤ ν.rowLen i + 1)
    ⟨fun h ↦ isVerticalStrip_iff.mpr fun i ↦ by
      by_cases hi : i < max (μ.colLen 0) (ν.colLen 0)
      · exact h i (Finset.mem_range.mpr hi)
      · have hμ : μ.colLen 0 ≤ i := (le_max_left _ _).trans (not_lt.mp hi)
        have hν : ν.colLen 0 ≤ i := (le_max_right _ _).trans (not_lt.mp hi)
        rw [rowLen_eq_zero_of_colLen_le hμ, rowLen_eq_zero_of_colLen_le hν]
        exact ⟨le_rfl, Nat.zero_le 1⟩,
     fun h i _ ↦ isVerticalStrip_iff.mp h i⟩
end YoungDiagram

namespace TauCeti
open DirectSum Finset MvPolynomial
open YoungDiagram (ofPartition card_ofPartition)

/-! ### 1. Schur-basis coordinate formulas for the stable Pieri rules -/

section StablePieriRepr
variable {R : Type*} [CommRing R] {n : ℕ}
private theorem stableSchurBasis_repr_sum_filter {m : ℕ} (P : m.Partition → Prop)
    [DecidablePred P] (μ : m.Partition) :
    (stableSchurBasis R m).repr (∑ κ ∈ {κ : m.Partition | P κ}, stableSchur R κ) μ =
      if P μ then 1 else 0 := by
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [← stableSchurBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hμ : P μ
  · rw [Finset.sum_eq_single μ (fun κ _ hκ ↦ ite_eq_right hκ)
      (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hμ⟩) hnot),
      ite_eq_left rfl, ite_eq_left hμ]
  · rw [ite_eq_right hμ]
    exact Finset.sum_eq_zero fun κ hκ ↦
      ite_eq_right fun hEq : κ = μ ↦ hμ (hEq ▸ (Finset.mem_filter.mp hκ).2)

private theorem stableSchurBasis_repr_sum_of_filter_cast {a b : ℕ} (hab : a = b)
    (Q : YoungDiagram → Prop) [DecidablePred Q] (μ : b.Partition) :
    (stableSchurBasis R b).repr
        (((∑ κ ∈ {κ : a.Partition | Q (ofPartition κ)},
          (DirectSum.of _ a (stableSchur R κ) : SymmetricFunction R)) : SymmetricFunction R) b) μ =
      if Q (ofPartition μ) then 1 else 0 := by
  subst hab; rw [DirectSum.sum_apply]; simp only [DirectSum.of_eq_same]
  exact stableSchurBasis_repr_sum_filter (fun κ ↦ Q (ofPartition κ)) μ

/-- Schur-basis coordinate of $s_\nu \cdot h_r$ in $\Lambda_R^{n+r}$. -/
@[simp, grind =]
theorem stableSchurBasis_repr_stableSchur_mul_stableHsymm (ν : n.Partition) (r : ℕ)
    (μ : (n + r).Partition) :
    (stableSchurBasis R (n + r)).repr
        (stableSymmetricMul R n r (stableSchur R ν) (stableHsymm R r)) μ =
      if (ofPartition μ).InterlacedBy (ofPartition ν) then 1 else 0 := by
  rw [stableSymmetricMul_stableSchur_stableHsymm]
  convert stableSchurBasis_repr_sum_filter (fun κ ↦ (ofPartition κ).InterlacedBy (ofPartition ν)) μ

/-- Schur-basis coordinate of $s_\nu \cdot e_r$ in $\Lambda_R^{n+r}$. -/
@[simp, grind =]
theorem stableSchurBasis_repr_stableSchur_mul_stableEsymm (ν : n.Partition) (r : ℕ)
    (μ : (n + r).Partition) :
    (stableSchurBasis R (n + r)).repr
        (stableSymmetricMul R n r (stableSchur R ν) (stableEsymm R r)) μ =
      if (ofPartition μ).IsVerticalStrip (ofPartition ν) then 1 else 0 := by
  rw [stableSymmetricMul_stableSchur_stableEsymm]
  convert stableSchurBasis_repr_sum_filter
    (fun κ ↦ (ofPartition κ).IsVerticalStrip (ofPartition ν)) μ

/-- Schur-basis coordinate of the degree-$(n+r)$ component of $h_r \cdot s_\nu$ in $\Lambda_R$. -/
@[simp, grind =]
theorem stableSchurBasis_repr_of_stableHsymm_mul_of_stableSchur (r : ℕ) (ν : n.Partition)
    (μ : (n + r).Partition) :
    (stableSchurBasis R (n + r)).repr
        (((DirectSum.of _ r (stableHsymm R r) *
          DirectSum.of _ n (stableSchur R ν) : SymmetricFunction R)) (n + r)) μ =
      if (ofPartition μ).InterlacedBy (ofPartition ν) then 1 else 0 := by
  rw [SymmetricFunction.of_stableHsymm_mul_of_stableSchur]
  convert stableSchurBasis_repr_sum_of_filter_cast rfl (·.InterlacedBy (ofPartition ν)) μ

/-- Schur-basis coordinate of the degree-$(n+r)$ component of $e_r \cdot s_\nu$ in $\Lambda_R$. -/
@[simp, grind =]
theorem stableSchurBasis_repr_of_stableEsymm_mul_of_stableSchur (r : ℕ) (ν : n.Partition)
    (μ : (n + r).Partition) :
    (stableSchurBasis R (n + r)).repr
        (((DirectSum.of _ r (stableEsymm R r) *
          DirectSum.of _ n (stableSchur R ν) : SymmetricFunction R)) (n + r)) μ =
      if (ofPartition μ).IsVerticalStrip (ofPartition ν) then 1 else 0 := by
  rw [SymmetricFunction.of_stableEsymm_mul_of_stableSchur]
  convert stableSchurBasis_repr_sum_of_filter_cast rfl (·.IsVerticalStrip (ofPartition ν)) μ
end StablePieriRepr

/-! ### 2. Canonical partition constructors `twoRowTail` and `twoOne` -/

namespace Nat.Partition
private theorem sort_replicate_ge (k c : ℕ) :
    (Multiset.replicate k c).sort (· ≥ ·) = List.replicate k c := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.sort_cons c (Multiset.replicate k c) (· ≥ ·)
      fun b hb ↦ by rw [Multiset.eq_of_mem_replicate hb], ih, List.replicate_succ]

private theorem card_filter_replicate (p : ℕ → Prop) [DecidablePred p] (k c : ℕ) :
    ((Multiset.replicate k c).filter p).card = if p c then k else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.filter_cons]; split_ifs with h <;> simp [ih, h]

/-- The partition $(a, 2^k)$ of $a + 2k$ ($a \ge 2$), with parts `a ::ₘ Multiset.replicate k 2`. -/
def twoRowTail (a k : ℕ) (ha : 2 ≤ a) : (a + 2 * k).Partition where
  parts := a ::ₘ Multiset.replicate k 2
  parts_pos {x} hx := by
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · omega
    · rw [Multiset.eq_of_mem_replicate hx]; omega
  parts_sum := by simp [mul_comm]

@[simp, grind =] theorem twoRowTail_parts (a k : ℕ) (ha : 2 ≤ a) :
    (twoRowTail a k ha).parts = a ::ₘ Multiset.replicate k 2 := (rfl)

/-- Number of parts of `twoRowTail a k ha`: $\ell(a, 2^k) = k + 1$. -/
theorem card_parts_twoRowTail (a k : ℕ) (ha : 2 ≤ a) :
    (twoRowTail a k ha).parts.card = k + 1 := by simp

/-- Decreasingly sorted parts of `twoRowTail a k ha`: `a :: List.replicate k 2`. -/
theorem sort_parts_twoRowTail (a k : ℕ) (ha : 2 ≤ a) :
    (twoRowTail a k ha).parts.sort (· ≥ ·) = a :: List.replicate k 2 := by
  rw [twoRowTail_parts, Multiset.sort_cons a (Multiset.replicate k 2) (· ≥ ·)
    fun b hb ↦ by rw [Multiset.eq_of_mem_replicate hb]; exact ha, sort_replicate_ge]

/-- Row lengths of $(a, 2^k)$: $a$ at row $0$, $2$ for $1 \le i \le k$, and $0$ for $i > k$. -/
@[grind =] theorem rowLen_ofPartition_twoRowTail (a k : ℕ) (ha : 2 ≤ a) (i : ℕ) :
    (ofPartition (twoRowTail a k ha)).rowLen i =
      if i = 0 then a else if i ≤ k then 2 else 0 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_twoRowTail]
  rcases i with _ | i
  · rfl
  · simp only [Nat.succ_ne_zero, ↓reduceIte, List.getD_cons_succ]
    by_cases hi : i < k
    · rw [ite_eq_left (by omega), List.getD_eq_getElem _ _ (by simpa using hi),
        List.getElem_replicate]
    · rw [ite_eq_right (by omega), List.getD_eq_default _ _ (by simpa using not_lt.mp hi)]

/-- Column lengths of $(a, 2^k)$: $k + 1$ for $j < 2$, $1$ for $2 \le j < a$, $0$ for $j \ge a$. -/
@[grind =] theorem colLen_ofPartition_twoRowTail (a k : ℕ) (ha : 2 ≤ a) (j : ℕ) :
    (ofPartition (twoRowTail a k ha)).colLen j =
      if j < 2 then k + 1 else if j < a then 1 else 0 := by
  rw [YoungDiagram.colLen_ofPartition, twoRowTail_parts, Multiset.filter_cons]
  by_cases hj2 : j < 2
  · simp [hj2, hj2.trans_le ha, card_filter_replicate, add_comm]
  · by_cases hja : j < a <;> simp [hj2, hja, card_filter_replicate]

/-- Number of cells of `ofPartition (twoRowTail a k ha)`. -/
theorem card_ofPartition_twoRowTail (a k : ℕ) (ha : 2 ≤ a) :
    (ofPartition (twoRowTail a k ha)).card = a + 2 * k := YoungDiagram.card_ofPartition _

/-- The two-column partition $(2^k, 1^m)$ of $2k + m$, with parts
`Multiset.replicate k 2 + Multiset.replicate m 1`. -/
def twoOne (k m : ℕ) : (2 * k + m).Partition where
  parts := Multiset.replicate k 2 + Multiset.replicate m 1
  parts_pos {x} hx := by
    rcases Multiset.mem_add.mp hx with hx | hx <;> · rw [Multiset.eq_of_mem_replicate hx]; omega
  parts_sum := by simp [mul_comm]

@[simp, grind =] theorem twoOne_parts (k m : ℕ) :
    (twoOne k m).parts = Multiset.replicate k 2 + Multiset.replicate m 1 := (rfl)

/-- Number of parts of `twoOne k m`: $\ell(2^k, 1^m) = k + m$. -/
theorem card_parts_twoOne (k m : ℕ) : (twoOne k m).parts.card = k + m := by simp

/-- Decreasingly sorted parts of `twoOne k m`: `List.replicate k 2 ++ List.replicate m 1`. -/
theorem sort_parts_twoOne (k m : ℕ) :
    (twoOne k m).parts.sort (· ≥ ·) = List.replicate k 2 ++ List.replicate m 1 := by
  rw [twoOne_parts]
  induction k with
  | zero => simp [sort_replicate_ge]
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.cons_add,
      Multiset.sort_cons 2 (Multiset.replicate k 2 + Multiset.replicate m 1) (· ≥ ·) fun b hb ↦ by
        rcases Multiset.mem_add.mp hb with hb | hb
        · rw [Multiset.eq_of_mem_replicate hb]
        · rw [Multiset.eq_of_mem_replicate hb]; omega,
      ih, List.replicate_succ, List.cons_append]

/-- Row lengths of $(2^k, 1^m)$: $2$ for $i < k$, $1$ for $k \le i < k + m$, and $0$ otherwise. -/
@[grind =] theorem rowLen_ofPartition_twoOne (k m i : ℕ) :
    (ofPartition (twoOne k m)).rowLen i =
      if i < k then 2 else if i < k + m then 1 else 0 := by
  rw [YoungDiagram.rowLen_ofPartition, sort_parts_twoOne]
  by_cases hik : i < k
  · rw [ite_eq_left hik, List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_left (by simpa using hik), List.getElem_replicate]
  · rw [ite_eq_right hik]
    by_cases him : i < k + m
    · rw [ite_eq_left him, List.getD_eq_getElem _ _ (by simpa using him),
        List.getElem_append_right (by simpa using not_lt.mp hik)]
      simp
    · rw [ite_eq_right him, List.getD_eq_default _ _ (by simpa using not_lt.mp him)]

/-- Column lengths of $(2^k, 1^m)$: $k + m$ at $j = 0$, $k$ at $j = 1$, and $0$ for $j \ge 2$. -/
@[grind =] theorem colLen_ofPartition_twoOne (k m j : ℕ) :
    (ofPartition (twoOne k m)).colLen j =
      if j = 0 then k + m else if j = 1 then k else 0 := by
  rw [YoungDiagram.colLen_ofPartition, twoOne_parts, Multiset.filter_add, Multiset.card_add,
    card_filter_replicate, card_filter_replicate]
  rcases j with _ | _ | j <;> simp

/-- Number of cells of `ofPartition (twoOne k m)`. -/
theorem card_ofPartition_twoOne (k m : ℕ) :
    (ofPartition (twoOne k m)).card = 2 * k + m := YoungDiagram.card_ofPartition _
end Nat.Partition

/-! ### 3. Gao–Li–Xie alternating $e$-Pieri identity -/

section AlternatingPieri
variable {R : Type*} [CommRing R]
private theorem sum_range_rowLen_le_card (D : YoungDiagram) (M : ℕ) :
    ∑ i ∈ Finset.range M, D.rowLen i ≤ D.card := by
  rw [D.sum_range_rowLen_eq_card_filter_fst]; exact Finset.card_filter_le _ _

private theorem isVerticalStrip_twoRowTail_iff {D : YoungDiagram} {j k : ℕ} :
    D.IsVerticalStrip (ofPartition (Nat.Partition.twoRowTail (j + 2) k (by omega))) ↔
      (j + 2 ≤ D.rowLen 0 ∧ D.rowLen 0 ≤ j + 3) ∧
      (∀ i, 1 ≤ i → i ≤ k → 2 ≤ D.rowLen i ∧ D.rowLen i ≤ 3) ∧
      (∀ i, k < i → D.rowLen i ≤ 1) := by
  rw [YoungDiagram.isVerticalStrip_iff]
  refine ⟨fun h ↦ ⟨by have h0 := h 0; rwa [Nat.Partition.rowLen_ofPartition_twoRowTail,
      ite_eq_left rfl] at h0, fun i hi1 hik ↦ ?_, fun i hik ↦ ?_⟩, ?_⟩
  · have hi := h i
    rwa [Nat.Partition.rowLen_ofPartition_twoRowTail, ite_eq_right (by omega),
      ite_eq_left hik] at hi
  · have hi := h i
    rw [Nat.Partition.rowLen_ofPartition_twoRowTail, ite_eq_right (by omega),
      ite_eq_right (by omega)] at hi
    exact hi.2
  · rintro ⟨h0, hmid, htail⟩ i
    rw [Nat.Partition.rowLen_ofPartition_twoRowTail]
    by_cases hi0 : i = 0
    · subst hi0; simpa using h0
    · rw [ite_eq_right hi0]
      by_cases hik : i ≤ k
      · rw [ite_eq_left hik]; exact hmid i (by omega) hik
      · rw [ite_eq_right hik]; exact ⟨Nat.zero_le _, htail i (by omega)⟩

private theorem eq_twoOne_of_rowLen_zero_eq_two {k m : ℕ} {μ : (2 * (k + 1) + m).Partition}
    (h0 : (ofPartition μ).rowLen 0 = 2)
    (hmid : ∀ i, 1 ≤ i → i ≤ k → 2 ≤ (ofPartition μ).rowLen i ∧ (ofPartition μ).rowLen i ≤ 3)
    (htail : ∀ i, k < i → (ofPartition μ).rowLen i ≤ 1) :
    μ = Nat.Partition.twoOne (k + 1) m := by
  let D := ofPartition μ
  have hfirst : ∀ i < k + 1, D.rowLen i = 2 := fun i hi ↦ by
    rcases eq_or_ne i 0 with rfl | hi0
    · exact h0
    · exact le_antisymm ((D.rowLen_anti 0 i (Nat.zero_le i)).trans h0.le)
        (hmid i (by omega) (by omega)).1
  let N := max (D.colLen 0) (k + 1 + m)
  have hkN : k + 1 + m ≤ N := le_max_right _ _
  have hcard : ∑ i ∈ Finset.range N, D.rowLen i = 2 * (k + 1) + m := by
    rw [← D.card_eq_sum_range_rowLen (le_max_left _ _)]; exact YoungDiagram.card_ofPartition μ
  have hsplit := (Finset.sum_range_add_sum_Ico D.rowLen (by omega : k + 1 ≤ N)).symm
  rw [hcard, Finset.sum_congr rfl fun i hi ↦ hfirst i (Finset.mem_range.mp hi),
    Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm] at hsplit
  have hsum_tail : ∑ i ∈ Finset.Ico (k + 1) N, D.rowLen i = m := by omega
  refine YoungDiagram.ofPartition_injective (YoungDiagram.rowLen_injective (funext fun i ↦ ?_))
  change D.rowLen i = (ofPartition (Nat.Partition.twoOne (k + 1) m)).rowLen i
  rw [Nat.Partition.rowLen_ofPartition_twoOne]
  by_cases hik : i < k + 1
  · rw [ite_eq_left hik]; exact hfirst i hik
  · rw [ite_eq_right hik]
    by_cases him : i < k + 1 + m
    · rw [ite_eq_left him]
      have hle1 : D.rowLen i ≤ 1 := htail i (by omega)
      by_contra hne1
      have hzero : D.rowLen i = 0 := by omega
      have h1 : ∑ t ∈ Finset.Ico (k + 1) i, D.rowLen t ≤ i - (k + 1) := by
        simpa using Finset.sum_le_sum (s := Finset.Ico (k + 1) i) (f := D.rowLen)
          (g := fun _ ↦ 1) fun t ht ↦ htail t (by have := (Finset.mem_Ico.mp ht).1; omega)
      have h2 : ∑ t ∈ Finset.Ico i N, D.rowLen t = 0 :=
        Finset.sum_eq_zero fun t ht ↦ Nat.eq_zero_of_le_zero
          ((D.rowLen_anti i t (Finset.mem_Ico.mp ht).1).trans hzero.le)
      have hcon := Finset.sum_Ico_consecutive D.rowLen (not_lt.mp hik) (by omega : i ≤ N)
      omega
    · rw [ite_eq_right him]
      by_contra hne0
      have hone : 1 ≤ D.rowLen i := Nat.pos_of_ne_zero hne0
      have hsub : m + 1 ≤ ∑ t ∈ Finset.Ico (k + 1) (i + 1), D.rowLen t := by
        have hle := Finset.sum_le_sum (s := Finset.Ico (k + 1) (i + 1)) (f := fun _ ↦ 1)
          (g := D.rowLen) fun t ht ↦
            hone.trans (D.rowLen_anti t i (by have := (Finset.mem_Ico.mp ht).2; omega))
        have hc : m + 1 ≤ (Finset.Ico (k + 1) (i + 1)).card := by rw [Nat.card_Ico]; omega
        exact hc.trans (by simpa using hle)
      have hsp := (Finset.sum_range_add_sum_Ico D.rowLen (by omega : k + 1 ≤ i + 1)).symm
      rw [Finset.sum_congr rfl fun t ht ↦ hfirst t (Finset.mem_range.mp ht),
        Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm] at hsp
      have htot := (by omega : 2 * (k + 1) + (m + 1) ≤ ∑ t ∈ Finset.range (i + 1), D.rowLen t).trans
        (sum_range_rowLen_le_card D (i + 1))
      have hcardD : D.card = 2 * (k + 1) + m := YoungDiagram.card_ofPartition μ
      omega

private theorem sum_alternating_isVerticalStrip_twoRowTail (k m : ℕ)
    (μ : (2 * (k + 1) + m).Partition) :
    (∑ j ∈ Finset.range (m + 1),
        (-1 : R) ^ j *
          if (ofPartition μ).IsVerticalStrip
              (ofPartition (Nat.Partition.twoRowTail (j + 2) k (by omega)))
            then (1 : R) else 0) =
      if μ = Nat.Partition.twoOne (k + 1) m then 1 else 0 := by
  let D := ofPartition μ
  have hne_of_row0 (hne2 : D.rowLen 0 ≠ 2) : μ ≠ Nat.Partition.twoOne (k + 1) m := fun hEq ↦ by
    have hrow := congrArg (fun p ↦ (ofPartition p).rowLen 0) hEq
    change D.rowLen 0 = (ofPartition (Nat.Partition.twoOne (k + 1) m)).rowLen 0 at hrow
    rw [Nat.Partition.rowLen_ofPartition_twoOne, ite_eq_left (Nat.succ_pos k)] at hrow
    exact hne2 hrow
  by_cases hshape :
      (∀ i, 1 ≤ i → i ≤ k → 2 ≤ D.rowLen i ∧ D.rowLen i ≤ 3) ∧
        (∀ i, k < i → D.rowLen i ≤ 1)
  · obtain ⟨hmid, htail⟩ := hshape
    have hsimp : ∀ j,
        ((ofPartition μ).IsVerticalStrip
          (ofPartition (Nat.Partition.twoRowTail (j + 2) k (by omega)))) ↔
          (j + 2 ≤ D.rowLen 0 ∧ D.rowLen 0 ≤ j + 3) :=
      fun j ↦ isVerticalStrip_twoRowTail_iff.trans (and_iff_left ⟨hmid, htail⟩)
    simp only [hsimp]
    rcases lt_trichotomy (D.rowLen 0) 2 with hlt2 | h2 | hgt2
    · rw [ite_eq_right (hne_of_row0 hlt2.ne)]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [ite_eq_right (by omega), mul_zero]
    · rw [ite_eq_left (eq_twoOne_of_rowLen_zero_eq_two h2 hmid htail),
        Finset.sum_eq_single 0 (fun j _ hj ↦ by rw [ite_eq_right (by omega), mul_zero])
          (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos m)) hnot),
        ite_eq_left (by omega), pow_zero, one_mul]
    · rw [ite_eq_right (hne_of_row0 hgt2.ne')]
      have hbound : D.rowLen 0 ≤ m + 2 := by
        have htot := sum_range_rowLen_le_card D (k + 1)
        have hcardD : D.card = 2 * (k + 1) + m := YoungDiagram.card_ofPartition μ
        rw [hcardD, ← Finset.sum_range_add_sum_Ico D.rowLen (by omega : 1 ≤ k + 1),
          Finset.sum_range_one] at htot
        have hge2 : 2 * k ≤ ∑ i ∈ Finset.Ico 1 (k + 1), D.rowLen i := by
          simpa [mul_comm] using Finset.sum_le_sum (s := Finset.Ico 1 (k + 1)) (f := fun _ ↦ 2)
            (g := D.rowLen) fun i hi ↦
              (hmid i (Finset.mem_Ico.mp hi).1 (by have := (Finset.mem_Ico.mp hi).2; omega)).1
        omega
      set j₀ := D.rowLen 0 - 3
      have hpair : (Finset.range (m + 1)).filter
          (fun j ↦ j + 2 ≤ D.rowLen 0 ∧ D.rowLen 0 ≤ j + 3) = {j₀, j₀ + 1} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          Finset.mem_singleton]; omega
      rw [← Finset.sum_filter_of_ne
          (p := fun j ↦ j + 2 ≤ D.rowLen 0 ∧ D.rowLen 0 ≤ j + 3)
          (fun j _ hj ↦ by by_contra hc; rw [ite_eq_right hc, mul_zero] at hj; exact hj rfl),
        hpair, Finset.sum_pair (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
        pow_succ]
      ring
  · have hne : μ ≠ Nat.Partition.twoOne (k + 1) m := fun hEq ↦ hshape <| by
      change (∀ i, 1 ≤ i → i ≤ k → 2 ≤ (ofPartition μ).rowLen i ∧ (ofPartition μ).rowLen i ≤ 3) ∧
        (∀ i, k < i → (ofPartition μ).rowLen i ≤ 1)
      subst hEq
      refine ⟨fun i _ hik ↦ ?_, fun i hik ↦ ?_⟩
      · rw [Nat.Partition.rowLen_ofPartition_twoOne, ite_eq_left (by omega)]; omega
      · rw [Nat.Partition.rowLen_ofPartition_twoOne, ite_eq_right (by omega)]; split_ifs <;> omega
    rw [ite_eq_right hne]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [ite_eq_right fun hvs ↦ hshape (isVerticalStrip_twoRowTail_iff.mp hvs).2, mul_zero]

namespace SymmetricFunction
/-- **Gao–Li–Xie alternating $e$-Pieri identity**: over any commutative ring $R$, for all
$k, m \in \mathbb{N}$,
$\sum_{j=0}^m (-1)^j e_{m-j} s_{(j+2, 2^k)} = s_{(2^{k+1}, 1^m)}$ in $\Lambda_R$. -/
theorem sum_alternating_stableEsymm_mul_stableSchur_twoRowTail (k m : ℕ) :
    ∑ j ∈ Finset.range (m + 1),
        (-1 : R) ^ j •
          ((DirectSum.of _ (m - j) (stableEsymm R (m - j)) : SymmetricFunction R) *
            DirectSum.of _ (j + 2 + 2 * k)
              (stableSchur R (Nat.Partition.twoRowTail (j + 2) k (by omega)))) =
      DirectSum.of _ (2 * (k + 1) + m)
        (stableSchur R (Nat.Partition.twoOne (k + 1) m)) := by
  refine DirectSum.ext fun d ↦ ?_
  rw [DirectSum.sum_apply]
  obtain rfl | hd := eq_or_ne d (2 * (k + 1) + m)
  · rw [DirectSum.of_eq_same]
    refine (stableSchurBasis R (2 * (k + 1) + m)).ext_elem fun μ ↦ ?_
    rw [map_sum, Finsupp.finsetSum_apply, ← stableSchurBasis_apply, Module.Basis.repr_self,
      Finsupp.single_apply, if_congr eq_comm rfl rfl]
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
      (sum_alternating_isVerticalStrip_twoRowTail (R := R) k m μ)
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [DirectSum.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
      of_stableEsymm_mul_of_stableSchur]
    refine congrArg ((-1 : R) ^ j * ·) ?_
    have hcast : j + 2 + 2 * k + (m - j) = 2 * (k + 1) + m := by omega
    convert stableSchurBasis_repr_sum_of_filter_cast hcast
      (·.IsVerticalStrip (ofPartition (Nat.Partition.twoRowTail (j + 2) k (by omega)))) μ
  · rw [DirectSum.of_eq_of_ne _ _ _ hd]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne : d ≠ (m - j) + (j + 2 + 2 * k) := by omega
    rw [DirectSum.smul_apply, DirectSum.of_mul_of, DirectSum.of_eq_of_ne _ _ _ hne, smul_zero]

/-- `k ≥ 1` formulation of `sum_alternating_stableEsymm_mul_stableSchur_twoRowTail`:
$\sum_{j=0}^m (-1)^j e_{m-j} s_{(j+2, 2^{k-1})} = s_{(2^k, 1^m)}$ for all $k \ge 1$ and
$m \in \mathbb{N}$. -/
theorem sum_alternating_stableEsymm_mul_stableSchur_twoRowTail_of_one_le {k : ℕ} (hk : 1 ≤ k)
    (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1),
        (-1 : R) ^ j •
          ((DirectSum.of _ (m - j) (stableEsymm R (m - j)) : SymmetricFunction R) *
            DirectSum.of _ (j + 2 + 2 * (k - 1))
              (stableSchur R (Nat.Partition.twoRowTail (j + 2) (k - 1) (by omega)))) =
      DirectSum.of _ (2 * k + m) (stableSchur R (Nat.Partition.twoOne k m)) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_one.mpr hk
  simpa using sum_alternating_stableEsymm_mul_stableSchur_twoRowTail (R := R) k' m
end SymmetricFunction
end AlternatingPieri

/-! ### 4. Cycle-matroid Kazhdan–Lusztig and $Z$-polynomial symmetric functions -/

namespace SymmetricFunction
section CycleMatroid
private theorem coeff_monomial_mul' {S : Type*} [Semiring S] (k d : ℕ) (r : S) (p : Polynomial S) :
    (Polynomial.monomial k r * p).coeff d = if k ≤ d then r * p.coeff (d - k) else 0 := by
  by_cases hkd : k ≤ d
  · rw [ite_eq_left hkd, ← Nat.sub_add_cancel hkd, Polynomial.coeff_monomial_mul,
      Nat.add_sub_cancel]
  · rw [ite_eq_right hkd, Polynomial.coeff_mul]
    exact Finset.sum_eq_zero fun x hx ↦ by
      rw [Polynomial.coeff_monomial, Finsupp.single_apply,
        ite_eq_right (by have := Finset.mem_antidiagonal.mp hx; omega), zero_mul]

private theorem of_stableSchur_twoRowTail_congr {R : Type*} [CommSemiring R] {a₁ a₂ k : ℕ}
    (ha₁ : 2 ≤ a₁) (h : a₁ = a₂) :
    (DirectSum.of _ (a₁ + 2 * k) (stableSchur R (Nat.Partition.twoRowTail a₁ k ha₁)) :
        SymmetricFunction R) =
      DirectSum.of _ (a₂ + 2 * k)
        (stableSchur R (Nat.Partition.twoRowTail a₂ k (h ▸ ha₁))) := by
  subst h; rfl

variable (R : Type*) [CommRing R]
/-- **Equivariant Kazhdan–Lusztig symmetric polynomial of the cycle matroid $C_n$**:
for $n \ge 2$, $C_n(t) = \sum_{i=0}^{\lfloor n/2 \rfloor - 1} s_{(n-2i, 2^i)} t^i \in \Lambda_R[t]$;
for $n < 2$, $C_n(t) = h_n$. -/
noncomputable def cycleKLSym (n : ℕ) : Polynomial (SymmetricFunction R) :=
  if 2 ≤ n then
    ∑ i ∈ (Finset.range (n / 2)).attach,
      Polynomial.monomial i.1
        (DirectSum.of _ (n - 2 * i.1 + 2 * i.1)
          (stableSchur R (Nat.Partition.twoRowTail (n - 2 * i.1) i.1
            (by have := Finset.mem_range.mp i.2; omega))))
  else Polynomial.C (DirectSum.of _ n (stableHsymm R n))

/-- Definitional expansion of `TauCeti.SymmetricFunction.cycleKLSym`. -/
theorem cycleKLSym_def (n : ℕ) :
    cycleKLSym R n =
      if 2 ≤ n then
        ∑ i ∈ (Finset.range (n / 2)).attach,
          Polynomial.monomial i.1
            (DirectSum.of _ (n - 2 * i.1 + 2 * i.1)
              (stableSchur R (Nat.Partition.twoRowTail (n - 2 * i.1) i.1
                (by have := Finset.mem_range.mp i.2; omega))))
      else Polynomial.C (DirectSum.of _ n (stableHsymm R n)) := (rfl)

/-- **Equivariant $Z$-polynomial symmetric function of the cycle matroid $C_n$**:
$Z_n(t) = h_n t^{n-1} + \sum_{k=0}^{n-2} h_k t^k C_{n-k}(t) \in \Lambda_R[t]$. -/
noncomputable def cycleZSym (n : ℕ) : Polynomial (SymmetricFunction R) :=
  Polynomial.monomial (n - 1) (DirectSum.of _ n (stableHsymm R n)) +
    ∑ k ∈ Finset.range (n - 1),
      Polynomial.monomial k (DirectSum.of _ k (stableHsymm R k)) * cycleKLSym R (n - k)

/-- Definitional expansion of `TauCeti.SymmetricFunction.cycleZSym`. -/
theorem cycleZSym_def (n : ℕ) :
    cycleZSym R n =
      Polynomial.monomial (n - 1) (DirectSum.of _ n (stableHsymm R n)) +
        ∑ k ∈ Finset.range (n - 1),
          Polynomial.monomial k (DirectSum.of _ k (stableHsymm R k)) * cycleKLSym R (n - k) := (rfl)

variable {R}
/-- For $n < 2$, `cycleKLSym R n` is the constant polynomial $h_n$. -/
theorem cycleKLSym_of_lt_two {n : ℕ} (hn : n < 2) :
    cycleKLSym R n = Polynomial.C (DirectSum.of _ n (stableHsymm R n)) := by
  rw [cycleKLSym_def, ite_eq_right (not_le.mpr hn)]

@[simp, grind =] theorem cycleKLSym_zero : cycleKLSym R 0 = 1 := by
  rw [cycleKLSym_of_lt_two (by omega), stableHsymm_zero, of_stableSymmetricOne, map_one]

@[simp, grind =]
theorem cycleKLSym_one : cycleKLSym R 1 = Polynomial.C (DirectSum.of _ 1 (stableHsymm R 1)) :=
  cycleKLSym_of_lt_two (by omega)

/-- Explicit $t^d$-coefficient of `cycleKLSym R n` for $n \ge 2$. -/
theorem coeff_cycleKLSym_of_two_le {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    (cycleKLSym R n).coeff d =
      if hd : d < n / 2 then
        DirectSum.of _ (n - 2 * d + 2 * d)
          (stableSchur R (Nat.Partition.twoRowTail (n - 2 * d) d (by omega)))
      else 0 := by
  rw [cycleKLSym_def, ite_eq_left hn, Polynomial.finsetSum_coeff]
  by_cases hd : d < n / 2
  · rw [dite_eq_left hd, Finset.sum_eq_single ⟨d, Finset.mem_range.mpr hd⟩
      (fun b _ hb ↦ Polynomial.coeff_monomial_of_ne _ fun hEq ↦ hb (Subtype.ext hEq.symm))
      (fun hnot ↦ absurd (Finset.mem_attach _ _) hnot),
      Polynomial.coeff_monomial_same]
  · rw [dite_eq_right hd]
    exact Finset.sum_eq_zero fun b _ ↦
      Polynomial.coeff_monomial_of_ne _ fun hEq ↦ hd (hEq ▸ Finset.mem_range.mp b.2)

/-- **Kazhdan–Lusztig degree bound for cycle matroids**: for every $n \ge 2$ and $d \in \mathbb{N}$
with $n - 1 \le 2d$, the $t^d$-coefficient of `cycleKLSym R n` vanishes. -/
theorem coeff_cycleKLSym_eq_zero_of_le {n d : ℕ} (hn : 2 ≤ n) (hd : n - 1 ≤ 2 * d) :
    (cycleKLSym R n).coeff d = 0 := by
  rw [coeff_cycleKLSym_of_two_le hn, dite_eq_right (by omega)]

@[simp, grind =] theorem coeff_cycleKLSym_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (cycleKLSym R n).coeff 0 = DirectSum.of _ n (stableHsymm R n) := by
  rw [coeff_cycleKLSym_of_two_le hn, dite_eq_left (by omega)]
  refine ext_specialization fun e ↦ ?_
  rw [specialization_of, specialization_of, coe_stableSymmetricProj_stableSchur,
    coe_stableSymmetricProj_stableHsymm]
  change schurPoly (Fin e) R (Nat.Partition.twoRowTail n 0 hn) = hsymm (Fin e) R n
  have hp : Nat.Partition.twoRowTail n 0 hn = _root_.Nat.Partition.indiscrete n :=
    _root_.Nat.Partition.ext (by simp [_root_.Nat.Partition.indiscrete_parts (by omega : n ≠ 0)])
  rw [hp]; simp

@[simp, grind =] theorem cycleZSym_zero : cycleZSym R 0 = 1 := by rw [cycleZSym_def]; simp

@[simp, grind =]
theorem cycleZSym_one : cycleZSym R 1 = Polynomial.C (DirectSum.of _ 1 (stableHsymm R 1)) := by
  rw [cycleZSym_def]; simp [Polynomial.monomial_zero_left]

/-- **$Z$-polynomial degree bound for cycle matroids**: for all $n, d \in \mathbb{N}$ with
$n - 1 < d$, `(cycleZSym R n).coeff d = 0`. -/
theorem coeff_cycleZSym_eq_zero_of_lt {n d : ℕ} (hd : n - 1 < d) :
    (cycleZSym R n).coeff d = 0 := by
  rw [cycleZSym_def, Polynomial.coeff_add, Polynomial.coeff_monomial_of_ne _ (by omega), zero_add,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkn : k < n - 1 := Finset.mem_range.mp hk
  by_cases hkd : k ≤ d
  · rw [coeff_monomial_mul', ite_eq_left hkd,
      coeff_cycleKLSym_eq_zero_of_le (by omega) (by omega), mul_zero]
  · rw [coeff_monomial_mul', ite_eq_right hkd]

@[simp, grind =] theorem coeff_cycleZSym_zero (n : ℕ) :
    (cycleZSym R n).coeff 0 = DirectSum.of _ n (stableHsymm R n) := by
  rcases lt_or_ge n 2 with hn | hn
  · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp
  · rw [cycleZSym_def, Polynomial.coeff_add, Polynomial.coeff_monomial_of_ne _ (by omega),
      zero_add, Polynomial.finsetSum_coeff, Finset.sum_eq_single 0
        (fun k _ hk0 ↦ by rw [coeff_monomial_mul', ite_eq_right (by omega)])
        (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot),
      coeff_monomial_mul', ite_eq_left le_rfl, Nat.sub_zero, Nat.sub_zero,
      coeff_cycleKLSym_zero_of_two_le hn, stableHsymm_zero, of_stableSymmetricOne, one_mul]

@[simp, grind =] theorem coeff_cycleZSym_pred (n : ℕ) :
    (cycleZSym R n).coeff (n - 1) = DirectSum.of _ n (stableHsymm R n) := by
  rw [cycleZSym_def, Polynomial.coeff_add, Polynomial.coeff_monomial_same,
    Polynomial.finsetSum_coeff, Finset.sum_eq_zero fun k hk ↦ ?_, add_zero]
  have hkn : k < n - 1 := Finset.mem_range.mp hk
  rw [coeff_monomial_mul', ite_eq_left hkn.le,
    coeff_cycleKLSym_eq_zero_of_le (by omega) (by omega), mul_zero]

private theorem coeff_cycleZSym_interior {n d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n - 2) :
    (cycleZSym R n).coeff d =
      ∑ i ∈ (Finset.range (min d (n - 2 - d) + 1)).attach,
        (DirectSum.of _ (d - i.1) (stableHsymm R (d - i.1)) : SymmetricFunction R) *
          DirectSum.of _ (n - d - i.1 + 2 * i.1)
            (stableSchur R (Nat.Partition.twoRowTail (n - d - i.1) i.1
              (by have := Finset.mem_range.mp i.2; omega))) := by
  rw [cycleZSym_def, Polynomial.coeff_add, Polynomial.coeff_monomial_of_ne _ (by omega), zero_add,
    Polynomial.finsetSum_coeff]
  let S := (Finset.range (n - 1)).filter fun k ↦ k ≤ d ∧ d - k < (n - k) / 2
  have hfilter : ∑ k ∈ Finset.range (n - 1),
        (Polynomial.monomial k (DirectSum.of _ k (stableHsymm R k)) *
          cycleKLSym R (n - k)).coeff d =
      ∑ k ∈ S,
        (Polynomial.monomial k (DirectSum.of _ k (stableHsymm R k)) *
          cycleKLSym R (n - k)).coeff d := by
    refine (Finset.sum_filter_of_ne fun k hk hne ↦ ?_).symm
    have hkn : k < n - 1 := Finset.mem_range.mp hk
    by_contra hnot; rw [coeff_monomial_mul'] at hne
    by_cases hkd : k ≤ d
    · rw [ite_eq_left hkd, coeff_cycleKLSym_of_two_le (by omega),
        dite_eq_right (fun hlt ↦ hnot ⟨hkd, hlt⟩), mul_zero] at hne
      exact hne rfl
    · rw [ite_eq_right hkd] at hne; exact hne rfl
  rw [hfilter]; symm
  refine Finset.sum_bij (fun i _ ↦ d - i.1) (fun i _ ↦ ?_) (fun i₁ _ i₂ _ hEq ↦ ?_)
    (fun k hk ↦ ?_) (fun i _ ↦ ?_)
  · have hi := le_min_iff.mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
  · have hi₁ := (Nat.lt_succ_iff.mp (Finset.mem_range.mp i₁.2)).trans (min_le_left _ _)
    have hi₂ := (Nat.lt_succ_iff.mp (Finset.mem_range.mp i₂.2)).trans (min_le_left _ _)
    exact Subtype.ext (by omega)
  · obtain ⟨hkr, hkd, hlt⟩ := Finset.mem_filter.mp hk
    have hkn : k < n - 1 := Finset.mem_range.mp hkr
    refine ⟨⟨d - k, by rw [Finset.mem_range, Nat.lt_succ_iff, le_min_iff]; omega⟩,
      Finset.mem_attach _ _, by dsimp only; omega⟩
  · have hi := le_min_iff.mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2))
    have hsub : d - (d - i.1) = i.1 := by omega
    have hnk : 2 ≤ n - (d - i.1) := by omega
    rw [coeff_monomial_mul', ite_eq_left (Nat.sub_le d i.1), coeff_cycleKLSym_of_two_le hnk]
    congr 1; revert hnk; rw [hsub]; intro hnk; rw [dite_eq_left (by omega)]
    exact of_stableSchur_twoRowTail_congr (by omega) (by omega)
end CycleMatroid
end SymmetricFunction

section CyclePalindromicAux
private theorem interlacedBy_twoRowTail_iff {D : YoungDiagram} {a i : ℕ} (ha : 2 ≤ a) :
    D.InterlacedBy (ofPartition (Nat.Partition.twoRowTail a i ha)) ↔
      (D.rowLen 1 ≤ a ∧ a ≤ D.rowLen 0) ∧
      (∀ t, 1 ≤ t → t ≤ i → D.rowLen (t + 1) ≤ 2 ∧ 2 ≤ D.rowLen t) ∧
      D.rowLen (i + 2) = 0 := by
  rw [YoungDiagram.interlacedBy_iff]
  refine ⟨fun h ↦ ⟨by have h0 := h 0; rwa [Nat.Partition.rowLen_ofPartition_twoRowTail,
      ite_eq_left rfl] at h0, fun t ht1 hti ↦ ?_, ?_⟩, ?_⟩
  · have ht := h t
    rwa [Nat.Partition.rowLen_ofPartition_twoRowTail, ite_eq_right (by omega),
      ite_eq_left hti] at ht
  · have hi := h (i + 1)
    rw [Nat.Partition.rowLen_ofPartition_twoRowTail, ite_eq_right (by omega),
      ite_eq_right (by omega)] at hi
    exact Nat.eq_zero_of_le_zero hi.1
  · rintro ⟨h0, hmid, hzero⟩ t
    rw [Nat.Partition.rowLen_ofPartition_twoRowTail]
    by_cases ht0 : t = 0
    · subst ht0; simpa using h0
    · rw [ite_eq_right ht0]
      by_cases hti : t ≤ i
      · rw [ite_eq_left hti]; exact hmid t (by omega) hti
      · rw [ite_eq_right hti]
        exact ⟨Nat.le_zero.mpr (Nat.eq_zero_of_le_zero
          ((D.rowLen_anti (i + 2) (t + 1) (by omega)).trans hzero.le)), Nat.zero_le _⟩

private theorem card_eq_rowLen_zero_add_one_add_colLen {D : YoungDiagram}
    (h1 : 2 ≤ D.rowLen 1) (h2 : D.rowLen 2 ≤ 2) :
    D.card + 4 = D.rowLen 0 + D.rowLen 1 + D.colLen 0 + D.colLen 1 := by
  have hc1_ge : 2 ≤ D.colLen 1 := by
    have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h1); omega
  have hc0_ge : D.colLen 1 ≤ D.colLen 0 := D.colLen_anti 0 1 (Nat.zero_le 1)
  have hsum := D.card_eq_sum_range_rowLen le_rfl
  rw [← Finset.sum_range_add_sum_Ico D.rowLen (by omega : 2 ≤ D.colLen 0),
    ← Finset.sum_Ico_consecutive D.rowLen hc1_ge hc0_ge,
    Finset.sum_range_succ, Finset.sum_range_one] at hsum
  have hmid : ∑ t ∈ Finset.Ico 2 (D.colLen 1), D.rowLen t = 2 * (D.colLen 1 - 2) := by
    have hEq : ∀ t ∈ Finset.Ico 2 (D.colLen 1), D.rowLen t = 2 := fun t ht ↦ by
      obtain ⟨ht2, htc1⟩ := Finset.mem_Ico.mp ht
      have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr htc1)
      exact le_antisymm ((D.rowLen_anti 2 t ht2).trans h2) (by omega)
    rw [Finset.sum_congr rfl hEq, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
  have htail : ∑ t ∈ Finset.Ico (D.colLen 1) (D.colLen 0), D.rowLen t =
      D.colLen 0 - D.colLen 1 := by
    have hEq : ∀ t ∈ Finset.Ico (D.colLen 1) (D.colLen 0), D.rowLen t = 1 := fun t ht ↦ by
      obtain ⟨htc1, htc0⟩ := Finset.mem_Ico.mp ht
      have hge1 := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr htc0)
      have hlt2 : ¬ 2 ≤ D.rowLen t := fun h2' ↦ by
        have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h2'); omega
      omega
    rw [Finset.sum_congr rfl hEq, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  omega

private theorem cycle_dual_conditions {n d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n - 2)
    {D : YoungDiagram} (hcardD : D.card = n) {i : ℕ} (hi : i ≤ min d (n - 2 - d))
    (hint : D.InterlacedBy (ofPartition (Nat.Partition.twoRowTail (n - d - i) i
      (by rw [le_min_iff] at hi; omega)))) :
    let i' := (D.colLen 0 - 2) + (D.colLen 1 - 1) - i
    let a' := n - (n - 1 - d) - i'
    2 ≤ a' ∧ (i' ≤ n - 1 - d ∧ i' ≤ n - 2 - (n - 1 - d)) ∧
      (D.colLen 0 - 2) + (D.colLen 1 - 1) - i' = i ∧
      ((D.rowLen 1 ≤ a' ∧ a' ≤ D.rowLen 0) ∧
        (∀ t, 1 ≤ t → t ≤ i' → D.rowLen (t + 1) ≤ 2 ∧ 2 ≤ D.rowLen t) ∧
        D.rowLen (i' + 2) = 0) := by
  have hb := le_min_iff.mp hi
  obtain ⟨⟨hr1, hr0⟩, hmid, hzero⟩ := interlacedBy_twoRowTail_iff (by omega) |>.mp hint
  have hc0_le : D.colLen 0 ≤ i + 2 := by
    by_contra hgt
    have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp hgt))
    omega
  by_cases hD1 : 2 ≤ D.rowLen 1
  · have hD2 : D.rowLen 2 ≤ 2 := by
      rcases eq_or_ne i 0 with rfl | hi0
      · have hz : D.rowLen 2 = 0 := by simpa using hzero
        omega
      · exact (hmid 1 le_rfl (by omega)).1
    have hc1_ge : 2 ≤ D.colLen 1 := by
      have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hD1); omega
    have hc0_ge : D.colLen 1 ≤ D.colLen 0 := D.colLen_anti 0 1 (Nat.zero_le 1)
    have hic1 : i ≤ D.colLen 1 - 1 := by
      rcases eq_or_ne i 0 with rfl | hi0
      · omega
      · have h2i := (hmid i (by omega) le_rfl).2
        have := YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr h2i); omega
    have hs := card_eq_rowLen_zero_add_one_add_colLen hD1 hD2
    dsimp only
    refine ⟨by omega, ⟨by omega, by omega⟩, by omega, ⟨by omega, by omega⟩,
      fun t ht1 hti' ↦ ⟨(D.rowLen_anti 2 (t + 1) (by omega)).trans hD2, ?_⟩,
      D.rowLen_eq_zero_of_colLen_le (by omega)⟩
    have htc1 : t < D.colLen 1 := by omega
    have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr htc1); omega
  · have hi0 : i = 0 := by by_contra hi0; exact hD1 ((hmid 1 le_rfl (by omega)).2)
    subst hi0
    have hc1_le : D.colLen 1 ≤ 1 := by
      by_contra hgt
      exact hD1 (YoungDiagram.mem_iff_lt_rowLen.mp
        (YoungDiagram.mem_iff_lt_colLen.mpr (not_le.mp hgt)))
    have hsum := D.card_eq_sum_range_rowLen hc0_le
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
    have hi'_eq : (D.colLen 0 - 2) + (D.colLen 1 - 1) - 0 = 0 := by omega
    dsimp only
    exact ⟨by omega, ⟨by omega, by omega⟩, by omega, ⟨by omega, by omega⟩,
      fun t ht1 ht0 ↦ absurd ht1 (by omega), by rwa [hi'_eq]⟩

private theorem card_interlacedBy_cycle_step {n d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n - 2)
    {D : YoungDiagram} (hcardD : D.card = n) {i : ℕ} (hi : i ≤ min d (n - 2 - d))
    (hint : D.InterlacedBy (ofPartition (Nat.Partition.twoRowTail (n - d - i) i
      (by rw [le_min_iff] at hi; omega)))) :
    let i' := (D.colLen 0 - 2) + (D.colLen 1 - 1) - i
    (i' ≤ n - 1 - d ∧ i' ≤ n - 2 - (n - 1 - d)) ∧
      (D.colLen 0 - 2) + (D.colLen 1 - 1) - i' = i ∧
      D.InterlacedBy (ofPartition (Nat.Partition.twoRowTail (n - (n - 1 - d) - i') i'
        (cycle_dual_conditions hd1 hd2 hcardD hi hint).1)) := by
  have hc := cycle_dual_conditions hd1 hd2 hcardD hi hint
  exact ⟨hc.2.1, hc.2.2.1, (interlacedBy_twoRowTail_iff hc.1).mpr hc.2.2.2⟩
end CyclePalindromicAux

namespace SymmetricFunction
section CyclePalindromic
variable {R : Type*} [CommRing R]
private theorem stableSchurBasis_repr_coeff_cycleZSym_interior {n d : ℕ} (hd1 : 1 ≤ d)
    (hd2 : d ≤ n - 2) (μ : n.Partition) :
    (stableSchurBasis R n).repr (((cycleZSym R n).coeff d) n) μ =
      (((Finset.range (min d (n - 2 - d) + 1)).filter fun i ↦
        if hi : i ≤ min d (n - 2 - d) then
          (ofPartition μ).InterlacedBy
            (ofPartition (Nat.Partition.twoRowTail (n - d - i) i
              (by rw [le_min_iff] at hi; omega)))
        else False).card : R) := by
  rw [coeff_cycleZSym_interior hd1 hd2, DirectSum.sum_apply, map_sum, Finsupp.finsetSum_apply]
  let P (i : ℕ) : Prop :=
    if hi : i ≤ min d (n - 2 - d) then
      (ofPartition μ).InterlacedBy
        (ofPartition (Nat.Partition.twoRowTail (n - d - i) i (by rw [le_min_iff] at hi; omega)))
    else False
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
    (by rw [Finset.sum_attach _ fun j ↦ if P j then (1 : R) else 0, Finset.sum_boole])
  have hi : i.1 ≤ min d (n - 2 - d) := Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2)
  have hb := le_min_iff.mp hi
  rw [of_stableHsymm_mul_of_stableSchur]
  have hcast : n - d - i.1 + 2 * i.1 + (d - i.1) = n := by omega
  trans (if (ofPartition μ).InterlacedBy
      (ofPartition (Nat.Partition.twoRowTail (n - d - i.1) i.1 (by omega))) then (1 : R) else 0)
  · convert stableSchurBasis_repr_sum_of_filter_cast hcast
      (·.InterlacedBy (ofPartition (Nat.Partition.twoRowTail (n - d - i.1) i.1 (by omega)))) μ
  · refine if_congr ?_ rfl rfl
    dsimp only [P]; rw [dite_eq_left hi]

/-- **Palindromicity of the cycle-matroid $Z$-polynomial symmetric function**: for every
$n \in \mathbb{N}$ and every $d \le n - 1$,
`(cycleZSym R n).coeff d = (cycleZSym R n).coeff (n - 1 - d)`. -/
theorem isPalindromic_cycleZSym (n : ℕ) :
    ∀ d ≤ n - 1, (cycleZSym R n).coeff d = (cycleZSym R n).coeff (n - 1 - d) := by
  intro d hd
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [Nat.sub_zero, coeff_cycleZSym_zero, coeff_cycleZSym_pred]
  · rcases eq_or_lt_of_le hd with rfl | hdlt
    · rw [Nat.sub_self, coeff_cycleZSym_pred, coeff_cycleZSym_zero]
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hd2 : d ≤ n - 2 := by omega
      have hd1' : 1 ≤ n - 1 - d := by omega
      have hd2' : n - 1 - d ≤ n - 2 := by omega
      refine DirectSum.ext fun m ↦ ?_
      obtain rfl | hmn := eq_or_ne m n
      · refine (stableSchurBasis R m).ext_elem fun μ ↦ ?_
        rw [stableSchurBasis_repr_coeff_cycleZSym_interior hd1 hd2 μ,
          stableSchurBasis_repr_coeff_cycleZSym_interior hd1' hd2' μ]
        congr 1
        have hcardμ : (ofPartition μ).card = m := YoungDiagram.card_ofPartition μ
        refine Finset.card_bij
          (fun i _ ↦ ((ofPartition μ).colLen 0 - 2) + ((ofPartition μ).colLen 1 - 1) - i)
          (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ hEq ↦ ?_) (fun j hj ↦ ?_)
        · obtain ⟨hir, hcond⟩ := Finset.mem_filter.mp hi
          have hile := Nat.lt_succ_iff.mp (Finset.mem_range.mp hir)
          rw [dite_eq_left hile] at hcond
          obtain ⟨hi'b, -, hint'⟩ := card_interlacedBy_cycle_step hd1 hd2 hcardμ hile hcond
          have hi'le := le_min_iff.mpr hi'b
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi'le),
              by rw [dite_eq_left hi'le]; exact hint'⟩
        · obtain ⟨hir₁, hcond₁⟩ := Finset.mem_filter.mp hi₁
          obtain ⟨hir₂, hcond₂⟩ := Finset.mem_filter.mp hi₂
          have hile₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hir₁)
          have hile₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hir₂)
          rw [dite_eq_left hile₁] at hcond₁; rw [dite_eq_left hile₂] at hcond₂
          rw [← (card_interlacedBy_cycle_step hd1 hd2 hcardμ hile₁ hcond₁).2.1,
            ← (card_interlacedBy_cycle_step hd1 hd2 hcardμ hile₂ hcond₂).2.1, hEq]
        · obtain ⟨hjr, hcondj⟩ := Finset.mem_filter.mp hj
          have hjle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjr)
          rw [dite_eq_left hjle] at hcondj
          obtain ⟨hib, hinvj, hint⟩ := card_interlacedBy_cycle_step hd1' hd2' hcardμ hjle hcondj
          have hsub : m - 1 - (m - 1 - d) = d := by omega
          have hile' : ((ofPartition μ).colLen 0 - 2) + ((ofPartition μ).colLen 1 - 1) - j ≤
              min d (m - 2 - d) := by rw [hsub] at hib; exact le_min_iff.mpr hib
          refine ⟨((ofPartition μ).colLen 0 - 2) + ((ofPartition μ).colLen 1 - 1) - j,
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hile'), ?_⟩, hinvj⟩
          rw [dite_eq_left hile']
          have hpart : ∀ (a₁ a₂ k : ℕ) (ha₁ : 2 ≤ a₁) (ha₂ : 2 ≤ a₂), a₁ = a₂ →
              (ofPartition μ).InterlacedBy (ofPartition (Nat.Partition.twoRowTail a₁ k ha₁)) →
              (ofPartition μ).InterlacedBy (ofPartition (Nat.Partition.twoRowTail a₂ k ha₂)) := by
            rintro a₁ _ k ha₁ ha₂ rfl h; exact h
          exact hpart _ _ _ _ _ (by rw [hsub]) hint
      · have hzero_deg : ∀ {e : ℕ}, 1 ≤ e → e ≤ n - 2 → ((cycleZSym R n).coeff e) m = 0 := by
          intro e he1 he2; rw [coeff_cycleZSym_interior he1 he2, DirectSum.sum_apply]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hi := le_min_iff.mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp i.2))
          rw [DirectSum.of_mul_of, DirectSum.of_eq_of_ne _ _ _ (by omega)]
        rw [hzero_deg hd1 hd2, hzero_deg hd1' hd2']
end CyclePalindromic

/-! ### 5. Non-vacuity and separation witnesses -/

section Witnesses
variable (R : Type*) [CommRing R] [Nontrivial R]
/-- Over any nontrivial commutative ring $R$, `(cycleKLSym R 4).coeff 1` equals $s_{(2, 2)} \ne 0$,
witnessing a genuine degree-$1$ Kazhdan–Lusztig term at $n = 4$. -/
theorem coeff_one_cycleKLSym_four_ne_zero : (cycleKLSym R 4).coeff 1 ≠ 0 := by
  rw [coeff_cycleKLSym_of_two_le (by omega), dite_eq_left (by omega)]
  intro h
  have hrepr := congrArg (fun x : SymmetricFunction R ↦
    (stableSchurBasis R 4).repr (x 4) (Nat.Partition.twoRowTail 2 1 le_rfl)) h
  simp only [DirectSum.of_eq_same, ← stableSchurBasis_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, DirectSum.zero_apply, map_zero, Finsupp.zero_apply] at hrepr
  exact one_ne_zero hrepr

/-- Over any nontrivial commutative ring $R$, `(cycleZSym R 4).coeff 1 ≠ (cycleZSym R 4).coeff 0`.
Its $s_{(2, 2)}$-coordinate is $1$, whereas that of $h_4 = s_{(4)}$ is $0$. -/
theorem coeff_one_cycleZSym_four_ne_coeff_zero :
    (cycleZSym R 4).coeff 1 ≠ (cycleZSym R 4).coeff 0 := by
  intro h
  let p22 : (4 : ℕ).Partition := Nat.Partition.twoRowTail 2 1 le_rfl
  have hp22_ne : p22 ≠ _root_.Nat.Partition.indiscrete 4 := fun hEq ↦ by
    have hc := congrArg (fun p : (4 : ℕ).Partition ↦ p.parts.card) hEq
    rw [Nat.Partition.card_parts_twoRowTail,
      _root_.Nat.Partition.indiscrete_parts (by decide : 4 ≠ 0), Multiset.card_singleton] at hc
    omega
  have hlhs : (stableSchurBasis R 4).repr (((cycleZSym R 4).coeff 1) 4) p22 = 1 := by
    rw [stableSchurBasis_repr_coeff_cycleZSym_interior (by omega) (by omega) p22]
    have hf : ((Finset.range (min 1 (4 - 2 - 1) + 1)).filter fun i ↦
        if hi : i ≤ min 1 (4 - 2 - 1) then
          (ofPartition p22).InterlacedBy
            (ofPartition (Nat.Partition.twoRowTail (4 - 1 - i) i
              (by rw [le_min_iff] at hi; omega)))
        else False) = {1} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      refine ⟨fun ⟨hi, hcond⟩ ↦ ?_, fun hEq ↦ ?_⟩
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · rw [dite_eq_left (by omega)] at hcond
          have h0 := (YoungDiagram.interlacedBy_iff.mp hcond 0).2
          change (ofPartition (Nat.Partition.twoRowTail 3 0 (by omega))).rowLen 0 ≤
            (ofPartition (Nat.Partition.twoRowTail 2 1 le_rfl)).rowLen 0 at h0
          rw [Nat.Partition.rowLen_ofPartition_twoRowTail,
            Nat.Partition.rowLen_ofPartition_twoRowTail] at h0
          simp at h0
        · rfl
      · subst hEq; refine ⟨by omega, ?_⟩; rw [dite_eq_left (by omega)]
        exact YoungDiagram.interlacedBy_iff.mpr fun t ↦ by
          change (ofPartition (Nat.Partition.twoRowTail 2 1 le_rfl)).rowLen (t + 1) ≤
            (ofPartition (Nat.Partition.twoRowTail 2 1 (by omega))).rowLen t ∧
            (ofPartition (Nat.Partition.twoRowTail 2 1 (by omega))).rowLen t ≤
            (ofPartition (Nat.Partition.twoRowTail 2 1 le_rfl)).rowLen t
          simp only [Nat.Partition.rowLen_ofPartition_twoRowTail]; rcases t with _ | _ | t <;> simp
    rw [hf, Finset.card_singleton, Nat.cast_one]
  have hrhs : (stableSchurBasis R 4).repr (((cycleZSym R 4).coeff 0) 4) p22 = 0 := by
    rw [coeff_cycleZSym_zero, DirectSum.of_eq_same,
      show stableHsymm R 4 = stableSchur R (_root_.Nat.Partition.indiscrete 4) from
        stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp),
      ← stableSchurBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hp22_ne]
  have hEq := congrArg (fun x : SymmetricFunction R ↦ (stableSchurBasis R 4).repr (x 4) p22) h
  rw [hlhs, hrhs] at hEq; exact one_ne_zero hEq
end Witnesses
end SymmetricFunction
end TauCeti
