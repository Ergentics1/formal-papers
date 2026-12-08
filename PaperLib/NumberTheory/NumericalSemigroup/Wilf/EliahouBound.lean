module

public import PaperLib.NumberTheory.NumericalSemigroup.Wilf.TypeBound
import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayBound.Compression
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Eliahou's Small-Conductor Theorem for Wilf's Conjecture

This module proves **Eliahou's small-conductor theorem** (S. Eliahou, *"Wilf's conjecture and
Macaulay's theorem"*, J. Eur. Math. Soc. 20 (2018), 2105–2129) under standard Lean axioms: every
numerical semigroup `S : AddSubmonoid ℕ` whose conductor satisfies `c(S) ≤ 3 * m(S)` (equivalently
`F(S) + 1 ≤ 3 * m(S)`) obeys Wilf's inequality `S.WilfConjectureFor`, i.e.,
`e(S) * g(S) ≤ (e(S) - 1) * c(S)` and `c(S) ≤ e(S) * n(S)`.

In the critical regime `2 * m(S) < c(S) ≤ 3 * m(S)`, the Apéry set `Ap(S, m(S))` decomposes across
multiplicity intervals `[k * m(S), (k + 1) * m(S))` for `1 ≤ k ≤ 3`. Non-atom Apéry elements in
`[3 * m(S), 4 * m(S))` fall into three classes relative to `A₁ = Ap(S, m(S)) ∩ [m(S), 2 * m(S))`
and its low-conductor subset `B₁ = {x ∈ A₁ | x + m(S) < c(S)}`: pairwise sums `x + y` with
`x ∈ B₁` and `y ∈ A₁` (which combine disjointly with non-atom Apéry elements in
`[2 * m(S), 3 * m(S))`), sums `x + b` with `x ∈ B₁` and an atom `b ∈ [2 * m(S), c(S))`, and
degree-`3` sums `x + y + z` over `B₁`. Choosing lexicographically minimal exponent tuples on `B₁`
injects the third class into the downward-shadow extension `MvPolynomial.expDownExt` of
lexicographically minimal degree-`2` representations of non-atom Apéry elements in
`[2 * m(S), c(S))`, where Macaulay's combinatorial growth bound
`MvPolynomial.card_expDownExt_le_macaulayUpper` closes `c(S) ≤ e(S) * n(S)`.

## Main declarations

- `AddSubmonoid.IsNumericalSemigroup.wilfConjectureFor_iff_numericalConductor_le`: conductor
  characterization `S.WilfConjectureFor ↔ c(S) ≤ e(S) * n(S)`.
- `AddSubmonoid.IsNumericalSemigroup.wilfConjectureFor_of_numericalConductor_le_three_mul`:
  Eliahou's theorem `c(S) ≤ 3 * m(S) → S.WilfConjectureFor`.
- `AddSubmonoid.IsNumericalSemigroup.wilfConjectureFor_of_numericalFrobenius_add_one_le_three_mul`,
  `AddSubmonoid.IsNumericalSemigroup.wilfConjectureFor_of_numericalFrobenius_lt_three_mul`:
  Frobenius-number formulations of Eliahou's theorem.
- `AddSubmonoid.IsNumericalSemigroup.numericalConductor_le_mul_of_le_three_mul`,
  `AddSubmonoid.IsNumericalSemigroup.numericalGenus_le_mul_of_le_three_mul`,
  `AddSubmonoid.IsNumericalSemigroup.one_div_numericalEmbeddingDim_le_of_le_three_mul`:
  conductor, genus, and sporadic-density corollaries in `ℕ` and `ℚ`.
- `AddSubmonoid.eliahou_tightness_closure_four_thirteen_fourteen_fifteen`: tightness witness
  `⟨4, 13, 14, 15⟩` with `e = 4`, `m = 4`, `c = 12 = 3 * m`, `t = 3`, and `e * g = (e - 1) * c`.
- `AddSubmonoid.eliahou_scope_boundary_closure_four_seventeen_eighteen_nineteen`: scope-boundary
  witness `⟨4, 17, 18, 19⟩` with `e = 4`, `m = 4`, and `c = 16 > 3 * m`.
-/

public section

namespace AddSubmonoid

section CombinatorialBounds

private lemma choose_two_mul_two (n : ℕ) : n.choose 2 * 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd]

private lemma choose_three_mul_six (n : ℕ) : n.choose 3 * 6 = n * (n - 1) * (n - 2) := by
  rcases n with _ | _ | _ | k
  · decide
  · decide
  · decide
  · have hstep : ∀ m : ℕ, (m + 3).choose 3 * 6 = (m + 3) * (m + 2) * (m + 1) := by
      intro m
      induction m with
      | zero => decide
      | succ m ih =>
        have hpas : (m + 4).choose 3 = (m + 3).choose 2 + (m + 3).choose 3 :=
          Nat.choose_succ_succ (m + 3) 2
        have h2 := choose_two_mul_two (m + 3)
        have hsub : m + 3 - 1 = m + 2 := by omega
        rw [hsub] at h2
        calc
          (m + 4).choose 3 * 6 = (m + 3).choose 2 * 2 * 3 + (m + 3).choose 3 * 6 := by
            rw [hpas]; ring
          _ = (m + 3) * (m + 2) * 3 + (m + 3) * (m + 2) * (m + 1) := by rw [h2, ih]
          _ = (m + 4) * (m + 3) * (m + 2) := by ring
    have hk1 : k + 3 - 1 = k + 2 := by omega
    have hk2 : k + 3 - 2 = k + 1 := by omega
    rw [show k + 1 + 1 + 1 = k + 3 by omega, hk1, hk2]
    exact hstep k

/-- Sharp quadratic-linear bound on degree-`2` Macaulay upper growth: for every `b, u : ℕ` with
`2 * u ≤ b * (b + 1)`, one has `6 * Nat.macaulayUpper 2 u ≤ b * b + 2 * (1 + b) * u + b`. -/
private lemma six_mul_macaulayUpper_two_le {b u : ℕ} (hu : 2 * u ≤ b * (b + 1)) :
    6 * Nat.macaulayUpper 2 u ≤ b * b + 2 * (1 + b) * u + b := by
  rcases Nat.eq_zero_or_pos u with rfl | hu_pos
  · simp
  · have hb_pos : 1 ≤ b := by
      rcases eq_or_ne b 0 with rfl | hb0
      · simp at hu; omega
      · omega
    obtain ⟨hr_ge, hr_le, hr_lt⟩ := Nat.findGreatest_choose_spec 0 (c := u) hu_pos.ne'
    set r := Nat.findGreatest (fun k ↦ k.choose 2 ≤ u) (u + 2)
    change 2 ≤ r at hr_ge
    change r.choose 2 ≤ u at hr_le
    change u < (r + 1).choose 2 at hr_lt
    set s := u - r.choose 2
    have hpas : (r + 1).choose 2 = r + r.choose 2 := by
      simpa using Nat.choose_succ_succ r 1
    have hs_lt_r : s < r := by omega
    have hs_lt : s < r.choose 1 := by simpa using hs_lt_r
    have hu_eq : u = r.choose 2 + s := by omega
    have hm_eq : Nat.macaulayUpper 2 u = (r + 1).choose 3 + (s + 1).choose 2 := by
      rw [hu_eq, Nat.macaulayUpper_choose_add le_rfl hr_ge hs_lt, Nat.macaulayUpper_one]
    have hub_ch2 : (b + 1).choose 2 * 2 = (b + 1) * b := by
      simpa using choose_two_mul_two (b + 1)
    have hr_le_b1 : r ≤ b + 1 := by
      by_contra hgt
      have hch : (b + 2).choose 2 ≤ r.choose 2 := Nat.choose_le_choose 2 (by omega)
      have hch2 : (b + 2).choose 2 * 2 = (b + 2) * (b + 1) := by
        simpa using choose_two_mul_two (b + 2)
      have hr_le2 : r.choose 2 * 2 ≤ 2 * u := by omega
      nlinarith
    rcases eq_or_lt_of_le hr_le_b1 with hr_eq | hr_lt_b1
    · have hs0 : s = 0 := by
        have h1 : u * 2 = (b + 1).choose 2 * 2 + 2 * s := by rw [hu_eq, ← hr_eq]; ring
        nlinarith
      have hu2 : 2 * u = b * (b + 1) := by
        have h1 : u * 2 = (b + 1).choose 2 * 2 := by rw [hu_eq, hr_eq, hs0, add_zero]
        linarith
      have h3 : (b + 2).choose 3 * 6 = (b + 2) * (b + 1) * b := by
        simpa using choose_three_mul_six (b + 2)
      have hm6 : 6 * Nat.macaulayUpper 2 u = (b + 2) * (b + 1) * b := by
        rw [hm_eq, hr_eq, hs0]; simpa [mul_comm] using h3
      have hrhs : b * b + 2 * (1 + b) * u + b = b * b + (1 + b) * (2 * u) + b := by ring
      rw [hm6, hrhs, hu2]
      nlinarith
    · obtain ⟨t, ht⟩ : ∃ t, r = s + t + 1 := ⟨r - 1 - s, by omega⟩
      obtain ⟨d, hd⟩ : ∃ d, b = s + t + 1 + d := ⟨b - r, by omega⟩
      have h3 : (r + 1).choose 3 * 6 = (s + t + 2) * (s + t + 1) * (s + t) := by
        have h_1 : r + 1 = s + t + 2 := by omega
        rw [h_1, choose_three_mul_six]
        have h_2 : s + t + 2 - 1 = s + t + 1 := by omega
        have h_3 : s + t + 2 - 2 = s + t := by omega
        rw [h_2, h_3]
      have hr2 : r.choose 2 * 2 = (s + t + 1) * (s + t) := by
        have h := choose_two_mul_two r
        have h_1 : r - 1 = s + t := by omega
        rw [h, h_1, ht]
      have hs2 : (s + 1).choose 2 * 2 = (s + 1) * s := by
        simpa using choose_two_mul_two (s + 1)
      have hm6 : 6 * Nat.macaulayUpper 2 u =
          (s + t + 2) * (s + t + 1) * (s + t) + 3 * ((s + 1) * s) := by
        have h : 6 * Nat.macaulayUpper 2 u =
            (r + 1).choose 3 * 6 + 3 * ((s + 1).choose 2 * 2) := by rw [hm_eq]; ring
        rw [h, h3, hs2]
      have hu2 : 2 * u = (s + t + 1) * (s + t) + 2 * s := by
        have h : 2 * u = r.choose 2 * 2 + 2 * s := by rw [hu_eq]; ring
        rw [h, hr2]
      have hdiff : b * b + (1 + b) * (2 * u) + b =
          ((s + t + 2) * (s + t + 1) * (s + t) + 3 * ((s + 1) * s)) +
            (2 + 4 * s + 3 * t + t * t + 4 * s * t +
              d * (3 + 5 * s + 3 * t + s * s + 2 * s * t + t * t) + d * d) := by
        rw [hd, hu2]; ring
      have hrhs : b * b + 2 * (1 + b) * u + b = b * b + (1 + b) * (2 * u) + b := by ring
      rw [hm6, hrhs, hdiff]
      exact Nat.le_add_right _ _

/-- Pure algebraic closing lemma for the `2 * m(S) < c(S) ≤ 3 * m(S)` case of Eliahou's theorem. -/
private lemma eliahou_algebraic_close
    {b₁ d₁ e₂p u₂p e₂pp u₂ppB u₂ppD e₃ u₃pB u₃pD u₃r m c e n : ℕ}
    (hm : m = 1 + (b₁ + d₁) + (e₂p + u₂p) + (e₂pp + u₂ppB + u₂ppD) +
      (e₃ + u₃pB + u₃pD + u₃r))
    (hc : c + d₁ + (e₂pp + u₂ppB + u₂ppD) ≤ 3 * m)
    (he : 1 + (b₁ + d₁) + e₂p + e₂pp + e₃ ≤ e)
    (hn : 3 + (b₁ + d₁) + b₁ + (e₂p + u₂p) ≤ n)
    (hu₂p : 2 * u₂p ≤ b₁ * (b₁ + 1))
    (hu_B : 2 * (u₂p + u₃pB + u₂ppB) ≤ b₁ * (b₁ + 1) + 2 * b₁ * d₁)
    (hu_DD : 2 * (u₂ppD + u₃pD) ≤ d₁ * (d₁ + 1))
    (hu₃pD : u₃pD ≤ d₁ + e₂pp + u₂ppB)
    (hu₃r : u₃r ≤ b₁ * e₂p + Nat.macaulayUpper 2 u₂p) :
    c ≤ e * n := by
  have hmac := six_mul_macaulayUpper_two_le hu₂p
  have hc_lin : 2 * c + 2 * d₁ + 2 * (e₂pp + u₂ppB + u₂ppD) ≤ 6 * m := by omega
  have hu₃r_6 : 6 * u₃r ≤ 6 * b₁ * e₂p + (b₁ * b₁ + 2 * (1 + b₁) * u₂p + b₁) := by
    have := Nat.mul_le_mul_left 6 hu₃r
    linarith
  have hu_comb : 6 * u₂p + 6 * u₃pB + 6 * u₂ppB ≤
      3 * b₁ * (b₁ + 1) + 6 * b₁ * d₁ := by linarith
  have hu_dd_4 : 4 * u₂ppD + 4 * u₃pD ≤ 2 * (d₁ * (d₁ + 1)) := by linarith
  have hbase : 6 + 4 * d₁ + 6 * b₁ +
      (3 * b₁ * (b₁ + 1) + 6 * b₁ * d₁) + (2 * (d₁ * (d₁ + 1)) + 2 * d₁) +
      (b₁ * b₁ + 2 * (1 + b₁) * u₂p + b₁) ≤
      2 * ((1 + (b₁ + d₁)) * (3 + (b₁ + d₁) + b₁ + u₂p)) := by
    have hid : 2 * ((1 + (b₁ + d₁)) * (3 + (b₁ + d₁) + b₁ + u₂p)) =
        (6 + 4 * d₁ + 6 * b₁ +
          (3 * b₁ * (b₁ + 1) + 6 * b₁ * d₁) + (2 * (d₁ * (d₁ + 1)) + 2 * d₁) +
          (b₁ * b₁ + 2 * (1 + b₁) * u₂p + b₁)) + (2 * d₁ * u₂p) := by ring
    rw [hid]
    exact Nat.le_add_right _ _
  have hextra : 6 * e₂p + 6 * e₂pp + 6 * e₃ + 6 * b₁ * e₂p ≤
      2 * ((e₂p + e₂pp + e₃) * (3 + (b₁ + d₁) + b₁ + (e₂p + u₂p)) +
        (1 + (b₁ + d₁)) * e₂p) := by
    have hid : 2 * ((e₂p + e₂pp + e₃) * (3 + (b₁ + d₁) + b₁ + (e₂p + u₂p)) +
        (1 + (b₁ + d₁)) * e₂p) =
        (6 * e₂p + 6 * e₂pp + 6 * e₃ + 6 * b₁ * e₂p) +
          (2 * e₂p * (1 + 2 * d₁ + e₂p + u₂p) +
            2 * e₂pp * (2 * b₁ + d₁ + e₂p + u₂p) +
            2 * e₃ * (2 * b₁ + d₁ + e₂p + u₂p)) := by ring
    rw [hid]
    exact Nat.le_add_right _ _
  have hprod_expand :
      (1 + (b₁ + d₁)) * (3 + (b₁ + d₁) + b₁ + u₂p) +
        ((e₂p + e₂pp + e₃) * (3 + (b₁ + d₁) + b₁ + (e₂p + u₂p)) +
          (1 + (b₁ + d₁)) * e₂p) =
      (1 + (b₁ + d₁) + e₂p + e₂pp + e₃) * (3 + (b₁ + d₁) + b₁ + (e₂p + u₂p)) := by ring
  have hprod_le :
      (1 + (b₁ + d₁) + e₂p + e₂pp + e₃) * (3 + (b₁ + d₁) + b₁ + (e₂p + u₂p)) ≤ e * n :=
    Nat.mul_le_mul he hn
  have h2c : 2 * c ≤ 2 * (e * n) := by linarith
  omega

/-- Symmetric pair-sum cardinality bound: for any finite set `A : Set ℕ`, the set of sums
`{x + y | x ∈ A, y ∈ A}` has cardinality at most `A.ncard * (A.ncard + 1) / 2`. -/
private lemma ncard_pair_sums_le {A W : Set ℕ} (hA : A.Finite)
    (hW : ∀ w ∈ W, ∃ x ∈ A, ∃ y ∈ A, w = x + y) :
    2 * W.ncard ≤ A.ncard * (A.ncard + 1) := by
  let B : Finset ℕ := hA.toFinset
  have hB_card : B.card = A.ncard := (Set.ncard_eq_toFinset_card A hA).symm
  rcases Nat.eq_zero_or_pos B.card with hk0 | hk_pos
  · have hW_emp : W = ∅ := by
      ext w; simp only [Set.mem_empty_iff_false, iff_false]
      intro hw; obtain ⟨x, hxA, _, _, _⟩ := hW w hw
      have hpos : 0 < B.card := Finset.card_pos.mpr ⟨x, hA.mem_toFinset.mpr hxA⟩
      omega
    rw [hW_emp, Set.ncard_empty]; simp
  · let n := B.card - 1
    have hn1 : n + 1 = B.card := Nat.sub_add_cancel hk_pos
    let enumB : Fin (n + 1) ≃o B := B.orderIsoOfFin hn1.symm
    let eval2 (e : Fin (n + 1) →₀ ℕ) : ℕ := ∑ i : Fin (n + 1), e i * (enumB i).1
    have heval_single : ∀ ix : Fin (n + 1),
        ∑ i : Fin (n + 1), (Finsupp.single ix 1 : Fin (n + 1) →₀ ℕ) i * (enumB i).1 =
          (enumB ix).1 := by
      intro ix
      rw [Finset.sum_eq_single ix]
      · simp
      · intro j _ hj; rw [Finsupp.single_eq_of_ne hj, zero_mul]
      · intro h; exact (h (Finset.mem_univ ix)).elim
    have hsub : W ⊆ ↑((MvPolynomial.monomialExpFinset n 2).image eval2) := by
      intro w hw
      obtain ⟨x, hxA, y, hyA, rfl⟩ := hW w hw
      let ix : Fin (n + 1) := enumB.symm ⟨x, hA.mem_toFinset.mpr hxA⟩
      let iy : Fin (n + 1) := enumB.symm ⟨y, hA.mem_toFinset.mpr hyA⟩
      let e : Fin (n + 1) →₀ ℕ := Finsupp.single ix 1 + Finsupp.single iy 1
      have heM : e ∈ MvPolynomial.monomialExpFinset n 2 := by
        rw [MvPolynomial.mem_monomialExpFinset, map_add, Finsupp.degree_single,
          Finsupp.degree_single]
      have he_val : eval2 e = x + y := by
        simp only [eval2, e, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
        rw [heval_single ix, heval_single iy]
        simp [ix, iy]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨e, heM, he_val⟩)
    have hcard_le : W.ncard ≤ ((MvPolynomial.monomialExpFinset n 2).image eval2).card :=
      (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans (Set.ncard_coe_finset _).le
    have himg_le : ((MvPolynomial.monomialExpFinset n 2).image eval2).card ≤
        (MvPolynomial.monomialExpFinset n 2).card := Finset.card_image_le
    rw [MvPolynomial.card_monomialExpFinset] at himg_le
    have hch2 := choose_two_mul_two (n + 2)
    have hn2 : n + 2 = A.ncard + 1 := by omega
    rw [hn2, Nat.add_sub_cancel] at hch2
    have hle : W.ncard ≤ (n + 2).choose 2 := hcard_le.trans himg_le
    rw [hn2] at hle
    nlinarith

/-- Asymmetric pair-sum bound: if `B ⊆ A` are finite sets of `ℕ` and every `w ∈ W` is `x + y`
with `x ∈ B` and `y ∈ A`, then
`2 * W.ncard ≤ B.ncard * (B.ncard + 1) + 2 * B.ncard * (A.ncard - B.ncard)`. -/
private lemma ncard_bipartite_pair_sums_le {A B W : Set ℕ} (hA : A.Finite) (hBA : B ⊆ A)
    (hW : ∀ w ∈ W, ∃ x ∈ B, ∃ y ∈ A, w = x + y) :
    2 * W.ncard ≤ B.ncard * (B.ncard + 1) + 2 * B.ncard * (A.ncard - B.ncard) := by
  have hB : B.Finite := hA.subset hBA
  let W_BB : Set ℕ := {w ∈ W | ∃ x ∈ B, ∃ y ∈ B, w = x + y}
  let W_rem : Set ℕ := W \ W_BB
  have hW_fin : W.Finite := by
    refine ((hB.prod hA).image (fun p : ℕ × ℕ ↦ p.1 + p.2)).subset fun w hw ↦ ?_
    obtain ⟨x, hxB, y, hyA, rfl⟩ := hW w hw
    exact ⟨(x, y), ⟨hxB, hyA⟩, rfl⟩
  have hW_sub : W ⊆ W_BB ∪ W_rem := fun w hw ↦
    (Classical.em (w ∈ W_BB)).elim Or.inl fun h ↦ Or.inr ⟨hw, h⟩
  have hW_split : W.ncard ≤ W_BB.ncard + W_rem.ncard :=
    (Set.ncard_le_ncard hW_sub
      ((hW_fin.subset (show W_BB ⊆ W from fun _ h ↦ h.1)).union hW_fin.sdiff)).trans
      (Set.ncard_union_le W_BB W_rem)
  have hBB : 2 * W_BB.ncard ≤ B.ncard * (B.ncard + 1) :=
    ncard_pair_sums_le hB fun w hw ↦ hw.2
  have hrem_sub : W_rem ⊆ (fun p : ℕ × ℕ ↦ p.1 + p.2) '' (B ×ˢ (A \ B)) := by
    intro w ⟨hwW, hnotBB⟩
    obtain ⟨x, hxB, y, hyA, rfl⟩ := hW w hwW
    have hy_notB : y ∉ B := fun hyB ↦ hnotBB ⟨hwW, x, hxB, y, hyB, rfl⟩
    exact ⟨(x, y), ⟨hxB, hyA, hy_notB⟩, rfl⟩
  have hAB_card : (A \ B).ncard = A.ncard - B.ncard := by
    have hdj : Disjoint B (A \ B) := Set.disjoint_sdiff_right
    have hun : B ∪ (A \ B) = A := Set.union_sdiff_cancel hBA
    have hc := Set.ncard_union_eq hdj hB hA.sdiff
    rw [hun] at hc; omega
  have hrem_card : W_rem.ncard ≤ B.ncard * (A.ncard - B.ncard) := by
    calc W_rem.ncard
      _ ≤ ((fun p : ℕ × ℕ ↦ p.1 + p.2) '' (B ×ˢ (A \ B))).ncard :=
        Set.ncard_le_ncard hrem_sub ((hB.prod hA.sdiff).image _)
      _ ≤ (B ×ˢ (A \ B)).ncard := Set.ncard_image_le (hB.prod hA.sdiff)
      _ = B.ncard * (A.ncard - B.ncard) := by rw [Set.ncard_prod, hAB_card]
  linarith

private lemma toLex_add_single_lt_iff {N : ℕ} {f g : Fin N →₀ ℕ} (j : Fin N) :
    toLex (f + Finsupp.single j 1) < toLex (g + Finsupp.single j 1) ↔ toLex f < toLex g := by
  rw [Finsupp.Lex.lt_iff, Finsupp.Lex.lt_iff]
  refine ⟨fun ⟨i, hlt_eq, hlt⟩ ↦ ⟨i, fun k hk ↦ ?_, ?_⟩,
    fun ⟨i, hlt_eq, hlt⟩ ↦ ⟨i, fun k hk ↦ ?_, ?_⟩⟩
  · have h : (f + Finsupp.single j 1 : Fin N →₀ ℕ) k =
        (g + Finsupp.single j 1 : Fin N →₀ ℕ) k := hlt_eq k hk
    rw [Finsupp.add_apply, Finsupp.add_apply] at h
    exact Nat.add_right_cancel h
  · have h : (f + Finsupp.single j 1 : Fin N →₀ ℕ) i <
        (g + Finsupp.single j 1 : Fin N →₀ ℕ) i := hlt
    rw [Finsupp.add_apply, Finsupp.add_apply] at h
    exact Nat.lt_of_add_lt_add_right h
  · change (f + Finsupp.single j 1 : Fin N →₀ ℕ) k =
        (g + Finsupp.single j 1 : Fin N →₀ ℕ) k
    rw [Finsupp.add_apply, Finsupp.add_apply, show f k = g k from hlt_eq k hk]
  · change (f + Finsupp.single j 1 : Fin N →₀ ℕ) i <
        (g + Finsupp.single j 1 : Fin N →₀ ℕ) i
    have h : f i < g i := hlt
    rw [Finsupp.add_apply, Finsupp.add_apply]
    exact Nat.add_lt_add_right h _

/-- **Lexicographic Macaulay shadow bound on additive triples**: if `B` and `U₂` are finite sets
of `ℕ`, every `w ∈ W₃` is a sum `x + y + z` of three elements of `B`, and `x + y ∈ U₂` for every
representation `w = x + y + z` with `x, y, z ∈ B`, then
`W₃.ncard ≤ Nat.macaulayUpper 2 U₂.ncard`. -/
private lemma ncard_triple_sums_le_macaulayUpper {B U₂ W₃ : Set ℕ}
    (hB : B.Finite) (hU₂ : U₂.Finite)
    (hW₃ : ∀ w ∈ W₃, ∃ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, w = x + y + z)
    (hsub_mem : ∀ w ∈ W₃, ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, w = x + y + z → x + y ∈ U₂) :
    W₃.ncard ≤ Nat.macaulayUpper 2 U₂.ncard := by
  classical
  let Bf : Finset ℕ := hB.toFinset
  rcases Nat.eq_zero_or_pos Bf.card with hk0 | hk_pos
  · have hW_emp : W₃ = ∅ := by
      ext w; simp only [Set.mem_empty_iff_false, iff_false]
      intro hw; obtain ⟨x, hxB, _, _, _, _, _⟩ := hW₃ w hw
      have hxBf : x ∈ Bf := hB.mem_toFinset.mpr hxB
      have hpos : 0 < Bf.card := Finset.card_pos.mpr ⟨x, hxBf⟩
      omega
    rw [hW_emp, Set.ncard_empty]; exact Nat.zero_le _
  · let n := Bf.card - 1
    have hn1 : n + 1 = Bf.card := Nat.sub_add_cancel hk_pos
    let enumB : Fin (n + 1) ≃o Bf := Bf.orderIsoOfFin hn1.symm
    let evalB (e : Fin (n + 1) →₀ ℕ) : ℕ := ∑ i : Fin (n + 1), e i * (enumB i).1
    have heval_add : ∀ e₁ e₂ : Fin (n + 1) →₀ ℕ, evalB (e₁ + e₂) = evalB e₁ + evalB e₂ := by
      intro e₁ e₂
      simp only [evalB, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
    have heval_single : ∀ i : Fin (n + 1), evalB (Finsupp.single i 1) = (enumB i).1 := by
      intro i
      dsimp only [evalB]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; rw [Finsupp.single_eq_of_ne hj, zero_mul]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have heval_single_mem : ∀ i : Fin (n + 1), (enumB i).1 ∈ B :=
      fun i ↦ hB.mem_toFinset.mp (enumB i).2
    let M₂ := MvPolynomial.monomialExpFinset n 2
    let M₃ := MvPolynomial.monomialExpFinset n 3
    have hdeg2_rep : ∀ e ∈ M₂, ∃ x ∈ B, ∃ y ∈ B, evalB e = x + y := by
      intro e he
      have he_deg : e.degree = 2 := MvPolynomial.mem_monomialExpFinset.mp he
      have hdeg : ∑ i : Fin (n + 1), e i = 2 := by
        rw [← he_deg, Finsupp.degree_apply]
        exact (Finset.sum_subset (Finset.subset_univ _) fun _ _ hi ↦ by simpa using hi).symm
      obtain ⟨i, hi_pos⟩ : ∃ i : Fin (n + 1), 1 ≤ e i := by
        by_contra! hall
        have h0 : ∑ i : Fin (n + 1), e i = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by have := hall i; omega
        omega
      let e' : Fin (n + 1) →₀ ℕ := e - Finsupp.single i 1
      have he_eq : e' + Finsupp.single i 1 = e := by
        ext k; simp only [e', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with h <;> subst_vars <;> omega
      have hdeg'_1 : e'.degree = 1 := by
        have hd := congrArg Finsupp.degree he_eq
        rw [map_add, Finsupp.degree_single, he_deg] at hd; omega
      have hdeg' : ∑ k : Fin (n + 1), e' k = 1 := by
        have h1 : e'.degree = ∑ k : Fin (n + 1), e' k := by
          rw [Finsupp.degree_apply]
          exact Finset.sum_subset (Finset.subset_univ _) fun _ _ hi ↦ by simpa using hi
        omega
      obtain ⟨j, hj_pos⟩ : ∃ j : Fin (n + 1), 1 ≤ e' j := by
        by_contra! hall
        have h0 : ∑ k : Fin (n + 1), e' k = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by have := hall k; omega
        omega
      have he'_eq : e' = Finsupp.single j 1 := by
        ext k
        by_cases hkj : k = j
        · subst hkj; rw [Finsupp.single_eq_same]
          have hle := Finset.single_le_sum (f := fun m ↦ e' m) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ k)
          omega
        · rw [Finsupp.single_eq_of_ne hkj]
          have hsub_s : ({k, j} : Finset (Fin (n + 1))) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m ↦ e' m)
            hsub_s (fun _ _ _ ↦ Nat.zero_le _)
          rw [Finset.sum_pair hkj] at hle
          omega
      refine ⟨(enumB j).1, heval_single_mem j, (enumB i).1, heval_single_mem i, ?_⟩
      rw [← he_eq, heval_add, he'_eq, heval_single, heval_single]
    let fib₂ (u : ℕ) : Finset (Fin (n + 1) →₀ ℕ) := M₂.filter fun e ↦ evalB e = u
    let fib₃ (w : ℕ) : Finset (Fin (n + 1) →₀ ℕ) := M₃.filter fun e ↦ evalB e = w
    have hfib₃_ne : ∀ w ∈ W₃, (fib₃ w).Nonempty := by
      intro w hw
      obtain ⟨x, hxB, y, hyB, z, hzB, rfl⟩ := hW₃ w hw
      let ix := enumB.symm ⟨x, hB.mem_toFinset.mpr hxB⟩
      let iy := enumB.symm ⟨y, hB.mem_toFinset.mpr hyB⟩
      let iz := enumB.symm ⟨z, hB.mem_toFinset.mpr hzB⟩
      let e := Finsupp.single ix 1 + Finsupp.single iy 1 + Finsupp.single iz 1
      refine ⟨e, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · rw [MvPolynomial.mem_monomialExpFinset, map_add, map_add, Finsupp.degree_single,
          Finsupp.degree_single, Finsupp.degree_single]
      · rw [heval_add, heval_add, heval_single, heval_single, heval_single]
        simp [ix, iy, iz]
    let U₂f : Finset ℕ := hU₂.toFinset.filter fun u ↦ (fib₂ u).Nonempty
    let minExp₂ (u : ℕ) : Fin (n + 1) →₀ ℕ :=
      if h : (fib₂ u).Nonempty then
        ofLex (((fib₂ u).image toLex).min' (h.image toLex))
      else 0
    have hminExp₂_spec : ∀ u, (h : (fib₂ u).Nonempty) →
        minExp₂ u ∈ fib₂ u ∧ ∀ f ∈ fib₂ u, toLex (minExp₂ u) ≤ toLex f := by
      intro u h
      have hmem_img := Finset.min'_mem ((fib₂ u).image toLex) (h.image toLex)
      obtain ⟨e₀, he₀, he₀_eq⟩ := Finset.mem_image.mp hmem_img
      have hm_eq : minExp₂ u = e₀ := by
        simp only [minExp₂, h, ↓reduceDIte]
        rw [← he₀_eq]; rfl
      refine ⟨hm_eq ▸ he₀, fun f hf ↦ ?_⟩
      simp only [minExp₂, h, ↓reduceDIte, toLex_ofLex]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem toLex hf)
    let U : Finset (Fin (n + 1) →₀ ℕ) := U₂f.image minExp₂
    have hU_sub : U ⊆ M₂ := by
      intro e he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
      have hne : (fib₂ u).Nonempty := (Finset.mem_filter.mp hu).2
      exact (Finset.mem_filter.mp (hminExp₂_spec u hne).1).1
    have hU_card : U.card ≤ U₂.ncard := by
      calc U.card ≤ U₂f.card := Finset.card_image_le
        _ ≤ hU₂.toFinset.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = U₂.ncard := (Set.ncard_eq_toFinset_card U₂ hU₂).symm
    let minExp₃ (w : ℕ) : Fin (n + 1) →₀ ℕ :=
      if h : (fib₃ w).Nonempty then
        ofLex (((fib₃ w).image toLex).min' (h.image toLex))
      else 0
    have hminExp₃_spec : ∀ w, (h : (fib₃ w).Nonempty) →
        minExp₃ w ∈ fib₃ w ∧ ∀ f ∈ fib₃ w, toLex (minExp₃ w) ≤ toLex f := by
      intro w h
      have hmem_img := Finset.min'_mem ((fib₃ w).image toLex) (h.image toLex)
      obtain ⟨e₀, he₀, he₀_eq⟩ := Finset.mem_image.mp hmem_img
      have hm_eq : minExp₃ w = e₀ := by
        simp only [minExp₃, h, ↓reduceDIte]
        rw [← he₀_eq]; rfl
      refine ⟨hm_eq ▸ he₀, fun f hf ↦ ?_⟩
      simp only [minExp₃, h, ↓reduceDIte, toLex_ofLex]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem toLex hf)
    have hmaps : Set.MapsTo minExp₃ W₃ ↑(MvPolynomial.expDownExt n 2 U) := by
      intro w hw
      have hne₃ := hfib₃_ne w hw
      obtain ⟨he₃_fib, he₃_min⟩ := hminExp₃_spec w hne₃
      obtain ⟨he₃M, he₃_val⟩ := Finset.mem_filter.mp he₃_fib
      rw [Finset.mem_coe, MvPolynomial.mem_expDownExt]
      refine ⟨he₃M, fun j hj ↦ ?_⟩
      let e' : Fin (n + 1) →₀ ℕ := minExp₃ w - Finsupp.single j 1
      have he_eq : e' + Finsupp.single j 1 = minExp₃ w := by
        ext k; simp only [e', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with h <;> subst_vars <;> omega
      have he'M : e' ∈ M₂ := by
        have hd := congrArg Finsupp.degree he_eq
        rw [map_add, Finsupp.degree_single, MvPolynomial.mem_monomialExpFinset.mp he₃M] at hd
        rw [MvPolynomial.mem_monomialExpFinset]; omega
      let u := evalB e'
      have hw_eq_ub : w = u + (enumB j).1 := by
        have hval := congrArg evalB he_eq
        rw [heval_add, heval_single, he₃_val] at hval
        exact hval.symm
      obtain ⟨x, hxB, y, hyB, hu_xy⟩ := hdeg2_rep e' he'M
      have hu_in_U₂ : u ∈ U₂ := by
        change evalB e' ∈ U₂
        rw [hu_xy]
        exact hsub_mem w hw x hxB y hyB (enumB j).1 (heval_single_mem j)
          (by dsimp only [u] at hw_eq_ub; omega)
      have he'_fib : e' ∈ fib₂ u := Finset.mem_filter.mpr ⟨he'M, rfl⟩
      have hne₂ : (fib₂ u).Nonempty := ⟨e', he'_fib⟩
      have hu_in_U₂f : u ∈ U₂f := Finset.mem_filter.mpr ⟨hU₂.mem_toFinset.mpr hu_in_U₂, hne₂⟩
      obtain ⟨hm₂_fib, hm₂_le⟩ := hminExp₂_spec u hne₂
      obtain ⟨hm₂M, hm₂_val⟩ := Finset.mem_filter.mp hm₂_fib
      have he'_eq_min : e' = minExp₂ u := by
        apply ofLex.injective
        apply le_antisymm _ (hm₂_le e' he'_fib)
        by_contra! hlt
        let f₃ := minExp₂ u + Finsupp.single j 1
        have hf₃_fib : f₃ ∈ fib₃ w := by
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · rw [MvPolynomial.mem_monomialExpFinset, map_add,
              MvPolynomial.mem_monomialExpFinset.mp hm₂M, Finsupp.degree_single]
          · rw [heval_add, hm₂_val, heval_single, ← hw_eq_ub]
        have hf₃_lt : toLex f₃ < toLex (minExp₃ w) := by
          rw [← he_eq]
          exact (toLex_add_single_lt_iff j).mpr hlt
        exact hf₃_lt.not_ge (he₃_min f₃ hf₃_fib)
      change e' ∈ U
      rw [he'_eq_min]
      exact Finset.mem_image_of_mem minExp₂ hu_in_U₂f
    have hinj : Set.InjOn minExp₃ W₃ := by
      intro w₁ hw₁ w₂ hw₂ heq
      have h₁ := (Finset.mem_filter.mp (hminExp₃_spec w₁ (hfib₃_ne w₁ hw₁)).1).2
      have h₂ := (Finset.mem_filter.mp (hminExp₃_spec w₂ (hfib₃_ne w₂ hw₂)).1).2
      rw [← h₁, ← h₂, heq]
    have hcard_ext : W₃.ncard ≤ (MvPolynomial.expDownExt n 2 U).card :=
      (Set.ncard_le_ncard_of_injOn minExp₃ hmaps hinj (Finset.finite_toSet _)).trans
        (Set.ncard_coe_finset _).le
    exact (hcard_ext.trans (MvPolynomial.card_expDownExt_le_macaulayUpper n 2 (by decide) U hU_sub))
      |>.trans (Nat.macaulayUpper_mono 2 hU_card)

end CombinatorialBounds

section IntervalDecomposition

variable {S : AddSubmonoid ℕ}

private lemma aperySet_lt_conductor_add_multiplicity (hS : S.IsNumericalSemigroup)
    {w : ℕ} (hw : w ∈ S.aperySet S.numericalMultiplicity) (hw0 : w ≠ 0) :
    w < S.numericalConductor + S.numericalMultiplicity := by
  let m := S.numericalMultiplicity
  have hmw : m ≤ w := numericalMultiplicity_le (aperySet_subset hw) (Nat.pos_of_ne_zero hw0)
  have hnot : w - m ∉ S := (mem_aperySet_iff_sub.mp hw).2 hmw
  have hlt : w - m < S.numericalConductor := by
    by_contra hge
    exact hnot (mem_of_numericalConductor_le hS (by omega))
  omega

/-- Every element of `S` in `(m(S), 2 * m(S))` is a minimal generator belonging to
`Ap(S, m(S))`. -/
private lemma aperySet_Ico_one_two_eq_inter_S :
    S.aperySet S.numericalMultiplicity ∩
        Set.Ico S.numericalMultiplicity (2 * S.numericalMultiplicity) =
      (S : Set ℕ) ∩ Set.Ioo S.numericalMultiplicity (2 * S.numericalMultiplicity) := by
  let m := S.numericalMultiplicity
  ext w
  simp only [Set.mem_inter_iff, mem_aperySet_iff_sub, Set.mem_Ico, SetLike.mem_coe, Set.mem_Ioo]
  refine ⟨fun ⟨⟨hwS, hsub⟩, hmw, hlt⟩ ↦ ⟨hwS, ?_, hlt⟩,
    fun ⟨hwS, hgt, hlt⟩ ↦ ⟨⟨hwS, fun _ hmem ↦ ?_⟩, hgt.le, hlt⟩⟩
  · rcases eq_or_lt_of_le hmw with rfl | hgt
    · exact False.elim (hsub le_rfl (by simp))
    · exact hgt
  · have hge := numericalMultiplicity_le hmem (by omega)
    omega

private lemma gt_multiplicity_of_mem_aperySet_Ico {w : ℕ}
    (hw : w ∈ S.aperySet S.numericalMultiplicity ∩
      Set.Ico S.numericalMultiplicity (2 * S.numericalMultiplicity)) :
    S.numericalMultiplicity < w :=
  (aperySet_Ico_one_two_eq_inter_S.subset hw).2.1

private lemma subset_minimalGenerators_aperySet_Ico_one_two (hS : S.IsNumericalSemigroup) :
    S.aperySet S.numericalMultiplicity ∩
        Set.Ico S.numericalMultiplicity (2 * S.numericalMultiplicity) ⊆
      S.minimalGenerators := by
  let m := S.numericalMultiplicity
  intro w ⟨hw_ap, hmw, hlt⟩
  rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
  refine ⟨aperySet_subset hw_ap, lt_of_lt_of_le (numericalMultiplicity_pos hS) hmw,
    fun a ha b hb hapos hbpos _ ↦ ?_⟩
  have ha_ge : m ≤ a := numericalMultiplicity_le ha hapos
  have hb_ge : m ≤ b := numericalMultiplicity_le hb hbpos
  omega

/-- Every non-atom Apéry element in `[2 * m(S), 3 * m(S))` decomposes as `x + y` with both
`x, y ∈ Ap(S, m(S)) ∩ [m(S), 2 * m(S))` and `x + y - m(S) < c(S)`. -/
private lemma decomp_apery_Ico_two_three (hS : S.IsNumericalSemigroup) {w : ℕ}
    (hw_ap : w ∈ S.aperySet S.numericalMultiplicity)
    (hw_ge : 2 * S.numericalMultiplicity ≤ w) (hw_lt : w < 3 * S.numericalMultiplicity)
    (hw_not_atom : w ∉ S.minimalGenerators) :
    ∃ x ∈ S.aperySet S.numericalMultiplicity ∩
        Set.Ico S.numericalMultiplicity (2 * S.numericalMultiplicity),
      ∃ y ∈ S.aperySet S.numericalMultiplicity ∩
          Set.Ico S.numericalMultiplicity (2 * S.numericalMultiplicity),
        w = x + y ∧ x + y - S.numericalMultiplicity < S.numericalConductor := by
  let m := S.numericalMultiplicity
  have hm_pos : 0 < m := numericalMultiplicity_pos hS
  have hnot_min := (isMinimalGenerator_iff S w).not.mp
    ((mem_minimalGenerators_iff S).not.mp hw_not_atom)
  push Not at hnot_min
  obtain ⟨x, hxS, y, hyS, hx_pos, hy_pos, hxy⟩ := hnot_min (aperySet_subset hw_ap) (by omega)
  have hx_ge : m ≤ x := numericalMultiplicity_le hxS hx_pos
  have hy_ge : m ≤ y := numericalMultiplicity_le hyS hy_pos
  have hnot_sub : w - m ∉ S := (mem_aperySet_iff_sub.mp hw_ap).2 (by omega)
  have hx_gt : m < x := lt_of_le_of_ne hx_ge fun h ↦
    hnot_sub ((show w - m = y by omega) ▸ hyS)
  have hy_gt : m < y := lt_of_le_of_ne hy_ge fun h ↦
    hnot_sub ((show w - m = x by omega) ▸ hxS)
  have hx_lt : x < 2 * m := by omega
  have hy_lt : y < 2 * m := by omega
  have hw_lt_cm := aperySet_lt_conductor_add_multiplicity hS hw_ap (by omega)
  have hx_ap : x ∈ S.aperySet m ∩ Set.Ico m (2 * m) := by
    rw [aperySet_Ico_one_two_eq_inter_S]
    exact ⟨hxS, hx_gt, hx_lt⟩
  have hy_ap : y ∈ S.aperySet m ∩ Set.Ico m (2 * m) := by
    rw [aperySet_Ico_one_two_eq_inter_S]
    exact ⟨hyS, hy_gt, hy_lt⟩
  exact ⟨x, hx_ap, y, hy_ap, hxy, by omega⟩

/-- Every non-atom Apéry element `w ∈ [3 * m(S), 4 * m(S))` decomposes as `w = x + y` with
`x ∈ Ap(S, m(S)) ∩ [m(S), 2 * m(S))` and `y ∈ Ap(S, m(S)) ∩ [m(S), c(S))`, where in particular
`y ∈ [m(S), 2 * m(S))` or (`y ∈ [2 * m(S), c(S))` and `x + m(S) < c(S)`). -/
private lemma decomp_apery_Ico_three_four (hS : S.IsNumericalSemigroup) {w : ℕ}
    (hw_ap : w ∈ S.aperySet S.numericalMultiplicity)
    (hw_ge : 3 * S.numericalMultiplicity ≤ w) (hw_lt : w < 4 * S.numericalMultiplicity)
    (hw_not_atom : w ∉ S.minimalGenerators) :
    (∃ x ∈ S.aperySet S.numericalMultiplicity ∩
          Set.Ico S.numericalMultiplicity (2 * S.numericalMultiplicity),
        ∃ y ∈ S.aperySet S.numericalMultiplicity ∩
            Set.Ico S.numericalMultiplicity (2 * S.numericalMultiplicity),
          w = x + y) ∨
      (∃ x ∈ S.aperySet S.numericalMultiplicity ∩
          Set.Ico S.numericalMultiplicity (2 * S.numericalMultiplicity),
        x + S.numericalMultiplicity < S.numericalConductor ∧
        ∃ y ∈ S.aperySet S.numericalMultiplicity ∩
            Set.Ico (2 * S.numericalMultiplicity) S.numericalConductor,
          w = x + y) := by
  let m := S.numericalMultiplicity
  have hm_pos : 0 < m := numericalMultiplicity_pos hS
  have hnot_min := (isMinimalGenerator_iff S w).not.mp
    ((mem_minimalGenerators_iff S).not.mp hw_not_atom)
  push Not at hnot_min
  obtain ⟨a, haS, b, hbS, ha_pos, hb_pos, hab⟩ := hnot_min (aperySet_subset hw_ap) (by omega)
  have ha_ge : m ≤ a := numericalMultiplicity_le haS ha_pos
  have hb_ge : m ≤ b := numericalMultiplicity_le hbS hb_pos
  have hnot_sub : w - m ∉ S := (mem_aperySet_iff_sub.mp hw_ap).2 (by omega)
  have hw_lt_cm := aperySet_lt_conductor_add_multiplicity hS hw_ap (by omega)
  have ha_gt : m < a := lt_of_le_of_ne ha_ge fun h ↦
    hnot_sub ((show w - m = b by omega) ▸ hbS)
  have hb_gt : m < b := lt_of_le_of_ne hb_ge fun h ↦
    hnot_sub ((show w - m = a by omega) ▸ haS)
  by_cases hab2 : a < 2 * m ∧ b < 2 * m
  · left
    have ha_ap : a ∈ S.aperySet m ∩ Set.Ico m (2 * m) := by
      rw [aperySet_Ico_one_two_eq_inter_S]; exact ⟨haS, ha_gt, hab2.1⟩
    have hb_ap : b ∈ S.aperySet m ∩ Set.Ico m (2 * m) := by
      rw [aperySet_Ico_one_two_eq_inter_S]; exact ⟨hbS, hb_gt, hab2.2⟩
    exact ⟨a, ha_ap, b, hb_ap, hab⟩
  · right
    have hsplit : (a < 2 * m ∧ 2 * m ≤ b) ∨ (b < 2 * m ∧ 2 * m ≤ a) := by omega
    suffices ∀ x y : ℕ, x ∈ S → y ∈ S → m < x → x < 2 * m → 2 * m ≤ y → w = x + y →
        x ∈ S.aperySet m ∩ Set.Ico m (2 * m) ∧ x + m < S.numericalConductor ∧
          y ∈ S.aperySet m ∩ Set.Ico (2 * m) S.numericalConductor by
      rcases hsplit with ⟨ha2, hb2⟩ | ⟨hb2, ha2⟩
      · obtain ⟨h1, h2, h3⟩ := this a b haS hbS ha_gt ha2 hb2 hab
        exact ⟨a, h1, h2, b, h3, hab⟩
      · obtain ⟨h1, h2, h3⟩ := this b a hbS haS hb_gt hb2 ha2 (by omega)
        exact ⟨b, h1, h2, a, h3, by omega⟩
    intro x y hxS hyS hx_gt hx_lt hy_ge2 hw_xy
    have hy_ap : y ∈ S.aperySet m := mem_aperySet_iff_sub.mpr ⟨hyS, fun _ hsub ↦
      hnot_sub (by rw [show w - m = x + (y - m) by omega]; exact S.add_mem hxS hsub)⟩
    have hx_ap : x ∈ S.aperySet m ∩ Set.Ico m (2 * m) := by
      rw [aperySet_Ico_one_two_eq_inter_S]
      exact ⟨hxS, hx_gt, hx_lt⟩
    exact ⟨hx_ap, by omega, ⟨hy_ap, Set.mem_Ico.mpr ⟨hy_ge2, by omega⟩⟩⟩

private lemma ncard_sdiff_add_ncard_eq {A B : Set ℕ} (hBA : B ⊆ A) (hA : A.Finite) :
    (A \ B).ncard + B.ncard = A.ncard := by
  have hdj : Disjoint (A \ B) B := Set.disjoint_sdiff_left
  have hun : (A \ B) ∪ B = A := Set.sdiff_union_of_subset hBA
  rw [← Set.ncard_union_eq hdj hA.sdiff (hA.subset hBA), hun]

end IntervalDecomposition

section EliahouSmallConductor

variable {S : AddSubmonoid ℕ}

/-- Conductor characterization of `WilfConjectureFor`: for any numerical semigroup `S`,
`S.WilfConjectureFor ↔ S.numericalConductor ≤ S.numericalEmbeddingDim * S.numericalLeftCard`. -/
theorem IsNumericalSemigroup.wilfConjectureFor_iff_numericalConductor_le
    (hS : S.IsNumericalSemigroup) :
    S.WilfConjectureFor ↔
      S.numericalConductor ≤ S.numericalEmbeddingDim * S.numericalLeftCard := by
  have he : 1 ≤ S.numericalEmbeddingDim := hS.numericalEmbeddingDim_pos
  rw [hS.wilfConjectureFor_iff_numericalLeftCard,
    hS.numericalConductor_eq_numericalGenus_add_numericalLeftCard]
  have hmul : S.numericalEmbeddingDim * S.numericalLeftCard =
      (S.numericalEmbeddingDim - 1) * S.numericalLeftCard + S.numericalLeftCard := by
    conv_lhs => rw [← Nat.sub_add_cancel he, add_mul, one_mul]
  omega

/-- Case `c(S) ≤ m(S)` of Eliahou's theorem. -/
private lemma wilfConjectureFor_of_conductor_le_multiplicity
    (hS : S.IsNumericalSemigroup) (hc : S.numericalConductor ≤ S.numericalMultiplicity) :
    S.WilfConjectureFor := by
  by_cases htop : S = ⊤
  · subst htop; exact wilfConjectureFor_top
  · let m := S.numericalMultiplicity
    have hc_pos : 0 < S.numericalConductor := numericalConductor_pos hS htop
    have hc1_not : S.numericalConductor - 1 ∉ S := numericalConductor_sub_one_notMem hS htop
    have hm_eq_c : S.numericalConductor = m := by
      apply le_antisymm hc
      by_contra hlt
      have hm1_pos : 0 < m - 1 := by
        have hc1_ne : S.numericalConductor - 1 ≠ 0 := fun h0 ↦ hc1_not (h0 ▸ S.zero_mem)
        omega
      have hm1_mem : m - 1 ∈ S := mem_of_numericalConductor_le hS (by omega)
      have hm_le_m1 : m ≤ m - 1 := numericalMultiplicity_le hm1_mem hm1_pos
      omega
    have hmed : S.IsMaximalEmbeddingDimension := by
      rw [isMaximalEmbeddingDimension_iff_aperySet_subset hS]
      intro w ⟨hw_ap, hw0⟩
      rw [Set.mem_singleton_iff] at hw0
      have hw_lt : w < 2 * m := by
        have := aperySet_lt_conductor_add_multiplicity hS hw_ap hw0
        omega
      have hw_ge : m ≤ w :=
        numericalMultiplicity_le (aperySet_subset hw_ap) (Nat.pos_of_ne_zero hw0)
      exact subset_minimalGenerators_aperySet_Ico_one_two hS ⟨hw_ap, Set.mem_Ico.mpr ⟨hw_ge, hw_lt⟩⟩
    exact hmed.wilfConjectureFor

/-- Case `m(S) < c(S) ≤ 2 * m(S)` of Eliahou's theorem. -/
private lemma wilfConjectureFor_of_conductor_le_two_mul_multiplicity
    (hS : S.IsNumericalSemigroup) (hmc : S.numericalMultiplicity < S.numericalConductor)
    (hc : S.numericalConductor ≤ 2 * S.numericalMultiplicity) :
    S.WilfConjectureFor := by
  let m := S.numericalMultiplicity
  let c := S.numericalConductor
  have hm_pos : 0 < m := numericalMultiplicity_pos hS
  let A₁ : Set ℕ := S.aperySet m ∩ Set.Ico m (2 * m)
  let A₂ : Set ℕ := S.aperySet m ∩ Set.Ico (2 * m) (3 * m)
  let B₁ : Set ℕ := A₁ ∩ Set.Iio c
  let E₂ : Set ℕ := A₂ ∩ S.minimalGenerators
  let U₂ : Set ℕ := A₂ \ S.minimalGenerators
  have hfin_ap : (S.aperySet m).Finite := hS.finite_aperySet (n := m)
  have hfin_A₁ : A₁.Finite := hfin_ap.subset Set.inter_subset_left
  have hfin_A₂ : A₂.Finite := hfin_ap.subset Set.inter_subset_left
  have hfin_B₁ : B₁.Finite := hfin_A₁.subset Set.inter_subset_left
  have hfin_E₂ : E₂.Finite := hfin_A₂.subset Set.inter_subset_left
  have hfin_U₂ : U₂.Finite := hfin_A₂.subset Set.sdiff_subset
  -- 1. Apéry partition: Ap(S, m) = {0} ⊔ A₁ ⊔ A₂
  have hap_part : S.aperySet m = {0} ∪ (A₁ ∪ A₂) := by
    ext w
    simp only [Set.mem_union, Set.mem_singleton_iff, A₁, A₂, Set.mem_inter_iff, Set.mem_Ico]
    refine ⟨fun hw ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_ne w 0 with rfl | hw0
      · exact Or.inl rfl
      · have hge : m ≤ w := numericalMultiplicity_le (aperySet_subset hw) (Nat.pos_of_ne_zero hw0)
        have hlt3 : w < 3 * m := by
          have := aperySet_lt_conductor_add_multiplicity hS hw hw0
          omega
        rcases lt_or_ge w (2 * m) with hlt2 | hge2
        · exact Or.inr (Or.inl ⟨hw, hge, hlt2⟩)
        · exact Or.inr (Or.inr ⟨hw, hge2, hlt3⟩)
    · rcases h with rfl | ⟨hw, _⟩ | ⟨hw, _⟩
      · exact zero_mem_aperySet hm_pos.ne'
      · exact hw
      · exact hw
  have hdisj_A₁_A₂ : Disjoint A₁ A₂ :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      simp only [A₁, A₂, Set.mem_inter_iff, Set.mem_Ico] at h₁ h₂; omega
  have h0_not : 0 ∉ A₁ ∪ A₂ := by
    rintro (⟨_, hm0, _⟩ | ⟨_, hm0, _⟩) <;> omega
  have hm_eq : m = 1 + A₁.ncard + A₂.ncard := by
    have hcard : (S.aperySet m).ncard = m := by
      rw [← Nat.card_coe_set_eq, hS.natCard_aperySet (numericalMultiplicity_mem hS)]
    rw [hap_part, Set.singleton_union, Set.ncard_insert_of_notMem h0_not (hfin_A₁.union hfin_A₂),
      Set.ncard_union_eq hdisj_A₁_A₂ hfin_A₁ hfin_A₂] at hcard
    omega
  have hA₂_split : A₂.ncard = E₂.ncard + U₂.ncard := by
    have hun : E₂ ∪ U₂ = A₂ := by
      ext w; simp only [E₂, U₂, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hdj : Disjoint E₂ U₂ := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2
    have hc_un := Set.ncard_union_eq hdj hfin_E₂ hfin_U₂
    rw [hun] at hc_un
    exact hc_un
  -- 2. Lower bound on embedding dimension: {m} ⊔ A₁ ⊔ E₂ ⊆ minimalGenerators
  have he_ge : 1 + A₁.ncard + E₂.ncard ≤ S.numericalEmbeddingDim := by
    have hsub_gen : {m} ∪ (A₁ ∪ E₂) ⊆ S.minimalGenerators := by
      rintro w (rfl | hwA₁ | hwE₂)
      · exact hS.multiplicity_mem_minimalGenerators
      · exact subset_minimalGenerators_aperySet_Ico_one_two hS hwA₁
      · exact hwE₂.2
    have hm_not_AE : m ∉ A₁ ∪ E₂ := by
      rintro (h₁ | h₂)
      · exact lt_irrefl m (gt_multiplicity_of_mem_aperySet_Ico h₁)
      · have := h₂.1.2.1; omega
    have hdj_AE : Disjoint A₁ E₂ := hdisj_A₁_A₂.mono_right Set.inter_subset_left
    have hcard_gen := Set.ncard_le_ncard hsub_gen S.finite_minimalGenerators
    rw [Set.singleton_union, Set.ncard_insert_of_notMem hm_not_AE (hfin_A₁.union hfin_E₂),
      Set.ncard_union_eq hdj_AE hfin_A₁ hfin_E₂, ← numericalEmbeddingDim_def] at hcard_gen
    omega
  -- 3. Lower bound on sporadic elements: {0, m} ⊔ B₁ ⊆ N(S)
  have hn_ge : 2 + B₁.ncard ≤ S.numericalLeftCard := by
    have hsub_left : ({0, m} : Set ℕ) ∪ B₁ ⊆ S.numericalLeftElements := by
      rw [numericalLeftElements_eq_inter_Iio]
      rintro w ((rfl | rfl) | ⟨hwA₁, hwc⟩)
      · exact ⟨S.zero_mem, lt_trans hm_pos hmc⟩
      · exact ⟨numericalMultiplicity_mem hS, hmc⟩
      · exact ⟨aperySet_subset hwA₁.1, hwc⟩
    have hdj_0m_B₁ : Disjoint ({0, m} : Set ℕ) B₁ := by
      rw [Set.disjoint_left]
      rintro w (rfl | rfl) ⟨hwA₁, _⟩
      · have := hwA₁.2.1; omega
      · exact lt_irrefl m (gt_multiplicity_of_mem_aperySet_Ico hwA₁)
    have hcard_left := Set.ncard_le_ncard hsub_left hS.finite_numericalLeftElements
    rw [Set.ncard_union_eq hdj_0m_B₁ (Set.toFinite _) hfin_B₁,
      Set.ncard_pair hm_pos.ne, ← numericalLeftCard_def] at hcard_left
    exact hcard_left
  -- 4. Conductor identity: A₁ \ B₁ = [c, 2m)
  have hc_add_le : c + A₁.ncard ≤ 2 * m + B₁.ncard := by
    have hIco_eq : A₁ \ B₁ = Set.Ico c (2 * m) := by
      ext x
      simp only [Set.mem_sdiff, A₁, B₁, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Iio, not_and,
        not_lt]
      refine ⟨fun ⟨hxA₁, hnot⟩ ↦ ⟨hnot hxA₁, hxA₁.2.2⟩, fun ⟨hcx, hx2m⟩ ↦ ⟨?_, fun _ ↦ hcx⟩⟩
      change x ∈ S.aperySet m ∩ Set.Ico m (2 * m)
      rw [aperySet_Ico_one_two_eq_inter_S]
      exact ⟨mem_of_numericalConductor_le hS hcx, lt_of_lt_of_le hmc hcx, hx2m⟩
    have hdiff_card : (A₁ \ B₁).ncard + B₁.ncard = A₁.ncard :=
      ncard_sdiff_add_ncard_eq (B := B₁) Set.inter_subset_left hfin_A₁
    have hIco_card : (Set.Ico c (2 * m)).ncard = 2 * m - c := by
      rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]
    rw [hIco_eq, hIco_card] at hdiff_card
    have hc_le_2m : c ≤ 2 * m := hc
    omega
  -- 5. Pair-sum bound: every w ∈ U₂ is x + y with x, y ∈ B₁
  have h2U₂ : 2 * U₂.ncard ≤ B₁.ncard * (B₁.ncard + 1) := by
    refine ncard_pair_sums_le hfin_B₁ fun w ⟨⟨hw_ap, hw2, hw3⟩, hw_not⟩ ↦ ?_
    obtain ⟨x, hxA₁, y, hyA₁, rfl, hxy_lt⟩ :=
      decomp_apery_Ico_two_three hS hw_ap hw2 hw3 hw_not
    have hx_gt : m < x := gt_multiplicity_of_mem_aperySet_Ico hxA₁
    have hy_gt : m < y := gt_multiplicity_of_mem_aperySet_Ico hyA₁
    exact ⟨x, ⟨hxA₁, Set.mem_Iio.mpr (by omega)⟩, y, ⟨hyA₁, Set.mem_Iio.mpr (by omega)⟩, rfl⟩
  -- 6. Close c ≤ e * n
  rw [hS.wilfConjectureFor_iff_numericalConductor_le]
  have hB₁_le_A₁ : B₁.ncard ≤ A₁.ncard := Set.ncard_le_ncard Set.inter_subset_left hfin_A₁
  have hprod : (1 + A₁.ncard + E₂.ncard) * (2 + B₁.ncard) ≤
      S.numericalEmbeddingDim * S.numericalLeftCard := Nat.mul_le_mul he_ge hn_ge
  change c ≤ S.numericalEmbeddingDim * S.numericalLeftCard
  nlinarith

/-- Case `2 * m(S) < c(S) ≤ 3 * m(S)` of Eliahou's theorem. -/
private lemma wilfConjectureFor_of_two_mul_lt_conductor_le_three_mul
    (hS : S.IsNumericalSemigroup) (hmc : 2 * S.numericalMultiplicity < S.numericalConductor)
    (hc : S.numericalConductor ≤ 3 * S.numericalMultiplicity) :
    S.WilfConjectureFor := by
  classical
  let m := S.numericalMultiplicity
  let c := S.numericalConductor
  have hm_pos : 0 < m := numericalMultiplicity_pos hS
  have hm_mem : m ∈ S := numericalMultiplicity_mem hS
  let A₁ : Set ℕ := S.aperySet m ∩ Set.Ico m (2 * m)
  let A₂p : Set ℕ := S.aperySet m ∩ Set.Ico (2 * m) c
  let A₂pp : Set ℕ := S.aperySet m ∩ Set.Ico c (3 * m)
  let A₃ : Set ℕ := S.aperySet m ∩ Set.Ico (3 * m) (4 * m)
  let B₁ : Set ℕ := {x ∈ A₁ | x + m < c}
  let D₁ : Set ℕ := A₁ \ B₁
  let E₂p : Set ℕ := A₂p ∩ S.minimalGenerators
  let U₂p : Set ℕ := A₂p \ S.minimalGenerators
  let E₂pp : Set ℕ := A₂pp ∩ S.minimalGenerators
  let U₂pp : Set ℕ := A₂pp \ S.minimalGenerators
  let U₂ppB : Set ℕ := {w ∈ U₂pp | ∃ x ∈ B₁, ∃ y ∈ A₁, w = x + y}
  let U₂ppD : Set ℕ := U₂pp \ U₂ppB
  let E₃ : Set ℕ := A₃ ∩ S.minimalGenerators
  let U₃ : Set ℕ := A₃ \ S.minimalGenerators
  let U₃pB : Set ℕ := {w ∈ U₃ | ∃ x ∈ B₁, ∃ y ∈ A₁, w = x + y}
  let U₃pD : Set ℕ := {w ∈ U₃ \ U₃pB | ∃ x ∈ D₁, ∃ y ∈ D₁, w = x + y}
  let U₃r : Set ℕ := (U₃ \ U₃pB) \ U₃pD
  have hfin_ap : (S.aperySet m).Finite := hS.finite_aperySet (n := m)
  have hfin_A₁ : A₁.Finite := hfin_ap.subset Set.inter_subset_left
  have hfin_A₂p : A₂p.Finite := hfin_ap.subset Set.inter_subset_left
  have hfin_A₂pp : A₂pp.Finite := hfin_ap.subset Set.inter_subset_left
  have hfin_A₃ : A₃.Finite := hfin_ap.subset Set.inter_subset_left
  have hfin_B₁ : B₁.Finite := hfin_A₁.subset fun _ h ↦ h.1
  have hfin_D₁ : D₁.Finite := hfin_A₁.sdiff
  have hfin_E₂p : E₂p.Finite := hfin_A₂p.subset Set.inter_subset_left
  have hfin_U₂p : U₂p.Finite := hfin_A₂p.subset Set.sdiff_subset
  have hfin_E₂pp : E₂pp.Finite := hfin_A₂pp.subset Set.inter_subset_left
  have hfin_U₂pp : U₂pp.Finite := hfin_A₂pp.subset Set.sdiff_subset
  have hfin_U₂ppB : U₂ppB.Finite := hfin_U₂pp.subset fun _ h ↦ h.1
  have hfin_U₂ppD : U₂ppD.Finite := hfin_U₂pp.sdiff
  have hfin_E₃ : E₃.Finite := hfin_A₃.subset Set.inter_subset_left
  have hfin_U₃ : U₃.Finite := hfin_A₃.subset Set.sdiff_subset
  have hfin_U₃pB : U₃pB.Finite := hfin_U₃.subset fun _ h ↦ h.1
  have hfin_U₃pD : U₃pD.Finite := hfin_U₃.sdiff.subset fun _ h ↦ h.1
  have hfin_U₃r : U₃r.Finite := hfin_U₃.sdiff.sdiff
  -- 1. Apéry partition: m = 1 + (b₁ + d₁) + (e₂' + u₂') + (e₂'' + u₂''_B + u₂''_D) + ...
  have hap_part : S.aperySet m = {0} ∪ (A₁ ∪ (A₂p ∪ (A₂pp ∪ A₃))) := by
    ext w
    simp only [Set.mem_union, Set.mem_singleton_iff, A₁, A₂p, A₂pp, A₃, Set.mem_inter_iff,
      Set.mem_Ico]
    refine ⟨fun hw ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_ne w 0 with rfl | hw0
      · exact Or.inl rfl
      · have hge : m ≤ w := numericalMultiplicity_le (aperySet_subset hw) (Nat.pos_of_ne_zero hw0)
        have hlt4 : w < 4 * m := by
          have := aperySet_lt_conductor_add_multiplicity hS hw hw0
          omega
        rcases lt_or_ge w (2 * m) with hlt2 | hge2
        · exact Or.inr (Or.inl ⟨hw, hge, hlt2⟩)
        · rcases lt_or_ge w c with hltc | hgec
          · exact Or.inr (Or.inr (Or.inl ⟨hw, hge2, hltc⟩))
          · rcases lt_or_ge w (3 * m) with hlt3 | hge3
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hw, hgec, hlt3⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hw, hge3, hlt4⟩)))
    · rcases h with rfl | ⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩
      · exact zero_mem_aperySet hm_pos.ne'
      all_goals exact hw
  have hdj_2pp_3 : Disjoint A₂pp A₃ :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      simp only [A₂pp, A₃, Set.mem_inter_iff, Set.mem_Ico] at h₁ h₂; omega
  have hdj_2p_rest : Disjoint A₂p (A₂pp ∪ A₃) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      simp only [A₂p, A₂pp, A₃, Set.mem_union, Set.mem_inter_iff, Set.mem_Ico] at h₁ h₂
      rcases h₂ with h₂ | h₂ <;> omega
  have hdj_1_rest : Disjoint A₁ (A₂p ∪ (A₂pp ∪ A₃)) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      simp only [A₁, A₂p, A₂pp, A₃, Set.mem_union, Set.mem_inter_iff, Set.mem_Ico] at h₁ h₂
      rcases h₂ with h₂ | h₂ | h₂ <;> omega
  have h0_not_all : 0 ∉ A₁ ∪ (A₂p ∪ (A₂pp ∪ A₃)) := by
    rintro (⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩) <;> omega
  have hm_eq : m = 1 + A₁.ncard + A₂p.ncard + A₂pp.ncard + A₃.ncard := by
    have hcard : (S.aperySet m).ncard = m := by
      rw [← Nat.card_coe_set_eq, hS.natCard_aperySet hm_mem]
    rw [hap_part, Set.singleton_union,
      Set.ncard_insert_of_notMem h0_not_all
        (hfin_A₁.union (hfin_A₂p.union (hfin_A₂pp.union hfin_A₃))),
      Set.ncard_union_eq hdj_1_rest hfin_A₁ (hfin_A₂p.union (hfin_A₂pp.union hfin_A₃)),
      Set.ncard_union_eq hdj_2p_rest hfin_A₂p (hfin_A₂pp.union hfin_A₃),
      Set.ncard_union_eq hdj_2pp_3 hfin_A₂pp hfin_A₃] at hcard
    omega
  have hsplit_card : ∀ (A : Set ℕ), A.Finite →
      A.ncard = (A ∩ S.minimalGenerators).ncard + (A \ S.minimalGenerators).ncard := by
    intro A hfin
    have hun : (A ∩ S.minimalGenerators) ∪ (A \ S.minimalGenerators) = A := by
      ext w; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hdj : Disjoint (A ∩ S.minimalGenerators) (A \ S.minimalGenerators) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2 h₁.2
    have hc_un := Set.ncard_union_eq hdj (hfin.subset Set.inter_subset_left) hfin.sdiff
    rw [hun] at hc_un
    exact hc_un
  have hA₁_eq : D₁.ncard + B₁.ncard = A₁.ncard :=
    ncard_sdiff_add_ncard_eq (B := B₁) (fun _ h ↦ h.1) hfin_A₁
  have hA₂p_eq : A₂p.ncard = E₂p.ncard + U₂p.ncard := hsplit_card A₂p hfin_A₂p
  have hA₂pp_eq : A₂pp.ncard = E₂pp.ncard + U₂ppB.ncard + U₂ppD.ncard := by
    have h1 := hsplit_card A₂pp hfin_A₂pp
    have h2 : U₂ppD.ncard + U₂ppB.ncard = U₂pp.ncard :=
      ncard_sdiff_add_ncard_eq (B := U₂ppB) (fun _ h ↦ h.1) hfin_U₂pp
    change A₂pp.ncard = E₂pp.ncard + U₂pp.ncard at h1
    omega
  have hA₃_eq : A₃.ncard = E₃.ncard + U₃pB.ncard + U₃pD.ncard + U₃r.ncard := by
    have h1 := hsplit_card A₃ hfin_A₃
    have h2 : (U₃ \ U₃pB).ncard + U₃pB.ncard = U₃.ncard :=
      ncard_sdiff_add_ncard_eq (B := U₃pB) (fun _ h ↦ h.1) hfin_U₃
    have h3 : U₃r.ncard + U₃pD.ncard = (U₃ \ U₃pB).ncard :=
      ncard_sdiff_add_ncard_eq (B := U₃pD) (fun _ h ↦ h.1) hfin_U₃.sdiff
    change A₃.ncard = E₃.ncard + U₃.ncard at h1
    omega
  -- 2. Embedding dimension lower bound: e ≥ 1 + a₁ + e₂' + e₂'' + e₃
  have he_ge : 1 + A₁.ncard + E₂p.ncard + E₂pp.ncard + E₃.ncard ≤ S.numericalEmbeddingDim := by
    have hsub_gen : {m} ∪ (A₁ ∪ (E₂p ∪ (E₂pp ∪ E₃))) ⊆ S.minimalGenerators := by
      rintro w (rfl | hw₁ | hw₂p | hw₂pp | hw₃)
      · exact hS.multiplicity_mem_minimalGenerators
      · exact subset_minimalGenerators_aperySet_Ico_one_two hS hw₁
      · exact hw₂p.2
      · exact hw₂pp.2
      · exact hw₃.2
    have hdj_E2pp_3 : Disjoint E₂pp E₃ :=
      hdj_2pp_3.mono Set.inter_subset_left Set.inter_subset_left
    have hdj_E2p : Disjoint E₂p (E₂pp ∪ E₃) :=
      hdj_2p_rest.mono Set.inter_subset_left
        (Set.union_subset_union Set.inter_subset_left Set.inter_subset_left)
    have hdj_A1_E : Disjoint A₁ (E₂p ∪ (E₂pp ∪ E₃)) :=
      hdj_1_rest.mono_right (Set.union_subset_union Set.inter_subset_left
        (Set.union_subset_union Set.inter_subset_left Set.inter_subset_left))
    have hm_not_E : m ∉ A₁ ∪ (E₂p ∪ (E₂pp ∪ E₃)) := by
      rintro (h₁ | ⟨⟨_, h, _⟩, _⟩ | ⟨⟨_, h, _⟩, _⟩ | ⟨⟨_, h, _⟩, _⟩)
      · exact lt_irrefl m (gt_multiplicity_of_mem_aperySet_Ico h₁)
      all_goals omega
    have hcard_gen := Set.ncard_le_ncard hsub_gen S.finite_minimalGenerators
    rw [Set.singleton_union,
      Set.ncard_insert_of_notMem hm_not_E
        (hfin_A₁.union (hfin_E₂p.union (hfin_E₂pp.union hfin_E₃))),
      Set.ncard_union_eq hdj_A1_E hfin_A₁ (hfin_E₂p.union (hfin_E₂pp.union hfin_E₃)),
      Set.ncard_union_eq hdj_E2p hfin_E₂p (hfin_E₂pp.union hfin_E₃),
      Set.ncard_union_eq hdj_E2pp_3 hfin_E₂pp hfin_E₃,
      ← numericalEmbeddingDim_def] at hcard_gen
    omega
  -- 3. Left-element lower bound: {0, m, 2m} ⊔ A₁ ⊔ ((· + m) '' B₁) ⊔ A₂p ⊆ N(S)
  have hn_ge : 3 + A₁.ncard + B₁.ncard + A₂p.ncard ≤ S.numericalLeftCard := by
    let B₁_shift : Set ℕ := (· + m) '' B₁
    have hfin_B₁s : B₁_shift.Finite := hfin_B₁.image _
    have hcard_B₁s : B₁_shift.ncard = B₁.ncard :=
      Set.ncard_image_of_injective B₁ fun _ _ h ↦ Nat.add_right_cancel h
    have hsub_left : ({0, m, 2 * m} : Set ℕ) ∪ (A₁ ∪ (B₁_shift ∪ A₂p)) ⊆
        S.numericalLeftElements := by
      rw [numericalLeftElements_eq_inter_Iio]
      rintro w ((rfl | rfl | rfl) | hw₁ | ⟨x, ⟨hx₁, hxc⟩, rfl⟩ | hw₂p)
      · exact ⟨S.zero_mem, lt_of_le_of_lt (Nat.zero_le _) hmc⟩
      · exact ⟨hm_mem, lt_of_le_of_lt (by omega : m ≤ 2 * m) hmc⟩
      · exact ⟨by rw [two_mul]; exact S.add_mem hm_mem hm_mem, hmc⟩
      · exact ⟨aperySet_subset hw₁.1, lt_trans hw₁.2.2 hmc⟩
      · exact ⟨S.add_mem (aperySet_subset hx₁.1) hm_mem, hxc⟩
      · exact ⟨aperySet_subset hw₂p.1, hw₂p.2.2⟩
    have hdj_Bs_A2p : Disjoint B₁_shift A₂p := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, ⟨hxA₁, _⟩, rfl⟩ ⟨hw_ap, _⟩
      exact (mem_aperySet_iff.mp hw_ap).2 x (aperySet_subset hxA₁.1) rfl
    have hdj_A1_Bs : Disjoint A₁ (B₁_shift ∪ A₂p) := by
      rw [Set.disjoint_left]
      rintro w hw₁ (⟨x, ⟨hxA₁, _⟩, hxm⟩ | hw₂p)
      · have hx_gt := gt_multiplicity_of_mem_aperySet_Ico hxA₁
        have hw_lt : w < 2 * m := hw₁.2.2
        change x + m = w at hxm
        omega
      · have := hw₁.2.2; have := hw₂p.2.1; omega
    have hdj_0m2_rest : Disjoint ({0, m, 2 * m} : Set ℕ) (A₁ ∪ (B₁_shift ∪ A₂p)) := by
      rw [Set.disjoint_left]
      rintro w hw_left hw_right
      rcases hw_left with rfl | rfl | rfl
      · rcases hw_right with hw₁ | ⟨x, _, hxm⟩ | hw₂p
        · have := hw₁.2.1; omega
        · change x + m = 0 at hxm; omega
        · have := hw₂p.2.1; omega
      · rcases hw_right with hw₁ | ⟨x, ⟨hxA₁, _⟩, hxm⟩ | hw₂p
        · exact lt_irrefl m (gt_multiplicity_of_mem_aperySet_Ico hw₁)
        · have hx_gt := gt_multiplicity_of_mem_aperySet_Ico hxA₁
          change x + m = m at hxm; omega
        · have := hw₂p.2.1; omega
      · rcases hw_right with hw₁ | ⟨x, ⟨hxA₁, _⟩, hxm⟩ | hw₂p
        · have := hw₁.2.2; omega
        · have hx_gt := gt_multiplicity_of_mem_aperySet_Ico hxA₁
          change x + m = 2 * m at hxm; omega
        · exact (mem_aperySet_iff.mp hw₂p.1).2 m hm_mem (two_mul m).symm
    have hcard_3 : ({0, m, 2 * m} : Set ℕ).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨0, m, 2 * m, by omega, by omega, by omega, rfl⟩
    have hcard_left := Set.ncard_le_ncard hsub_left hS.finite_numericalLeftElements
    rw [Set.ncard_union_eq hdj_0m2_rest (Set.toFinite _)
        (hfin_A₁.union (hfin_B₁s.union hfin_A₂p)),
      Set.ncard_union_eq hdj_A1_Bs hfin_A₁ (hfin_B₁s.union hfin_A₂p),
      Set.ncard_union_eq hdj_Bs_A2p hfin_B₁s hfin_A₂p,
      hcard_3, hcard_B₁s, ← numericalLeftCard_def] at hcard_left
    omega
  -- 4. Conductor identity: ((· + m) '' D₁) ⊔ A₂pp = [c, 3m)
  have hc_eq : c + D₁.ncard + A₂pp.ncard = 3 * m := by
    let R₁ : Set ℕ := (· + m) '' D₁
    have hfin_R₁ : R₁.Finite := hfin_D₁.image _
    have hmc_2m : 2 * m < c := hmc
    have hc_3m : c ≤ 3 * m := hc
    have hIco_eq : R₁ ∪ A₂pp = Set.Ico c (3 * m) := by
      ext z
      simp only [Set.mem_union, R₁, Set.mem_image, D₁, Set.mem_sdiff, B₁, Set.mem_ofPred_eq,
        A₂pp, Set.mem_inter_iff, Set.mem_Ico]
      constructor
      · rintro (⟨x, ⟨hxA₁, hnotB⟩, rfl⟩ | ⟨_, hcz, hz3m⟩)
        · have hxc : c ≤ x + m := by
            by_contra! hlt
            exact hnotB ⟨hxA₁, hlt⟩
          have hx_lt2 : x < 2 * m := hxA₁.2.2
          exact ⟨hxc, by omega⟩
        · exact ⟨hcz, hz3m⟩
      · rintro ⟨hcz, hz3m⟩
        have hzS : z ∈ S := mem_of_numericalConductor_le hS hcz
        by_cases hzm : z - m ∈ S
        · refine Or.inl ⟨z - m, ⟨?_, fun hB ↦ ?_⟩, Nat.sub_add_cancel (by omega)⟩
          · change z - m ∈ S.aperySet m ∩ Set.Ico m (2 * m)
            rw [aperySet_Ico_one_two_eq_inter_S]
            exact ⟨hzm, by omega, by omega⟩
          · have := hB.2; omega
        · exact Or.inr ⟨mem_aperySet_iff_sub.mpr ⟨hzS, fun _ ↦ hzm⟩, hcz, hz3m⟩
    have hdj_R₁_A2pp : Disjoint R₁ A₂pp := by
      rw [Set.disjoint_left]
      rintro z ⟨x, ⟨hxA₁, _⟩, rfl⟩ ⟨hz_ap, _⟩
      exact (mem_aperySet_iff.mp hz_ap).2 x (aperySet_subset hxA₁.1) rfl
    have hR₁_card : R₁.ncard = D₁.ncard :=
      Set.ncard_image_of_injective _ fun _ _ h ↦ Nat.add_right_cancel h
    have hIco_card : (Set.Ico c (3 * m)).ncard = 3 * m - c := by
      rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]
    have h_un_card : D₁.ncard + A₂pp.ncard = 3 * m - c := by
      rw [← hR₁_card, ← Set.ncard_union_eq hdj_R₁_A2pp hfin_R₁ hfin_A₂pp, hIco_eq, hIco_card]
    omega
  -- 5. Pair-sum bounds on U₂p, (U₂p ∪ U₂ppB ∪ U₃pB), and (U₂ppD ∪ U₃pD)
  have h2U₂p : 2 * U₂p.ncard ≤ B₁.ncard * (B₁.ncard + 1) := by
    refine ncard_pair_sums_le hfin_B₁ fun w ⟨⟨hw_ap, hw2, hwc⟩, hw_not⟩ ↦ ?_
    have hc_3m : c ≤ 3 * m := hc
    obtain ⟨x, hxA₁, y, hyA₁, rfl, _⟩ :=
      decomp_apery_Ico_two_three hS hw_ap hw2 (by omega) hw_not
    have hx_gt : m < x := gt_multiplicity_of_mem_aperySet_Ico hxA₁
    have hy_gt : m < y := gt_multiplicity_of_mem_aperySet_Ico hyA₁
    exact ⟨x, ⟨hxA₁, by omega⟩, y, ⟨hyA₁, by omega⟩, rfl⟩
  have h2U_B : 2 * (U₂p.ncard + U₂ppB.ncard + U₃pB.ncard) ≤
      B₁.ncard * (B₁.ncard + 1) + 2 * B₁.ncard * D₁.ncard := by
    have hdj_2pp_3p : Disjoint U₂ppB U₃pB :=
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        have := h₁.1.1.2.2; have := h₂.1.1.2.1; omega
    have hdj_2p_rest' : Disjoint U₂p (U₂ppB ∪ U₃pB) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        rcases h₂ with h₂ | h₂
        · have := h₁.1.2.2; have := h₂.1.1.2.1; omega
        · have hc_3m : c ≤ 3 * m := hc
          have := h₁.1.2.2; have := h₂.1.1.2.1; omega
    have hun_card : (U₂p ∪ (U₂ppB ∪ U₃pB)).ncard = U₂p.ncard + U₂ppB.ncard + U₃pB.ncard := by
      rw [Set.ncard_union_eq hdj_2p_rest' hfin_U₂p (hfin_U₂ppB.union hfin_U₃pB),
        Set.ncard_union_eq hdj_2pp_3p hfin_U₂ppB hfin_U₃pB]
      omega
    have hsub_D₁ : D₁.ncard = A₁.ncard - B₁.ncard := by omega
    rw [← hun_card, hsub_D₁]
    refine ncard_bipartite_pair_sums_le hfin_A₁ (fun _ h ↦ h.1) fun w hw ↦ ?_
    rcases hw with ⟨⟨hw_ap, hw2, hwc⟩, hw_not⟩ | ⟨_, x, hxB, y, hyA₁, rfl⟩ |
        ⟨_, x, hxB, y, hyA₁, rfl⟩
    · have hc_3m : c ≤ 3 * m := hc
      obtain ⟨x, hxA₁, y, hyA₁, rfl, _⟩ :=
        decomp_apery_Ico_two_three hS hw_ap hw2 (by omega) hw_not
      have hy_gt : m < y := gt_multiplicity_of_mem_aperySet_Ico hyA₁
      exact ⟨x, ⟨hxA₁, by omega⟩, y, hyA₁, rfl⟩
    · exact ⟨x, hxB, y, hyA₁, rfl⟩
    · exact ⟨x, hxB, y, hyA₁, rfl⟩
  have h2U_DD : 2 * (U₂ppD.ncard + U₃pD.ncard) ≤ D₁.ncard * (D₁.ncard + 1) := by
    have hdj_DD : Disjoint U₂ppD U₃pD :=
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        have := h₁.1.1.2.2; have := h₂.1.1.1.2.1; omega
    rw [← Set.ncard_union_eq hdj_DD hfin_U₂ppD hfin_U₃pD]
    refine ncard_pair_sums_le hfin_D₁ fun w hw ↦ ?_
    rcases hw with ⟨⟨⟨hw_ap, hcw, hw3⟩, hw_not⟩, hw_notB⟩ | ⟨_, x, hxD, y, hyD, rfl⟩
    · have hmc_2m : 2 * m < c := hmc
      obtain ⟨x, hxA₁, y, hyA₁, rfl, _⟩ :=
        decomp_apery_Ico_two_three hS hw_ap (by omega) hw3 hw_not
      have hxD : x ∈ D₁ := ⟨hxA₁, fun hxB ↦
        hw_notB ⟨⟨⟨hw_ap, hcw, hw3⟩, hw_not⟩, x, hxB, y, hyA₁, rfl⟩⟩
      have hyD : y ∈ D₁ := ⟨hyA₁, fun hyB ↦
        hw_notB ⟨⟨⟨hw_ap, hcw, hw3⟩, hw_not⟩, y, hyB, x, hxA₁, add_comm x y⟩⟩
      exact ⟨x, hxD, y, hyD, rfl⟩
    · exact ⟨x, hxD, y, hyD, rfl⟩
  have hU₃pD_le : U₃pD.ncard ≤ D₁.ncard + E₂pp.ncard + U₂ppB.ncard := by
    have hsub_ico : U₂ppD ∪ U₃pD ⊆ Set.Ico (2 * c - 2 * m) (c + m) := by
      rintro w (hw2 | ⟨⟨⟨⟨hw_ap, hw3, _⟩, _⟩, _⟩, x, hxD, y, hyD, rfl⟩)
      · obtain ⟨⟨⟨hw_ap, hcw, hw3⟩, hw_not⟩, hw_notB⟩ := hw2
        have hmc_2m : 2 * m < c := hmc
        obtain ⟨x, hxA₁, y, hyA₁, hxy, _⟩ :=
          decomp_apery_Ico_two_three hS hw_ap (by omega) hw3 hw_not
        have hxc : c ≤ x + m := by
          by_contra! hlt
          exact hw_notB ⟨⟨⟨hw_ap, hcw, hw3⟩, hw_not⟩, x, ⟨hxA₁, hlt⟩, y, hyA₁, hxy⟩
        have hyc : c ≤ y + m := by
          by_contra! hlt
          exact hw_notB ⟨⟨⟨hw_ap, hcw, hw3⟩, hw_not⟩, y, ⟨hyA₁, hlt⟩, x, hxA₁, by omega⟩
        have hc_3m : c ≤ 3 * m := hc
        exact Set.mem_Ico.mpr ⟨by omega, by omega⟩
      · have hxc : c ≤ x + m := by
          by_contra! hlt
          exact hxD.2 ⟨hxD.1, hlt⟩
        have hyc : c ≤ y + m := by
          by_contra! hlt
          exact hyD.2 ⟨hyD.1, hlt⟩
        have hlt_cm := aperySet_lt_conductor_add_multiplicity hS hw_ap (by omega)
        exact Set.mem_Ico.mpr ⟨by omega, hlt_cm⟩
    have hdj_DD : Disjoint U₂ppD U₃pD :=
      Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
        have := h₁.1.1.2.2; have := h₂.1.1.1.2.1; omega
    have hle := Set.ncard_le_ncard hsub_ico (Set.finite_Ico (2 * c - 2 * m) (c + m))
    rw [Set.ncard_union_eq hdj_DD hfin_U₂ppD hfin_U₃pD, ← Finset.coe_Ico,
      Set.ncard_coe_finset, Nat.card_Ico] at hle
    have hmc_2m : 2 * m < c := hmc
    have hc_3m : c ≤ 3 * m := hc
    have hico_le : c + m - (2 * c - 2 * m) = 3 * m - c := by omega
    rw [hico_le] at hle
    omega
  -- 6. Decomposition and Macaulay shadow bound on U₃r
  have hU₃r_le : U₃r.ncard ≤ B₁.ncard * E₂p.ncard + Nat.macaulayUpper 2 U₂p.ncard := by
    let P_atom : Set ℕ := (fun p : ℕ × ℕ ↦ p.1 + p.2) '' (B₁ ×ˢ E₂p)
    let W₃ : Set ℕ := U₃r \ P_atom
    have hfin_Patom : P_atom.Finite := (hfin_B₁.prod hfin_E₂p).image _
    have hPatom_card : P_atom.ncard ≤ B₁.ncard * E₂p.ncard :=
      (Set.ncard_image_le (hfin_B₁.prod hfin_E₂p)).trans (by rw [Set.ncard_prod])
    have hU₃r_sub : U₃r ⊆ P_atom ∪ W₃ := fun w hw ↦
      if hp : w ∈ P_atom then Or.inl hp else Or.inr ⟨hw, hp⟩
    have hU₃r_split : U₃r.ncard ≤ B₁.ncard * E₂p.ncard + W₃.ncard := by
      have h1 := (Set.ncard_le_ncard hU₃r_sub (hfin_Patom.union hfin_U₃r.sdiff))
        |>.trans (Set.ncard_union_le P_atom W₃)
      omega
    have hW₃_le : W₃.ncard ≤ Nat.macaulayUpper 2 U₂p.ncard := by
      refine ncard_triple_sums_le_macaulayUpper hfin_B₁ hfin_U₂p
        (fun w ⟨⟨⟨⟨⟨hw_ap, hw3, hw4⟩, hw_not⟩, hw_not_BA⟩, hw_not_DD⟩, hw_notP⟩ ↦ ?_)
        (fun w ⟨⟨⟨⟨⟨hw_ap, _, _⟩, _⟩, _⟩, _⟩, _⟩ x hxB y hyB z hzB hw_xyz ↦ ?_)
      · rcases decomp_apery_Ico_three_four hS hw_ap hw3 hw4 hw_not with
          ⟨x, hxA₁, y, hyA₁, hxy⟩ | ⟨x, hxA₁, hxm_c, y, ⟨hy_ap, hy2, hy_c⟩, rfl⟩
        · by_cases hxB : x ∈ B₁
          · exact False.elim
              (hw_not_BA ⟨⟨⟨hw_ap, hw3, hw4⟩, hw_not⟩, x, hxB, y, hyA₁, hxy⟩)
          · by_cases hyB : y ∈ B₁
            · exact False.elim
                (hw_not_BA ⟨⟨⟨hw_ap, hw3, hw4⟩, hw_not⟩, y, hyB, x, hxA₁, by omega⟩)
            · exact False.elim
                (hw_not_DD ⟨⟨⟨⟨hw_ap, hw3, hw4⟩, hw_not⟩, hw_not_BA⟩,
                  x, ⟨hxA₁, hxB⟩, y, ⟨hyA₁, hyB⟩, hxy⟩)
        · have hxB : x ∈ B₁ := ⟨hxA₁, hxm_c⟩
          have hy_not_atom : y ∉ S.minimalGenerators := fun hy_atom ↦
            hw_notP ⟨(x, y), ⟨hxB, ⟨hy_ap, hy2, hy_c⟩, hy_atom⟩, rfl⟩
          have hc_3m : c ≤ 3 * m := hc
          obtain ⟨u, huA₁, v, hvA₁, rfl, _⟩ :=
            decomp_apery_Ico_two_three hS hy_ap hy2 (by omega) hy_not_atom
          have hu_gt : m < u := gt_multiplicity_of_mem_aperySet_Ico huA₁
          have hv_gt : m < v := gt_multiplicity_of_mem_aperySet_Ico hvA₁
          exact ⟨x, hxB, u, ⟨huA₁, by omega⟩, v, ⟨hvA₁, by omega⟩, by omega⟩
      · have hx_gt : m < x := gt_multiplicity_of_mem_aperySet_Ico hxB.1
        have hy_gt : m < y := gt_multiplicity_of_mem_aperySet_Ico hyB.1
        have hz_gt : m < z := gt_multiplicity_of_mem_aperySet_Ico hzB.1
        have hxyS : x + y ∈ S := S.add_mem (aperySet_subset hxB.1.1) (aperySet_subset hyB.1.1)
        have hnot_w_sub : w - m ∉ S := (mem_aperySet_iff_sub.mp hw_ap).2 (by omega)
        have hxy_ap : x + y ∈ S.aperySet m := mem_aperySet_iff_sub.mpr ⟨hxyS, fun _ hsub ↦
          hnot_w_sub (by
            rw [show w - m = (x + y - m) + z by omega]
            exact S.add_mem hsub (aperySet_subset hzB.1.1))⟩
        have hw_lt_cm := aperySet_lt_conductor_add_multiplicity hS hw_ap (by omega)
        have hxy_lt_c : x + y < c := by omega
        have hxy_ge2 : 2 * m ≤ x + y := by omega
        have hxy_not_atom : x + y ∉ S.minimalGenerators := fun hmin ↦
          ((isMinimalGenerator_iff S (x + y)).mp ((mem_minimalGenerators_iff S).mp hmin)).2.2
            x (aperySet_subset hxB.1.1) y (aperySet_subset hyB.1.1) (by omega) (by omega) rfl
        exact ⟨⟨hxy_ap, hxy_ge2, hxy_lt_c⟩, hxy_not_atom⟩
    omega
  -- 7. Close c ≤ e * n
  rw [hS.wilfConjectureFor_iff_numericalConductor_le]
  have hm_exp : m = 1 + (B₁.ncard + D₁.ncard) + (E₂p.ncard + U₂p.ncard) +
      (E₂pp.ncard + U₂ppB.ncard + U₂ppD.ncard) +
      (E₃.ncard + U₃pB.ncard + U₃pD.ncard + U₃r.ncard) := by omega
  exact eliahou_algebraic_close hm_exp
    (by rw [hA₂pp_eq] at hc_eq; exact hc_eq.le)
    (by rw [← hA₁_eq] at he_ge; exact le_of_eq_of_le (by ring) he_ge)
    (by rw [← hA₁_eq, hA₂p_eq] at hn_ge; omega)
    h2U₂p (by linarith [h2U_B]) h2U_DD hU₃pD_le hU₃r_le

/-- **Eliahou's small-conductor theorem** (S. Eliahou, *"Wilf's conjecture and Macaulay's
theorem"*, J. Eur. Math. Soc. 20 (2018), 2105–2129): every numerical semigroup `S` whose conductor
satisfies `c(S) ≤ 3 * m(S)` obeys Wilf's inequality (`S.WilfConjectureFor`). -/
theorem IsNumericalSemigroup.wilfConjectureFor_of_numericalConductor_le_three_mul
    (hS : S.IsNumericalSemigroup)
    (hc : S.numericalConductor ≤ 3 * S.numericalMultiplicity) :
    S.WilfConjectureFor := by
  rcases le_or_gt S.numericalConductor S.numericalMultiplicity with h1 | h1
  · exact wilfConjectureFor_of_conductor_le_multiplicity hS h1
  · rcases le_or_gt S.numericalConductor (2 * S.numericalMultiplicity) with h2 | h2
    · exact wilfConjectureFor_of_conductor_le_two_mul_multiplicity hS h1 h2
    · exact wilfConjectureFor_of_two_mul_lt_conductor_le_three_mul hS h2 hc

/-- Frobenius-number form of **Eliahou's small-conductor theorem**: if
`S.numericalFrobenius + 1 ≤ 3 * S.numericalMultiplicity` in `ℤ`, then `S.WilfConjectureFor`. -/
theorem IsNumericalSemigroup.wilfConjectureFor_of_numericalFrobenius_add_one_le_three_mul
    (hS : S.IsNumericalSemigroup)
    (hf : S.numericalFrobenius + 1 ≤ 3 * (S.numericalMultiplicity : ℤ)) :
    S.WilfConjectureFor := by
  rw [numericalFrobenius_add_one] at hf
  exact hS.wilfConjectureFor_of_numericalConductor_le_three_mul (by exact_mod_cast hf)

/-- Strict Frobenius-number form of **Eliahou's small-conductor theorem**: if
`S.numericalFrobenius < 3 * S.numericalMultiplicity` in `ℤ`, then `S.WilfConjectureFor`. -/
theorem IsNumericalSemigroup.wilfConjectureFor_of_numericalFrobenius_lt_three_mul
    (hS : S.IsNumericalSemigroup)
    (hf : S.numericalFrobenius < 3 * (S.numericalMultiplicity : ℤ)) :
    S.WilfConjectureFor :=
  hS.wilfConjectureFor_of_numericalFrobenius_add_one_le_three_mul (by omega)

/-- Conductor-product corollary of **Eliahou's theorem**: whenever `c(S) ≤ 3 * m(S)`,
`c(S) ≤ e(S) * n(S)`. -/
theorem IsNumericalSemigroup.numericalConductor_le_mul_of_le_three_mul
    (hS : S.IsNumericalSemigroup)
    (hc : S.numericalConductor ≤ 3 * S.numericalMultiplicity) :
    S.numericalConductor ≤ S.numericalEmbeddingDim * S.numericalLeftCard :=
  hS.wilfConjectureFor_iff_numericalConductor_le.mp
    (hS.wilfConjectureFor_of_numericalConductor_le_three_mul hc)

/-- Genus-bound corollary of **Eliahou's theorem**: whenever `c(S) ≤ 3 * m(S)`,
`g(S) ≤ (e(S) - 1) * n(S)`. -/
theorem IsNumericalSemigroup.numericalGenus_le_mul_of_le_three_mul
    (hS : S.IsNumericalSemigroup)
    (hc : S.numericalConductor ≤ 3 * S.numericalMultiplicity) :
    S.numericalGenus ≤ (S.numericalEmbeddingDim - 1) * S.numericalLeftCard :=
  hS.wilfConjectureFor_iff_numericalLeftCard.mp
    (hS.wilfConjectureFor_of_numericalConductor_le_three_mul hc)

/-- Rational sporadic-density corollary of **Eliahou's theorem**: for any proper numerical
semigroup `S ≠ ⊤` with `c(S) ≤ 3 * m(S)`,
`1 / e(S) ≤ n(S) / c(S)` in `ℚ`. -/
theorem IsNumericalSemigroup.one_div_numericalEmbeddingDim_le_of_le_three_mul
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    (hc : S.numericalConductor ≤ 3 * S.numericalMultiplicity) :
    (1 : ℚ) / S.numericalEmbeddingDim ≤
      (S.numericalLeftCard : ℚ) / S.numericalConductor := by
  have he_pos : (0 : ℚ) < S.numericalEmbeddingDim :=
    Nat.cast_pos.mpr hS.numericalEmbeddingDim_pos
  have hc_pos : (0 : ℚ) < S.numericalConductor :=
    Nat.cast_pos.mpr (numericalConductor_pos hS hne)
  have hmul : (S.numericalConductor : ℚ) ≤ S.numericalEmbeddingDim * S.numericalLeftCard := by
    exact_mod_cast hS.numericalConductor_le_mul_of_le_three_mul hc
  rw [div_le_div_iff₀ he_pos hc_pos]
  linarith

end EliahouSmallConductor

section BenchmarkWitnesses

private lemma mem_closure_four_step_iff (k n : ℕ) :
    n ∈ closure ({4, 4 * k + 1, 4 * k + 2, 4 * k + 3} : Set ℕ) ↔ 4 ∣ n ∨ 4 * k ≤ n := by
  let G : Set ℕ := {4, 4 * k + 1, 4 * k + 2, 4 * k + 3}
  change n ∈ closure G ↔ 4 ∣ n ∨ 4 * k ≤ n
  constructor
  · intro hn
    induction hn using closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl | rfl
      · exact Or.inl (dvd_refl 4)
      all_goals exact Or.inr (by omega)
    | zero => exact Or.inl (dvd_zero 4)
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨a, rfl⟩ | hx <;> rcases ihy with ⟨b, rfl⟩ | hy
      · exact Or.inl ⟨a + b, by ring⟩
      all_goals exact Or.inr (by omega)
  · intro h
    have hm : ∀ m (t : ℕ), t ∈ G → m * t ∈ closure G := fun m t ht ↦ by
      rw [← smul_eq_mul]; exact nsmul_mem (subset_closure ht) m
    have h4G : (4 : ℕ) ∈ G := Set.mem_insert 4 _
    rcases h with ⟨q, rfl⟩ | hge
    · rw [mul_comm 4 q]; exact hm q 4 h4G
    · have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hmod with h0 | h1 | h2 | h3
      · obtain ⟨q, rfl⟩ : 4 ∣ n := Nat.dvd_of_mod_eq_zero h0
        rw [mul_comm 4 q]; exact hm q 4 h4G
      · rw [show n = (n / 4 - k) * 4 + (4 * k + 1) by omega]
        exact add_mem (hm _ 4 h4G) (subset_closure (by simp [G]))
      · rw [show n = (n / 4 - k) * 4 + (4 * k + 2) by omega]
        exact add_mem (hm _ 4 h4G) (subset_closure (by simp [G]))
      · rw [show n = (n / 4 - k) * 4 + (4 * k + 3) by omega]
        exact add_mem (hm _ 4 h4G) (subset_closure (by simp [G]))

private lemma minimalGenerators_closure_four_step {k : ℕ} (hk : 1 ≤ k) :
    (closure ({4, 4 * k + 1, 4 * k + 2, 4 * k + 3} : Set ℕ)).minimalGenerators =
      {4, 4 * k + 1, 4 * k + 2, 4 * k + 3} := by
  apply Set.Subset.antisymm (minimalGenerators_subset_of_closure_eq rfl)
  intro x hx; rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
  rcases hx with rfl | rfl | rfl | rfl <;>
    exact ⟨subset_closure (by simp), by omega, fun a ha b hb _ _ _ ↦ by
      rw [mem_closure_four_step_iff] at ha hb
      rcases ha with ⟨_, rfl⟩ | _ <;> rcases hb with ⟨_, rfl⟩ | _ <;> omega⟩

private lemma invariants_closure_four_step {k : ℕ} (hk : 1 ≤ k) :
    let S := closure ({4, 4 * k + 1, 4 * k + 2, 4 * k + 3} : Set ℕ)
    S.IsNumericalSemigroup ∧ S.numericalMultiplicity = 4 ∧ S.numericalConductor = 4 * k ∧
      S.numericalEmbeddingDim = 4 ∧ S.numericalLeftCard = k ∧ S.numericalGenus = 3 * k := by
  set S := closure ({4, 4 * k + 1, 4 * k + 2, 4 * k + 3} : Set ℕ)
  have hS : S.IsNumericalSemigroup := (isNumericalSemigroup_iff_exists_bound S).mpr
    ⟨4 * k, fun n hn ↦ (mem_closure_four_step_iff k n).mpr (Or.inr hn)⟩
  have hm : S.numericalMultiplicity = 4 := by
    apply le_antisymm
      (numericalMultiplicity_le ((mem_closure_four_step_iff k 4).mpr (Or.inl (dvd_refl 4)))
        (by omega))
    have hm_pos := numericalMultiplicity_pos hS
    rcases (mem_closure_four_step_iff k S.numericalMultiplicity).mp
        (numericalMultiplicity_mem hS) with ⟨q, hq⟩ | hge
    · rw [hq] at hm_pos ⊢
      rcases eq_or_ne q 0 with rfl | hq0; · simp at hm_pos
      · exact Nat.le_mul_of_pos_right 4 (Nat.pos_of_ne_zero hq0)
    · exact le_trans (Nat.le_mul_of_pos_right 4 hk) hge
  have hF : S.numericalFrobenius = ((4 * k - 1 : ℕ) : ℤ) := by
    rw [numericalFrobenius_eq_natCast_iff]
    refine ⟨fun hmem ↦ ?_, fun n hn ↦ (mem_closure_four_step_iff k n).mpr (Or.inr (by omega))⟩
    rcases (mem_closure_four_step_iff k (4 * k - 1)).mp hmem with ⟨_, _⟩ | _ <;> omega
  have hc : S.numericalConductor = 4 * k := by have h1 := numericalFrobenius_add_one S; omega
  have he : S.numericalEmbeddingDim = 4 := by
    rw [numericalEmbeddingDim_def, minimalGenerators_closure_four_step hk]
    rw [Set.ncard_insert_of_notMem (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega)
        (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega)
        (Set.toFinite _),
      Set.ncard_pair (by omega)]
  have hleft_eq : S.numericalLeftElements = (fun i ↦ 4 * i) '' Set.Iio k := by
    rw [numericalLeftElements_eq_inter_Iio, hc]; ext n
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_Iio, Set.mem_image]
    refine ⟨fun ⟨hS_n, hlt⟩ ↦ ?_, fun ⟨i, hi, hi_eq⟩ ↦ ?_⟩
    · rcases (mem_closure_four_step_iff k n).mp hS_n with ⟨i, rfl⟩ | _
      · exact ⟨i, by omega, rfl⟩
      · omega
    · subst hi_eq; exact ⟨(mem_closure_four_step_iff k (4 * i)).mpr (Or.inl ⟨i, rfl⟩), by omega⟩
  have hn : S.numericalLeftCard = k := by
    rw [numericalLeftCard_def, hleft_eq,
      Set.ncard_image_of_injective _ (fun a b (h : 4 * a = 4 * b) ↦ by omega),
      ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  have hg : S.numericalGenus = 3 * k := by
    have hpart := hS.numericalConductor_eq_numericalGenus_add_numericalLeftCard; omega
  exact ⟨hS, hm, hc, he, hn, hg⟩

/-- **Tightness witness at the `c(S) = 3 * m(S)` boundary**: `S = ⟨4, 13, 14, 15⟩` is a numerical
semigroup of embedding dimension `e(S) = 4 > 3`, multiplicity `m(S) = 4`, conductor
`c(S) = 12 = 3 * m(S)`, sporadic count `n(S) = 3`, genus `g(S) = 9`, and Cohen–Macaulay type
`t(S) = 3`, attaining equality in both Eliahou's conductor hypothesis `c(S) = 3 * m(S)` and
Wilf's inequality `e(S) * g(S) = 36 = (e(S) - 1) * c(S)`. -/
theorem eliahou_tightness_closure_four_thirteen_fourteen_fifteen :
    let S := closure ({4, 13, 14, 15} : Set ℕ)
    S.IsNumericalSemigroup ∧ S.numericalMultiplicity = 4 ∧ S.numericalEmbeddingDim = 4 ∧
      S.numericalConductor = 12 ∧ S.numericalConductor = 3 * S.numericalMultiplicity ∧
      S.numericalLeftCard = 3 ∧ S.numericalGenus = 9 ∧ S.numericalCMType = 3 ∧
      S.WilfConjectureFor ∧
      S.numericalEmbeddingDim * S.numericalGenus =
        (S.numericalEmbeddingDim - 1) * S.numericalConductor := by
  let S := closure ({4, 13, 14, 15} : Set ℕ)
  change S.IsNumericalSemigroup ∧ S.numericalMultiplicity = 4 ∧ S.numericalEmbeddingDim = 4 ∧
    S.numericalConductor = 12 ∧ S.numericalConductor = 3 * S.numericalMultiplicity ∧
    S.numericalLeftCard = 3 ∧ S.numericalGenus = 9 ∧ S.numericalCMType = 3 ∧
    S.WilfConjectureFor ∧
    S.numericalEmbeddingDim * S.numericalGenus =
      (S.numericalEmbeddingDim - 1) * S.numericalConductor
  obtain ⟨hS, hm, hc, he, hn, hg⟩ : S.IsNumericalSemigroup ∧ S.numericalMultiplicity = 4 ∧
      S.numericalConductor = 12 ∧ S.numericalEmbeddingDim = 4 ∧
      S.numericalLeftCard = 3 ∧ S.numericalGenus = 9 :=
    invariants_closure_four_step (k := 3) (by decide)
  have hmemS : ∀ n, n ∈ S ↔ 4 ∣ n ∨ 12 ≤ n := mem_closure_four_step_iff 3
  have hpf : S.numericalPseudoFrobenius = {9, 10, 11} := by
    ext x; rw [mem_numericalPseudoFrobenius_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hnot, hall⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rw [hmemS] at hnot
      have hx4 : x + 4 ∈ S := hall 4 ((hmemS 4).mpr (Or.inl (dvd_refl 4))) (by decide)
      rw [hmemS] at hx4
      rcases hx4 with ⟨q, hq⟩ | hge
      · exact False.elim (hnot (Or.inl ⟨q - 1, by omega⟩))
      · omega
    · rcases hx with rfl | rfl | rfl <;>
        refine ⟨fun h ↦ by rcases (hmemS _).mp h with ⟨q, hq⟩ | hge <;> omega,
          fun s hs hspos ↦ (hmemS _).mpr ?_⟩ <;>
        (rcases (hmemS s).mp hs with ⟨q, rfl⟩ | hge <;> exact Or.inr (by omega))
  have ht : S.numericalCMType = 3 := by
    rw [numericalCMType_def, hpf]
    exact Set.ncard_eq_three.mpr ⟨9, 10, 11, by decide, by decide, by decide, rfl⟩
  exact ⟨hS, hm, he, hc, by rw [hc, hm], hn, hg, ht,
    hS.wilfConjectureFor_of_numericalConductor_le_three_mul (by rw [hc, hm]), by rw [he, hg, hc]⟩

/-- **Scope-boundary witness beyond `3 * m(S)`**: `S = ⟨4, 17, 18, 19⟩` is a numerical semigroup of
embedding dimension `e(S) = 4`, multiplicity `m(S) = 4`, sporadic count `n(S) = 4`, genus
`g(S) = 12`, and conductor `c(S) = 16 > 3 * m(S)`, demonstrating that `c(S) ≤ 3 * m(S)` is a
nontrivial small-conductor hypothesis on `4`-generated numerical semigroups (while `S` itself still
satisfies Wilf's inequality with equality `4 * 12 = 3 * 16`). -/
theorem eliahou_scope_boundary_closure_four_seventeen_eighteen_nineteen :
    let S := closure ({4, 17, 18, 19} : Set ℕ)
    S.IsNumericalSemigroup ∧ S.numericalMultiplicity = 4 ∧ S.numericalEmbeddingDim = 4 ∧
      S.numericalConductor = 16 ∧ ¬ (S.numericalConductor ≤ 3 * S.numericalMultiplicity) ∧
      S.numericalLeftCard = 4 ∧ S.numericalGenus = 12 ∧ S.WilfConjectureFor ∧
      S.numericalEmbeddingDim * S.numericalGenus =
        (S.numericalEmbeddingDim - 1) * S.numericalConductor := by
  let S := closure ({4, 17, 18, 19} : Set ℕ)
  change S.IsNumericalSemigroup ∧ S.numericalMultiplicity = 4 ∧ S.numericalEmbeddingDim = 4 ∧
    S.numericalConductor = 16 ∧ ¬ (S.numericalConductor ≤ 3 * S.numericalMultiplicity) ∧
    S.numericalLeftCard = 4 ∧ S.numericalGenus = 12 ∧ S.WilfConjectureFor ∧
    S.numericalEmbeddingDim * S.numericalGenus =
      (S.numericalEmbeddingDim - 1) * S.numericalConductor
  obtain ⟨hS, hm, hc, he, hn, hg⟩ : S.IsNumericalSemigroup ∧ S.numericalMultiplicity = 4 ∧
      S.numericalConductor = 16 ∧ S.numericalEmbeddingDim = 4 ∧
      S.numericalLeftCard = 4 ∧ S.numericalGenus = 12 :=
    invariants_closure_four_step (k := 4) (by decide)
  exact ⟨hS, hm, he, hc, by rw [hc, hm]; decide, hn, hg,
    wilfConjectureFor_iff.mpr (by rw [he, hg, hc]), by rw [he, hg, hc]⟩

end BenchmarkWitnesses

end AddSubmonoid
