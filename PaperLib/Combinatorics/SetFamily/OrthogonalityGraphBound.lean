module

public import PaperLib.Combinatorics.SetFamily.FranklRodl
public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.InformationTheory.Hamming
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Sharp Spectral, Orthogonal-Rank, and Frankl–Rödl Bounds for Boolean Orthogonality Graphs

This module establishes the exact Hoffman spectrum, Lovász theta number, and complex orthogonal
rank of the Boolean orthogonality graph `SimpleGraph.orthogonalityGraph d` for every positive
multiple `d` of `4`, together with an explicit exponential upper bound `(199 / 100) ^ d` on its
independence number and forbidden symmetric-difference families across all positive multiples `d` of
`4`.

## Main declarations

* `SimpleGraph.indepNum_orthogonalityGraph_le_div`: Hoffman spectral independence-number bound
  `d * (orthogonalityGraph d).indepNum ≤ 2 ^ d` for `0 < d` and `4 ∣ d`.
* `SimpleGraph.lovaszTheta_compl_orthogonalityGraph`: exact Lovász theta number
  `lovaszTheta (orthogonalityGraph d)ᶜ = d` for `0 < d` and `4 ∣ d`.
* `SimpleGraph.orthogonalRank_orthogonalityGraph`: exact complex orthogonal rank
  `(orthogonalityGraph d).orthogonalRank = d` for `0 < d` and `4 ∣ d`.
* `Finset.sq_card_mul_card_div_four_pow_le_sharp`: sharp 3-square parametric Frankl–Rödl bound
  with base `7 / 8 + (1 / 8) * a₁` for pairs of set families avoiding an interval `[ℓ, ℓ + k)`.
* `Finset.card_le_pow_of_forall_card_symmDiff_ne_two_mul`: explicit `(199 / 100) ^ (4 * m)` upper
  bound for every set family on `Fin (4 * m)` (`0 < m`) avoiding symmetric-difference size `2 * m`.
* `SimpleGraph.indepNum_orthogonalityGraph_le_pow`: explicit independence-number bound
  `((orthogonalityGraph d).indepNum : ℝ) ≤ (199 / 100 : ℝ) ^ d` for `0 < d` and `4 ∣ d`.
* `SimpleGraph.chromaticNumber_orthogonalityGraph_ge_pow`: explicit chromatic-number lower bound
  `(200 / 199 : ℝ) ^ d ≤ ((orthogonalityGraph d).chromaticNumber.toNat : ℝ)` for `0 < d` and
  `4 ∣ d`.
* `SimpleGraph.orthogonalRank_orthogonalityGraph_four`,
  `SimpleGraph.indepNum_orthogonalityGraph_four`: concrete `d = 4` non-degenerate witness theorems.
-/

@[expose] public section

open Finset Polynomial
open scoped Matrix symmDiff

/-! ### Part 1: Boolean Fourier Analysis, Krawtchouk Spectrum, Hoffman Bound, and Orthogonal Rank -/

namespace SimpleGraph

open PaperLib.SimpleGraph (lovaszTheta)

private def boolChar {d : ℕ} (T : Finset (Fin d)) (u : Fin d → Bool) : ℝ :=
  ∏ i ∈ T, if u i then (-1 : ℝ) else 1

private lemma boolChar_empty {d : ℕ} (u : Fin d → Bool) : boolChar (∅ : Finset (Fin d)) u = 1 := by
  simp [boolChar]

private lemma boolChar_xor {d : ℕ} (T : Finset (Fin d)) (u v : Fin d → Bool) :
    boolChar T (fun i ↦ xor (u i) (v i)) = boolChar T u * boolChar T v := by
  rw [boolChar, boolChar, boolChar, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases u i <;> cases v i <;> norm_num

private lemma boolChar_symmDiff {d : ℕ} (T₁ T₂ : Finset (Fin d)) (u : Fin d → Bool) :
    boolChar (T₁ ∆ T₂) u = boolChar T₁ u * boolChar T₂ u := by
  have hsq : ∀ i : Fin d, (if u i then (-1 : ℝ) else 1) * (if u i then (-1 : ℝ) else 1) = 1 := by
    intro i; cases u i <;> norm_num
  have h1 : boolChar T₁ u = boolChar (T₁ \ T₂) u * boolChar (T₁ ∩ T₂) u := by
    conv_lhs => rw [boolChar, ← Finset.sdiff_union_inter T₁ T₂,
      Finset.prod_union (Finset.disjoint_sdiff_inter T₁ T₂)]
    rfl
  have h2 : boolChar T₂ u = boolChar (T₂ \ T₁) u * boolChar (T₁ ∩ T₂) u := by
    conv_lhs => rw [boolChar, ← Finset.sdiff_union_inter T₂ T₁,
      Finset.prod_union (Finset.disjoint_sdiff_inter T₂ T₁), Finset.inter_comm]
    rfl
  have hself : boolChar (T₁ ∩ T₂) u * boolChar (T₁ ∩ T₂) u = 1 := by
    rw [boolChar, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ hsq i
  rw [h1, h2, boolChar, Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff]
  calc boolChar (T₁ \ T₂) u * boolChar (T₂ \ T₁) u
      = boolChar (T₁ \ T₂) u * boolChar (T₂ \ T₁) u * 1 := (mul_one _).symm
    _ = boolChar (T₁ \ T₂) u * boolChar (T₂ \ T₁) u *
          (boolChar (T₁ ∩ T₂) u * boolChar (T₁ ∩ T₂) u) := by rw [hself]
    _ = (boolChar (T₁ \ T₂) u * boolChar (T₁ ∩ T₂) u) *
          (boolChar (T₂ \ T₁) u * boolChar (T₁ ∩ T₂) u) := by ring

private lemma boolChar_self_mul {d : ℕ} (T : Finset (Fin d)) (u : Fin d → Bool) :
    boolChar T u * boolChar T u = 1 := by
  rw [← boolChar_symmDiff, symmDiff_self, Finset.bot_eq_empty, boolChar_empty]

private lemma sum_boolChar_finset {d : ℕ} (w : Fin d → Bool) :
    (∑ T : Finset (Fin d), boolChar T w) =
      if w = fun _ ↦ false then (2 : ℝ) ^ d else 0 := by
  split_ifs with hw
  · subst hw
    have h1 : ∀ T : Finset (Fin d), boolChar T (fun _ ↦ false) = 1 := fun T ↦ by
      simp [boolChar]
    simp [h1, Fintype.card_finset, Fintype.card_fin]
  · obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, w i = true := by
      by_contra hall; push Not at hall
      exact hw (funext fun i ↦ Bool.eq_false_iff.mpr (hall i))
    let f : Finset (Fin d) → Finset (Fin d) := fun T ↦ T ∆ {i₀}
    have hf_inv : Function.Involutive f := fun T ↦ by simp [f]
    have hneg : ∀ T : Finset (Fin d), boolChar (f T) w = -boolChar T w := fun T ↦ by
      rw [boolChar_symmDiff]
      have hsingle : boolChar ({i₀} : Finset (Fin d)) w = -1 := by simp [boolChar, hi₀]
      rw [hsingle]; ring
    have hsum : (∑ T : Finset (Fin d), boolChar T w) = ∑ T : Finset (Fin d), boolChar (f T) w :=
      (Fintype.sum_equiv hf_inv.toPerm _ _ fun _ ↦ rfl).symm
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum
    linarith

private lemma sum_boolChar_mul_finset {d : ℕ} (u v : Fin d → Bool) :
    (∑ T : Finset (Fin d), boolChar T u * boolChar T v) =
      if u = v then (2 : ℝ) ^ d else 0 := by
  simp_rw [← boolChar_xor, sum_boolChar_finset]
  have hiff : (fun i : Fin d ↦ xor (u i) (v i)) = (fun _ ↦ false) ↔ u = v := by
    constructor
    · intro h; funext i
      have hi := congr_fun h i
      cases hu : u i <;> cases hv : v i <;> simp [hu, hv] at hi ⊢
    · rintro rfl; funext i; cases u i <;> rfl
  simp [hiff]

private def boolFourier {d : ℕ} (f : (Fin d → Bool) → ℝ) (T : Finset (Fin d)) : ℝ :=
  ∑ u : Fin d → Bool, f u * boolChar T u

private lemma boolFourier_inversion {d : ℕ} (f : (Fin d → Bool) → ℝ) (v : Fin d → Bool) :
    (∑ T : Finset (Fin d), boolFourier f T * boolChar T v) = (2 : ℝ) ^ d * f v := by
  simp only [boolFourier, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ u : Fin d → Bool, ∑ T : Finset (Fin d), f u * boolChar T u * boolChar T v
      = ∑ u : Fin d → Bool, f u * ∑ T : Finset (Fin d), boolChar T u * boolChar T v := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ ↦ by ring
    _ = ∑ u : Fin d → Bool, f u * (if u = v then (2 : ℝ) ^ d else 0) := by
        simp_rw [sum_boolChar_mul_finset]
    _ = (2 : ℝ) ^ d * f v := by
        simp [mul_comm]

private lemma boolFourier_parseval {d : ℕ} (f : (Fin d → Bool) → ℝ) :
    (∑ T : Finset (Fin d), (boolFourier f T) ^ 2) = (2 : ℝ) ^ d * (f ⬝ᵥ f) := by
  calc ∑ T : Finset (Fin d), (boolFourier f T) ^ 2
      = ∑ T : Finset (Fin d), ∑ u : Fin d → Bool, boolFourier f T * (f u * boolChar T u) := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [sq, boolFourier, Finset.mul_sum]
    _ = ∑ u : Fin d → Bool, f u * ∑ T : Finset (Fin d), boolFourier f T * boolChar T u := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun T _ ↦ by ring
    _ = (2 : ℝ) ^ d * (f ⬝ᵥ f) := by
        simp_rw [boolFourier_inversion, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ by ring

private lemma boolFourier_quadForm {d : ℕ} {A : Matrix (Fin d → Bool) (Fin d → Bool) ℝ}
    (hA : A.IsSymm) {lam : Finset (Fin d) → ℝ}
    (heig : ∀ T : Finset (Fin d), A *ᵥ boolChar T = lam T • boolChar T)
    (f : (Fin d → Bool) → ℝ) :
    (2 : ℝ) ^ d * (f ⬝ᵥ (A *ᵥ f)) =
      ∑ T : Finset (Fin d), lam T * (boolFourier f T) ^ 2 := by
  have hcoef : ∀ T : Finset (Fin d), boolFourier (A *ᵥ f) T = lam T * boolFourier f T := fun T ↦ by
    calc boolFourier (A *ᵥ f) T
        = ∑ u : Fin d → Bool, (∑ v : Fin d → Bool, A u v * f v) * boolChar T u := by
          simp [boolFourier, Matrix.mulVec, dotProduct]
      _ = ∑ v : Fin d → Bool, f v * (∑ u : Fin d → Bool, A v u * boolChar T u) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have huv : A u v = A v u := congr_fun (congr_fun hA.eq v) u
          rw [huv]; ring
      _ = ∑ v : Fin d → Bool, f v * ((A *ᵥ boolChar T) v) := rfl
      _ = lam T * boolFourier f T := by
          simp_rw [heig T, Pi.smul_apply, smul_eq_mul, boolFourier, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ by ring
  calc (2 : ℝ) ^ d * (f ⬝ᵥ (A *ᵥ f))
      = ∑ u : Fin d → Bool, (A *ᵥ f) u * ((2 : ℝ) ^ d * f u) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
    _ = ∑ u : Fin d → Bool, (A *ᵥ f) u * ∑ T : Finset (Fin d), boolFourier f T * boolChar T u := by
        simp_rw [boolFourier_inversion]
    _ = ∑ T : Finset (Fin d), boolFourier (A *ᵥ f) T * boolFourier f T := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        conv_rhs => rw [boolFourier, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
    _ = ∑ T : Finset (Fin d), lam T * (boolFourier f T) ^ 2 := by
        refine Finset.sum_congr rfl fun T _ ↦ by rw [hcoef T, sq]; ring

private def boolEquivFinset (d : ℕ) : (Fin d → Bool) ≃ Finset (Fin d) where
  toFun u := Finset.univ.filter fun i ↦ u i = true
  invFun A i := decide (i ∈ A)
  left_inv u := by funext i; simp
  right_inv A := by ext i; simp

private lemma boolChar_eq_neg_one_pow_inter {d : ℕ} (T : Finset (Fin d)) (w : Fin d → Bool) :
    boolChar T w = (-1 : ℝ) ^ #(T ∩ boolEquivFinset d w) := by
  rw [boolChar, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  congr 2
  ext i
  simp [boolEquivFinset]

private lemma sum_powersetCard_neg_one_pow_inter {d : ℕ} (T : Finset (Fin d)) (k : ℕ) :
    (∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard k, (-1 : ℤ) ^ #(T ∩ S)) =
      ((1 - X : Polynomial ℤ) ^ #T * (1 + X : Polynomial ℤ) ^ (d - #T)).coeff k := by
  let c : Fin d → ℤ := fun i ↦ if i ∈ T then -1 else 1
  have hprod_lhs :
      (∏ i : Fin d, (C (c i) * X + 1 : Polynomial ℤ)) =
        (1 - X : Polynomial ℤ) ^ #T * (1 + X : Polynomial ℤ) ^ (d - #T) := by
    have huniv : (Finset.univ : Finset (Fin d)) = T ∪ Tᶜ := (Finset.union_compl T).symm
    rw [huniv, Finset.prod_union disjoint_compl_right]
    have hT : (∏ i ∈ T, (C (c i) * X + 1 : Polynomial ℤ)) = (1 - X : Polynomial ℤ) ^ #T := by
      have hcongr : ∀ i ∈ T, (C (c i) * X + 1 : Polynomial ℤ) = 1 - X := fun i hi ↦ by
        simp only [c, hi, ↓reduceIte, map_neg, map_one]; ring
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    have hTc :
        (∏ i ∈ Tᶜ, (C (c i) * X + 1 : Polynomial ℤ)) = (1 + X : Polynomial ℤ) ^ (d - #T) := by
      have hcongr : ∀ i ∈ Tᶜ, (C (c i) * X + 1 : Polynomial ℤ) = 1 + X := fun i hi ↦ by
        have hni : i ∉ T := Finset.mem_compl.mp hi
        simp only [c, hni, ↓reduceIte, map_one]; ring
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_compl, Fintype.card_fin]
    rw [hT, hTc]
  have hprod_rhs :
      (∏ i : Fin d, (C (c i) * X + 1 : Polynomial ℤ)) =
        ∑ S ∈ (Finset.univ : Finset (Fin d)).powerset, C ((-1 : ℤ) ^ #(T ∩ S)) * X ^ #S := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod]
    congr 2
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 2; ext i; simp [and_comm]
  rw [← hprod_lhs, hprod_rhs, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases h : #S = k
  · simp [h]
  · simp [h, Ne.symm h]

private lemma coeff_one_sub_X_sq_pow (h j : ℕ) :
    ((1 - X ^ 2 : Polynomial ℤ) ^ h).coeff j =
      if Even j then (-1 : ℤ) ^ (j / 2) * (h.choose (j / 2) : ℤ) else 0 := by
  have hpow : (1 - X ^ 2 : Polynomial ℤ) ^ h =
      ∑ k ∈ Finset.range (h + 1), C ((-1 : ℤ) ^ k * (h.choose k : ℤ)) * X ^ (2 * k) := by
    rw [show (1 - X ^ 2 : Polynomial ℤ) = -X ^ 2 + 1 by ring, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← pow_mul, map_mul, map_pow, map_neg,
      map_one, Polynomial.C_eq_natCast]
    ring
  rw [hpow, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hj
  · rcases hj with ⟨r, rfl⟩
    have hr2 : (r + r) / 2 = r := by omega
    rw [hr2]
    by_cases hrh : r ≤ h
    · rw [Finset.sum_eq_single r]
      · simp [two_mul]
      · intro k _ hkr
        have hne : r + r ≠ 2 * k := by omega
        simp [hne]
      · intro hr; exact (hr (Finset.mem_range.mpr (by omega))).elim
    · rw [Nat.choose_eq_zero_of_lt (by omega : h < r), Nat.cast_zero, mul_zero]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hklt : k < h + 1 := Finset.mem_range.mp hk
      have hne : r + r ≠ 2 * k := by omega
      simp [hne]
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : j ≠ 2 * k := fun heq ↦ hj ⟨k, by omega⟩
    simp [hne]

private noncomputable def orthKrawtchouk (d j : ℕ) : ℤ :=
  ((1 - X : Polynomial ℤ) ^ j * (1 + X : Polynomial ℤ) ^ (d - j)).coeff (d / 2)

private lemma adjMatrix_orthogonalityGraph_mulVec_boolChar {d : ℕ} (hd : 0 < d) (h4 : 4 ∣ d)
    (T : Finset (Fin d)) :
    (orthogonalityGraph d).adjMatrix ℝ *ᵥ boolChar T =
      (orthKrawtchouk d #T : ℝ) • boolChar T := by
  funext u
  have heven : 2 * (d / 2) = d := by omega
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, adjMatrix_apply]
  have hsum :
      (∑ v : Fin d → Bool, (if (orthogonalityGraph d).Adj u v then (1 : ℝ) else 0) * boolChar T v) =
        ∑ w : Fin d → Bool,
          (if #(boolEquivFinset d w) = d / 2 then (1 : ℝ) else 0) *
            (boolChar T u * boolChar T w) := by
    let e : (Fin d → Bool) ≃ (Fin d → Bool) :=
      { toFun := fun w i ↦ xor (u i) (w i)
        invFun := fun v i ↦ xor (u i) (v i)
        left_inv := fun w ↦ funext fun i ↦ by cases hu : u i <;> cases hw : w i <;> simp [hu, hw]
        right_inv := fun v ↦ funext fun i ↦ by cases hu : u i <;> cases hv : v i <;> simp [hu, hv] }
    rw [← Fintype.sum_equiv e _ _ fun _ ↦ rfl]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hhd : hammingDist u (e w) = #(boolEquivFinset d w) := by
      simp only [hammingDist, boolEquivFinset, Equiv.coe_fn_mk]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, e]
      cases hu : u i <;> cases hw : w i <;> simp [hu, hw]
    have hadj : (orthogonalityGraph d).Adj u (e w) ↔ #(boolEquivFinset d w) = d / 2 := by
      rw [orthogonalityGraph_adj, hhd]
      refine ⟨fun h ↦ by omega, fun h ↦ ⟨?_, by omega⟩⟩
      intro heq
      have h0 : hammingDist u (e w) = 0 := by rw [← heq, hammingDist_self]
      omega
    simp only [hadj]
    have hchar : boolChar T (e w) = boolChar T u * boolChar T w := boolChar_xor T u w
    rw [hchar]
  rw [hsum]
  have hfac :
      (∑ w : Fin d → Bool,
          (if #(boolEquivFinset d w) = d / 2 then (1 : ℝ) else 0) *
            (boolChar T u * boolChar T w)) =
        (∑ S ∈ (Finset.univ : Finset (Fin d)).powersetCard (d / 2), (-1 : ℝ) ^ #(T ∩ S)) *
          boolChar T u := by
    rw [Finset.sum_mul, Finset.powersetCard_eq_filter, Finset.powerset_univ, Finset.sum_filter]
    exact Fintype.sum_equiv (boolEquivFinset d) _ _ fun w ↦ by
      simp only [boolChar_eq_neg_one_pow_inter]
      split_ifs <;> ring
  rw [hfac]
  congr 1
  exact_mod_cast sum_powersetCard_neg_one_pow_inter T (d / 2)

private lemma choose_mul_orthKrawtchouk {d j : ℕ} (h4 : 4 ∣ d) :
    (d.choose j : ℤ) * orthKrawtchouk d j =
      (d.choose (d / 2) : ℤ) *
        (if Even j then (-1 : ℤ) ^ (j / 2) * ((d / 2).choose (j / 2) : ℤ) else 0) := by
  have heven : d - d / 2 = d / 2 := by omega
  have h1 :
      (∑ B ∈ (Finset.univ : Finset (Fin d)).powersetCard j,
        ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard (d / 2), (-1 : ℤ) ^ #(B ∩ A)) =
        (d.choose j : ℤ) * orthKrawtchouk d j := by
    calc ∑ B ∈ (Finset.univ : Finset (Fin d)).powersetCard j,
            ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard (d / 2), (-1 : ℤ) ^ #(B ∩ A)
        = ∑ B ∈ (Finset.univ : Finset (Fin d)).powersetCard j, orthKrawtchouk d j := by
          refine Finset.sum_congr rfl fun B hB ↦ ?_
          rw [sum_powersetCard_neg_one_pow_inter B (d / 2), (Finset.mem_powersetCard.mp hB).2]
          rfl
      _ = (d.choose j : ℤ) * orthKrawtchouk d j := by
          simp [Finset.card_powersetCard, Fintype.card_fin]
  have h2 :
      (∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard (d / 2),
        ∑ B ∈ (Finset.univ : Finset (Fin d)).powersetCard j, (-1 : ℤ) ^ #(A ∩ B)) =
        (d.choose (d / 2) : ℤ) *
          (if Even j then (-1 : ℤ) ^ (j / 2) * ((d / 2).choose (j / 2) : ℤ) else 0) := by
    calc ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard (d / 2),
            ∑ B ∈ (Finset.univ : Finset (Fin d)).powersetCard j, (-1 : ℤ) ^ #(A ∩ B)
        = ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard (d / 2),
            ((1 - X ^ 2 : Polynomial ℤ) ^ (d / 2)).coeff j := by
          refine Finset.sum_congr rfl fun A hA ↦ ?_
          rw [sum_powersetCard_neg_one_pow_inter A j, (Finset.mem_powersetCard.mp hA).2, heven,
            ← mul_pow]
          congr 2; ring
      _ = (d.choose (d / 2) : ℤ) *
            (if Even j then (-1 : ℤ) ^ (j / 2) * ((d / 2).choose (j / 2) : ℤ) else 0) := by
          simp [coeff_one_sub_X_sq_pow, Finset.card_powersetCard, Fintype.card_fin]
  have hcomm :
      (∑ B ∈ (Finset.univ : Finset (Fin d)).powersetCard j,
        ∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard (d / 2), (-1 : ℤ) ^ #(B ∩ A)) =
      (∑ A ∈ (Finset.univ : Finset (Fin d)).powersetCard (d / 2),
        ∑ B ∈ (Finset.univ : Finset (Fin d)).powersetCard j, (-1 : ℤ) ^ #(A ∩ B)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ by rw [Finset.inter_comm]
  linarith

private lemma nat_choose_ratio_step {h r : ℕ} (hr : 2 * r + 1 ≤ h) :
    h.choose (r + 1) * (2 * h).choose (2 * r) ≤ h.choose r * (2 * h).choose (2 * r + 2) := by
  have h1 : h.choose (r + 1) * (r + 1) = h.choose r * (h - r) := Nat.choose_succ_right_eq h r
  have h2 : (2 * h).choose (2 * r + 1) * (2 * r + 1) = (2 * h).choose (2 * r) * (2 * h - 2 * r) :=
    Nat.choose_succ_right_eq (2 * h) (2 * r)
  have h3 : (2 * h).choose (2 * r + 2) * (2 * r + 2) =
      (2 * h).choose (2 * r + 1) * (2 * h - (2 * r + 1)) :=
    Nat.choose_succ_right_eq (2 * h) (2 * r + 1)
  have hsub : 2 * h - 2 * r = 2 * (h - r) := by omega
  have h23 : (2 * h).choose (2 * r + 2) * ((2 * r + 1) * (2 * r + 2)) =
      (2 * h).choose (2 * r) * (2 * (h - r)) * (2 * h - (2 * r + 1)) := by
    calc (2 * h).choose (2 * r + 2) * ((2 * r + 1) * (2 * r + 2))
        = ((2 * h).choose (2 * r + 2) * (2 * r + 2)) * (2 * r + 1) := by ring
      _ = ((2 * h).choose (2 * r + 1) * (2 * r + 1)) * (2 * h - (2 * r + 1)) := by rw [h3]; ring
      _ = (2 * h).choose (2 * r) * (2 * (h - r)) * (2 * h - (2 * r + 1)) := by rw [h2, hsub]
  have hpos : 0 < (2 * r + 1) * (2 * r + 2) := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have hlhs :
      h.choose (r + 1) * (2 * h).choose (2 * r) * ((2 * r + 1) * (2 * r + 2)) =
        (2 * r + 1) * (h.choose r * (2 * h).choose (2 * r) * (2 * (h - r))) := by
    calc h.choose (r + 1) * (2 * h).choose (2 * r) * ((2 * r + 1) * (2 * r + 2))
        = (h.choose (r + 1) * (r + 1)) * (2 * h).choose (2 * r) * (2 * (2 * r + 1)) := by ring
      _ = (h.choose r * (h - r)) * (2 * h).choose (2 * r) * (2 * (2 * r + 1)) := by rw [h1]
      _ = (2 * r + 1) * (h.choose r * (2 * h).choose (2 * r) * (2 * (h - r))) := by ring
  have hrhs :
      h.choose r * (2 * h).choose (2 * r + 2) * ((2 * r + 1) * (2 * r + 2)) =
        (2 * h - (2 * r + 1)) * (h.choose r * (2 * h).choose (2 * r) * (2 * (h - r))) := by
    calc h.choose r * (2 * h).choose (2 * r + 2) * ((2 * r + 1) * (2 * r + 2))
        = h.choose r * ((2 * h).choose (2 * r + 2) * ((2 * r + 1) * (2 * r + 2))) := by ring
      _ = h.choose r * ((2 * h).choose (2 * r) * (2 * (h - r)) * (2 * h - (2 * r + 1))) := by
          rw [h23]
      _ = (2 * h - (2 * r + 1)) * (h.choose r * (2 * h).choose (2 * r) * (2 * (h - r))) := by ring
  rw [hlhs, hrhs]
  exact Nat.mul_le_mul_right _ (by omega)

private lemma nat_choose_ratio_bound {h r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < h) :
    (2 * h - 1) * h.choose r ≤ (2 * h).choose (2 * r) := by
  have hhalf : ∀ k : ℕ, 1 ≤ k → 2 * k ≤ h → (2 * h - 1) * h.choose k ≤ (2 * h).choose (2 * k) := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ hk2
      by_cases hk0 : k = 0
      · subst hk0
        have hch2 : (2 * h).choose 2 = h * (2 * h - 1) := by
          have := Nat.choose_two_right (2 * h)
          have hdiv : 2 * h * (2 * h - 1) / 2 = h * (2 * h - 1) := by
            rw [mul_assoc, Nat.mul_div_right _ (by norm_num : 0 < 2)]
          rw [this, hdiv]
        rw [Nat.choose_one_right, hch2, mul_comm]
      · have hk1 : 1 ≤ k := by omega
        have hih := ih hk1 (by omega)
        have hstep := nat_choose_ratio_step (h := h) (r := k) (by omega)
        have hpos : 0 < h.choose k := Nat.choose_pos (by omega)
        refine Nat.le_of_mul_le_mul_left ?_ hpos
        calc h.choose k * ((2 * h - 1) * h.choose (k + 1))
            = (2 * h - 1) * h.choose k * h.choose (k + 1) := by ring
          _ ≤ (2 * h).choose (2 * k) * h.choose (k + 1) := Nat.mul_le_mul_right _ hih
          _ = h.choose (k + 1) * (2 * h).choose (2 * k) := mul_comm _ _
          _ ≤ h.choose k * (2 * h).choose (2 * k + 2) := hstep
  by_cases hle : 2 * r ≤ h
  · exact hhalf r hr1 hle
  · have hsym := hhalf (h - r) (by omega) (by omega)
    rw [Nat.choose_symm (by omega : r ≤ h),
      show 2 * (h - r) = 2 * h - 2 * r by omega,
      Nat.choose_symm (by omega : 2 * r ≤ 2 * h)] at hsym
    exact hsym

private lemma orthKrawtchouk_zero {d : ℕ} (h4 : 4 ∣ d) :
    (orthKrawtchouk d 0 : ℝ) = (d.choose (d / 2) : ℝ) := by
  have h := choose_mul_orthKrawtchouk (j := 0) h4
  have hev0 : Even (0 : ℕ) := ⟨0, rfl⟩
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, hev0, ↓reduceIte, Nat.zero_div,
    pow_zero, mul_one] at h
  exact_mod_cast h

private lemma orthKrawtchouk_two {d : ℕ} (hd : 0 < d) (h4 : 4 ∣ d) :
    (orthKrawtchouk d 2 : ℝ) = -((d.choose (d / 2) : ℝ) / ((d : ℝ) - 1)) := by
  have h := choose_mul_orthKrawtchouk (j := 2) h4
  have hch2 : d.choose 2 = (d / 2) * (d - 1) := by
    have hd2 : d = 2 * (d / 2) := by omega
    rw [Nat.choose_two_right]
    conv_lhs => rw [hd2]
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), ← hd2]
  have hreal : ((d / 2 : ℕ) : ℝ) * ((d : ℝ) - 1) * (orthKrawtchouk d 2 : ℝ) =
      -((d.choose (d / 2) : ℝ) * ((d / 2 : ℕ) : ℝ)) := by
    have h' : ((d.choose 2 : ℕ) : ℝ) * (orthKrawtchouk d 2 : ℝ) =
        -((d.choose (d / 2) : ℝ) * ((d / 2 : ℕ) : ℝ)) := by
      have : Even (2 : ℕ) := ⟨1, rfl⟩
      simp only [this, ↓reduceIte, show (2 : ℕ) / 2 = 1 by rfl, pow_one, Nat.choose_one_right,
        neg_one_mul, mul_neg] at h
      exact_mod_cast h
    rw [hch2] at h'
    have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    push_cast at h'
    rwa [hsub] at h'
  have hd2_pos : (0 : ℝ) < ((d / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d / 2)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 4 ≤ d)
    linarith
  rw [← neg_div, eq_div_iff hd1_pos.ne']
  exact mul_left_cancel₀ hd2_pos.ne' (by linarith)

private lemma orthKrawtchouk_bounds {d j : ℕ} (hd : 0 < d) (h4 : 4 ∣ d) (hj : j ≤ d) :
    -((d.choose (d / 2) : ℝ) / ((d : ℝ) - 1)) ≤ (orthKrawtchouk d j : ℝ) ∧
      (orthKrawtchouk d j : ℝ) ≤ (d.choose (d / 2) : ℝ) := by
  set C : ℝ := (d.choose (d / 2) : ℝ)
  have hC_pos : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos (by omega : d / 2 ≤ d))
  have hd1_ge : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 4 ≤ d)
    linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hch_pos : (0 : ℝ) < (d.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hsym := choose_mul_orthKrawtchouk (j := j) h4
  by_cases hev : Even j
  · rcases hev with ⟨r, rfl⟩
    have hr_le : r ≤ d / 2 := by omega
    have hsym_r : (d.choose (r + r) : ℝ) * (orthKrawtchouk d (r + r) : ℝ) =
        C * ((-1 : ℝ) ^ r * ((d / 2).choose r : ℝ)) := by
      have : Even (r + r) := ⟨r, rfl⟩
      simp only [this, ↓reduceIte, show (r + r) / 2 = r by omega] at hsym
      dsimp only [C]
      exact_mod_cast hsym
    by_cases hr0 : r = 0
    · subst hr0
      simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero,
        mul_one] at hsym_r
      rw [hsym_r]
      exact ⟨by linarith [div_pos hC_pos hd1_pos], le_rfl⟩
    · by_cases hrh : r = d / 2
      · subst hrh
        have hsum : d / 2 + d / 2 = d := by omega
        have heven_half : Even (d / 2) := ⟨d / 4, by omega⟩
        rw [hsum, Nat.choose_self, Nat.choose_self, heven_half.neg_one_pow] at hsym_r
        simp only [Nat.cast_one, one_mul, mul_one] at hsym_r
        rw [hsum, hsym_r]
        exact ⟨by linarith [div_pos hC_pos hd1_pos], le_rfl⟩
      · have hnat := nat_choose_ratio_bound (h := d / 2) (r := r) (by omega) (by omega)
        have hd_eq : 2 * (d / 2) = d := by omega
        rw [hd_eq, two_mul] at hnat
        have hnat_r : ((d : ℝ) - 1) * ((d / 2).choose r : ℝ) ≤ (d.choose (r + r) : ℝ) := by
          have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
          rw [← hsub]; exact_mod_cast hnat
        have habs : |(orthKrawtchouk d (r + r) : ℝ)| ≤ C / ((d : ℝ) - 1) := by
          have hmul_abs :
              (d.choose (r + r) : ℝ) * |(orthKrawtchouk d (r + r) : ℝ)| =
                C * ((d / 2).choose r : ℝ) := by
            have hnn : (0 : ℝ) ≤ ((d / 2).choose r : ℝ) := Nat.cast_nonneg _
            have := congrArg abs hsym_r
            rwa [abs_mul, abs_of_pos hch_pos, abs_mul, abs_of_pos hC_pos, abs_mul,
              abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hnn] at this
          rw [le_div_iff₀ hd1_pos]
          have hle1 : ((d : ℝ) - 1) * (C * ((d / 2).choose r : ℝ)) ≤
              C * (d.choose (r + r) : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left hnat_r hC_pos.le
            linarith
          have hle2 : (d.choose (r + r) : ℝ) * (|(orthKrawtchouk d (r + r) : ℝ)| * ((d : ℝ) - 1)) ≤
              (d.choose (r + r) : ℝ) * C := by
            calc (d.choose (r + r) : ℝ) * (|(orthKrawtchouk d (r + r) : ℝ)| * ((d : ℝ) - 1))
                = ((d : ℝ) - 1) * ((d.choose (r + r) : ℝ) * |(orthKrawtchouk d (r + r) : ℝ)|) := by
                  ring
              _ = ((d : ℝ) - 1) * (C * ((d / 2).choose r : ℝ)) := by rw [hmul_abs]
              _ ≤ C * (d.choose (r + r) : ℝ) := hle1
              _ = (d.choose (r + r) : ℝ) * C := mul_comm _ _
          exact le_of_mul_le_mul_left hle2 hch_pos
        have hCdiv : C / ((d : ℝ) - 1) ≤ C := div_le_self hC_pos.le hd1_ge
        exact ⟨by linarith [(abs_le.mp habs).1], (abs_le.mp habs).2.trans hCdiv⟩
  · simp only [hev, ↓reduceIte, mul_zero] at hsym
    have h0 : (orthKrawtchouk d j : ℝ) = 0 := by
      have hsym_r : (d.choose j : ℝ) * (orthKrawtchouk d j : ℝ) = 0 := by exact_mod_cast hsym
      exact (mul_eq_zero.mp hsym_r).resolve_left hch_pos.ne'
    rw [h0]
    exact ⟨by linarith [div_pos hC_pos hd1_pos], hC_pos.le⟩

/-- **Hoffman spectral independence-number bound for `Ω(d)`**: for every positive multiple `d` of
`4`, `d * (orthogonalityGraph d).indepNum ≤ 2 ^ d`. -/
theorem indepNum_orthogonalityGraph_le_div {d : ℕ} (hd : 0 < d) (h4 : 4 ∣ d) :
    d * (orthogonalityGraph d).indepNum ≤ 2 ^ d := by
  obtain ⟨I, hI⟩ := (orthogonalityGraph d).exists_isNIndepSet_indepNum
  rw [← hI.card_eq]
  by_cases hI0 : #I = 0
  · simp [hI0]
  let A := (orthogonalityGraph d).adjMatrix ℝ
  let f : (Fin d → Bool) → ℝ := fun u ↦ if u ∈ I then 1 else 0
  set C : ℝ := (d.choose (d / 2) : ℝ)
  have hC_pos : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos (by omega : d / 2 ≤ d))
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 4 ≤ d)
    linarith
  have hquad0 : f ⬝ᵥ (A *ᵥ f) = 0 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, A, adjMatrix_apply]
    refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hu : u ∈ I
    · by_cases hv : v ∈ I
      · have hna : ¬ (orthogonalityGraph d).Adj u v := by
          by_cases huv : u = v
          · subst huv; exact (orthogonalityGraph d).loopless.irrefl u
          · exact hI.1 hu hv huv
        simp only [hna, ↓reduceIte, mul_zero, zero_mul]
      · simp [f, hv]
    · simp [f, hu]
  have hf_dot : f ⬝ᵥ f = (#I : ℝ) := by
    simp [f, dotProduct]
  have hf0 : boolFourier f ∅ = (#I : ℝ) := by
    simp [boolFourier, boolChar_empty, f]
  have hpars :
      (∑ T ∈ (Finset.univ : Finset (Finset (Fin d))).erase ∅, (boolFourier f T) ^ 2) =
        (2 : ℝ) ^ d * (#I : ℝ) - (#I : ℝ) ^ 2 := by
    have hsum := boolFourier_parseval f
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), hf0, hf_dot] at hsum
    linarith
  have hspec := boolFourier_quadForm (orthogonalityGraph d).isSymm_adjMatrix
    (fun T ↦ adjMatrix_orthogonalityGraph_mulVec_boolChar hd h4 T) f
  rw [hquad0, mul_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅),
    Finset.card_empty, orthKrawtchouk_zero h4, hf0] at hspec
  have hlb :
      -(C / ((d : ℝ) - 1)) * ((2 : ℝ) ^ d * (#I : ℝ) - (#I : ℝ) ^ 2) ≤
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin d))).erase ∅,
          (orthKrawtchouk d #T : ℝ) * (boolFourier f T) ^ 2 := by
    rw [← hpars, Finset.mul_sum]
    refine Finset.sum_le_sum fun T _ ↦ ?_
    exact mul_le_mul_of_nonneg_right
      (orthKrawtchouk_bounds hd h4 (by simpa using Finset.card_le_univ T)).1 (sq_nonneg _)
  have hineq : C * (#I : ℝ) ^ 2 - (C / ((d : ℝ) - 1)) * ((2 : ℝ) ^ d * (#I : ℝ) - (#I : ℝ) ^ 2) ≤
      0 := by linarith
  have hineq2 : C * ((#I : ℝ) * ((d : ℝ) * (#I : ℝ) - (2 : ℝ) ^ d)) ≤ 0 := by
    have hmul := mul_nonpos_of_nonpos_of_nonneg hineq hd1_pos.le
    have hcancel : (C / ((d : ℝ) - 1)) * ((d : ℝ) - 1) = C := div_mul_cancel₀ C hd1_pos.ne'
    have hid :
        (C * (#I : ℝ) ^ 2 - (C / ((d : ℝ) - 1)) * ((2 : ℝ) ^ d * (#I : ℝ) - (#I : ℝ) ^ 2)) *
          ((d : ℝ) - 1) = C * ((#I : ℝ) * ((d : ℝ) * (#I : ℝ) - (2 : ℝ) ^ d)) := by
      rw [sub_mul, mul_right_comm (C / ((d : ℝ) - 1)), hcancel]; ring
    linarith
  have hI_pos : (0 : ℝ) < (#I : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hI0
  have hsub : (d : ℝ) * (#I : ℝ) - (2 : ℝ) ^ d ≤ 0 :=
    nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right hineq2 hC_pos) hI_pos
  have hreal : (d : ℝ) * (#I : ℝ) ≤ (2 : ℝ) ^ d := by linarith
  exact_mod_cast hreal

private lemma orthGraph_hasOrthogonalRep {d : ℕ} (hd : 0 < d) :
    (orthogonalityGraph d).HasOrthogonalRep d := by
  refine ⟨fun u i ↦ if u i then (1 : ℂ) else -1, fun u h0 ↦ ?_, fun u v huv ↦ ?_⟩
  · have h := congr_fun h0 ⟨0, hd⟩
    cases hval : u ⟨0, hd⟩ <;> simp [hval] at h
  · have hsum := (orthogonalityGraph_adj_iff_sum_sign_eq_zero huv.1).mp huv
    have hcast : (∑ i : Fin d,
        ((if u i then (1 : ℤ) else -1) * (if v i then (1 : ℤ) else -1) : ℤ) : ℂ) = 0 := by
      exact_mod_cast hsum
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hcast
    cases hu : u i <;> cases hv : v i <;> simp [hu, hv]

private lemma orthGraph_hoffman_lower {d : ℕ} (hd : 0 < d) (h4 : 4 ∣ d) :
    (d : ℝ) ≤ lovaszTheta (orthogonalityGraph d)ᶜ := by
  set V := Fin d → Bool
  let A : Matrix V V ℝ := (orthogonalityGraph d).adjMatrix ℝ
  have hA_mem : A ∈ (orthogonalityGraph d).weightedAdjSet :=
    adjMatrix_mem_weightedAdjSet (orthogonalityGraph d)
  have hA_symm : A.IsSymm := hA_mem.1
  have hA_ne : A ≠ 0 := by
    intro h0
    let v : V := fun i ↦ decide (i.val < d / 2)
    have hcard : #(Finset.univ.filter fun i : Fin d ↦ i.val < d / 2) = d / 2 := by
      rw [show (Finset.univ.filter fun i : Fin d ↦ i.val < d / 2) =
          Finset.univ.image (Fin.castLE (by omega : d / 2 ≤ d)) by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩]
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective _),
        Finset.card_univ, Fintype.card_fin]
    have hhd : hammingDist (fun _ : Fin d ↦ false) v = d / 2 := by
      simpa [hammingDist, v] using hcard
    have hadj : (orthogonalityGraph d).Adj (fun _ ↦ false) v := by
      rw [orthogonalityGraph_adj]
      refine ⟨fun heq ↦ ?_, by omega⟩
      have := congr_fun heq ⟨0, hd⟩
      simp [v, show 0 < d / 2 by omega] at this
    have hent := congr_fun (congr_fun h0 (fun _ ↦ false)) v
    simp only [A, adjMatrix_apply, hadj, ↓reduceIte, Matrix.zero_apply] at hent
    norm_num at hent
  set C : ℝ := (d.choose (d / 2) : ℝ)
  have hC_pos : 0 < C := Nat.cast_pos.mpr (Nat.choose_pos (by omega : d / 2 ≤ d))
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 4 ≤ d)
    linarith
  set lamMax : ℝ := hA_symm.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  set lamMin : ℝ := hA_symm.isHermitian.eigenvalues₀
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hmax_ge : C ≤ lamMax := by
    have hray := dotProduct_mulVec_le_eigenvalues₀_zero hA_symm (boolChar (∅ : Finset (Fin d)))
    have heig := adjMatrix_orthogonalityGraph_mulVec_boolChar hd h4 (∅ : Finset (Fin d))
    rw [Finset.card_empty, orthKrawtchouk_zero h4] at heig
    have hnorm : boolChar (∅ : Finset (Fin d)) ⬝ᵥ boolChar (∅ : Finset (Fin d)) = (2 : ℝ) ^ d := by
      simp [dotProduct, boolChar_empty, Fintype.card_fin, Fintype.card_bool]
    rw [show A *ᵥ boolChar ∅ = C • boolChar ∅ from heig, dotProduct_smul, smul_eq_mul,
      hnorm] at hray
    exact le_of_mul_le_mul_right hray (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)
  have hmin_le : lamMin ≤ -(C / ((d : ℝ) - 1)) := by
    let T₂ : Finset (Fin d) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    have hT₂_card : #T₂ = 2 := Finset.card_pair (by intro h; simp [Fin.ext_iff] at h)
    have hray := eigenvalues₀_last_le_dotProduct_mulVec hA_symm (boolChar T₂)
    have heig := adjMatrix_orthogonalityGraph_mulVec_boolChar hd h4 T₂
    rw [hT₂_card, orthKrawtchouk_two hd h4] at heig
    have hnorm : boolChar T₂ ⬝ᵥ boolChar T₂ = (2 : ℝ) ^ d := by
      simp [dotProduct, boolChar_self_mul, Fintype.card_fin, Fintype.card_bool]
    rw [show A *ᵥ boolChar T₂ = (-(C / ((d : ℝ) - 1))) • boolChar T₂ from heig,
      dotProduct_smul, smul_eq_mul, hnorm] at hray
    exact le_of_mul_le_mul_right hray (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)
  have hmin_ge : -(C / ((d : ℝ) - 1)) ≤ lamMin := by
    let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let kLast : Fin (Fintype.card V) :=
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let u : V → ℝ := (hA_symm.isHermitian.eigenvectorBasis (e kLast)).ofLp
    have hu_norm : u ⬝ᵥ u = 1 := by
      have hsq := congrArg (· ^ 2) (hA_symm.isHermitian.eigenvectorBasis.norm_eq_one (e kLast))
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        one_pow] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq
      simpa only [u, dotProduct, sq] using hsq
    have hu_eig : A *ᵥ u = lamMin • u := by
      have h := hA_symm.isHermitian.mulVec_eigenvectorBasis (e kLast)
      rwa [hA_symm.isHermitian.eigenvalues_apply_equivOfCardEq] at h
    have hspec := boolFourier_quadForm hA_symm
      (fun T ↦ adjMatrix_orthogonalityGraph_mulVec_boolChar hd h4 T) u
    have hpars := boolFourier_parseval u
    rw [hu_eig, dotProduct_smul, smul_eq_mul, hu_norm, mul_one] at hspec
    rw [hu_norm, mul_one] at hpars
    have hlb : (2 : ℝ) ^ d * (-(C / ((d : ℝ) - 1))) ≤ (2 : ℝ) ^ d * lamMin := by
      rw [mul_comm ((2 : ℝ) ^ d), hspec, ← hpars, Finset.mul_sum]
      exact Finset.sum_le_sum fun T _ ↦ mul_le_mul_of_nonneg_right
        (orthKrawtchouk_bounds hd h4 (by simpa using Finset.card_le_univ T)).1 (sq_nonneg _)
    exact le_of_mul_le_mul_left hlb (pow_pos (by norm_num : (0 : ℝ) < 2) d)
  have hmin_eq : lamMin = -(C / ((d : ℝ) - 1)) := le_antisymm hmin_le hmin_ge
  have hlov := one_add_maxEig_div_neg_minEig_le_lovaszTheta_compl hA_mem hA_ne
  have hneg_pos : 0 < -lamMin := by rw [hmin_eq, neg_neg]; exact div_pos hC_pos hd1_pos
  have hratio : (d : ℝ) - 1 ≤ lamMax / (-lamMin) := by
    rw [le_div_iff₀ hneg_pos, hmin_eq, neg_neg]
    have hcancel : ((d : ℝ) - 1) * (C / ((d : ℝ) - 1)) = C := mul_div_cancel₀ C hd1_pos.ne'
    linarith
  linarith

/-- **Exact Lovász theta number of the complement of `Ω(d)`**: for every positive multiple `d` of
`4`, `lovaszTheta (orthogonalityGraph d)ᶜ = d`. -/
theorem lovaszTheta_compl_orthogonalityGraph {d : ℕ} (hd : 0 < d) (h4 : 4 ∣ d) :
    lovaszTheta (orthogonalityGraph d)ᶜ = d :=
  le_antisymm
    ((orthogonalityGraph d).lovaszTheta_compl_le_orthogonalRank.trans
      (Nat.cast_le.mpr (orthogonalRank_le_of_hasOrthogonalRep (orthGraph_hasOrthogonalRep hd))))
    (orthGraph_hoffman_lower hd h4)

/-- **Exact complex orthogonal rank of `Ω(d)`**: for every positive multiple `d` of `4`,
`(orthogonalityGraph d).orthogonalRank = d`. -/
theorem orthogonalRank_orthogonalityGraph {d : ℕ} (hd : 0 < d) (h4 : 4 ∣ d) :
    (orthogonalityGraph d).orthogonalRank = d := by
  refine le_antisymm (orthogonalRank_le_of_hasOrthogonalRep (orthGraph_hasOrthogonalRep hd)) ?_
  exact_mod_cast (orthGraph_hoffman_lower hd h4).trans
    (orthogonalityGraph d).lovaszTheta_compl_le_orthogonalRank

end SimpleGraph

/-! ### Part 2: Sharp 3-Square Frankl–Rödl Bound and Explicit `(199 / 100) ^ d` Estimate -/

namespace Finset

private lemma franklRodl_three_square_ineq {a b c u v w : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    (((a + b + 2 * c) * (u + v + 2 * w)) / 4) ^ 2 ≤
      (1 / 4) * ((a + c) * (u + v + w)) ^ 2 + (1 / 4) * ((a + b + c) * (u + w)) ^ 2 +
      (1 / 8) * ((b + c) * (v + w)) ^ 2 + (3 / 16) * (c * (v + w)) ^ 2 +
      (3 / 16) * ((b + c) * w) ^ 2 := by
  let R : ℝ :=
    (2 * c * u + 2 * a * w + a * u + b * u + a * v - b * v) ^ 2 +
    (2 * c * v + a * v - 2 * b * w - b * u) ^ 2 + (a * v - b * u) ^ 2 +
    (2 * c ^ 2 * v * w + c ^ 2 * v ^ 2 + 2 * b * c * w ^ 2 + b ^ 2 * w ^ 2 +
     8 * a * c * u * w + 4 * a * c * u * v + 8 * a * c * u ^ 2 + 4 * a * b * u * w +
     4 * a * b * u ^ 2 + 8 * a ^ 2 * u * w + 4 * a ^ 2 * u * v + 6 * a ^ 2 * u ^ 2)
  have hR : 0 ≤ R := by positivity
  have hid : 16 * ((1 / 4) * ((a + c) * (u + v + w)) ^ 2 +
      (1 / 4) * ((a + b + c) * (u + w)) ^ 2 + (1 / 8) * ((b + c) * (v + w)) ^ 2 +
      (3 / 16) * (c * (v + w)) ^ 2 + (3 / 16) * ((b + c) * w) ^ 2 -
      (((a + b + 2 * c) * (u + v + 2 * w)) / 4) ^ 2) = R := by
    simp only [R]; ring
  linarith

private lemma last_notMem_map_castSucc_sharp {n : ℕ} (A : Finset (Fin n)) :
    Fin.last n ∉ A.map Fin.castSuccEmb := by
  simp [Fin.castSucc_ne_last]

private lemma card_split_last_sharp {n : ℕ} (𝒜 : Finset (Finset (Fin (n + 1)))) :
    #𝒜 =
      #(Finset.univ.filter fun A : Finset (Fin n) ↦ A.map Fin.castSuccEmb ∈ 𝒜) +
      #(Finset.univ.filter fun A : Finset (Fin n) ↦
          insert (Fin.last n) (A.map Fin.castSuccEmb) ∈ 𝒜) := by
  let e : Finset (Fin n) × Bool ≃ Finset (Fin (n + 1)) :=
    { toFun := fun p ↦ if p.2 then insert (Fin.last n) (p.1.map Fin.castSuccEmb)
        else p.1.map Fin.castSuccEmb
      invFun := fun S ↦ (Finset.univ.filter fun i ↦ Fin.castSucc i ∈ S, decide (Fin.last n ∈ S))
      left_inv := fun ⟨A, b⟩ ↦ by cases b <;> ext <;> simp [Fin.castSucc_ne_last]
      right_inv := fun S ↦ by
        ext x; refine Fin.lastCases ?_ ?_ x
        · by_cases h : Fin.last n ∈ S <;> simp [h, Fin.castSucc_ne_last]
        · intro i; by_cases h : Fin.last n ∈ S <;> simp [h, Fin.castSucc_ne_last] }
  calc #𝒜 = ∑ S : Finset (Fin (n + 1)), if S ∈ 𝒜 then 1 else 0 := by simp
    _ = ∑ p : Finset (Fin n) × Bool, if e p ∈ 𝒜 then 1 else 0 :=
        (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    _ = ∑ A : Finset (Fin n),
          ((if e (A, true) ∈ 𝒜 then 1 else 0) + (if e (A, false) ∈ 𝒜 then 1 else 0)) := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun A _ ↦ Fintype.sum_bool _
    _ = _ := by
        rw [Finset.sum_add_distrib, add_comm, ← Finset.card_filter, ← Finset.card_filter]
        simp [e]

private lemma card_split_three_sharp {α : Type*} [DecidableEq α] (X Y : Finset α) :
    #X = #(X \ Y) + #(X ∩ Y) ∧ #Y = #(Y \ X) + #(X ∩ Y) ∧
      #(X ∪ Y) = #(X \ Y) + #(Y \ X) + #(X ∩ Y) := by
  have h1 := Finset.card_sdiff_add_card_inter X Y
  have h2 := Finset.card_sdiff_add_card_inter Y X
  have h3 := Finset.card_union_add_card_inter X Y
  rw [Finset.inter_comm] at h2
  omega

private lemma franklRodl_sharp_step {n k : ℕ} {ℓ : ℤ} {a₁ b₂ : ℝ}
    (hk : 1 ≤ k) (ha₁ : 1 ≤ a₁) (hb₂_pos : 0 < b₂)
    (ih : ∀ {k' : ℕ} {ℓ' : ℤ}, 1 ≤ k' → ∀ {𝒜' ℬ' : Finset (Finset (Fin n))},
      (∀ A ∈ 𝒜', ∀ B ∈ ℬ', ¬ (ℓ' ≤ (#(A ∩ B) : ℤ) ∧ (#(A ∩ B) : ℤ) < ℓ' + k')) →
      (((#𝒜' : ℝ) * (#ℬ' : ℝ)) / (4 : ℝ) ^ n) ^ 2 ≤
        (7 / 8 + (1 / 8) * a₁) ^ n * a₁ ^ (-(ℓ' + (k' : ℤ) - 1)) +
          (1 / 2 + (1 / 2) * b₂) ^ n * b₂ ^ (-ℓ'))
    {𝒜 ℬ : Finset (Finset (Fin (n + 1)))}
    (hforb : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ (ℓ ≤ (#(A ∩ B) : ℤ) ∧ (#(A ∩ B) : ℤ) < ℓ + k)) :
    (((#𝒜 : ℝ) * (#ℬ : ℝ)) / (4 : ℝ) ^ (n + 1)) ^ 2 ≤
      (7 / 8 + (1 / 8) * a₁) ^ (n + 1) * a₁ ^ (-(ℓ + (k : ℤ) - 1)) +
        (1 / 2 + (1 / 2) * b₂) ^ (n + 1) * b₂ ^ (-ℓ) := by
  have ha₁_pos : 0 < a₁ := lt_of_lt_of_le zero_lt_one ha₁
  let 𝒜₀ := Finset.univ.filter fun A : Finset (Fin n) ↦ A.map Fin.castSuccEmb ∈ 𝒜
  let 𝒜₁ := Finset.univ.filter fun A : Finset (Fin n) ↦
    insert (Fin.last n) (A.map Fin.castSuccEmb) ∈ 𝒜
  let ℬ₀ := Finset.univ.filter fun B : Finset (Fin n) ↦ B.map Fin.castSuccEmb ∈ ℬ
  let ℬ₁ := Finset.univ.filter fun B : Finset (Fin n) ↦
    insert (Fin.last n) (B.map Fin.castSuccEmb) ∈ ℬ
  have h𝒜_card : #𝒜 = #𝒜₀ + #𝒜₁ := card_split_last_sharp 𝒜
  have hℬ_card : #ℬ = #ℬ₀ + #ℬ₁ := card_split_last_sharp ℬ
  rcases card_split_three_sharp 𝒜₀ 𝒜₁ with ⟨h𝒜₀s, h𝒜₁s, h𝒜us⟩
  rcases card_split_three_sharp ℬ₀ ℬ₁ with ⟨hℬ₀s, hℬ₁s, hℬus⟩
  have hci00 (A B : Finset (Fin n)) :
      #(A.map Fin.castSuccEmb ∩ B.map Fin.castSuccEmb) = #(A ∩ B) := by
    rw [← Finset.map_inter, Finset.card_map]
  have hci01 (A B : Finset (Fin n)) :
      #(A.map Fin.castSuccEmb ∩ insert (Fin.last n) (B.map Fin.castSuccEmb)) = #(A ∩ B) := by
    rw [Finset.inter_insert_of_notMem (last_notMem_map_castSucc_sharp A), hci00]
  have hci10 (A B : Finset (Fin n)) :
      #(insert (Fin.last n) (A.map Fin.castSuccEmb) ∩ B.map Fin.castSuccEmb) = #(A ∩ B) := by
    rw [Finset.insert_inter_of_notMem (last_notMem_map_castSucc_sharp B), hci00]
  have hci11 (A B : Finset (Fin n)) :
      #(insert (Fin.last n) (A.map Fin.castSuccEmb) ∩
        insert (Fin.last n) (B.map Fin.castSuccEmb)) = #(A ∩ B) + 1 := by
    rw [← Finset.insert_inter_distrib,
      Finset.card_insert_of_notMem (by
        rw [← Finset.map_inter]; exact last_notMem_map_castSucc_sharp (A ∩ B)), hci00]
  have hf0 : ∀ A ∈ 𝒜₀, ∀ B ∈ ℬ₀ ∪ ℬ₁, ¬ (ℓ ≤ (#(A ∩ B) : ℤ) ∧ (#(A ∩ B) : ℤ) < ℓ + k) := by
    intro A hA B hB
    rcases Finset.mem_union.mp hB with hB₀ | hB₁
    · simpa [hci00] using hforb _ (Finset.mem_filter.mp hA).2 _ (Finset.mem_filter.mp hB₀).2
    · have := hforb _ (Finset.mem_filter.mp hA).2 _ (Finset.mem_filter.mp hB₁).2
      rwa [hci01] at this
  have hf0' : ∀ A ∈ 𝒜₀ ∪ 𝒜₁, ∀ B ∈ ℬ₀, ¬ (ℓ ≤ (#(A ∩ B) : ℤ) ∧ (#(A ∩ B) : ℤ) < ℓ + k) := by
    intro A hA B hB
    rcases Finset.mem_union.mp hA with hA₀ | hA₁
    · simpa [hci00] using hforb _ (Finset.mem_filter.mp hA₀).2 _ (Finset.mem_filter.mp hB).2
    · have := hforb _ (Finset.mem_filter.mp hA₁).2 _ (Finset.mem_filter.mp hB).2
      rwa [hci10] at this
  have hf1 : ∀ A ∈ 𝒜₁, ∀ B ∈ ℬ₁,
      ¬ (ℓ - 1 ≤ (#(A ∩ B) : ℤ) ∧ (#(A ∩ B) : ℤ) < ℓ - 1 + k) := fun A hA B hB hmem ↦
    hforb _ (Finset.mem_filter.mp hA).2 _ (Finset.mem_filter.mp hB).2 (by have := hci11 A B; omega)
  have hf2 : ∀ A ∈ 𝒜₀ ∩ 𝒜₁, ∀ B ∈ ℬ₁,
      ¬ (ℓ - 1 ≤ (#(A ∩ B) : ℤ) ∧ (#(A ∩ B) : ℤ) < ℓ - 1 + ((k + 1 : ℕ) : ℤ)) := by
    intro A hA B hB hmem
    rcases Finset.mem_inter.mp hA with ⟨hA₀, hA₁⟩
    by_cases hlt : (#(A ∩ B) : ℤ) < ℓ
    · exact hf1 A hA₁ B hB ⟨hmem.1, by omega⟩
    · exact hf0 A hA₀ B (Finset.mem_union_right _ hB) ⟨by omega, by omega⟩
  have hf2' : ∀ A ∈ 𝒜₁, ∀ B ∈ ℬ₀ ∩ ℬ₁,
      ¬ (ℓ - 1 ≤ (#(A ∩ B) : ℤ) ∧ (#(A ∩ B) : ℤ) < ℓ - 1 + ((k + 1 : ℕ) : ℤ)) := by
    intro A hA B hB hmem
    rcases Finset.mem_inter.mp hB with ⟨hB₀, hB₁⟩
    by_cases hlt : (#(A ∩ B) : ℤ) < ℓ
    · exact hf1 A hA B hB₁ ⟨hmem.1, by omega⟩
    · exact hf0' A (Finset.mem_union_right _ hA) B hB₀ ⟨by omega, by omega⟩
  have ih0 := ih hk hf0; have ih0' := ih hk hf0'; have ih1 := ih hk hf1
  have ih2 := ih (by omega : 1 ≤ k + 1) hf2; have ih2' := ih (by omega : 1 ≤ k + 1) hf2'
  have hexp_a1 : a₁ ^ (-(ℓ - 1 + (k : ℤ) - 1)) = a₁ ^ (-(ℓ + (k : ℤ) - 1)) * a₁ := by
    rw [show -(ℓ - 1 + (k : ℤ) - 1) = -(ℓ + (k : ℤ) - 1) + 1 by ring, zpow_add_one₀ ha₁_pos.ne']
  have hexp_a2 : a₁ ^ (-(ℓ - 1 + ((k + 1 : ℕ) : ℤ) - 1)) = a₁ ^ (-(ℓ + (k : ℤ) - 1)) := by
    congr 1; push_cast; ring
  have hexp_b : b₂ ^ (-(ℓ - 1)) = b₂ ^ (-ℓ) * b₂ := by
    rw [show -(ℓ - 1) = -ℓ + 1 by ring, zpow_add_one₀ hb₂_pos.ne']
  rw [hexp_a1, hexp_b] at ih1; rw [hexp_a2, hexp_b] at ih2 ih2'
  set a : ℝ := (#(𝒜₀ \ 𝒜₁) : ℝ) / (2 : ℝ) ^ n; set b : ℝ := (#(𝒜₁ \ 𝒜₀) : ℝ) / (2 : ℝ) ^ n
  set c : ℝ := (#(𝒜₀ ∩ 𝒜₁) : ℝ) / (2 : ℝ) ^ n; set u : ℝ := (#(ℬ₀ \ ℬ₁) : ℝ) / (2 : ℝ) ^ n
  set v : ℝ := (#(ℬ₁ \ ℬ₀) : ℝ) / (2 : ℝ) ^ n; set w : ℝ := (#(ℬ₀ ∩ ℬ₁) : ℝ) / (2 : ℝ) ^ n
  have h4eq : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have hS : ((#𝒜 : ℝ) * (#ℬ : ℝ)) / (4 : ℝ) ^ (n + 1) =
      ((a + b + 2 * c) * (u + v + 2 * w)) / 4 := by
    rw [pow_succ, h4eq,
      show (#𝒜 : ℝ) = (#(𝒜₀ \ 𝒜₁) : ℝ) + (#(𝒜₁ \ 𝒜₀) : ℝ) + 2 * (#(𝒜₀ ∩ 𝒜₁) : ℝ) by
        exact_mod_cast (by omega : #𝒜 = #(𝒜₀ \ 𝒜₁) + #(𝒜₁ \ 𝒜₀) + 2 * #(𝒜₀ ∩ 𝒜₁)),
      show (#ℬ : ℝ) = (#(ℬ₀ \ ℬ₁) : ℝ) + (#(ℬ₁ \ ℬ₀) : ℝ) + 2 * (#(ℬ₀ ∩ ℬ₁) : ℝ) by
        exact_mod_cast (by omega : #ℬ = #(ℬ₀ \ ℬ₁) + #(ℬ₁ \ ℬ₀) + 2 * #(ℬ₀ ∩ ℬ₁))]
    simp only [a, b, c, u, v, w]; ring
  have hx0 : ((#𝒜₀ : ℝ) * (#(ℬ₀ ∪ ℬ₁) : ℝ)) / (4 : ℝ) ^ n = (a + c) * (u + v + w) := by
    rw [show (#𝒜₀ : ℝ) = (#(𝒜₀ \ 𝒜₁) : ℝ) + (#(𝒜₀ ∩ 𝒜₁) : ℝ) by exact_mod_cast h𝒜₀s,
      show (#(ℬ₀ ∪ ℬ₁) : ℝ) = (#(ℬ₀ \ ℬ₁) : ℝ) + (#(ℬ₁ \ ℬ₀) : ℝ) + (#(ℬ₀ ∩ ℬ₁) : ℝ) by
        exact_mod_cast hℬus, h4eq]
    simp only [a, c, u, v, w]; ring
  have hx0' : ((#(𝒜₀ ∪ 𝒜₁) : ℝ) * (#ℬ₀ : ℝ)) / (4 : ℝ) ^ n = (a + b + c) * (u + w) := by
    rw [show (#(𝒜₀ ∪ 𝒜₁) : ℝ) = (#(𝒜₀ \ 𝒜₁) : ℝ) + (#(𝒜₁ \ 𝒜₀) : ℝ) + (#(𝒜₀ ∩ 𝒜₁) : ℝ) by
        exact_mod_cast h𝒜us,
      show (#ℬ₀ : ℝ) = (#(ℬ₀ \ ℬ₁) : ℝ) + (#(ℬ₀ ∩ ℬ₁) : ℝ) by exact_mod_cast hℬ₀s, h4eq]
    simp only [a, b, c, u, w]; ring
  have hx1 : ((#𝒜₁ : ℝ) * (#ℬ₁ : ℝ)) / (4 : ℝ) ^ n = (b + c) * (v + w) := by
    rw [show (#𝒜₁ : ℝ) = (#(𝒜₁ \ 𝒜₀) : ℝ) + (#(𝒜₀ ∩ 𝒜₁) : ℝ) by exact_mod_cast h𝒜₁s,
      show (#ℬ₁ : ℝ) = (#(ℬ₁ \ ℬ₀) : ℝ) + (#(ℬ₀ ∩ ℬ₁) : ℝ) by exact_mod_cast hℬ₁s, h4eq]
    simp only [b, c, v, w]; ring
  have hx2 : ((#(𝒜₀ ∩ 𝒜₁) : ℝ) * (#ℬ₁ : ℝ)) / (4 : ℝ) ^ n = c * (v + w) := by
    rw [show (#ℬ₁ : ℝ) = (#(ℬ₁ \ ℬ₀) : ℝ) + (#(ℬ₀ ∩ ℬ₁) : ℝ) by exact_mod_cast hℬ₁s, h4eq]
    simp only [c, v, w]; ring
  have hx2' : ((#𝒜₁ : ℝ) * (#(ℬ₀ ∩ ℬ₁) : ℝ)) / (4 : ℝ) ^ n = (b + c) * w := by
    rw [show (#𝒜₁ : ℝ) = (#(𝒜₁ \ 𝒜₀) : ℝ) + (#(𝒜₀ ∩ 𝒜₁) : ℝ) by exact_mod_cast h𝒜₁s, h4eq]
    simp only [b, c, w]; ring
  rw [hx0] at ih0; rw [hx0'] at ih0'; rw [hx1] at ih1; rw [hx2] at ih2; rw [hx2'] at ih2'
  have h3sq := franklRodl_three_square_ineq (a := a) (b := b) (c := c) (u := u) (v := v) (w := w)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
  set P₁ : ℝ := (7 / 8 + (1 / 8) * a₁) ^ n * a₁ ^ (-(ℓ + (k : ℤ) - 1))
  set P₂ : ℝ := (1 / 2 + (1 / 2) * b₂) ^ n * b₂ ^ (-ℓ)
  have hmul1 : (7 / 8 + (1 / 8) * a₁) ^ n * (a₁ ^ (-(ℓ + (k : ℤ) - 1)) * a₁) = P₁ * a₁ := by
    simp only [P₁]; ring
  have hmul2 : (1 / 2 + (1 / 2) * b₂) ^ n * (b₂ ^ (-ℓ) * b₂) = P₂ * b₂ := by simp only [P₂]; ring
  rw [hmul1, hmul2] at ih1; rw [hmul2] at ih2 ih2'
  have hrhs : (7 / 8 + (1 / 8) * a₁) ^ (n + 1) * a₁ ^ (-(ℓ + (k : ℤ) - 1)) +
      (1 / 2 + (1 / 2) * b₂) ^ (n + 1) * b₂ ^ (-ℓ) =
      (7 / 8) * P₁ + (1 / 8) * (P₁ * a₁) + (1 / 2) * P₂ + (1 / 2) * (P₂ * b₂) := by
    simp only [P₁, P₂, pow_succ]; ring
  rw [hS, hrhs]
  linarith

/-- **Sharp 3-square parametric Frankl–Rödl forbidden-intersection theorem**: for pairs of set
families on `Fin n` avoiding a nonempty contiguous interval `[ℓ, ℓ + k)` of intersection sizes
(`1 ≤ k`), the normalized product squared obeys the sharper `(7 / 8 + (1 / 8) * a₁)` inductive
bound. -/
theorem sq_card_mul_card_div_four_pow_le_sharp {n k : ℕ} {ℓ : ℤ}
    {a₁ b₂ : ℝ} (hk : 1 ≤ k) (ha₁ : 1 ≤ a₁) (hb₂_pos : 0 < b₂) (hb₂_le : b₂ ≤ 1)
    {𝒜 ℬ : Finset (Finset (Fin n))}
    (hforb : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ (ℓ ≤ (#(A ∩ B) : ℤ) ∧ (#(A ∩ B) : ℤ) < ℓ + k)) :
    (((#𝒜 : ℝ) * (#ℬ : ℝ)) / (4 : ℝ) ^ n) ^ 2 ≤
      (7 / 8 + (1 / 8) * a₁) ^ n * a₁ ^ (-(ℓ + (k : ℤ) - 1)) +
        (1 / 2 + (1 / 2) * b₂) ^ n * b₂ ^ (-ℓ) := by
  induction n generalizing k ℓ with
  | zero =>
    have hM₁_nonneg : 0 ≤ a₁ ^ (-(ℓ + (k : ℤ) - 1)) := zpow_nonneg (by linarith) _
    have hM₂_nonneg : 0 ≤ b₂ ^ (-ℓ) := zpow_nonneg hb₂_pos.le _
    simp only [pow_zero, div_one, one_mul]
    by_cases h0 : ℓ ≤ 0 ∧ (0 : ℤ) < ℓ + k
    · have hempty : 𝒜 = ∅ ∨ ℬ = ∅ := by
        by_contra h; push Not at h
        rcases h.1 with ⟨A, hA⟩; rcases h.2 with ⟨B, hB⟩
        have hAB : #(A ∩ B) = 0 :=
          Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x ↦ Fin.elim0 x)
        exact hforb A hA B hB (by rw [hAB, Nat.cast_zero]; exact h0)
      rcases hempty with rfl | rfl <;>
        simpa only [Finset.card_empty, Nat.cast_zero, zero_mul, mul_zero,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
            add_nonneg hM₁_nonneg hM₂_nonneg
    · have h𝒜_le : (#𝒜 : ℝ) ≤ 1 := by
        exact_mod_cast (Finset.card_le_univ 𝒜).trans_eq (by decide : #(Finset.univ :
          Finset (Finset (Fin 0))) = 1)
      have hℬ_le : (#ℬ : ℝ) ≤ 1 := by
        exact_mod_cast (Finset.card_le_univ ℬ).trans_eq (by decide : #(Finset.univ :
          Finset (Finset (Fin 0))) = 1)
      have h0ab : 0 ≤ (#𝒜 : ℝ) * (#ℬ : ℝ) := by positivity
      have hab : (#𝒜 : ℝ) * (#ℬ : ℝ) ≤ 1 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) #𝒜, Nat.cast_nonneg (α := ℝ) #ℬ]
      have hlhs_le : ((#𝒜 : ℝ) * (#ℬ : ℝ)) ^ 2 ≤ 1 := by nlinarith
      rcases (by omega : 0 < ℓ ∨ ℓ + (k : ℤ) ≤ 0) with hℓ_pos | hℓk_nonpos
      · have : (1 : ℝ) ≤ b₂ ^ (-ℓ) := by
          rw [zpow_neg, ← inv_zpow]
          exact one_le_zpow₀ ((one_le_inv₀ hb₂_pos).mpr hb₂_le) hℓ_pos.le
        linarith
      · have : (1 : ℝ) ≤ a₁ ^ (-(ℓ + (k : ℤ) - 1)) := one_le_zpow₀ ha₁ (by omega)
        linarith
  | succ n ih => exact franklRodl_sharp_step hk ha₁ hb₂_pos ih hforb

private lemma sq_card_mul_card_div_four_pow_le_band {n l : ℕ}
    (hl_lo : n ≤ 4 * l) (hl_hi : 3 * l ≤ n)
    {𝒜 ℬ : Finset (Finset (Fin n))} (hforb : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, #(A ∩ B) ≠ l) :
    (((#𝒜 : ℝ) * (#ℬ : ℝ)) / (4 : ℝ) ^ n) ^ 2 ≤ 2 * ((79 / 80 : ℝ) ^ 4) ^ n := by
  have hfr := sq_card_mul_card_div_four_pow_le_sharp (k := 1) (ℓ := (l : ℤ))
    (a₁ := 7 / 3) (b₂ := 1 / 2) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (fun A hA B hB hmem ↦ hforb A hA B hB (by omega))
  have hsimp1 : (7 / 8 + 1 / 8 * (7 / 3 : ℝ)) ^ n * (7 / 3 : ℝ) ^ (-((l : ℤ) + (1 : ℕ) - 1)) =
      (7 / 6 : ℝ) ^ n * (3 / 7 : ℝ) ^ l := by
    rw [show -((l : ℤ) + ((1 : ℕ) : ℤ) - 1) = -(l : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, ← inv_pow]; norm_num
  have hsimp2 : (1 / 2 + 1 / 2 * (1 / 2 : ℝ)) ^ n * (1 / 2 : ℝ) ^ (-(l : ℤ)) =
      (3 / 4 : ℝ) ^ n * (2 : ℝ) ^ l := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]; norm_num
  have hT1 : (7 / 6 : ℝ) ^ n * (3 / 7 : ℝ) ^ l ≤ ((79 / 80 : ℝ) ^ 4) ^ n := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm n 4, mul_comm l 4]
    calc (7 / 6 : ℝ) ^ (4 * n) * (3 / 7 : ℝ) ^ (4 * l)
        ≤ (7 / 6 : ℝ) ^ (4 * n) * (3 / 7 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hl_lo) (by positivity)
      _ = ((7 / 6 : ℝ) ^ 4 * (3 / 7 : ℝ)) ^ n := by rw [mul_pow, ← pow_mul]
      _ ≤ ((79 / 80 : ℝ) ^ 16) ^ n := pow_le_pow_left₀ (by positivity) (by norm_num) n
      _ = (79 / 80 : ℝ) ^ (4 * (4 * n)) := by rw [← pow_mul]; congr 1; ring
  have hT2 : (3 / 4 : ℝ) ^ n * (2 : ℝ) ^ l ≤ ((79 / 80 : ℝ) ^ 4) ^ n := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm n 3, mul_comm l 3]
    calc (3 / 4 : ℝ) ^ (3 * n) * (2 : ℝ) ^ (3 * l)
        ≤ (3 / 4 : ℝ) ^ (3 * n) * (2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hl_hi) (by positivity)
      _ = ((3 / 4 : ℝ) ^ 3 * (2 : ℝ)) ^ n := by rw [mul_pow, ← pow_mul]
      _ ≤ ((79 / 80 : ℝ) ^ 12) ^ n := pow_le_pow_left₀ (by positivity) (by norm_num) n
      _ = (79 / 80 : ℝ) ^ (4 * (3 * n)) := by rw [← pow_mul]; congr 1; ring
  rw [hsimp1, hsimp2] at hfr
  linarith

private lemma sum_choose_upper_tail_seven_twelfths (n : ℕ) :
    (∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ 7 * n < 12 * j), (n.choose j : ℝ)) ≤
      (79 / 40 : ℝ) ^ n := by
  let U := (Finset.range (n + 1)).filter fun j ↦ 7 * n < 12 * j
  let S : ℝ := ∑ j ∈ U, (n.choose j : ℝ)
  let q : ℕ := (7 * n) / 12 + 1
  have hS_mul : S * (7 / 5 : ℝ) ^ q ≤ (12 / 5 : ℝ) ^ n := by
    rw [Finset.sum_mul]
    calc ∑ j ∈ U, (n.choose j : ℝ) * (7 / 5 : ℝ) ^ q
        ≤ ∑ j ∈ U, (n.choose j : ℝ) * (7 / 5 : ℝ) ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hq_le : q ≤ j := by
            have := (Finset.mem_filter.mp hj).2
            omega
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) hq_le) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (7 / 5 : ℝ) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = (1 + (7 / 5 : ℝ)) ^ n := by
          rw [add_comm 1 (7 / 5 : ℝ), add_pow]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (12 / 5 : ℝ) ^ n := by norm_num
  have h12 : S ^ 12 * (7 / 5 : ℝ) ^ (7 * n) ≤ (12 / 5 : ℝ) ^ (12 * n) := by
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ S * (7 / 5 : ℝ) ^ q) hS_mul 12
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm q 12, mul_comm n 12] at hpow
    have hq12 : 7 * n ≤ 12 * q := by omega
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) hq12) (by positivity)).trans hpow
  refine le_of_pow_le_pow_left₀ (by norm_num : 12 ≠ 0) (by positivity) ?_
  rw [← pow_mul, mul_comm n 12]
  have hdiv : S ^ 12 ≤ ((12 / 5 : ℝ) ^ 12 / (7 / 5 : ℝ) ^ 7) ^ n := by
    rw [div_pow, ← pow_mul, ← pow_mul, le_div_iff₀ (by positivity)]
    exact h12
  exact hdiv.trans (by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) n)

private lemma sum_choose_lower_tail_five_twelfths (n : ℕ) :
    (∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ 12 * j < 5 * n), (n.choose j : ℝ)) ≤
      (79 / 40 : ℝ) ^ n := by
  have heq :
      (∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ 12 * j < 5 * n), (n.choose j : ℝ)) =
      (∑ k ∈ (Finset.range (n + 1)).filter (fun k ↦ 7 * n < 12 * k), (n.choose k : ℝ)) := by
    refine Finset.sum_nbij (fun j ↦ n - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
      dsimp only at h; omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      exact ⟨n - k, by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]; omega,
        by dsimp only; omega⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj; rw [Nat.choose_symm (by omega)]
  rw [heq]
  exact sum_choose_upper_tail_seven_twelfths n

private lemma card_uniform_layer_le_of_symmDiff_ne {m j : ℕ}
    (hj_lo : 6 * (4 * m) ≤ 12 * j) (hj_hi : 12 * j ≤ 7 * (4 * m))
    {ℱ : Finset (Finset (Fin (4 * m)))} (hunif : ∀ A ∈ ℱ, #A = j)
    (hforb : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∆ B) ≠ 2 * m) :
    (#ℱ : ℝ) ≤ (6 / 5 : ℝ) * (79 / 40 : ℝ) ^ (4 * m) := by
  let n : ℕ := 4 * m
  have hinter : ∀ A ∈ ℱ, ∀ B ∈ ℱ, #(A ∩ B) ≠ j - m := by
    intro A hA B hB heq
    have hsd : #(A ∆ B) + 2 * #(A ∩ B) = #A + #B := by
      have h2 := Finset.card_sdiff_add_card_inter A B
      have h3 := Finset.card_sdiff_add_card_inter B A
      rw [Finset.inter_comm] at h3
      rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]; omega
    have hAc := hunif A hA; have hBc := hunif B hB
    exact hforb A hA B hB (by omega)
  have hfr := sq_card_mul_card_div_four_pow_le_band (n := n) (l := j - m)
    (by omega) (by omega) hinter
  have hpow4 : ((#ℱ : ℝ) / (2 : ℝ) ^ n) ^ 4 ≤ ((6 / 5 : ℝ) * (79 / 80 : ℝ) ^ n) ^ 4 := by
    rw [show ((#ℱ : ℝ) / (2 : ℝ) ^ n) ^ 4 = (((#ℱ : ℝ) * (#ℱ : ℝ)) / (4 : ℝ) ^ n) ^ 2 by
      rw [show (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]]; ring]
    refine hfr.trans ?_
    rw [mul_pow, ← pow_mul, mul_comm 4 n, pow_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ (6 / 5 : ℝ) ^ 4) (by positivity)
  have hdiv := le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hpow4
  have hle := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp hdiv
  calc (#ℱ : ℝ) ≤ (6 / 5 : ℝ) * (79 / 80 : ℝ) ^ n * (2 : ℝ) ^ n := hle
    _ = (6 / 5 : ℝ) * ((79 / 80 : ℝ) * 2) ^ n := by rw [mul_assoc, ← mul_pow]
    _ = (6 / 5 : ℝ) * (79 / 40 : ℝ) ^ n := by norm_num

private lemma card_le_linear_mul_pow_of_symmDiff_ne {m : ℕ}
    {S : Finset (Finset (Fin (4 * m)))} (hS : ∀ A ∈ S, ∀ B ∈ S, #(A ∆ B) ≠ 2 * m) :
    (#S : ℝ) ≤ (((4 * m : ℕ) : ℝ) / 5 + 4) * (79 / 40 : ℝ) ^ (4 * m) := by
  let n : ℕ := 4 * m
  have hpart : (#S : ℝ) = ∑ j ∈ Finset.range (n + 1), (#(S.filter fun A ↦ #A = j) : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := Finset.card) (s := S)
      (t := Finset.range (n + 1)) (fun A _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (by simpa [n] using Finset.card_le_univ A)))
  let L := (Finset.range (n + 1)).filter fun j ↦ 12 * j < 5 * n
  let U := (Finset.range (n + 1)).filter fun j ↦ 7 * n < 12 * j
  let M := (Finset.range (n + 1)).filter fun j ↦ 5 * n ≤ 12 * j ∧ 12 * j ≤ 7 * n
  have hsplit :
      ∑ j ∈ Finset.range (n + 1), (#(S.filter fun A ↦ #A = j) : ℝ) =
        (∑ j ∈ L, (#(S.filter fun A ↦ #A = j) : ℝ)) +
        (∑ j ∈ U, (#(S.filter fun A ↦ #A = j) : ℝ)) +
        (∑ j ∈ M, (#(S.filter fun A ↦ #A = j) : ℝ)) := by
    have hLU : Disjoint L U := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hLUM : Disjoint (L ∪ U) M := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
      simp only [Finset.mem_union, Finset.mem_filter, L, U, M] at hj₁ hj₂; omega
    have hunion : Finset.range (n + 1) = (L ∪ U) ∪ M := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, L, U, M]; omega
    rw [hunion, Finset.sum_union hLUM, Finset.sum_union hLU]
  have hlayer_le (j : ℕ) : (#(S.filter fun A ↦ #A = j) : ℝ) ≤ (n.choose j : ℝ) := by
    have hle := Finset.card_le_card (s := S.filter fun A ↦ #A = j)
      (t := (Finset.univ : Finset (Fin n)).powersetCard j) fun A hA ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hA).2⟩
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hle; exact_mod_cast hle
  have hL_le : ∑ j ∈ L, (#(S.filter fun A ↦ #A = j) : ℝ) ≤ (79 / 40 : ℝ) ^ n :=
    (Finset.sum_le_sum fun j _ ↦ hlayer_le j).trans (sum_choose_lower_tail_five_twelfths n)
  have hU_le : ∑ j ∈ U, (#(S.filter fun A ↦ #A = j) : ℝ) ≤ (79 / 40 : ℝ) ^ n :=
    (Finset.sum_le_sum fun j _ ↦ hlayer_le j).trans (sum_choose_upper_tail_seven_twelfths n)
  have hM_each : ∀ j ∈ M, (#(S.filter fun A ↦ #A = j) : ℝ) ≤ (6 / 5 : ℝ) * (79 / 40 : ℝ) ^ n := by
    intro j hj
    have hjM : 5 * n ≤ 12 * j ∧ 12 * j ≤ 7 * n := (Finset.mem_filter.mp hj).2
    let Sj := S.filter fun A ↦ #A = j
    by_cases hmid : 6 * n ≤ 12 * j
    · exact card_uniform_layer_le_of_symmDiff_ne hmid hjM.2
        (fun A hA ↦ (Finset.mem_filter.mp hA).2)
        (fun A hA B hB ↦ hS A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
    · let Sj' := Sj.image (fun A : Finset (Fin (4 * m)) ↦ Aᶜ)
      have hcard' : #Sj' = #Sj :=
        Finset.card_image_of_injective Sj fun A B hAB ↦ compl_injective hAB
      rw [← hcard']
      refine card_uniform_layer_le_of_symmDiff_ne (j := n - j) (by omega) (by omega) ?_ ?_
      · intro A' hA'
        rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
        rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_filter.mp hA).2]
      · intro A' hA' B' hB'
        rcases Finset.mem_image.mp hA' with ⟨A, hA, rfl⟩
        rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
        have hcs : Aᶜ ∆ Bᶜ = A ∆ B := by
          ext x; simp only [Finset.mem_symmDiff, Finset.mem_compl]; tauto
        rw [hcs]
        exact hS A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1
  have hM_card : 6 * #M ≤ n + 6 := by
    have hsub : M ⊆ Finset.Ico ((5 * n + 11) / 12) ((7 * n) / 12 + 1) := by
      intro j hj
      have hjM := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_Ico]; omega
    have hle := (Finset.card_le_card hsub).trans_eq (Nat.card_Ico _ _)
    omega
  have hM_le :
      ∑ j ∈ M, (#(S.filter fun A ↦ #A = j) : ℝ) ≤
        (((n : ℝ) + 6) / 5) * (79 / 40 : ℝ) ^ n := by
    calc ∑ j ∈ M, (#(S.filter fun A ↦ #A = j) : ℝ)
        ≤ ∑ _j ∈ M, ((6 / 5 : ℝ) * (79 / 40 : ℝ) ^ n) := Finset.sum_le_sum hM_each
      _ = (#M : ℝ) * ((6 / 5 : ℝ) * (79 / 40 : ℝ) ^ n) := by simp
      _ = ((6 * (#M : ℝ)) / 5) * (79 / 40 : ℝ) ^ n := by ring
      _ ≤ (((n : ℝ) + 6) / 5) * (79 / 40 : ℝ) ^ n := by
          gcongr; exact_mod_cast hM_card
  have hpow_nn : (0 : ℝ) ≤ (79 / 40 : ℝ) ^ n := by positivity
  rw [hpart, hsplit]
  linarith

private lemma linear_mul_pow_le_large {d : ℕ} (hd : 920 ≤ d) :
    ((d : ℝ) / 5 + 4) * (79 / 40 : ℝ) ^ d ≤ (199 / 100 : ℝ) ^ d := by
  have hstep92 : (2 : ℝ) ≤ (398 / 395 : ℝ) ^ 92 := by
    have h23 : (119 / 100 : ℝ) ≤ (398 / 395 : ℝ) ^ 23 := by norm_num
    have h4 : (2 : ℝ) ≤ (119 / 100 : ℝ) ^ 4 := by norm_num
    calc (2 : ℝ) ≤ (119 / 100 : ℝ) ^ 4 := h4
      _ ≤ ((398 / 395 : ℝ) ^ 23) ^ 4 := pow_le_pow_left₀ (by norm_num) h23 4
      _ = (398 / 395 : ℝ) ^ 92 := by rw [← pow_mul]
  have h2pow : ∀ q : ℕ, 10 ≤ q → 20 * (q + 2) ≤ 2 ^ q := by
    intro q hq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
    induction k with
    | zero => norm_num
    | succ k ih =>
      have h1 : 2 ^ (k + 1 + 10) = 2 * 2 ^ (k + 10) := by
        rw [show k + 1 + 10 = (k + 10) + 1 by omega, pow_succ, mul_comm]
      omega
  let q : ℕ := d / 92
  have hq10 : 10 ≤ q := by omega
  have hlin : (d : ℝ) / 5 + 4 ≤ (2 : ℝ) ^ q := by
    have h1 : (d : ℝ) ≤ 92 * ((q : ℝ) + 1) := by exact_mod_cast (by omega : d ≤ 92 * (q + 1))
    have h2 : (20 * ((q : ℝ) + 2)) ≤ (2 : ℝ) ^ q := by exact_mod_cast h2pow q hq10
    linarith
  have hexp : (2 : ℝ) ^ q ≤ (398 / 395 : ℝ) ^ d := by
    calc (2 : ℝ) ^ q ≤ ((398 / 395 : ℝ) ^ 92) ^ q := pow_le_pow_left₀ (by norm_num) hstep92 q
      _ = (398 / 395 : ℝ) ^ (92 * q) := by rw [← pow_mul]
      _ ≤ (398 / 395 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (by omega : 92 * q ≤ d)
  calc ((d : ℝ) / 5 + 4) * (79 / 40 : ℝ) ^ d
      ≤ (398 / 395 : ℝ) ^ d * (79 / 40 : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right (hlin.trans hexp) (by positivity)
    _ = ((398 / 395 : ℝ) * (79 / 40 : ℝ)) ^ d := by rw [← mul_pow]
    _ = (199 / 100 : ℝ) ^ d := by norm_num

private lemma two_pow_div_le_small {d : ℕ} (hd4 : 4 ≤ d) (hd920 : d < 920) :
    (2 : ℝ) ^ d / (d : ℝ) ≤ (199 / 100 : ℝ) ^ d := by
  have h100 : (200 / 199 : ℝ) ^ 100 ≤ 17 / 10 := by
    have h25 : (200 / 199 : ℝ) ^ 25 ≤ 114 / 100 := by norm_num
    calc (200 / 199 : ℝ) ^ 100 = ((200 / 199 : ℝ) ^ 25) ^ 4 := by rw [← pow_mul]
      _ ≤ (114 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h25 4
      _ ≤ 17 / 10 := by norm_num
  have hpow_le_d : (200 / 199 : ℝ) ^ d ≤ (d : ℝ) := by
    by_cases h1 : d ≤ 100
    · calc (200 / 199 : ℝ) ^ d ≤ (200 / 199 : ℝ) ^ 100 := pow_le_pow_right₀ (by norm_num) h1
        _ ≤ 17 / 10 := h100
        _ ≤ (d : ℝ) := by
            have hd4r : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
            linarith
    · by_cases h2 : d ≤ 400
      · calc (200 / 199 : ℝ) ^ d ≤ (200 / 199 : ℝ) ^ 400 := pow_le_pow_right₀ (by norm_num) h2
          _ = ((200 / 199 : ℝ) ^ 100) ^ 4 := by rw [← pow_mul]
          _ ≤ (17 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h100 4
          _ ≤ 100 := by norm_num
          _ ≤ (d : ℝ) := by exact_mod_cast (by omega : 100 ≤ d)
      · calc (200 / 199 : ℝ) ^ d ≤ (200 / 199 : ℝ) ^ 1000 :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          _ = ((200 / 199 : ℝ) ^ 100) ^ 10 := by rw [← pow_mul]
          _ ≤ (17 / 10 : ℝ) ^ 10 := pow_le_pow_left₀ (by positivity) h100 10
          _ ≤ 400 := by norm_num
          _ ≤ (d : ℝ) := by exact_mod_cast (by omega : 400 ≤ d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [div_le_iff₀ hd_pos]
  calc (2 : ℝ) ^ d = ((199 / 100 : ℝ) * (200 / 199 : ℝ)) ^ d := by norm_num
    _ = (199 / 100 : ℝ) ^ d * (200 / 199 : ℝ) ^ d := mul_pow _ _ _
    _ ≤ (199 / 100 : ℝ) ^ d * (d : ℝ) :=
        mul_le_mul_of_nonneg_left hpow_le_d (by positivity)

/-- **Explicit Frankl–Rödl forbidden symmetric-difference bound**: for every `m ≥ 1`, any family
of subsets of `Fin (4 * m)` with no pair at symmetric-difference cardinality `2 * m` has size at
most `(199 / 100 : ℝ) ^ (4 * m)`. -/
theorem card_le_pow_of_forall_card_symmDiff_ne_two_mul {m : ℕ} (hm : 0 < m)
    {S : Finset (Finset (Fin (4 * m)))} (hS : ∀ A ∈ S, ∀ B ∈ S, #(A ∆ B) ≠ 2 * m) :
    (#S : ℝ) ≤ (199 / 100 : ℝ) ^ (4 * m) := by
  by_cases hlarge : 920 ≤ 4 * m
  · exact (card_le_linear_mul_pow_of_symmDiff_ne hS).trans (linear_mul_pow_le_large hlarge)
  · let toVec : Finset (Fin (4 * m)) → (Fin (4 * m) → Bool) := fun A i ↦ decide (i ∈ A)
    have htoVec_inj : Function.Injective toVec := fun A B hAB ↦ by
      ext i
      have hi := congr_fun hAB i
      simpa [toVec] using hi
    let I : Finset (Fin (4 * m) → Bool) := S.image toVec
    have hI_indep : (SimpleGraph.orthogonalityGraph (4 * m)).IsIndepSet
        (I : Set (Fin (4 * m) → Bool)) := by
      intro u hu v hv huv hadj
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨B, hB, rfl⟩
      have hhd : hammingDist (toVec A) (toVec B) = #(A ∆ B) := by
        simp only [hammingDist, toVec]
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff]
        by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> simp [hiA, hiB]
      rw [SimpleGraph.orthogonalityGraph_adj, hhd] at hadj
      exact hS A hA B hB (by omega)
    have hcard_le : #S ≤ (SimpleGraph.orthogonalityGraph (4 * m)).indepNum := by
      rw [← Finset.card_image_of_injective S htoVec_inj]
      exact hI_indep.card_le_indepNum
    have hhoff := SimpleGraph.indepNum_orthogonalityGraph_le_div (d := 4 * m) (by omega) ⟨m, rfl⟩
    have hmul : (4 * m) * #S ≤ 2 ^ (4 * m) := (Nat.mul_le_mul_left _ hcard_le).trans hhoff
    have hdiv : (#S : ℝ) ≤ (2 : ℝ) ^ (4 * m) / ((4 * m : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < 4 * m) : (0 : ℝ) < ((4 * m : ℕ) : ℝ))]
      rw [mul_comm]
      exact_mod_cast hmul
    exact hdiv.trans (two_pow_div_le_small (by omega) (by omega))

end Finset

/-! ### Part 3: Explicit Bounds and Concrete Witnesses for `SimpleGraph.orthogonalityGraph` -/

namespace SimpleGraph

/-- **Explicit exponential independence-number bound for `Ω(d)`**: for every positive multiple `d`
of `4`, `((orthogonalityGraph d).indepNum : ℝ) ≤ (199 / 100 : ℝ) ^ d`. -/
theorem indepNum_orthogonalityGraph_le_pow {d : ℕ} (hd : 0 < d) (h4 : 4 ∣ d) :
    ((orthogonalityGraph d).indepNum : ℝ) ≤ (199 / 100 : ℝ) ^ d := by
  rcases h4 with ⟨m, rfl⟩
  obtain ⟨I, hI⟩ := (orthogonalityGraph (4 * m)).exists_isNIndepSet_indepNum
  let S : Finset (Finset (Fin (4 * m))) := I.image (boolEquivFinset (4 * m))
  have hScard : #S = (orthogonalityGraph (4 * m)).indepNum := by
    rw [Finset.card_image_of_injective _ (boolEquivFinset (4 * m)).injective, hI.card_eq]
  rw [← hScard]
  refine Finset.card_le_pow_of_forall_card_symmDiff_ne_two_mul (by omega : 0 < m) fun A hA B hB ↦ ?_
  rcases Finset.mem_image.mp hA with ⟨u, hu, rfl⟩
  rcases Finset.mem_image.mp hB with ⟨v, hv, rfl⟩
  have hsd : #(boolEquivFinset (4 * m) u ∆ boolEquivFinset (4 * m) v) = hammingDist u v := by
    have heq : boolEquivFinset (4 * m) u ∆ boolEquivFinset (4 * m) v =
        Finset.univ.filter fun i : Fin (4 * m) ↦ u i ≠ v i := by
      ext i
      simp only [Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and,
        boolEquivFinset, Equiv.coe_fn_mk]
      cases u i <;> cases v i <;> decide
    rw [heq]; rfl
  rw [hsd]
  by_cases huv : u = v
  · subst huv; simp; omega
  · exact fun hdist ↦ hI.1 hu hv huv ⟨huv, by omega⟩

/-- **Explicit exponential chromatic-number lower bound for `Ω(d)`**: for every positive multiple
`d` of `4`, `(200 / 199 : ℝ) ^ d ≤ ((orthogonalityGraph d).chromaticNumber.toNat : ℝ)`. -/
theorem chromaticNumber_orthogonalityGraph_ge_pow {d : ℕ} (hd : 0 < d) (h4 : 4 ∣ d) :
    (200 / 199 : ℝ) ^ d ≤ ((orthogonalityGraph d).chromaticNumber.toNat : ℝ) := by
  let G := orthogonalityGraph d
  have hne_top : G.chromaticNumber ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) G.colorable_of_fintype.chromaticNumber_le
  have hcol : G.Colorable G.chromaticNumber.toNat := by
    rw [← chromaticNumber_le_iff_colorable, ENat.natCast_toNat hne_top]
  obtain ⟨c⟩ := hcol
  have hcard_nat : 2 ^ d ≤ G.chromaticNumber.toNat * G.indepNum := by
    calc 2 ^ d = Fintype.card (Fin d → Bool) := by
          simp [Fintype.card_fin, Fintype.card_bool]
      _ = ∑ a : Fin G.chromaticNumber.toNat,
            #(Finset.univ.filter fun v : Fin d → Bool ↦ c v = a) := by
          simpa using Finset.card_eq_sum_card_fiberwise (f := fun v ↦ c v)
            (s := (Finset.univ : Finset (Fin d → Bool)))
            (t := (Finset.univ : Finset (Fin G.chromaticNumber.toNat)))
            (fun _ _ ↦ Finset.mem_univ _)
      _ ≤ ∑ _a : Fin G.chromaticNumber.toNat, G.indepNum := Finset.sum_le_sum fun a _ ↦
          IsIndepSet.card_le_indepNum fun u hu v hv _ hadj ↦ c.valid hadj
            ((Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2.trans
              (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2.symm)
      _ = G.chromaticNumber.toNat * G.indepNum := by simp
  have hcard : (2 : ℝ) ^ d ≤ (G.chromaticNumber.toNat : ℝ) * (G.indepNum : ℝ) := by
    exact_mod_cast hcard_nat
  have hind := indepNum_orthogonalityGraph_le_pow hd h4
  have hle : (2 : ℝ) ^ d ≤ (G.chromaticNumber.toNat : ℝ) * (199 / 100 : ℝ) ^ d :=
    hcard.trans (mul_le_mul_of_nonneg_left hind (Nat.cast_nonneg _))
  rw [show (200 / 199 : ℝ) = 2 / (199 / 100) by norm_num, div_pow, div_le_iff₀ (by positivity)]
  linarith

/-- Non-degenerate concrete witness: the complex orthogonal rank of `Ω(4)` is `4`. -/
theorem orthogonalRank_orthogonalityGraph_four : (orthogonalityGraph 4).orthogonalRank = 4 :=
  orthogonalRank_orthogonalityGraph (by norm_num) (by norm_num)

/-- Non-degenerate concrete witness: the independence number of `Ω(4)` equals `4`, attaining
equality in the Hoffman bound `4 * α(Ω(4)) ≤ 2 ^ 4`. -/
theorem indepNum_orthogonalityGraph_four : (orthogonalityGraph 4).indepNum = 4 := by
  refine le_antisymm ?_ ?_
  · have h := indepNum_orthogonalityGraph_le_div (by norm_num : 0 < 4) (by norm_num : 4 ∣ 4)
    omega
  · let t : Finset (Fin 4 → Bool) :=
      {fun _ ↦ false, fun _ ↦ true, fun i ↦ decide (i.val = 0), fun i ↦ decide (i.val ≠ 0)}
    have ht : (orthogonalityGraph 4).IsIndepSet (t : Set (Fin 4 → Bool)) := by
      have hdec : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ¬ (orthogonalityGraph 4).Adj x y := by decide
      exact fun x hx y hy hxy ↦ hdec x hx y hy hxy
    simpa [show #t = 4 by decide] using ht.card_le_indepNum

end SimpleGraph
