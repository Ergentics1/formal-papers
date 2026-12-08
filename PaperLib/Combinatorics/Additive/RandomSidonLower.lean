module

public import PaperLib.Combinatorics.Additive.SidonSubset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subcritical Lower-Tail Bound for Random Sidon Subsets

This module establishes the subcritical Kohayakawa--Lee--Rödl lower-tail bound for the maximum
additive Sidon subset cardinality `Finset.maxAddSidonCard` of a uniformly random `m`-element subset
of `{1, ..., n}` when `m ~ n ^ a` with `1 / 3 ≤ a`, together with its supporting combinatorial
lemmas.

## Main declarations

* `PaperLib.Combinatorics.Additive.choose_sub_mul_pow_le`: binomial ratio inequality for
  `r ≤ k ≤ n`.
* `Finset.powersetCard_filter_mono_le`: monotonicity of downward-closed slice densities.
* `Nat.card_le_maxAddSidonCard_add_nonSidon`: deterministic Sidon deletion bound
  `#S ≤ S.maxAddSidonCard + #Q₄(S) + #Q₃(S)`.
* `Nat.tendsto_random_addSidon_lower_subcritical`: subcritical lower-tail convergence to `0`.
* `Nat.card_le_maxAddSidonCard_add_nonSidon_witness`, `Finset.powersetCard_filter_mono_le_witness`:
  concrete non-degenerate witnesses on `Finset.Icc 1 4`.
-/

@[expose] public section

open scoped Topology

/-! ### 1. Binomial Ratio Inequality -/

private lemma choose_sub_mul_pow_le_nat {r k n : ℕ} (hrk : r ≤ k) (hkn : k ≤ n) :
    (n - r).choose (k - r) * n ^ r ≤ k ^ r * n.choose k := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrk' : r ≤ k := Nat.le_of_succ_le hrk
    have hih := ih hrk'
    have hnr_pos : 0 < n - r := by omega
    have hchoose : (n - r) * (n - (r + 1)).choose (k - (r + 1)) =
        (k - r) * (n - r).choose (k - r) := by
      rw [(by omega : n - r = (n - (r + 1)) + 1), (by omega : k - r = (k - (r + 1)) + 1),
        Nat.add_one_mul_choose_eq, mul_comm]
    have hmul_le : (k - r) * n ≤ k * (n - r) := by zify [hrk', hrk'.trans hkn]; nlinarith
    have hstep : (n - r) * ((n - (r + 1)).choose (k - (r + 1)) * n ^ (r + 1)) ≤
        (n - r) * (k ^ (r + 1) * n.choose k) := by
      calc
        (n - r) * ((n - (r + 1)).choose (k - (r + 1)) * n ^ (r + 1))
            = ((k - r) * n) * ((n - r).choose (k - r) * n ^ r) := by rw [← mul_assoc, hchoose]; ring
        _ ≤ (k * (n - r)) * (k ^ r * n.choose k) := Nat.mul_le_mul hmul_le hih
        _ = (n - r) * (k ^ (r + 1) * n.choose k) := by ring
    exact Nat.le_of_mul_le_mul_left hstep hnr_pos

/-- Binomial ratio inequality: for natural numbers `r ≤ k ≤ n`,
`((n - r).choose (k - r) : ℝ) * (n : ℝ) ^ r ≤ (k : ℝ) ^ r * (n.choose k : ℝ)`. -/
theorem PaperLib.Combinatorics.Additive.choose_sub_mul_pow_le {r k n : ℕ}
    (hrk : r ≤ k) (hkn : k ≤ n) :
    ((n - r).choose (k - r) : ℝ) * (n : ℝ) ^ r ≤ (k : ℝ) ^ r * (n.choose k : ℝ) := by
  exact_mod_cast choose_sub_mul_pow_le_nat hrk hkn

/-! ### 2. Monotonicity of Downward-Closed Slice Densities -/

section SliceDensity

open Finset

private lemma card_filter_subset_powersetCard {α : Type*} [DecidableEq α]
    {A E : Finset α} (hEA : E ⊆ A) {k : ℕ} (hk : #E ≤ k) :
    #((A.powersetCard k).filter (E ⊆ ·)) = (#A - #E).choose (k - #E) := by
  classical
  have himg : (A.powersetCard k).filter (E ⊆ ·) =
      ((A \ E).powersetCard (k - #E)).image (E ∪ ·) := by
    ext B; simp only [mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨hBA, hBk⟩, hEB⟩
      refine ⟨B \ E, ⟨sdiff_subset_sdiff hBA Subset.rfl, ?_⟩, union_sdiff_of_subset hEB⟩
      rw [card_sdiff_of_subset hEB, hBk]
    · rintro ⟨C, ⟨hCAE, hCk⟩, rfl⟩
      have hdisj : Disjoint E C := disjoint_of_subset_right hCAE disjoint_sdiff_self_right
      refine ⟨⟨union_subset hEA (hCAE.trans sdiff_subset), ?_⟩, subset_union_left⟩
      rw [card_union_of_disjoint hdisj, hCk]; omega
  have hinj : Set.InjOn (E ∪ ·) ((A \ E).powersetCard (k - #E) : Set (Finset α)) := by
    intro C₁ hC₁ C₂ hC₂ hEq
    rw [mem_coe, mem_powersetCard] at hC₁ hC₂
    have hd₁ : Disjoint E C₁ := disjoint_of_subset_right hC₁.1 disjoint_sdiff_self_right
    have hd₂ : Disjoint E C₂ := disjoint_of_subset_right hC₂.1 disjoint_sdiff_self_right
    dsimp only at hEq
    rw [← (by rw [union_sdiff_left, hd₁.symm.sdiff_eq_left] : (E ∪ C₁) \ E = C₁), hEq,
      union_sdiff_left, hd₂.symm.sdiff_eq_left]
  rw [himg, card_image_of_injOn hinj, card_powersetCard, card_sdiff_of_subset hEA]

/-- Monotonicity of downward-closed slice densities: if `P` is downward closed on finite sets
and `k ≤ m ≤ #A`, then the fraction of `m`-element subsets of `A` satisfying `P` is at most
the fraction of `k`-element subsets of `A` satisfying `P`. -/
theorem Finset.powersetCard_filter_mono_le {α : Type*} (A : Finset α)
    (P : Finset α → Prop) [DecidablePred P]
    (hP : ∀ ⦃S B : Finset α⦄, S ⊆ B → P B → P S)
    {k m : ℕ} (hkm : k ≤ m) (hmA : m ≤ #A) :
    (#((A.powersetCard m).filter P) : ℝ) / ((#A).choose m : ℝ) ≤
      (#((A.powersetCard k).filter P) : ℝ) / ((#A).choose k : ℝ) := by
  classical
  set Fm := (A.powersetCard m).filter P
  set Fk := (A.powersetCard k).filter P
  have hdouble : #Fm * m.choose k ≤ #Fk * (#A - k).choose (m - k) := by
    calc
      #Fm * m.choose k = ∑ B ∈ Fm, #(B.powersetCard k) := by
            rw [eq_comm]
            refine (sum_eq_card_nsmul fun B hB ↦ ?_).trans (smul_eq_mul _ _)
            rw [card_powersetCard, (mem_powersetCard.mp (mem_filter.mp hB).1).2]
      _ = ∑ B ∈ Fm, ∑ S ∈ Fk, (if S ⊆ B then 1 else 0) := by
            refine sum_congr rfl fun B hB ↦ ?_
            obtain ⟨hBA, hPB⟩ := mem_filter.mp hB
            have hfilter : B.powersetCard k = Fk.filter (· ⊆ B) := by
              ext S; simp only [Fk, mem_powersetCard, mem_filter]
              exact ⟨fun ⟨hSB, hSk⟩ ↦
                  ⟨⟨⟨hSB.trans (mem_powersetCard.mp hBA).1, hSk⟩, hP hSB hPB⟩, hSB⟩,
                fun ⟨⟨⟨_, hSk⟩, _⟩, hSB⟩ ↦ ⟨hSB, hSk⟩⟩
            rw [hfilter, card_filter]
      _ = ∑ S ∈ Fk, ∑ B ∈ Fm, (if S ⊆ B then 1 else 0) := sum_comm
      _ ≤ ∑ S ∈ Fk, ∑ B ∈ A.powersetCard m, (if S ⊆ B then 1 else 0) :=
            sum_le_sum fun S _ ↦
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ Nat.zero_le _)
      _ = #Fk * (#A - k).choose (m - k) := by
            refine (sum_eq_card_nsmul fun S hS ↦ ?_).trans (smul_eq_mul _ _)
            obtain ⟨hSA, hSk⟩ := mem_powersetCard.mp (mem_filter.mp hS).1
            rw [← card_filter, card_filter_subset_powersetCard hSA (hSk ▸ hkm), hSk]
  have hnat : #Fm * (#A).choose k ≤ #Fk * (#A).choose m := by
    have hmul : (#Fm * (#A).choose k) * m.choose k ≤ (#Fk * (#A).choose m) * m.choose k := calc
      (#Fm * (#A).choose k) * m.choose k = (#Fm * m.choose k) * (#A).choose k := by ring
      _ ≤ (#Fk * (#A - k).choose (m - k)) * (#A).choose k := Nat.mul_le_mul_right _ hdouble
      _ = #Fk * ((#A).choose k * (#A - k).choose (m - k)) := by ring
      _ = (#Fk * (#A).choose m) * m.choose k := by rw [← Nat.choose_mul hkm]; ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.choose_pos hkm)
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hmA))
    (Nat.cast_pos.mpr (Nat.choose_pos (hkm.trans hmA)))]
  exact_mod_cast hnat

/-! ### 3. Deterministic Sidon Deletion Bound -/

/-- Local decidability instance for non-trivial additive $4$-tuples. -/
local instance instDecidableRandomSidonFour :
    DecidablePred fun e : Finset ℕ ↦ ∃ a b c d : ℕ, ({a, b, c, d} : Finset ℕ) = e ∧ a + b = c + d :=
  fun e ↦ decidable_of_iff'
    (∃ a ∈ e, ∃ b ∈ e, ∃ c ∈ e, ∃ d ∈ e, ({a, b, c, d} : Finset ℕ) = e ∧ a + b = c + d)
    ⟨fun ⟨a, b, c, d, he, hsum⟩ ↦
      ⟨a, he ▸ by simp, b, he ▸ by simp, c, he ▸ by simp, d, he ▸ by simp, he, hsum⟩,
      fun ⟨a, _, b, _, c, _, d, _, he, hsum⟩ ↦ ⟨a, b, c, d, he, hsum⟩⟩

/-- Local decidability instance for non-trivial additive $3$-tuples. -/
local instance instDecidableRandomSidonThree :
    DecidablePred fun t : Finset ℕ ↦ ∃ a b c : ℕ, ({a, b, c} : Finset ℕ) = t ∧ 2 * a = b + c :=
  fun t ↦ decidable_of_iff'
    (∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, ({a, b, c} : Finset ℕ) = t ∧ 2 * a = b + c)
    ⟨fun ⟨a, b, c, ht, hsum⟩ ↦
      ⟨a, ht ▸ by simp, b, ht ▸ by simp, c, ht ▸ by simp, ht, hsum⟩,
      fun ⟨a, _, b, _, c, _, ht, hsum⟩ ↦ ⟨a, b, c, ht, hsum⟩⟩

private def nonSidonFour (S : Finset ℕ) : Finset (Finset ℕ) :=
  (S.powersetCard 4).filter fun e ↦ ∃ a b c d : ℕ, ({a, b, c, d} : Finset ℕ) = e ∧ a + b = c + d

private def nonSidonThree (S : Finset ℕ) : Finset (Finset ℕ) :=
  (S.powersetCard 3).filter fun t ↦ ∃ a b c : ℕ, ({a, b, c} : Finset ℕ) = t ∧ 2 * a = b + c

private def pickElem (A : Finset ℕ) : ℕ := if h : A.Nonempty then A.min' h else 0

private lemma pickElem_mem {A : Finset ℕ} (hA : A.Nonempty) : pickElem A ∈ A := by
  simp only [pickElem, hA, ↓reduceDIte]; exact Finset.min'_mem A hA

private lemma mem_nonSidonThree_of_eq {S : Finset ℕ} {a b c : ℕ}
    (hsub : ({a, b, c} : Finset ℕ) ⊆ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsum : 2 * a = b + c) : ({a, b, c} : Finset ℕ) ∈ nonSidonThree S := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, ?_⟩, a, b, c, rfl, hsum⟩
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

/-- Deterministic Sidon deletion bound: every finite set `S : Finset ℕ` satisfies
`#S ≤ S.maxAddSidonCard + #Q₄(S) + #Q₃(S)`, where `Q₄(S)` and `Q₃(S)` are the collections of
4-element and 3-element subsets of `S` witnessing a non-trivial additive relation. -/
theorem Nat.card_le_maxAddSidonCard_add_nonSidon (S : Finset ℕ) :
    #S ≤ S.maxAddSidonCard +
      #((S.powersetCard 4).filter fun e ↦
        ∃ a b c d : ℕ, ({a, b, c, d} : Finset ℕ) = e ∧ a + b = c + d) +
      #((S.powersetCard 3).filter fun t ↦
        ∃ a b c : ℕ, ({a, b, c} : Finset ℕ) = t ∧ 2 * a = b + c) := by
  change #S ≤ S.maxAddSidonCard + #(nonSidonFour S) + #(nonSidonThree S)
  set R4 : Finset ℕ := (nonSidonFour S).image pickElem
  set R3 : Finset ℕ := (nonSidonThree S).image pickElem
  set S' : Finset ℕ := S \ (R4 ∪ R3)
  have hSidon : Set.IsAddSidon (S' : Set ℕ) := by
    intro x hx y hy z hz w hw hsum
    by_contra hneq
    rw [Finset.mem_coe] at hx hy hz hw
    let T : Finset ℕ := {x, y, z, w}
    have hTS' : T ⊆ S' := fun u hu ↦ by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    have hTS : T ⊆ S := hTS'.trans Finset.sdiff_subset
    have hnotR : ∀ u ∈ T, u ∉ R4 ∧ u ∉ R3 := fun u hu ↦ by
      have hu' := (Finset.mem_sdiff.mp (hTS' hu)).2
      exact ⟨fun h ↦ hu' (Finset.mem_union_left R3 h), fun h ↦ hu' (Finset.mem_union_right R4 h)⟩
    by_cases hxy : x = y <;> by_cases hzw : z = w
    · omega
    · have hTeq : T = {x, z, w} := by
        ext u; simp only [T, Finset.mem_insert, Finset.mem_singleton, hxy]; tauto
      have hTQ3 : T ∈ nonSidonThree S := hTeq ▸
        mem_nonSidonThree_of_eq (hTeq ▸ hTS) (by omega) (by omega) hzw (by omega)
      exact (hnotR (pickElem T) (pickElem_mem ⟨x, by simp [T]⟩)).2 (Finset.mem_image_of_mem _ hTQ3)
    · have hTeq : T = {z, x, y} := by
        ext u; simp only [T, Finset.mem_insert, Finset.mem_singleton, hzw]; tauto
      have hTQ3 : T ∈ nonSidonThree S := hTeq ▸
        mem_nonSidonThree_of_eq (hTeq ▸ hTS) (by omega) (by omega) hxy (by omega)
      exact (hnotR (pickElem T) (pickElem_mem ⟨x, by simp [T]⟩)).2 (Finset.mem_image_of_mem _ hTQ3)
    · have hTcard : #T = 4 := by
        simp only [T]
        rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
      have hTQ4 : T ∈ nonSidonFour S :=
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hTS, hTcard⟩, x, y, z, w, rfl, hsum⟩
      exact (hnotR (pickElem T) (pickElem_mem ⟨x, by simp [T]⟩)).1 (Finset.mem_image_of_mem _ hTQ4)
  have hS'_le : #S' ≤ S.maxAddSidonCard :=
    Finset.card_le_maxAddSidonCard Finset.sdiff_subset hSidon
  have hsub_union : S ⊆ S' ∪ (R4 ∪ R3) := fun x hx ↦ by
    by_cases hxR : x ∈ R4 ∪ R3
    · exact Finset.mem_union_right _ hxR
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxR⟩)
  have hS_le : #S ≤ #S' + #(R4 ∪ R3) :=
    (Finset.card_le_card hsub_union).trans (Finset.card_union_le S' (R4 ∪ R3))
  have hR_le : #(R4 ∪ R3) ≤ #(nonSidonFour S) + #(nonSidonThree S) :=
    (Finset.card_union_le R4 R3).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  omega

/-! ### 4. Subcritical Lower-Tail Bound for Random Sidon Subsets -/

private lemma card_nonSidonFour_le (A : Finset ℕ) : #(nonSidonFour A) ≤ (#A) ^ 3 := by
  classical
  have hsub : nonSidonFour A ⊆
      (A ×ˢ A ×ˢ A).image fun x : ℕ × ℕ × ℕ ↦ {x.1, x.2.1, x.2.2, x.1 + x.2.1 - x.2.2} := by
    intro e he
    obtain ⟨heA, a, b, c, d, rfl, habcd⟩ := Finset.mem_filter.mp he
    have hsubA : ({a, b, c, d} : Finset ℕ) ⊆ A := (Finset.mem_powersetCard.mp heA).1
    refine Finset.mem_image.mpr ⟨(a, b, c), Finset.mk_mem_product (hsubA (by simp))
      (Finset.mk_mem_product (hsubA (by simp)) (hsubA (by simp))), ?_⟩
    rw [(by omega : a + b - c = d)]
  calc
    #(nonSidonFour A) ≤ #((A ×ˢ A ×ˢ A).image
        fun x : ℕ × ℕ × ℕ ↦ {x.1, x.2.1, x.2.2, x.1 + x.2.1 - x.2.2}) := Finset.card_le_card hsub
    _ ≤ #(A ×ˢ A ×ˢ A) := Finset.card_image_le
    _ = (#A) ^ 3 := by simp [Finset.card_product]; ring

private lemma card_nonSidonThree_le (A : Finset ℕ) : #(nonSidonThree A) ≤ (#A) ^ 2 := by
  classical
  have hsub : nonSidonThree A ⊆
      (A ×ˢ A).image fun x : ℕ × ℕ ↦ {(x.1 + x.2) / 2, x.1, x.2} := by
    intro t ht
    obtain ⟨htA, a, b, c, rfl, habc⟩ := Finset.mem_filter.mp ht
    have hsubA : ({a, b, c} : Finset ℕ) ⊆ A := (Finset.mem_powersetCard.mp htA).1
    refine Finset.mem_image.mpr
      ⟨(b, c), Finset.mk_mem_product (hsubA (by simp)) (hsubA (by simp)), ?_⟩
    rw [(by omega : (b + c) / 2 = a)]
  calc
    #(nonSidonThree A) ≤ #((A ×ˢ A).image fun x : ℕ × ℕ ↦ {(x.1 + x.2) / 2, x.1, x.2}) :=
        Finset.card_le_card hsub
    _ ≤ #(A ×ˢ A) := Finset.card_image_le
    _ = (#A) ^ 2 := by simp [Finset.card_product]; ring

private lemma sum_card_filter_subset_powersetCard {α : Type*} [DecidableEq α]
    (A : Finset α) (F : Finset (Finset α)) {r k : ℕ} (hrk : r ≤ k)
    (hF : ∀ e ∈ F, e ⊆ A ∧ #e = r) :
    ∑ S ∈ A.powersetCard k, #(F.filter (· ⊆ S)) = #F * (#A - r).choose (k - r) := by
  classical
  calc
    ∑ S ∈ A.powersetCard k, #(F.filter (· ⊆ S))
        = ∑ S ∈ A.powersetCard k, ∑ e ∈ F, (if e ⊆ S then 1 else 0) :=
          Finset.sum_congr rfl fun S _ ↦ Finset.card_filter _ _
    _ = ∑ e ∈ F, ∑ S ∈ A.powersetCard k, (if e ⊆ S then 1 else 0) := Finset.sum_comm
    _ = #F * (#A - r).choose (k - r) := by
          refine (Finset.sum_eq_card_nsmul fun e he ↦ ?_).trans (smul_eq_mul _ _)
          obtain ⟨heA, her⟩ := hF e he
          rw [← Finset.card_filter, card_filter_subset_powersetCard heA (her ▸ hrk), her]

private lemma choose_sub_div_le {r k n : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) (hkn : k ≤ n)
    (hn : (0 : ℝ) < n) :
    (n : ℝ) ^ (r - 1) * ((n - r).choose (k - r) : ℝ) ≤
      ((k : ℝ) ^ r / (n : ℝ)) * (n.choose k : ℝ) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [Nat.add_sub_cancel, div_mul_eq_mul_div, le_div_iff₀ hn]
  calc
    ((n : ℝ) ^ r' * ((n - (r' + 1)).choose (k - (r' + 1)) : ℝ)) * (n : ℝ)
        = ((n - (r' + 1)).choose (k - (r' + 1)) : ℝ) * (n : ℝ) ^ (r' + 1) := by ring
    _ ≤ (k : ℝ) ^ (r' + 1) * (n.choose k : ℝ) :=
      PaperLib.Combinatorics.Additive.choose_sub_mul_pow_le hrk hkn

private lemma slice_tail_bound {n k : ℕ} (hk4 : 4 ≤ k) (hkn : k ≤ n) (thr : ℝ)
    (hthr : thr ≤ (k : ℝ) / 2) :
    (#(((Finset.Icc 1 n).powersetCard k).filter fun S ↦ (S.maxAddSidonCard : ℝ) < thr) : ℝ) /
        (n.choose k : ℝ) ≤
      4 * (k : ℝ) ^ 3 / (n : ℝ) := by
  classical
  set A := Finset.Icc 1 n
  have hA_card : #A = n := by rw [Nat.card_Icc]; omega
  set Fk := (A.powersetCard k).filter fun S ↦ (S.maxAddSidonCard : ℝ) < thr
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hsum4 : ∑ S ∈ A.powersetCard k, #(nonSidonFour S) ≤ n ^ 3 * (n - 4).choose (k - 4) := by
    have hcongr : ∑ S ∈ A.powersetCard k, #(nonSidonFour S) =
        ∑ S ∈ A.powersetCard k, #((nonSidonFour A).filter (· ⊆ S)) :=
      Finset.sum_congr rfl fun S hS ↦ congrArg Finset.card <| by
        ext e; simp only [nonSidonFour, Finset.mem_filter, Finset.mem_powersetCard]
        have hSA := (Finset.mem_powersetCard.mp hS).1
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨⟨h1.trans hSA, h2⟩, h3⟩, h1⟩,
          fun ⟨⟨⟨_, h2⟩, h3⟩, h1⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
    rw [hcongr, sum_card_filter_subset_powersetCard A (nonSidonFour A) hk4
      (fun e he ↦ Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1), hA_card]
    exact Nat.mul_le_mul_right _ ((card_nonSidonFour_le A).trans_eq (by rw [hA_card]))
  have hsum3 : ∑ S ∈ A.powersetCard k, #(nonSidonThree S) ≤ n ^ 2 * (n - 3).choose (k - 3) := by
    have hcongr : ∑ S ∈ A.powersetCard k, #(nonSidonThree S) =
        ∑ S ∈ A.powersetCard k, #((nonSidonThree A).filter (· ⊆ S)) :=
      Finset.sum_congr rfl fun S hS ↦ congrArg Finset.card <| by
        ext t; simp only [nonSidonThree, Finset.mem_filter, Finset.mem_powersetCard]
        have hSA := (Finset.mem_powersetCard.mp hS).1
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨⟨h1.trans hSA, h2⟩, h3⟩, h1⟩,
          fun ⟨⟨⟨_, h2⟩, h3⟩, h1⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
    rw [hcongr, sum_card_filter_subset_powersetCard A (nonSidonThree A) (by omega)
      (fun t ht ↦ Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1), hA_card]
    exact Nat.mul_le_mul_right _ ((card_nonSidonThree_le A).trans_eq (by rw [hA_card]))
  have hmarkov : (#Fk : ℝ) * ((k : ℝ) / 2) ≤
      ((k : ℝ) ^ 4 / (n : ℝ) + (k : ℝ) ^ 3 / (n : ℝ)) * (n.choose k : ℝ) := calc
    (#Fk : ℝ) * ((k : ℝ) / 2) = ∑ _S ∈ Fk, ((k : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ S ∈ Fk, ((#(nonSidonFour S) : ℝ) + (#(nonSidonThree S) : ℝ)) := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          obtain ⟨hSA, _⟩ := Finset.mem_filter.mp hS
          have hdelR : (k : ℝ) ≤ (S.maxAddSidonCard : ℝ) +
              (#(nonSidonFour S) : ℝ) + (#(nonSidonThree S) : ℝ) := by
            rw [← (Finset.mem_powersetCard.mp hSA).2]
            exact_mod_cast Nat.card_le_maxAddSidonCard_add_nonSidon S
          linarith
    _ ≤ ∑ S ∈ A.powersetCard k, ((#(nonSidonFour S) : ℝ) + (#(nonSidonThree S) : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ by positivity)
    _ = ((∑ S ∈ A.powersetCard k, #(nonSidonFour S) : ℕ) : ℝ) +
          ((∑ S ∈ A.powersetCard k, #(nonSidonThree S) : ℕ) : ℝ) := by
          rw [Finset.sum_add_distrib]; push_cast; rfl
    _ ≤ (n : ℝ) ^ 3 * ((n - 4).choose (k - 4) : ℝ) +
          (n : ℝ) ^ 2 * ((n - 3).choose (k - 3) : ℝ) :=
          add_le_add (by exact_mod_cast hsum4) (by exact_mod_cast hsum3)
    _ ≤ ((k : ℝ) ^ 4 / (n : ℝ)) * (n.choose k : ℝ) +
          ((k : ℝ) ^ 3 / (n : ℝ)) * (n.choose k : ℝ) :=
          add_le_add (choose_sub_div_le (by decide : 1 ≤ 4) hk4 hkn hn_pos)
            (choose_sub_div_le (by decide : 1 ≤ 3) (Nat.le_trans (by decide) hk4) hkn hn_pos)
    _ = ((k : ℝ) ^ 4 / (n : ℝ) + (k : ℝ) ^ 3 / (n : ℝ)) * (n.choose k : ℝ) := by ring
  calc
    (#Fk : ℝ) / (n.choose k : ℝ)
        ≤ (((k : ℝ) ^ 4 / (n : ℝ) + (k : ℝ) ^ 3 / (n : ℝ)) * (n.choose k : ℝ)) /
            ((n.choose k : ℝ) * ((k : ℝ) / 2)) := by
          rw [div_le_div_iff₀ hchoose_pos (mul_pos hchoose_pos (by positivity))]
          calc
            (#Fk : ℝ) * ((n.choose k : ℝ) * ((k : ℝ) / 2))
                = ((#Fk : ℝ) * ((k : ℝ) / 2)) * (n.choose k : ℝ) := by ring
            _ ≤ (((k : ℝ) ^ 4 / (n : ℝ) + (k : ℝ) ^ 3 / (n : ℝ)) * (n.choose k : ℝ)) *
                  (n.choose k : ℝ) := mul_le_mul_of_nonneg_right hmarkov (Nat.cast_nonneg _)
    _ = 2 * ((k : ℝ) ^ 3 / (n : ℝ) + (k : ℝ) ^ 2 / (n : ℝ)) := by
          have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          have hc_ne : (n.choose k : ℝ) ≠ 0 := hchoose_pos.ne'
          field_simp
    _ ≤ 4 * (k : ℝ) ^ 3 / (n : ℝ) := by
          have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          have hdiv : (k : ℝ) ^ 2 / (n : ℝ) ≤ (k : ℝ) ^ 3 / (n : ℝ) :=
            div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
          rw [show 2 * ((k : ℝ) ^ 3 / (n : ℝ) + (k : ℝ) ^ 2 / (n : ℝ)) =
              2 * ((k : ℝ) ^ 3 / (n : ℝ)) + 2 * ((k : ℝ) ^ 2 / (n : ℝ)) by ring,
            show 4 * (k : ℝ) ^ 3 / (n : ℝ) =
              2 * ((k : ℝ) ^ 3 / (n : ℝ)) + 2 * ((k : ℝ) ^ 3 / (n : ℝ)) by ring]
          gcongr

private lemma tendsto_random_addSidon_lower_subcritical_aux
    {a ε : ℝ} (ha₁ : (1 : ℝ) / 3 ≤ a) (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 6)
    {m : ℕ → ℕ} (hm_le : ∀ n : ℕ, m n ≤ n)
    (hm_asymp : Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) ^ a) Filter.atTop (𝓝 1)) :
    Filter.Tendsto (fun n : ℕ ↦
      (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
          (B.maxAddSidonCard : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3 - ε)).card : ℝ) /
        (n.choose (m n) : ℝ))
      Filter.atTop (𝓝 0) := by
  classical
  let β : ℝ := (1 : ℝ) / 3 - ε / 2
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  let k : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) ^ β⌋₊
  have hn1_ev : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  have hk4_ev : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ k n := by
    have ht := (tendsto_rpow_atTop hβ_pos).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_ge_atTop 4] with n hn using Nat.le_floor hn
  have hkm_ev : ∀ᶠ n : ℕ in Filter.atTop, k n ≤ m n := by
    have ht_neg := (tendsto_rpow_neg_atTop (by dsimp [β]; linarith : 0 < a - β)).comp
      tendsto_natCast_atTop_atTop
    filter_upwards [hn1_ev,
      (ht_neg.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le,
      (hm_asymp.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun _ h ↦ h.le]
      with n hn1 hneg hm
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hna_pos : (0 : ℝ) < (n : ℝ) ^ a := Real.rpow_pos_of_pos hn_pos a
    have hrpow_eq : (n : ℝ) ^ β = (n : ℝ) ^ a * (n : ℝ) ^ (-(a - β)) := by
      conv_lhs => rw [(by ring : β = a + -(a - β)), Real.rpow_add hn_pos]
    have hm_lower : (1 / 2 : ℝ) * (n : ℝ) ^ a ≤ (m n : ℝ) := by
      rw [le_div_iff₀ hna_pos] at hm; linarith
    exact Nat.cast_le.mp <| calc
      (k n : ℝ) ≤ (n : ℝ) ^ β := Nat.floor_le (by positivity)
      _ = (n : ℝ) ^ a * (n : ℝ) ^ (-(a - β)) := hrpow_eq
      _ ≤ (n : ℝ) ^ a * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hneg hna_pos.le
      _ ≤ (m n : ℝ) := by linarith
  have hthr_ev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤ (k n : ℝ) / 2 := by
    have ht_neg := (tendsto_rpow_neg_atTop (by linarith : 0 < ε / 2)).comp
      tendsto_natCast_atTop_atTop
    filter_upwards [hn1_ev, hk4_ev,
      (ht_neg.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ h.le]
      with n hn1 hk4 hneg
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnβ_pos : (0 : ℝ) < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
    have hk1 : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast (by omega : 1 ≤ k n)
    have hlt : (n : ℝ) ^ β < (k n : ℝ) + 1 := Nat.lt_floor_add_one ((n : ℝ) ^ β)
    calc
      (n : ℝ) ^ ((1 : ℝ) / 3 - ε)
          = (n : ℝ) ^ β * (n : ℝ) ^ (-(ε / 2)) := by
            rw [(by dsimp [β]; ring : (1 : ℝ) / 3 - ε = β + -(ε / 2)), Real.rpow_add hn_pos]
      _ ≤ (n : ℝ) ^ β * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hneg hnβ_pos.le
      _ ≤ (k n : ℝ) / 2 := by linarith
  have hbound_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
          (B.maxAddSidonCard : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3 - ε)).card : ℝ) /
        (n.choose (m n) : ℝ) ≤ 4 * (n : ℝ) ^ (-(3 * ε / 2)) := by
    filter_upwards [hn1_ev, hk4_ev, hkm_ev, hthr_ev] with n hn1 hk4 hkm hthr
    have hA_card : #(Finset.Icc 1 n) = n := by rw [Nat.card_Icc]; omega
    have hmono := Finset.powersetCard_filter_mono_le (Finset.Icc 1 n)
      (fun B : Finset ℕ ↦ (B.maxAddSidonCard : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3 - ε))
      (fun S B hSB hB ↦ lt_of_le_of_lt (Nat.cast_le.mpr (Finset.maxAddSidonCard_mono hSB)) hB)
      hkm (by rw [hA_card]; exact hm_le n)
    rw [hA_card] at hmono
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hk3_le : (k n : ℝ) ^ 3 ≤ (n : ℝ) ^ (1 - 3 * ε / 2) := calc
      (k n : ℝ) ^ 3 ≤ ((n : ℝ) ^ β) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 3
      _ = (n : ℝ) ^ (1 - 3 * ε / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; dsimp [β]; ring_nf
    calc
      (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
          (B.maxAddSidonCard : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3 - ε)).card : ℝ) /
        (n.choose (m n) : ℝ)
          ≤ (((Finset.Icc 1 n).powersetCard (k n) |>.filter fun B ↦
              (B.maxAddSidonCard : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3 - ε)).card : ℝ) /
            (n.choose (k n) : ℝ) := hmono
      _ ≤ 4 * (k n : ℝ) ^ 3 / (n : ℝ) :=
            slice_tail_bound hk4 (hkm.trans (hm_le n)) ((n : ℝ) ^ ((1 : ℝ) / 3 - ε)) hthr
      _ ≤ 4 * (n : ℝ) ^ (1 - 3 * ε / 2) / (n : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk3_le (by norm_num)) hn_pos.le
      _ = 4 * (n : ℝ) ^ (-(3 * ε / 2)) := by
            rw [mul_div_assoc]; congr 1
            conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_sub hn_pos]; ring_nf
  have hlim_upper : Filter.Tendsto (fun n : ℕ ↦ 4 * (n : ℝ) ^ (-(3 * ε / 2)))
      Filter.atTop (𝓝 0) := by
    have ht := (tendsto_rpow_neg_atTop (by linarith : 0 < 3 * ε / 2)).comp
      tendsto_natCast_atTop_atTop
    simpa using ht.const_mul 4
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_upper
    (Filter.Eventually.of_forall fun n ↦ by positivity) hbound_ev

/-- Subcritical Kohayakawa--Lee--Rödl lower-tail bound: for every `a ≥ 1 / 3`, `ε > 0`, and
slice size sequence `m n ≤ n` with `m n / n ^ a → 1`, the fraction of `m n`-element subsets
`B ⊆ Finset.Icc 1 n` with `(B.maxAddSidonCard : ℝ) < (n : ℝ) ^ (1 / 3 - ε)` tends to `0` as
`n → ∞`. -/
theorem Nat.tendsto_random_addSidon_lower_subcritical
    {a ε : ℝ} (ha₁ : (1 : ℝ) / 3 ≤ a) (hε : 0 < ε)
    {m : ℕ → ℕ} (hm_le : ∀ n : ℕ, m n ≤ n)
    (hm_asymp : Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) ^ a) Filter.atTop (𝓝 1)) :
    Filter.Tendsto (fun n : ℕ ↦
      (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
          (B.maxAddSidonCard : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3 - ε)).card : ℝ) /
        (n.choose (m n) : ℝ))
      Filter.atTop (𝓝 0) := by
  classical
  set ε' : ℝ := min ε (1 / 6)
  have haux := tendsto_random_addSidon_lower_subcritical_aux ha₁
    (lt_min hε (by norm_num)) (min_le_right _ _) hm_le hm_asymp
  have hle_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
          (B.maxAddSidonCard : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3 - ε)).card : ℝ) /
        (n.choose (m n) : ℝ) ≤
      (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
          (B.maxAddSidonCard : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3 - ε')).card : ℝ) /
        (n.choose (m n) : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hrpow_le : (n : ℝ) ^ ((1 : ℝ) / 3 - ε) ≤ (n : ℝ) ^ ((1 : ℝ) / 3 - ε') :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith [min_le_left ε (1 / 6)])
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun B hB ↦ ?_))
      (Nat.cast_nonneg _)
    rw [Finset.mem_filter] at hB ⊢; exact ⟨hB.1, lt_of_lt_of_le hB.2 hrpow_le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds haux
    (Filter.Eventually.of_forall fun n ↦ by positivity) hle_ev

/-! ### 5. Concrete Non-Degenerate Witnesses -/

private lemma not_nonSidonThree_triple {x y z : ℕ}
    (h1 : 2 * x ≠ y + z) (h2 : 2 * y ≠ x + z) (h3 : 2 * z ≠ x + y) :
    ¬ ∃ a b c : ℕ, ({a, b, c} : Finset ℕ) = {x, y, z} ∧ 2 * a = b + c := by
  rintro ⟨a, b, c, habc, h⟩
  have hmem : a ∈ ({x, y, z} : Finset ℕ) ∧ b ∈ ({x, y, z} : Finset ℕ) ∧
      c ∈ ({x, y, z} : Finset ℕ) ∧ x ∈ ({a, b, c} : Finset ℕ) ∧
      y ∈ ({a, b, c} : Finset ℕ) ∧ z ∈ ({a, b, c} : Finset ℕ) :=
    ⟨habc ▸ by simp, habc ▸ by simp, habc ▸ by simp,
      habc.symm ▸ by simp, habc.symm ▸ by simp, habc.symm ▸ by simp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem; omega

/-- Concrete non-degenerate witness for `Nat.card_le_maxAddSidonCard_add_nonSidon` on
`Finset.Icc 1 4`, where `s₊({1, 2, 3, 4}) = 3`, `#Q₄({1, 2, 3, 4}) = 1`, and
`#Q₃({1, 2, 3, 4}) = 2`. -/
theorem Nat.card_le_maxAddSidonCard_add_nonSidon_witness :
    (Finset.Icc 1 4).maxAddSidonCard = 3 ∧
      #(((Finset.Icc 1 4).powersetCard 4).filter fun e ↦
        ∃ a b c d : ℕ, ({a, b, c, d} : Finset ℕ) = e ∧ a + b = c + d) = 1 ∧
      #(((Finset.Icc 1 4).powersetCard 3).filter fun t ↦
        ∃ a b c : ℕ, ({a, b, c} : Finset ℕ) = t ∧ 2 * a = b + c) = 2 ∧
      #(Finset.Icc 1 4) ≤ (Finset.Icc 1 4).maxAddSidonCard +
        #(((Finset.Icc 1 4).powersetCard 4).filter fun e ↦
          ∃ a b c d : ℕ, ({a, b, c, d} : Finset ℕ) = e ∧ a + b = c + d) +
        #(((Finset.Icc 1 4).powersetCard 3).filter fun t ↦
          ∃ a b c : ℕ, ({a, b, c} : Finset ℕ) = t ∧ 2 * a = b + c) := by
  have hmax : (Finset.Icc 1 4).maxAddSidonCard = 3 := by
    have hSid124 : Set.IsAddSidon (({1, 2, 4} : Finset ℕ) : Set ℕ) := by
      intro a ha b hb c hc d hd habcd
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb hc hd; omega
    have hge3 : 3 ≤ (Finset.Icc 1 4).maxAddSidonCard := by
      rw [← (by decide : #({1, 2, 4} : Finset ℕ) = 3)]
      exact Finset.card_le_maxAddSidonCard (by decide) hSid124
    have hnotSid : ¬ Set.IsAddSidon ((Finset.Icc 1 4 : Finset ℕ) : Set ℕ) := fun h ↦ by
      have := h (by decide : 1 ∈ ((Finset.Icc 1 4 : Finset ℕ) : Set ℕ))
        (by decide : 4 ∈ ((Finset.Icc 1 4 : Finset ℕ) : Set ℕ))
        (by decide : 2 ∈ ((Finset.Icc 1 4 : Finset ℕ) : Set ℕ))
        (by decide : 3 ∈ ((Finset.Icc 1 4 : Finset ℕ) : Set ℕ)) (by omega)
      omega
    have hne4 : (Finset.Icc 1 4).maxAddSidonCard ≠ 4 := fun h ↦
      hnotSid (Finset.maxAddSidonCard_eq_card_iff.mp (h.trans (by decide : 4 = #(Finset.Icc 1 4))))
    have hle4 : (Finset.Icc 1 4).maxAddSidonCard ≤ 4 :=
      (Finset.maxAddSidonCard_le_card (Finset.Icc 1 4)).trans_eq (by decide)
    omega
  have hq4 : #(((Finset.Icc 1 4).powersetCard 4).filter fun e ↦
      ∃ a b c d : ℕ, ({a, b, c, d} : Finset ℕ) = e ∧ a + b = c + d) = 1 := by
    have hfilt : ((Finset.Icc 1 4).powersetCard 4).filter
        (fun e ↦ ∃ a b c d : ℕ, ({a, b, c, d} : Finset ℕ) = e ∧ a + b = c + d) =
        {Finset.Icc 1 4} := by
      rw [(by decide : (Finset.Icc 1 4).powersetCard 4 = {Finset.Icc 1 4})]
      ext e; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl; exact ⟨1, 4, 2, 3, by decide, by omega⟩
    rw [hfilt, Finset.card_singleton]
  have hq3 : #(((Finset.Icc 1 4).powersetCard 3).filter fun t ↦
      ∃ a b c : ℕ, ({a, b, c} : Finset ℕ) = t ∧ 2 * a = b + c) = 2 := by
    let P3 : Finset ℕ → Prop := fun t ↦ ∃ a b c : ℕ, ({a, b, c} : Finset ℕ) = t ∧ 2 * a = b + c
    have hfilter3 : ((Finset.Icc 1 4).powersetCard 3).filter P3 = {{1, 2, 3}, {2, 3, 4}} := by
      ext t; rw [Finset.mem_filter, (by decide : (Finset.Icc 1 4).powersetCard 3 =
        {{1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}})]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, ht⟩
        · exact Or.inl rfl
        · exact absurd ht (not_nonSidonThree_triple (by omega) (by omega) (by omega))
        · exact absurd ht (not_nonSidonThree_triple (by omega) (by omega) (by omega))
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, 2, 1, 3, by ext x; simp; omega, by omega⟩
        · exact ⟨Or.inr (Or.inr (Or.inr rfl)), 3, 2, 4, by ext x; simp; omega, by omega⟩
    change #(((Finset.Icc 1 4).powersetCard 3).filter P3) = 2; rw [hfilter3]; decide
  exact ⟨hmax, hq4, hq3, Nat.card_le_maxAddSidonCard_add_nonSidon (Finset.Icc 1 4)⟩

/-- Concrete non-degenerate witness for `Finset.powersetCard_filter_mono_le` on
`Finset.Icc 1 4` with the additive Sidon predicate at slice sizes `k = 2` and `m = 3`. -/
theorem Finset.powersetCard_filter_mono_le_witness :
    (#(((Finset.Icc 1 4).powersetCard 3).filter fun B : Finset ℕ ↦
        Set.IsAddSidon (B : Set ℕ)) : ℝ) / ((#(Finset.Icc 1 4)).choose 3 : ℝ) = 1 / 2 ∧
      (#(((Finset.Icc 1 4).powersetCard 2).filter fun B : Finset ℕ ↦
        Set.IsAddSidon (B : Set ℕ)) : ℝ) / ((#(Finset.Icc 1 4)).choose 2 : ℝ) = 1 ∧
      (#(((Finset.Icc 1 4).powersetCard 3).filter fun B : Finset ℕ ↦
        Set.IsAddSidon (B : Set ℕ)) : ℝ) / ((#(Finset.Icc 1 4)).choose 3 : ℝ) ≤
        (#(((Finset.Icc 1 4).powersetCard 2).filter fun B : Finset ℕ ↦
          Set.IsAddSidon (B : Set ℕ)) : ℝ) / ((#(Finset.Icc 1 4)).choose 2 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(by decide : #(((Finset.Icc 1 4).powersetCard 3).filter fun B : Finset ℕ ↦
        Set.IsAddSidon (B : Set ℕ)) = 2), (by decide : (#(Finset.Icc 1 4)).choose 3 = 4)]; norm_num
  · rw [(by decide : #(((Finset.Icc 1 4).powersetCard 2).filter fun B : Finset ℕ ↦
        Set.IsAddSidon (B : Set ℕ)) = 6), (by decide : (#(Finset.Icc 1 4)).choose 2 = 6)]; norm_num
  · exact Finset.powersetCard_filter_mono_le (Finset.Icc 1 4)
      (fun B : Finset ℕ ↦ Set.IsAddSidon (B : Set ℕ)) (fun _ _ hSB hB ↦ hB.mono hSB)
      (by decide) (by decide)

end SliceDensity
