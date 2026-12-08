module

public import PaperLib.Combinatorics.Additive.SidonSubset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.Combinatorics.Additive.RandomSidonLower
import PaperLib.Combinatorics.Additive.SidonContainer
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper-Tail Bounds for Random Sidon Subsets via Hypergraph Containers

This module establishes the subcritical and supercritical Kohayakawa--Lee--Rödl upper-tail bounds
for the maximum additive Sidon subset cardinality `Finset.maxAddSidonCard` of a uniformly random
`m`-element subset of `{1, ..., n}`, by combining the additive Sidon container theorem
(`Nat.exists_sidon_Icc_container_family`) with a union bound over `k`-element Sidon subsets inside
each container.

## Main declarations

* `Nat.tendsto_random_addSidon_upper_subcritical`: in the subcritical regime `m ~ n ^ a` with
  `a ≤ 2 / 3`, the fraction of `m`-element subsets `B ⊆ Finset.Icc 1 n` with
  `(B.maxAddSidonCard : ℝ) > (n : ℝ) ^ (1 / 3 + ε)` tends to `0`.
* `Nat.tendsto_random_addSidon_upper_supercritical`: in the supercritical regime `m ~ n ^ a` with
  `2 / 3 ≤ a ≤ 1`, the fraction of `m`-element subsets `B ⊆ Finset.Icc 1 n` with
  `(B.maxAddSidonCard : ℝ) > (#B : ℝ) ^ (1 / 2 + ε)` tends to `0`.
-/

public section

open Filter Finset
open scoped Topology

namespace Nat

private lemma card_powersetCard_filter_maxAddSidonCard_le_of_container
    {n k m : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hmn : m ≤ n) {S : ℝ} (hS : 0 ≤ S)
    {𝒞 : Finset (Finset ℕ)}
    (h𝒞_sub : ∀ C ∈ 𝒞, C ⊆ Finset.Icc 1 n ∧ (#C : ℝ) ≤ S)
    (h𝒞_cov : ∀ I ⊆ Finset.Icc 1 n, Set.IsAddSidon (I : Set ℕ) → ∃ C ∈ 𝒞, I ⊆ C) :
    (#(((Finset.Icc 1 n).powersetCard m).filter fun B ↦ k ≤ B.maxAddSidonCard) : ℝ) /
        (n.choose m : ℝ) ≤
      (#𝒞 : ℝ) * (Real.exp 1 * S * (m : ℝ) / ((n : ℝ) * (k : ℝ))) ^ k := by
  classical
  by_cases hmk : m < k
  · have hemp : ((Finset.Icc 1 n).powersetCard m).filter (fun B ↦ k ≤ B.maxAddSidonCard) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro B hB
      have hcard : #B = m := (Finset.mem_powersetCard.mp hB).2
      have hle : B.maxAddSidonCard ≤ #B := Finset.maxAddSidonCard_le_card B
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · have hkm : k ≤ m := Nat.le_of_not_lt hmk
    set A : Finset ℕ := Finset.Icc 1 n
    have hA_card : #A = n := by rw [Nat.card_Icc]; omega
    set F : Finset (Finset ℕ) := (A.powersetCard m).filter fun B ↦ k ≤ B.maxAddSidonCard
    set ℐ : Finset (Finset ℕ) := 𝒞.biUnion fun C ↦ C.powersetCard k
    have hF_sub : F ⊆ ℐ.biUnion fun I ↦ (A.powersetCard m).filter (I ⊆ ·) := by
      intro B hB
      obtain ⟨hBA, hBk⟩ := Finset.mem_filter.mp hB
      have hBsub : B ⊆ A := (Finset.mem_powersetCard.mp hBA).1
      obtain ⟨I₀, hI₀B, hI₀_sid, hI₀_card⟩ := Finset.exists_subset_isAddSidon_card_eq B
      obtain ⟨I, hII₀, hI_card⟩ := Finset.exists_subset_card_eq (hI₀_card.symm ▸ hBk)
      have hIB : I ⊆ B := hII₀.trans hI₀B
      have hI_sid : Set.IsAddSidon (I : Set ℕ) := hI₀_sid.mono (Finset.coe_subset.mpr hII₀)
      obtain ⟨C, hCmem, hIC⟩ := h𝒞_cov I (hIB.trans hBsub) hI_sid
      refine Finset.mem_biUnion.mpr ⟨I, ?_, Finset.mem_filter.mpr ⟨hBA, hIB⟩⟩
      exact Finset.mem_biUnion.mpr ⟨C, hCmem, Finset.mem_powersetCard.mpr ⟨hIC, hI_card⟩⟩
    have hF_card : #F ≤ #ℐ * (n - k).choose (m - k) := by
      calc #F ≤ #(ℐ.biUnion fun I ↦ (A.powersetCard m).filter (I ⊆ ·)) :=
            Finset.card_le_card hF_sub
        _ ≤ ∑ I ∈ ℐ, #((A.powersetCard m).filter (I ⊆ ·)) := Finset.card_biUnion_le
        _ = ∑ _I ∈ ℐ, (n - k).choose (m - k) := by
            refine Finset.sum_congr rfl fun I hI ↦ ?_
            obtain ⟨C, hCmem, hIC⟩ := Finset.mem_biUnion.mp hI
            obtain ⟨hIC_sub, hI_card⟩ := Finset.mem_powersetCard.mp hIC
            have hIA : I ⊆ A := hIC_sub.trans (h𝒞_sub C hCmem).1
            rw [Finset.card_filter_powersetCard_subset I A m hIA (hI_card ▸ hkm), hA_card,
              hI_card]
        _ = #ℐ * (n - k).choose (m - k) := by rw [Finset.sum_const, smul_eq_mul]
    have hℐ_card : (#ℐ : ℝ) ≤ (#𝒞 : ℝ) * (Real.exp 1 * S / (k : ℝ)) ^ k := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hfac_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hkk : (k : ℝ) ^ k ≤ (Real.exp 1) ^ k * (k ! : ℝ) := by
        have h1 : (k : ℝ) ^ k / (k ! : ℝ) ≤ Real.exp (k : ℝ) :=
          Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
        have h2 : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
          rw [← Real.exp_nat_mul, mul_one]
        rw [h2] at h1
        exact (div_le_iff₀ hfac_pos).mp h1
      have hsum_le : (#ℐ : ℝ) ≤ ∑ C ∈ 𝒞, ((#C).choose k : ℝ) := by
        have hnat : #ℐ ≤ ∑ C ∈ 𝒞, #(C.powersetCard k) := Finset.card_biUnion_le
        have hcast : (#ℐ : ℝ) ≤ ∑ C ∈ 𝒞, (#(C.powersetCard k) : ℝ) := by exact_mod_cast hnat
        refine hcast.trans_eq (Finset.sum_congr rfl fun C _ ↦ ?_)
        rw [Finset.card_powersetCard]
      calc (#ℐ : ℝ) ≤ ∑ C ∈ 𝒞, ((#C).choose k : ℝ) := hsum_le
        _ ≤ ∑ _C ∈ 𝒞, (Real.exp 1 * S / (k : ℝ)) ^ k := by
            refine Finset.sum_le_sum fun C hC ↦ ?_
            have h1 : ((#C).choose k : ℝ) ≤ (#C : ℝ) ^ k / (k ! : ℝ) :=
              Nat.choose_le_pow_div k (#C)
            have h2 : (#C : ℝ) ^ k / (k ! : ℝ) ≤ (Real.exp 1 * (#C : ℝ) / (k : ℝ)) ^ k := by
              rw [div_pow, mul_pow, div_le_div_iff₀ hfac_pos (by positivity)]
              calc (#C : ℝ) ^ k * (k : ℝ) ^ k
                  ≤ (#C : ℝ) ^ k * ((Real.exp 1) ^ k * (k ! : ℝ)) :=
                    mul_le_mul_of_nonneg_left hkk (by positivity)
                _ = (Real.exp 1) ^ k * (#C : ℝ) ^ k * (k ! : ℝ) := by ring
            have h3 : (Real.exp 1 * (#C : ℝ) / (k : ℝ)) ^ k ≤
                (Real.exp 1 * S / (k : ℝ)) ^ k := by
              have hCS : (#C : ℝ) ≤ S := (h𝒞_sub C hC).2
              gcongr
            exact h1.trans (h2.trans h3)
        _ = (#𝒞 : ℝ) * (Real.exp 1 * S / (k : ℝ)) ^ k := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hbinom : ((n - k).choose (m - k) : ℝ) / (n.choose m : ℝ) ≤ ((m : ℝ) / (n : ℝ)) ^ k := by
      rw [div_pow, div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos hmn)) (by positivity)]
      exact PaperLib.Combinatorics.Additive.choose_sub_mul_pow_le hkm hmn
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    calc (#F : ℝ) / (n.choose m : ℝ)
        ≤ ((#ℐ : ℝ) * ((n - k).choose (m - k) : ℝ)) / (n.choose m : ℝ) := by
          gcongr
          exact_mod_cast hF_card
      _ = (#ℐ : ℝ) * (((n - k).choose (m - k) : ℝ) / (n.choose m : ℝ)) := by ring
      _ ≤ ((#𝒞 : ℝ) * (Real.exp 1 * S / (k : ℝ)) ^ k) * ((m : ℝ) / (n : ℝ)) ^ k := by
          gcongr
      _ = (#𝒞 : ℝ) * (Real.exp 1 * S * (m : ℝ) / ((n : ℝ) * (k : ℝ))) ^ k := by
          rw [mul_assoc, ← mul_pow]
          congr 2
          ring

private lemma tendsto_exp_mul_rpow_log_sq_sub_rpow_atTop
    {K α δ c : ℝ} (hK : 0 < K) (hα : 0 ≤ α) (hδ : 0 < δ) (hc : 0 < c) :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.exp (K * (n : ℝ) ^ α * (Real.log n) ^ 2 - c * (n : ℝ) ^ (α + δ)))
      Filter.atTop (𝓝 0) := by
  have ho : (fun x : ℝ ↦ Real.log x ^ (2 : ℝ)) =o[Filter.atTop] fun x : ℝ ↦ x ^ δ :=
    isLittleO_log_rpow_rpow_atTop 2 hδ
  have hcK : 0 < c / (2 * K) := by positivity
  have hbound := tendsto_natCast_atTop_atTop.eventually (ho.bound hcK)
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (K * (n : ℝ) ^ α * (Real.log n) ^ 2 - c * (n : ℝ) ^ (α + δ)) ≤
        Real.exp (-(c / 2) * (n : ℝ) ^ (α + δ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hbound] with n hn1 hb
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hnorm_log : ‖Real.log (n : ℝ) ^ (2 : ℝ)‖ = (Real.log (n : ℝ)) ^ 2 := by
      rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _)]
    have hnorm_rpow : ‖(n : ℝ) ^ δ‖ = (n : ℝ) ^ δ := Real.norm_of_nonneg (by positivity)
    rw [hnorm_log, hnorm_rpow] at hb
    have hmul : K * (n : ℝ) ^ α * (Real.log (n : ℝ)) ^ 2 ≤
        (c / 2) * (n : ℝ) ^ (α + δ) := by
      calc K * (n : ℝ) ^ α * (Real.log (n : ℝ)) ^ 2
          ≤ K * (n : ℝ) ^ α * (c / (2 * K) * (n : ℝ) ^ δ) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = (K * (c / (2 * K))) * ((n : ℝ) ^ α * (n : ℝ) ^ δ) := by ring
        _ = (c / 2) * (n : ℝ) ^ (α + δ) := by
            rw [← Real.rpow_add hn_pos, show K * (c / (2 * K)) = c / 2 by field_simp [hK.ne']]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp_lim : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(c / 2) * (n : ℝ) ^ (α + δ)))
      Filter.atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (((tendsto_rpow_atTop (by linarith)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop_of_neg (by linarith))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
    (Filter.Eventually.of_forall fun _ ↦ by positivity) hev

/-- Subcritical Kohayakawa--Lee--Rödl upper-tail bound: for every `a ≤ 2 / 3`, `ε > 0`, and
slice size sequence `m n ≤ n` with `m n / n ^ a → 1`, the fraction of `m n`-element subsets
`B ⊆ Finset.Icc 1 n` with `(B.maxAddSidonCard : ℝ) > (n : ℝ) ^ (1 / 3 + ε)` tends to `0` as
`n → ∞`. -/
theorem tendsto_random_addSidon_upper_subcritical
    {a ε : ℝ} (ha₂ : a ≤ (2 : ℝ) / 3) (hε : 0 < ε)
    {m : ℕ → ℕ} (hm_le : ∀ n : ℕ, m n ≤ n)
    (hm_asymp : Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) ^ a) Filter.atTop (𝓝 1)) :
    Filter.Tendsto (fun n : ℕ ↦
      (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
          (n : ℝ) ^ ((1 : ℝ) / 3 + ε) < (B.maxAddSidonCard : ℝ)).card : ℝ) /
        (n.choose (m n) : ℝ))
      Filter.atTop (𝓝 0) := by
  classical
  set ε' : ℝ := min ε (1 / 12)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  obtain ⟨K, hK_pos, hfam⟩ := Nat.exists_sidon_Icc_container_family
  let S : ℕ → ℝ := fun n ↦ (n : ℝ) ^ ((2 : ℝ) / 3)
  let k : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) ^ ((1 : ℝ) / 3 + ε')⌋₊ + 1
  have h4_ev : ∀ᶠ n : ℕ in Filter.atTop, (4 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  have hK_half_ev : ∀ᶠ n : ℕ in Filter.atTop, K * (n : ℝ) ^ (-(1 / 3 : ℝ)) < 1 / 2 := by
    have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
      tendsto_natCast_atTop_atTop).const_mul K
    rw [mul_zero] at ht
    exact ht.eventually (Iio_mem_nhds (by norm_num))
  have hm_ub_ev : ∀ᶠ n : ℕ in Filter.atTop, (m n : ℝ) / (n : ℝ) ^ a ≤ 2 :=
    (hm_asymp.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun _ h ↦ h.le
  have hbase_ev : ∀ᶠ n : ℕ in Filter.atTop,
      2 * Real.exp 1 * (n : ℝ) ^ (-ε') ≤ Real.exp (-1) := by
    have ht := ((tendsto_rpow_neg_atTop hε').comp
      tendsto_natCast_atTop_atTop).const_mul (2 * Real.exp 1)
    rw [mul_zero] at ht
    exact (ht.eventually (Iio_mem_nhds (Real.exp_pos (-1)))).mono fun _ h ↦ h.le
  have hbound_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
          (n : ℝ) ^ ((1 : ℝ) / 3 + ε) < (B.maxAddSidonCard : ℝ)).card : ℝ) /
        (n.choose (m n) : ℝ) ≤
      Real.exp (K * (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log n) ^ 2 -
        1 * (n : ℝ) ^ ((1 : ℝ) / 3 + ε')) := by
    filter_upwards [Filter.eventually_ge_atTop 2, h4_ev, hK_half_ev, hm_ub_ev, hbase_ev] with
      n hn2 h4 hK_half hm_ub hbase_exp
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hS4 : 4 * Real.sqrt n ≤ S n := by
      rw [Real.sqrt_eq_rpow]
      calc 4 * (n : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 2) := by gcongr
        _ = S n := by rw [← Real.rpow_add hn_pos]; dsimp [S]; norm_num
    have h1 : (n : ℝ) / (S n) ^ 2 = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
      dsimp [S]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hn_pos]
      norm_num
    have h2 : (n : ℝ) ^ ((1 : ℝ) / 3) / S n = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
      dsimp [S]
      rw [← Real.rpow_sub hn_pos]
      norm_num
    have hmax_half : max (K * (n : ℝ) / (S n) ^ 2)
        (K * (n : ℝ) ^ ((1 : ℝ) / 3) / S n) < 1 / 2 := by
      rw [mul_div_assoc, h1, mul_div_assoc, h2, max_self]
      exact hK_half
    obtain ⟨𝒞, h𝒞_card, h𝒞_sub, h𝒞_cov⟩ := hfam hn2 hS4 hmax_half
    have hn_div_S : (n : ℝ) / S n = (n : ℝ) ^ ((1 : ℝ) / 3) := by
      dsimp [S]
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hn_pos]
      norm_num
    rw [hn_div_S, max_self] at h𝒞_card
    have hfilt_sub : ((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
          (n : ℝ) ^ ((1 : ℝ) / 3 + ε) < (B.maxAddSidonCard : ℝ)) ⊆
        ((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦ k n ≤ B.maxAddSidonCard) := by
      intro B hB
      rw [Finset.mem_filter] at hB ⊢
      refine ⟨hB.1, ?_⟩
      have hrpow_le : (n : ℝ) ^ ((1 : ℝ) / 3 + ε') ≤ (n : ℝ) ^ ((1 : ℝ) / 3 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      have hlt : (n : ℝ) ^ ((1 : ℝ) / 3 + ε') < (B.maxAddSidonCard : ℝ) := hrpow_le.trans_lt hB.2
      exact (Nat.floor_lt (by positivity)).mpr hlt
    have hcard_le := card_powersetCard_filter_maxAddSidonCard_le_of_container (k := k n)
      hn1 (Nat.succ_pos _) (hm_le n) (by positivity : 0 ≤ S n) h𝒞_sub h𝒞_cov
    have hfilt_div : (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
          (n : ℝ) ^ ((1 : ℝ) / 3 + ε) < (B.maxAddSidonCard : ℝ)).card : ℝ) /
          (n.choose (m n) : ℝ) ≤
        (#𝒞 : ℝ) * (Real.exp 1 * S n * (m n : ℝ) / ((n : ℝ) * (k n : ℝ))) ^ (k n) :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hfilt_sub))
        (Nat.cast_nonneg _)).trans hcard_le
    have hm_le_2n : (m n : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have hma : (m n : ℝ) ≤ 2 * (n : ℝ) ^ a :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos a)).mp hm_ub
      exact hma.trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 ha₂) (by norm_num))
    have hk_ge : (n : ℝ) ^ ((1 : ℝ) / 3 + ε') ≤ (k n : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((n : ℝ) ^ ((1 : ℝ) / 3 + ε'))
      dsimp [k]
      exact_mod_cast hlt.le
    have hbase_le : Real.exp 1 * S n * (m n : ℝ) / ((n : ℝ) * (k n : ℝ)) ≤ Real.exp (-1) := by
      calc Real.exp 1 * S n * (m n : ℝ) / ((n : ℝ) * (k n : ℝ))
          ≤ Real.exp 1 * (n : ℝ) ^ ((2 : ℝ) / 3) * (2 * (n : ℝ) ^ ((2 : ℝ) / 3)) /
              ((n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3 + ε')) := by
            dsimp [S]
            gcongr
        _ = 2 * Real.exp 1 * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) /
              ((n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3 + ε'))) := by ring
        _ = 2 * Real.exp 1 * (n : ℝ) ^ (-ε') := by
            congr 1
            rw [← Real.rpow_add hn_pos]
            conv_lhs => rhs; lhs; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]
            congr 1
            ring
        _ ≤ Real.exp (-1) := hbase_exp
    have hpow_le : (Real.exp 1 * S n * (m n : ℝ) / ((n : ℝ) * (k n : ℝ))) ^ (k n) ≤
        Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 3 + ε')) := by
      calc (Real.exp 1 * S n * (m n : ℝ) / ((n : ℝ) * (k n : ℝ))) ^ (k n)
          ≤ (Real.exp (-1)) ^ (k n) := pow_le_pow_left₀ (by positivity) hbase_le (k n)
        _ = Real.exp (-(k n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 3 + ε')) := Real.exp_le_exp.mpr (by linarith)
    calc (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
            (n : ℝ) ^ ((1 : ℝ) / 3 + ε) < (B.maxAddSidonCard : ℝ)).card : ℝ) /
          (n.choose (m n) : ℝ)
        ≤ (#𝒞 : ℝ) * (Real.exp 1 * S n * (m n : ℝ) / ((n : ℝ) * (k n : ℝ))) ^ (k n) :=
          hfilt_div
      _ ≤ Real.exp (K * (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log n) ^ 2) *
            Real.exp (-(n : ℝ) ^ ((1 : ℝ) / 3 + ε')) := by gcongr
      _ = Real.exp (K * (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log n) ^ 2 -
            1 * (n : ℝ) ^ ((1 : ℝ) / 3 + ε')) := by
          rw [← Real.exp_add]
          congr 1
          ring
  have hlim := tendsto_exp_mul_rpow_log_sq_sub_rpow_atTop
    hK_pos (by norm_num : (0 : ℝ) ≤ 1 / 3) hε' (by norm_num : (0 : ℝ) < 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ by positivity) hbound_ev

/-- Supercritical Kohayakawa--Lee--Rödl upper-tail bound: for every `2 / 3 ≤ a ≤ 1`, `ε > 0`, and
slice size sequence `m n ≤ n` with `m n / n ^ a → 1`, the fraction of `m n`-element subsets
`B ⊆ Finset.Icc 1 n` with `(B.maxAddSidonCard : ℝ) > (#B : ℝ) ^ (1 / 2 + ε)` tends to `0` as
`n → ∞`. -/
theorem tendsto_random_addSidon_upper_supercritical
    {a ε : ℝ} (ha₁ : (2 : ℝ) / 3 ≤ a) (ha₂ : a ≤ 1) (hε : 0 < ε)
    {m : ℕ → ℕ} (hm_le : ∀ n : ℕ, m n ≤ n)
    (hm_asymp : Filter.Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) ^ a) Filter.atTop (𝓝 1)) :
    Filter.Tendsto (fun n : ℕ ↦
      (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
          (#B : ℝ) ^ ((1 : ℝ) / 2 + ε) < (B.maxAddSidonCard : ℝ)).card : ℝ) /
        (n.choose (m n) : ℝ))
      Filter.atTop (𝓝 0) := by
  classical
  set ε' : ℝ := min ε (1 / 12)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_ub : ε' ≤ 1 / 12 := min_le_right _ _
  obtain ⟨K, hK_pos, hfam⟩ := Nat.exists_sidon_Icc_container_family
  let S : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 - a / 2 + ε' / 3)
  let k : ℕ → ℕ := fun n ↦ ⌊(m n : ℝ) ^ ((1 : ℝ) / 2 + ε')⌋₊ + 1
  have h4_ev : ∀ᶠ n : ℕ in Filter.atTop, (4 : ℝ) ≤ (n : ℝ) ^ (ε' / 3) :=
    ((tendsto_rpow_atTop (by linarith : 0 < ε' / 3)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  have hK1_ev : ∀ᶠ n : ℕ in Filter.atTop, K * (n : ℝ) ^ (-(2 * ε' / 3)) < 1 / 2 := by
    have ht := ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 * ε' / 3)).comp
      tendsto_natCast_atTop_atTop).const_mul K
    rw [mul_zero] at ht
    exact ht.eventually (Iio_mem_nhds (by norm_num))
  have hK2_ev : ∀ᶠ n : ℕ in Filter.atTop, K * (n : ℝ) ^ (-(1 / 6 : ℝ)) < 1 / 2 := by
    have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp
      tendsto_natCast_atTop_atTop).const_mul K
    rw [mul_zero] at ht
    exact ht.eventually (Iio_mem_nhds (by norm_num))
  have hm_lb_ev : ∀ᶠ n : ℕ in Filter.atTop, (1 / 2 : ℝ) ≤ (m n : ℝ) / (n : ℝ) ^ a :=
    (hm_asymp.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun _ h ↦ h.le
  have hm_ub_ev : ∀ᶠ n : ℕ in Filter.atTop, (m n : ℝ) / (n : ℝ) ^ a ≤ 2 :=
    (hm_asymp.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))).mono fun _ h ↦ h.le
  have hbase_ev : ∀ᶠ n : ℕ in Filter.atTop,
      4 * Real.exp 1 * (n : ℝ) ^ (-(ε' / 3)) ≤ Real.exp (-1) := by
    have ht := ((tendsto_rpow_neg_atTop (by linarith : 0 < ε' / 3)).comp
      tendsto_natCast_atTop_atTop).const_mul (4 * Real.exp 1)
    rw [mul_zero] at ht
    exact (ht.eventually (Iio_mem_nhds (Real.exp_pos (-1)))).mono fun _ h ↦ h.le
  have hbound_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
          (#B : ℝ) ^ ((1 : ℝ) / 2 + ε) < (B.maxAddSidonCard : ℝ)).card : ℝ) /
        (n.choose (m n) : ℝ) ≤
      Real.exp (K * (n : ℝ) ^ (a / 2) * (Real.log n) ^ 2 -
        (1 / 2 : ℝ) * (n : ℝ) ^ (a / 2 + a * ε')) := by
    filter_upwards [Filter.eventually_ge_atTop 4, h4_ev, hK1_ev, hK2_ev, hm_lb_ev, hm_ub_ev,
      hbase_ev] with n hn4 h4 hK1 hK2 hm_lb hm_ub hbase_exp
    have hn2 : 2 ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hna_pos : (0 : ℝ) < (n : ℝ) ^ a := Real.rpow_pos_of_pos hn_pos a
    have hm_lb' : (1 / 2 : ℝ) * (n : ℝ) ^ a ≤ (m n : ℝ) := (le_div_iff₀ hna_pos).mp hm_lb
    have hm_ub' : (m n : ℝ) ≤ 2 * (n : ℝ) ^ a := (div_le_iff₀ hna_pos).mp hm_ub
    have h2_le_sqrt : (2 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt' (by norm_num)]
      norm_num
      exact_mod_cast hn4
    have h2_le_na : (2 : ℝ) ≤ (n : ℝ) ^ a := by
      calc (2 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by rwa [← Real.sqrt_eq_rpow]
        _ ≤ (n : ℝ) ^ a := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have hm1 : (1 : ℝ) ≤ (m n : ℝ) := by linarith
    have hS4 : 4 * Real.sqrt n ≤ S n := by
      rw [Real.sqrt_eq_rpow]
      calc 4 * (n : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (n : ℝ) ^ (ε' / 3) * (n : ℝ) ^ ((1 : ℝ) / 2) := by gcongr
        _ = (n : ℝ) ^ (1 / 2 + ε' / 3) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
        _ ≤ S n := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have h1 : (n : ℝ) / (S n) ^ 2 ≤ (n : ℝ) ^ (-(2 * ε' / 3)) := by
      dsimp [S]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have h2 : (n : ℝ) ^ ((1 : ℝ) / 3) / S n ≤ (n : ℝ) ^ (-(1 / 6 : ℝ)) := by
      dsimp [S]
      rw [← Real.rpow_sub hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have hmax_half : max (K * (n : ℝ) / (S n) ^ 2)
        (K * (n : ℝ) ^ ((1 : ℝ) / 3) / S n) < 1 / 2 := by
      refine max_lt ?_ ?_
      · calc K * (n : ℝ) / (S n) ^ 2 = K * ((n : ℝ) / (S n) ^ 2) := by ring
          _ ≤ K * (n : ℝ) ^ (-(2 * ε' / 3)) := by gcongr
          _ < 1 / 2 := hK1
      · calc K * (n : ℝ) ^ ((1 : ℝ) / 3) / S n = K * ((n : ℝ) ^ ((1 : ℝ) / 3) / S n) := by ring
          _ ≤ K * (n : ℝ) ^ (-(1 / 6 : ℝ)) := by gcongr
          _ < 1 / 2 := hK2
    obtain ⟨𝒞, h𝒞_card, h𝒞_sub, h𝒞_cov⟩ := hfam hn2 hS4 hmax_half
    have hmax_na : max ((n : ℝ) / S n) ((n : ℝ) ^ ((1 : ℝ) / 3)) ≤ (n : ℝ) ^ (a / 2) := by
      refine max_le ?_ (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
      dsimp [S]
      conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_sub hn_pos]
      exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have h𝒞_card' : (#𝒞 : ℝ) ≤ Real.exp (K * (n : ℝ) ^ (a / 2) * (Real.log n) ^ 2) :=
      h𝒞_card.trans (Real.exp_le_exp.mpr (by gcongr))
    have hfilt_sub : ((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
          (#B : ℝ) ^ ((1 : ℝ) / 2 + ε) < (B.maxAddSidonCard : ℝ)) ⊆
        ((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦ k n ≤ B.maxAddSidonCard) := by
      intro B hB
      rw [Finset.mem_filter] at hB ⊢
      refine ⟨hB.1, ?_⟩
      have hB_card : (#B : ℝ) = (m n : ℝ) := by
        exact_mod_cast (Finset.mem_powersetCard.mp hB.1).2
      have hlt : (m n : ℝ) ^ ((1 : ℝ) / 2 + ε') < (B.maxAddSidonCard : ℝ) := by
        rw [← hB_card]
        exact (Real.rpow_le_rpow_of_exponent_le (hB_card ▸ hm1) (by linarith)).trans_lt hB.2
      exact (Nat.floor_lt (by positivity)).mpr hlt
    have hcard_le := card_powersetCard_filter_maxAddSidonCard_le_of_container (k := k n)
      hn1 (Nat.succ_pos _) (hm_le n) (by positivity : 0 ≤ S n) h𝒞_sub h𝒞_cov
    have hfilt_div : (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
          (#B : ℝ) ^ ((1 : ℝ) / 2 + ε) < (B.maxAddSidonCard : ℝ)).card : ℝ) /
          (n.choose (m n) : ℝ) ≤
        (#𝒞 : ℝ) * (Real.exp 1 * S n * (m n : ℝ) / ((n : ℝ) * (k n : ℝ))) ^ (k n) :=
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hfilt_sub))
        (Nat.cast_nonneg _)).trans hcard_le
    have hk_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (a / 2 + a * ε') ≤ (k n : ℝ) := by
      have hlt : (m n : ℝ) ^ ((1 : ℝ) / 2 + ε') < (k n : ℝ) := by
        have h1 := Nat.lt_floor_add_one ((m n : ℝ) ^ ((1 : ℝ) / 2 + ε'))
        dsimp [k]
        exact_mod_cast h1
      have hhalf_pow : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 2 + ε') := by
        conv_lhs => rw [← Real.rpow_one (1 / 2 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
      calc (1 / 2 : ℝ) * (n : ℝ) ^ (a / 2 + a * ε')
          ≤ (1 / 2 : ℝ) ^ ((1 : ℝ) / 2 + ε') * ((n : ℝ) ^ a) ^ ((1 : ℝ) / 2 + ε') := by
            rw [← Real.rpow_mul hn_pos.le, show a * ((1 : ℝ) / 2 + ε') = a / 2 + a * ε' by ring]
            gcongr
        _ = ((1 / 2 : ℝ) * (n : ℝ) ^ a) ^ ((1 : ℝ) / 2 + ε') := by
            rw [Real.mul_rpow (by norm_num) hna_pos.le]
        _ ≤ (m n : ℝ) ^ ((1 : ℝ) / 2 + ε') := by gcongr
        _ ≤ (k n : ℝ) := hlt.le
    have hbase_le : Real.exp 1 * S n * (m n : ℝ) / ((n : ℝ) * (k n : ℝ)) ≤ Real.exp (-1) := by
      calc Real.exp 1 * S n * (m n : ℝ) / ((n : ℝ) * (k n : ℝ))
          ≤ Real.exp 1 * (n : ℝ) ^ (1 - a / 2 + ε' / 3) * (2 * (n : ℝ) ^ a) /
              ((n : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ (a / 2 + a * ε'))) := by
            dsimp [S]
            gcongr
        _ = 4 * Real.exp 1 * ((n : ℝ) ^ (1 - a / 2 + ε' / 3) * (n : ℝ) ^ a /
              ((n : ℝ) * (n : ℝ) ^ (a / 2 + a * ε'))) := by ring
        _ = 4 * Real.exp 1 * (n : ℝ) ^ ((1 / 3 - a) * ε') := by
            congr 1
            rw [← Real.rpow_add hn_pos]
            conv_lhs => rhs; lhs; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]
            congr 1
            ring
        _ ≤ 4 * Real.exp 1 * (n : ℝ) ^ (-(ε' / 3)) := by
            have hexp_le : (1 / 3 - a) * ε' ≤ -(ε' / 3) := by nlinarith
            have hr := Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le
            gcongr
        _ ≤ Real.exp (-1) := hbase_exp
    have hpow_le : (Real.exp 1 * S n * (m n : ℝ) / ((n : ℝ) * (k n : ℝ))) ^ (k n) ≤
        Real.exp (-((1 / 2 : ℝ) * (n : ℝ) ^ (a / 2 + a * ε'))) := by
      calc (Real.exp 1 * S n * (m n : ℝ) / ((n : ℝ) * (k n : ℝ))) ^ (k n)
          ≤ (Real.exp (-1)) ^ (k n) := pow_le_pow_left₀ (by positivity) hbase_le (k n)
        _ = Real.exp (-(k n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (-((1 / 2 : ℝ) * (n : ℝ) ^ (a / 2 + a * ε'))) :=
            Real.exp_le_exp.mpr (by linarith)
    calc (((Finset.Icc 1 n).powersetCard (m n) |>.filter fun B ↦
            (#B : ℝ) ^ ((1 : ℝ) / 2 + ε) < (B.maxAddSidonCard : ℝ)).card : ℝ) /
          (n.choose (m n) : ℝ)
        ≤ (#𝒞 : ℝ) * (Real.exp 1 * S n * (m n : ℝ) / ((n : ℝ) * (k n : ℝ))) ^ (k n) :=
          hfilt_div
      _ ≤ Real.exp (K * (n : ℝ) ^ (a / 2) * (Real.log n) ^ 2) *
            Real.exp (-((1 / 2 : ℝ) * (n : ℝ) ^ (a / 2 + a * ε'))) := by gcongr
      _ = Real.exp (K * (n : ℝ) ^ (a / 2) * (Real.log n) ^ 2 -
            (1 / 2 : ℝ) * (n : ℝ) ^ (a / 2 + a * ε')) := by
          rw [← Real.exp_add, sub_eq_add_neg]
  have hlim := tendsto_exp_mul_rpow_log_sq_sub_rpow_atTop
    hK_pos (by linarith : 0 ≤ a / 2) (mul_pos (by linarith : 0 < a) hε')
    (by norm_num : (0 : ℝ) < 1 / 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ by positivity) hbound_ev

end Nat
