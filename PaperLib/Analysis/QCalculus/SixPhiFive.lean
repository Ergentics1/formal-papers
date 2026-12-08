module

public import PaperLib.Analysis.QCalculus.ThreeTermTransform
import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.QBinomial
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Jackson's Terminating, Rogers's Non-Terminating, and Confluent ${}_6\phi_5$ Summations

This module develops Jackson's terminating very-well-poised ${}_6\phi_5$ summation, Rogers's
genuine 3-parameter non-terminating very-well-poised ${}_6\phi_5$ summation with its 4-over-4
infinite product evaluation, and the unrestricted-ratio confluent very-well-poised ${}_5\phi_5$
summation over arbitrary and complete normed fields, including the pole-free $d = 1$ locus via
`QCalculus.vwpFactor` and `QCalculus.deltaBaileyAlpha`.

## Main declarations

* `QCalculus.vwpFactor`, `QCalculus.vwpFactor_def`, `QCalculus.vwpFactor_zero`,
  `QCalculus.vwpFactor_succ`, `QCalculus.vwpFactor_eq_of_one_sub_ne_zero`.
* `QCalculus.sum_jackson_6phi5_poleFree`, `QCalculus.sum_jackson_6phi5`.
* `QCalculus.summable_norm_rogers_6phi5_poleFree`, `QCalculus.summable_rogers_6phi5_poleFree`,
  `QCalculus.tsum_rogers_6phi5_poleFree`, `QCalculus.summable_rogers_6phi5`,
  `QCalculus.tsum_rogers_6phi5`, `QCalculus.tsum_rogers_6phi5_poleFree_witness`.
* `QCalculus.summable_norm_confluent_5phi5_poleFree`,
  `QCalculus.summable_confluent_5phi5_poleFree`, `QCalculus.tsum_confluent_5phi5_poleFree`,
  `QCalculus.summable_confluent_5phi5`, `QCalculus.tsum_confluent_5phi5`,
  `QCalculus.tsum_confluent_5phi5_poleFree_witness`.
-/

@[expose] public section

namespace QCalculus

open TauCeti (qPochhammer qPochhammerInf)

section PrivateHelpers

private lemma qPochhammer_ne_zero_of_le_field {F : Type*} [Field F] {a q : F} {k m : ℕ}
    (hkm : k ≤ m) (hm : qPochhammer a q m ≠ 0) : qPochhammer a q k ≠ 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
  exact left_ne_zero_of_mul (TauCeti.qPochhammer_add a q k r ▸ hm)

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

private lemma prod_sub_eq_pow_mul_qPochhammer {F : Type*} [Field F] {u : F} (hu : u ≠ 0)
    (v q : F) (k : ℕ) :
    (∏ i ∈ Finset.range k, (u - v * q ^ i)) = u ^ k * qPochhammer (v / u) q k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, TauCeti.qPochhammer_succ, pow_succ, ih]; field_simp [hu]

private lemma sum_range_triangular_swap {M : Type*} [AddCommMonoid M]
    (N : ℕ) (f : ℕ → ℕ → M) :
    (∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (k + 1), f k j) =
      ∑ j ∈ Finset.range (N + 1), ∑ r ∈ Finset.range (N - j + 1), f (j + r) j := by
  trans ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1), if j ≤ k then f k j else 0
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN := Finset.mem_range.mp hk
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_filter]; symm
    refine Finset.sum_nbij (fun r ↦ j + r)
      (fun r hr ↦ by
        simp only [Finset.mem_range] at hr; simp only [Finset.mem_filter, Finset.mem_range]; omega)
      (fun _ _ _ _ h ↦ by dsimp at h; omega)
      (fun k hk ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
        exact ⟨k - j, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩)
      (fun _ _ ↦ rfl)

private lemma tendsto_qPochhammer_of_tendsto_zero {𝕜 : Type*} [NormedField 𝕜]
    (q : 𝕜) (x : ℕ) {f : ℕ → 𝕜}
    (hf : Filter.Tendsto f Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N : ℕ ↦ qPochhammer (f N) q x) Filter.atTop (nhds 1) := by
  induction x with
  | zero => simp
  | succ x ih =>
    have hstep : Filter.Tendsto (fun N : ℕ ↦ 1 - f N * q ^ x) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (hf.mul_const (q ^ x))
    simpa [TauCeti.qPochhammer_succ] using ih.mul hstep

private lemma qPochhammerInf_mul_pow_ne_zero {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {a q : 𝕜} (hq : ‖q‖ < 1) (ha : qPochhammerInf a q ≠ 0) (k : ℕ) :
    qPochhammerInf (a * q ^ k) q ≠ 0 :=
  right_ne_zero_of_mul (TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a k ▸ ha)

end PrivateHelpers

/-! ### Jackson's terminating very-well-poised ${}_6\phi_5$ summation -/

section JacksonTerminating

variable {F : Type*} [Field F]

private lemma deltaBaileyAlpha_eq_of_one_sub_ne_zero {d q : F} (hd : 1 - d ≠ 0) (x : ℕ) :
    deltaBaileyAlpha d q x =
      (-1 : F) ^ x * q ^ (x.choose 2) *
        ((1 - d * q ^ (2 * x)) / (1 - d)) * (qPochhammer d q x / qPochhammer q q x) := by
  cases x with
  | zero => simp [div_self hd]
  | succ r =>
    rw [deltaBaileyAlpha_succ, Nat.choose_two_right, Nat.add_sub_cancel,
      TauCeti.qPochhammer_succ_left d q r]; field_simp [hd]

private lemma deltaBailey_partial_sum_finite {d q : F} {N : ℕ}
    (hqN : qPochhammer q q N ≠ 0) (hd2N : qPochhammer (d * q) q (2 * N) ≠ 0)
    {n : ℕ} (hnN : n ≤ N) (R : ℕ) (hRn : R < n) :
    (∑ r ∈ Finset.range (R + 1),
        deltaBaileyAlpha d q r / (qPochhammer (d * q) q (n + r) * qPochhammer q q (n - r))) =
      (-1 : F) ^ R * q ^ ((R + 1).choose 2) * qPochhammer (d * q) q R /
        ((1 - q ^ n) * qPochhammer q q R * qPochhammer (d * q) q (n + R) *
          qPochhammer q q (n - 1 - R)) := by
  have hn : n = (n - 1) + 1 := by omega
  have hqn_ne := qPochhammer_ne_zero_of_le_field hnN hqN
  have h1qn : 1 - q ^ n ≠ 0 := by
    rw [hn, TauCeti.qPochhammer_succ, ← pow_succ', ← hn] at hqn_ne
    exact right_ne_zero_of_mul hqn_ne
  induction R with
  | zero =>
    have hch1 : (1 : ℕ).choose 2 = 0 := rfl
    simp only [hch1, zero_add, Finset.range_one, Finset.sum_singleton, deltaBaileyAlpha_zero,
      add_zero, Nat.sub_zero, pow_zero, TauCeti.qPochhammer_zero, mul_one]
    have hqn1 := qPochhammer_ne_zero_of_le_field (by omega : n - 1 ≤ N) hqN
    have hdn := qPochhammer_ne_zero_of_le_field (by omega : n ≤ 2 * N) hd2N
    conv_lhs => rw [hn, TauCeti.qPochhammer_succ q q (n - 1), ← pow_succ', ← hn]
    field_simp [h1qn, hdn, hqn1]
  | succ R ih =>
    rw [Finset.sum_range_succ, ih (by omega), deltaBaileyAlpha_succ]
    have hsub : n - 1 - R = (n - 1 - (R + 1)) + 1 := by omega
    have hq_sub1 := qPochhammer_ne_zero_of_le_field (by omega : n - 1 - R ≤ N) hqN
    have h1qsub : 1 - q ^ (n - 1 - R) ≠ 0 := by
      rw [hsub, TauCeti.qPochhammer_succ, ← pow_succ', ← hsub] at hq_sub1
      exact right_ne_zero_of_mul hq_sub1
    have hqR1 := qPochhammer_ne_zero_of_le_field (by omega : R + 1 ≤ N) hqN
    have hqR := qPochhammer_ne_zero_of_le_field (Nat.le_succ R) hqR1
    have h1qR1 : 1 - q ^ (R + 1) ≠ 0 :=
      right_ne_zero_of_mul (by rwa [TauCeti.qPochhammer_succ, ← pow_succ'] at hqR1)
    have hdnR1 := qPochhammer_ne_zero_of_le_field (by omega : n + R + 1 ≤ 2 * N) hd2N
    have hdnR := qPochhammer_ne_zero_of_le_field (Nat.le_succ _) hdnR1
    have h1dnR1 : 1 - d * q ^ (n + R + 1) ≠ 0 :=
      right_ne_zero_of_mul (by rwa [TauCeti.qPochhammer_succ, mul_assoc, ← pow_succ'] at hdnR1)
    have hq_sub2 := qPochhammer_ne_zero_of_le_field (by omega : n - 1 - (R + 1) ≤ N) hqN
    have h1 : q ^ (R + 1) * q ^ (n - 1 - R) = q ^ n := by
      rw [← pow_add, show R + 1 + (n - 1 - R) = n by omega]
    have h2 : q ^ (R + 1) * q ^ (R + 1) = q ^ (2 * (R + 1)) := by
      rw [← pow_add, show R + 1 + (R + 1) = 2 * (R + 1) by omega]
    have h3 : q ^ (R + 1) * q ^ (n - 1 - R) * q ^ (R + 1) = q ^ (n + R + 1) := by
      rw [h1, ← pow_add, show n + (R + 1) = n + R + 1 by omega]
    have hchR : (R + 1) * R / 2 = (R + 1).choose 2 := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
    rw [hchR, show n - (R + 1) = n - 1 - R by omega,
      show n + (R + 1) = (n + R) + 1 by omega, TauCeti.qPochhammer_succ q q R, ← pow_succ' q R,
      TauCeti.qPochhammer_succ (d * q) q (n + R), mul_assoc d q (q ^ (n + R)),
      ← pow_succ' q (n + R), TauCeti.qPochhammer_succ (d * q) q R, mul_assoc d q (q ^ R),
      ← pow_succ' q R, choose_two_succ (R + 1), pow_add q ((R + 1).choose 2) (R + 1),
      pow_succ (-1 : F) R]
    conv_lhs => rw [hsub, TauCeti.qPochhammer_succ q q (n - 1 - (R + 1)), ← pow_succ', ← hsub]
    field_simp [h1qn, hqR, h1qR1, hdnR, h1dnR1, hq_sub2, h1qsub]
    rw [← h3, ← h2, ← h1]; ring

private lemma deltaBailey_sum_finite {d q : F} {N : ℕ}
    (hqN : qPochhammer q q N ≠ 0) (hd2N : qPochhammer (d * q) q (2 * N) ≠ 0)
    {n : ℕ} (hnN : n ≤ N) :
    (∑ x ∈ Finset.range (n + 1),
        deltaBaileyAlpha d q x / (qPochhammer (d * q) q (n + x) * qPochhammer q q (n - x))) =
      deltaBaileyBeta (F := F) n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [deltaBaileyBeta_succ, Finset.sum_range_succ,
      deltaBailey_partial_sum_finite hqN hd2N hnN m (Nat.lt_succ_self m), deltaBaileyAlpha_succ]
    have hqm1 := qPochhammer_ne_zero_of_le_field hnN hqN
    have hqm := qPochhammer_ne_zero_of_le_field (Nat.le_succ m) hqm1
    have h1qm1 : 1 - q ^ (m + 1) ≠ 0 :=
      right_ne_zero_of_mul (by rwa [TauCeti.qPochhammer_succ, ← pow_succ'] at hqm1)
    have hd2m2 := qPochhammer_ne_zero_of_le_field (by omega : 2 * (m + 1) ≤ 2 * N) hd2N
    have hd2m1 := qPochhammer_ne_zero_of_le_field (by omega : m + 1 + m ≤ 2 * N) hd2N
    have h1d : 1 - d * q ^ (2 * (m + 1)) ≠ 0 := by
      rw [show 2 * (m + 1) = (m + 1 + m) + 1 by omega, TauCeti.qPochhammer_succ, mul_assoc,
        ← pow_succ', show m + 1 + m + 1 = 2 * (m + 1) by omega] at hd2m2
      exact right_ne_zero_of_mul hd2m2
    have hchm : (m + 1) * m / 2 = (m + 1).choose 2 := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
    rw [hchm, show m + 1 - 1 - m = 0 by omega, Nat.sub_self,
      TauCeti.qPochhammer_zero, mul_one, mul_one, show m + 1 + (m + 1) = (m + 1 + m) + 1 by omega,
      TauCeti.qPochhammer_succ (d * q) q (m + 1 + m), mul_assoc d q, ← pow_succ',
      show m + 1 + m + 1 = 2 * (m + 1) by omega,
      TauCeti.qPochhammer_succ q q m, ← pow_succ' q m, pow_succ (-1 : F) m]
    field_simp [h1qm1, hqm, hd2m1, h1d]; ring

/-- **Pole-free Jackson's terminating very-well-poised ${}_6\phi_5$ summation** over any field `F`:
valid even at $d = 1$ because `QCalculus.deltaBaileyAlpha` has no $1 - d$ denominator. -/
theorem sum_jackson_6phi5_poleFree {d ρ₁ ρ₂ q : F} {N : ℕ}
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hq : q ≠ 0)
    (hqN : qPochhammer q q N ≠ 0)
    (hd2N : qPochhammer (d * q) q (2 * N) ≠ 0)
    (hdρ₁ : qPochhammer (d * q / ρ₁) q N ≠ 0)
    (hdρ₂ : qPochhammer (d * q / ρ₂) q N ≠ 0) :
    (∑ x ∈ Finset.range (N + 1),
        deltaBaileyAlpha d q x * (-1 : F) ^ x * (q ^ (x.choose 2))⁻¹ *
          (qPochhammer ρ₁ q x * qPochhammer ρ₂ q x * qPochhammer ((q ^ N)⁻¹) q x /
            (qPochhammer (d * q / ρ₁) q x * qPochhammer (d * q / ρ₂) q x *
              qPochhammer (d * q ^ (N + 1)) q x)) *
          (d * q ^ (N + 1) / (ρ₁ * ρ₂)) ^ x) =
      qPochhammer (d * q) q N * qPochhammer (d * q / (ρ₁ * ρ₂)) q N /
        (qPochhammer (d * q / ρ₁) q N * qPochhammer (d * q / ρ₂) q N) := by
  by_cases hd0 : d = 0
  · subst hd0
    rw [Finset.sum_range_succ' _ N]
    have htail := Finset.sum_eq_zero (s := Finset.range N) (fun x _ ↦ by
      simp [zero_pow (Nat.succ_ne_zero x)] : ∀ x ∈ Finset.range N,
        deltaBaileyAlpha 0 q (x + 1) * (-1 : F) ^ (x + 1) * (q ^ ((x + 1).choose 2))⁻¹ *
          (qPochhammer ρ₁ q (x + 1) * qPochhammer ρ₂ q (x + 1) *
              qPochhammer ((q ^ N)⁻¹) q (x + 1) /
            (qPochhammer (0 * q / ρ₁) q (x + 1) * qPochhammer (0 * q / ρ₂) q (x + 1) *
              qPochhammer (0 * q ^ (N + 1)) q (x + 1))) *
          (0 * q ^ (N + 1) / (ρ₁ * ρ₂)) ^ (x + 1) = 0)
    rw [htail, zero_add]; simp
  · have hdN := qPochhammer_ne_zero_of_le_field (by omega : N ≤ 2 * N) hd2N
    suffices hkey :
        (∑ x ∈ Finset.range (N + 1),
            deltaBaileyAlpha d q x *
              (qPochhammer ρ₁ q x * qPochhammer ρ₂ q x * (d * q / (ρ₁ * ρ₂)) ^ x /
                qPochhammer (d * q) q (2 * x)) *
              (qPochhammer (d * q / ρ₁ * q ^ x) q (N - x) *
                  qPochhammer (d * q / ρ₂ * q ^ x) q (N - x) /
                (qPochhammer q q (N - x) * qPochhammer (d * q * q ^ (2 * x)) q (N - x)))) =
          qPochhammer (d * q / (ρ₁ * ρ₂)) q N / qPochhammer q q N by
      have hmul := congrArg (fun t ↦
        t * (qPochhammer (d * q) q N * qPochhammer q q N /
          (qPochhammer (d * q / ρ₁) q N * qPochhammer (d * q / ρ₂) q N))) hkey
      rw [Finset.sum_mul] at hmul
      refine (Finset.sum_congr rfl fun x hx ↦ ?_).trans
        (hmul.trans (by field_simp [hqN, hdρ₁, hdρ₂]))
      have hxN : x ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
      have hqNx := qPochhammer_ne_zero_of_le_field (Nat.sub_le N x) hqN
      have hd1_split : qPochhammer (d * q / ρ₁) q N =
          qPochhammer (d * q / ρ₁) q x * qPochhammer (d * q / ρ₁ * q ^ x) q (N - x) := by
        rw [← TauCeti.qPochhammer_add, Nat.add_sub_of_le hxN]
      have hd2_split : qPochhammer (d * q / ρ₂) q N =
          qPochhammer (d * q / ρ₂) q x * qPochhammer (d * q / ρ₂ * q ^ x) q (N - x) := by
        rw [← TauCeti.qPochhammer_add, Nat.add_sub_of_le hxN]
      have hd_nx : qPochhammer (d * q) q (N + x) =
          qPochhammer (d * q) q N * qPochhammer (d * q ^ (N + 1)) q x := by
        rw [TauCeti.qPochhammer_add (d * q) q N x, mul_assoc d q (q ^ N), ← pow_succ' q N]
      have hd_2x : qPochhammer (d * q) q (N + x) =
          qPochhammer (d * q) q (2 * x) * qPochhammer (d * q * q ^ (2 * x)) q (N - x) := by
        rw [← TauCeti.qPochhammer_add, show 2 * x + (N - x) = N + x by omega]
      have hdNx_ne := qPochhammer_ne_zero_of_le_field (by omega : N + x ≤ 2 * N) hd2N
      have hd2x_ne := left_ne_zero_of_mul (hd_2x ▸ hdNx_ne)
      have hd2x_tail := right_ne_zero_of_mul (hd_2x ▸ hdNx_ne)
      have hdNx_tail := right_ne_zero_of_mul (hd_nx ▸ hdNx_ne)
      have hd1x_ne := left_ne_zero_of_mul (hd1_split ▸ hdρ₁)
      have hd2x_ρ₂ := left_ne_zero_of_mul (hd2_split ▸ hdρ₂)
      have hd1_tail0 := right_ne_zero_of_mul (hd1_split ▸ hdρ₁)
      have hd1_tail : qPochhammer (d * q * q ^ x / ρ₁) q (N - x) ≠ 0 := by
        rwa [div_mul_eq_mul_div] at hd1_tail0
      have hd2_tail0 := right_ne_zero_of_mul (hd2_split ▸ hdρ₂)
      have hd2_tail : qPochhammer (d * q * q ^ x / ρ₂) q (N - x) ≠ 0 := by
        rwa [div_mul_eq_mul_div] at hd2_tail0
      have hpow_arg : (d * q ^ (N + 1) / (ρ₁ * ρ₂)) ^ x =
          q ^ (N * x) * (d * q / (ρ₁ * ρ₂)) ^ x := by
        rw [pow_succ' q N, show d * (q * q ^ N) / (ρ₁ * ρ₂) = q ^ N * (d * q / (ρ₁ * ρ₂)) by ring,
          mul_pow, ← pow_mul]
      rw [qPochhammer_inv_pow_eq hq hxN hqNx, hpow_arg, hd1_split, hd2_split,
        div_mul_eq_mul_div (d * q) ρ₁ (q ^ x), div_mul_eq_mul_div (d * q) ρ₂ (q ^ x)]
      have hd_eq := hd_nx.symm.trans hd_2x
      field_simp [hqN, hqNx, hdN, hdNx_tail, hd2x_ne, hd2x_tail, hd1x_ne, hd1_tail,
        hd2x_ρ₂, hd2_tail, pow_ne_zero (x.choose 2) hq, pow_ne_zero (N * x) hq]
      have hsq1 : ((-1 : F) ^ x) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm x 2, pow_mul, neg_one_sq, one_pow]
      rw [hsq1]
      linear_combination deltaBaileyAlpha d q x * qPochhammer ρ₁ q x * qPochhammer ρ₂ q x * (-hd_eq)
    trans ∑ x ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N - x + 1),
        (qPochhammer (d * q / (ρ₁ * ρ₂)) q (N - (x + k)) / qPochhammer q q (N - (x + k))) *
          (qPochhammer ρ₁ q (x + k) * qPochhammer ρ₂ q (x + k) *
            (d * q / (ρ₁ * ρ₂)) ^ (x + k)) *
          (deltaBaileyAlpha d q x /
            (qPochhammer (d * q) q ((x + k) + x) * qPochhammer q q (x + k - x)))
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxN : x ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
      have hqNx := qPochhammer_ne_zero_of_le_field (Nat.sub_le N x) hqN
      have hd_2x : qPochhammer (d * q) q (N + x) =
          qPochhammer (d * q) q (2 * x) * qPochhammer (d * q * q ^ (2 * x)) q (N - x) := by
        rw [← TauCeti.qPochhammer_add, show 2 * x + (N - x) = N + x by omega]
      have hdNx_ne := qPochhammer_ne_zero_of_le_field (by omega : N + x ≤ 2 * N) hd2N
      have hd2x_ne := left_ne_zero_of_mul (hd_2x ▸ hdNx_ne)
      have hd2x_tail := right_ne_zero_of_mul (hd_2x ▸ hdNx_ne)
      have hCx_ne : d * q * q ^ (2 * x) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hd0 hq) (pow_ne_zero (2 * x) hq)
      have hconv := sum_cauchy_qConvolution_poleFree (d * q / ρ₁ * q ^ x) (d * q / ρ₂ * q ^ x)
        hqNx hd2x_tail hCx_ne
      have hrat : (d * q / ρ₁ * q ^ x) * (d * q / ρ₂ * q ^ x) / (d * q * q ^ (2 * x)) =
          d * q / (ρ₁ * ρ₂) := by
        rw [two_mul, pow_add q x x]; field_simp [hd0, hq, hρ₁, hρ₂, pow_ne_zero x hq]
      rw [hrat] at hconv; rw [← hconv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkNx := Finset.mem_range.mp hk
      have hA_ne : d * q / ρ₁ * q ^ x ≠ 0 :=
        mul_ne_zero (div_ne_zero (mul_ne_zero hd0 hq) hρ₁) (pow_ne_zero x hq)
      have hB_ne : d * q / ρ₂ * q ^ x ≠ 0 :=
        mul_ne_zero (div_ne_zero (mul_ne_zero hd0 hq) hρ₂) (pow_ne_zero x hq)
      have hCA : d * q * q ^ (2 * x) / (d * q / ρ₁ * q ^ x) = ρ₁ * q ^ x := by
        rw [two_mul, pow_add q x x]; field_simp [hd0, hq, hρ₁, pow_ne_zero x hq]
      have hCB : d * q * q ^ (2 * x) / (d * q / ρ₂ * q ^ x) = ρ₂ * q ^ x := by
        rw [two_mul, pow_add q x x]; field_simp [hd0, hq, hρ₂, pow_ne_zero x hq]
      rw [prod_sub_eq_pow_mul_qPochhammer hA_ne (d * q * q ^ (2 * x)) q k, hCA,
        prod_sub_eq_pow_mul_qPochhammer hB_ne (d * q * q ^ (2 * x)) q k, hCB,
        show N - x - k = N - (x + k) by omega, Nat.add_sub_cancel_left]
      have hpow_k : (d * q / ρ₁ * q ^ x) ^ k * (d * q / ρ₂ * q ^ x) ^ k /
            (d * q * q ^ (2 * x)) ^ k = (d * q / (ρ₁ * ρ₂)) ^ k := by
        rw [← mul_pow, ← div_pow, hrat]
      have hd_add : qPochhammer (d * q) q (2 * x) * qPochhammer (d * q * q ^ (2 * x)) q k =
          qPochhammer (d * q) q ((x + k) + x) := by
        rw [← TauCeti.qPochhammer_add, show 2 * x + k = x + k + x by omega]
      have hd_k_ne := right_ne_zero_of_mul (hd_add.symm ▸
        qPochhammer_ne_zero_of_le_field (by omega : x + k + x ≤ 2 * N) hd2N)
      have hqk_ne := qPochhammer_ne_zero_of_le_field (by omega : k ≤ N) hqN
      rw [pow_add (d * q / (ρ₁ * ρ₂)) x k, TauCeti.qPochhammer_add ρ₁ q x k,
        TauCeti.qPochhammer_add ρ₂ q x k, ← hd_add]
      calc _ = (qPochhammer (d * q / (ρ₁ * ρ₂)) q (N - (x + k)) / qPochhammer q q (N - (x + k))) *
              (qPochhammer ρ₁ q x * qPochhammer (ρ₁ * q ^ x) q k *
                (qPochhammer ρ₂ q x * qPochhammer (ρ₂ * q ^ x) q k) *
                ((d * q / (ρ₁ * ρ₂)) ^ x *
                  ((d * q / ρ₁ * q ^ x) ^ k * (d * q / ρ₂ * q ^ x) ^ k /
                    (d * q * q ^ (2 * x)) ^ k))) *
              (deltaBaileyAlpha d q x /
                (qPochhammer (d * q) q (2 * x) * qPochhammer (d * q * q ^ (2 * x)) q k *
                  qPochhammer q q k)) := by
            field_simp [hd2x_ne, hd_k_ne, hqk_ne, pow_ne_zero k hCx_ne]
        _ = _ := by rw [hpow_k]
    · rw [← sum_range_triangular_swap N (fun n x ↦
        (qPochhammer (d * q / (ρ₁ * ρ₂)) q (N - n) / qPochhammer q q (N - n)) *
          (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * (d * q / (ρ₁ * ρ₂)) ^ n) *
          (deltaBaileyAlpha d q x /
            (qPochhammer (d * q) q (n + x) * qPochhammer q q (n - x))))]
      have hcollapse : ∀ n ∈ Finset.range (N + 1),
          (∑ x ∈ Finset.range (n + 1),
              (qPochhammer (d * q / (ρ₁ * ρ₂)) q (N - n) / qPochhammer q q (N - n)) *
                (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * (d * q / (ρ₁ * ρ₂)) ^ n) *
                (deltaBaileyAlpha d q x /
                  (qPochhammer (d * q) q (n + x) * qPochhammer q q (n - x)))) =
            (qPochhammer (d * q / (ρ₁ * ρ₂)) q (N - n) / qPochhammer q q (N - n)) *
              (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * (d * q / (ρ₁ * ρ₂)) ^ n) *
              deltaBaileyBeta (F := F) n := fun n hn ↦ by
        rw [← Finset.mul_sum, deltaBailey_sum_finite hqN hd2N
          (Nat.le_of_lt_succ (Finset.mem_range.mp hn))]
      rw [Finset.sum_congr rfl hcollapse, Finset.sum_range_succ' _ N]; simp

/-- **Jackson's terminating very-well-poised ${}_6\phi_5$ summation** over any field `F` when
`1 - d ≠ 0`. -/
theorem sum_jackson_6phi5 {d ρ₁ ρ₂ q : F} {N : ℕ}
    (hd : 1 - d ≠ 0) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hq : q ≠ 0)
    (hqN : qPochhammer q q N ≠ 0)
    (hd2N : qPochhammer (d * q) q (2 * N) ≠ 0)
    (hdρ₁ : qPochhammer (d * q / ρ₁) q N ≠ 0)
    (hdρ₂ : qPochhammer (d * q / ρ₂) q N ≠ 0) :
    (∑ x ∈ Finset.range (N + 1),
        ((1 - d * q ^ (2 * x)) / (1 - d)) *
          (qPochhammer d q x * qPochhammer ρ₁ q x * qPochhammer ρ₂ q x *
              qPochhammer ((q ^ N)⁻¹) q x /
            (qPochhammer q q x * qPochhammer (d * q / ρ₁) q x * qPochhammer (d * q / ρ₂) q x *
              qPochhammer (d * q ^ (N + 1)) q x)) *
          (d * q ^ (N + 1) / (ρ₁ * ρ₂)) ^ x) =
      qPochhammer (d * q) q N * qPochhammer (d * q / (ρ₁ * ρ₂)) q N /
        (qPochhammer (d * q / ρ₁) q N * qPochhammer (d * q / ρ₂) q N) := by
  rw [← sum_jackson_6phi5_poleFree hρ₁ hρ₂ hq hqN hd2N hdρ₁ hdρ₂]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hsign : (-1 : F) ^ x * (-1 : F) ^ x = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hqp : q ^ (x.choose 2) * (q ^ (x.choose 2))⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero _ hq)
  rw [deltaBaileyAlpha_eq_of_one_sub_ne_zero hd x]; symm
  calc _ = ((-1 : F) ^ x * (-1 : F) ^ x) * (q ^ x.choose 2 * (q ^ x.choose 2)⁻¹) *
          (((1 - d * q ^ (2 * x)) / (1 - d)) *
            (qPochhammer d q x * qPochhammer ρ₁ q x * qPochhammer ρ₂ q x *
                qPochhammer ((q ^ N)⁻¹) q x /
              (qPochhammer q q x * qPochhammer (d * q / ρ₁) q x * qPochhammer (d * q / ρ₂) q x *
                qPochhammer (d * q ^ (N + 1)) q x)) *
            (d * q ^ (N + 1) / (ρ₁ * ρ₂)) ^ x) := by ring
    _ = _ := by rw [hsign, hqp, one_mul, one_mul]

end JacksonTerminating

/-! ### Rogers's non-terminating very-well-poised ${}_6\phi_5$ summation -/

section VeryWellPoisedFactor

variable {F : Type*} [Field F]

/-- Pole-free very-well-poised leading factor
$\gamma_n(d; q) = \frac{(1 - d q^{2n})(d q; q)_{n - 1}}{(q; q)_n}$ for $n \ge 1$ and $1$ for
$n = 0$, matching $\frac{1 - d q^{2n}}{1 - d} \frac{(d; q)_n}{(q; q)_n}$ whenever $1 - d \ne 0$
while remaining well-defined at $d = 1$. -/
def vwpFactor (d q : F) (n : ℕ) : F :=
  if n = 0 then 1 else
    (1 - d * q ^ (2 * n)) * qPochhammer (d * q) q (n - 1) / qPochhammer q q n

/-- Defining formula for `QCalculus.vwpFactor`. -/
theorem vwpFactor_def (d q : F) (n : ℕ) :
    vwpFactor d q n = if n = 0 then 1 else
      (1 - d * q ^ (2 * n)) * qPochhammer (d * q) q (n - 1) / qPochhammer q q n := rfl

@[simp, grind =] theorem vwpFactor_zero (d q : F) : vwpFactor d q 0 = 1 := rfl

@[simp, grind =] theorem vwpFactor_succ (d q : F) (n : ℕ) :
    vwpFactor d q (n + 1) =
      (1 - d * q ^ (2 * (n + 1))) * qPochhammer (d * q) q n / qPochhammer q q (n + 1) := rfl

/-- Standard very-well-poised form of `QCalculus.vwpFactor` when `1 - d ≠ 0`. -/
theorem vwpFactor_eq_of_one_sub_ne_zero {d q : F} (hd : 1 - d ≠ 0) (n : ℕ) :
    vwpFactor d q n =
      ((1 - d * q ^ (2 * n)) / (1 - d)) * (qPochhammer d q n / qPochhammer q q n) := by
  cases n with
  | zero => simp [div_self hd]
  | succ r =>
    rw [vwpFactor_succ, TauCeti.qPochhammer_succ_left d q r]; field_simp [hd]

private def rogersTerm (d ρ₁ ρ₂ ρ₃ q : F) (n : ℕ) : F :=
  vwpFactor d q n *
    (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * qPochhammer ρ₃ q n /
      (qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n *
        qPochhammer (d * q / ρ₃) q n)) *
    (d * q / (ρ₁ * ρ₂ * ρ₃)) ^ n

private def rogersTail (d ρ₁ ρ₂ ρ₃ q : F) (n : ℕ) : F :=
  (qPochhammer (d * q) q n * qPochhammer (ρ₁ * q) q n *
      qPochhammer ρ₂ q (n + 1) * qPochhammer ρ₃ q (n + 1) /
    (qPochhammer q q n * qPochhammer (d * q / ρ₁) q n *
      qPochhammer (d * q / ρ₂) q (n + 1) * qPochhammer (d * q / ρ₃) q (n + 1))) *
    (d * q / (ρ₂ * ρ₃)) * (d * q / (ρ₁ * ρ₂ * ρ₃)) ^ n

private lemma rogersTerm_cycle (d ρ₁ ρ₂ ρ₃ q : F) (n : ℕ) :
    rogersTerm d ρ₁ ρ₂ ρ₃ q n = rogersTerm d ρ₂ ρ₃ ρ₁ q n := by
  simp only [rogersTerm, show ρ₁ * ρ₂ * ρ₃ = ρ₂ * ρ₃ * ρ₁ by ring]
  ring

private lemma rogers_telescoping_poly {d ρ₁ ρ₂ ρ₃ q u : F}
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hρ₃ : ρ₃ ≠ 0) :
    (1 - d * q ^ 2 * u ^ 2) * (1 - ρ₁) * (1 - d * q ^ 2 * u / ρ₂) *
        (1 - d * q ^ 2 * u / ρ₃) * (d * q / (ρ₁ * ρ₂ * ρ₃)) -
      (1 - d * q ^ 3 * u ^ 2) * (1 - d * q * u) * (1 - ρ₁ * q * u) *
        (1 - d * q / (ρ₂ * ρ₃)) * (d * q / (ρ₁ * ρ₂ * ρ₃)) =
    (1 - d * q * u) * (1 - ρ₁ * q * u) * (1 - ρ₂ * q * u) * (1 - ρ₃ * q * u) *
        (d * q / (ρ₂ * ρ₃)) * (d * q / (ρ₁ * ρ₂ * ρ₃)) -
      (1 - q * u) * (1 - d * q * u / ρ₁) * (1 - d * q ^ 2 * u / ρ₂) *
        (1 - d * q ^ 2 * u / ρ₃) * (d * q / (ρ₂ * ρ₃)) := by
  field_simp [hρ₁, hρ₂, hρ₃]; ring

private lemma rogersTerm_shift_zero {d ρ₁ ρ₂ ρ₃ q : F}
    (hρ₂ : ρ₂ ≠ 0) (hρ₃ : ρ₃ ≠ 0)
    (h12 : 1 - d * q / ρ₂ ≠ 0) (h13 : 1 - d * q / ρ₃ ≠ 0) :
    rogersTerm d ρ₁ ρ₂ ρ₃ q 0 -
      ((1 - d * q) * (1 - d * q / (ρ₂ * ρ₃)) / ((1 - d * q / ρ₂) * (1 - d * q / ρ₃))) *
        rogersTerm (d * q) (ρ₁ * q) ρ₂ ρ₃ q 0 =
      rogersTail d ρ₁ ρ₂ ρ₃ q 0 := by
  simp only [rogersTerm, rogersTail, vwpFactor_zero, zero_add, TauCeti.qPochhammer_zero,
    TauCeti.qPochhammer_one, pow_zero, mul_one, one_mul, div_one]
  refine mul_right_cancel₀ (mul_ne_zero h12 h13) ?_
  rw [sub_mul, one_mul, div_mul_cancel₀ _ (mul_ne_zero h12 h13), mul_right_comm,
    div_mul_cancel₀ _ (mul_ne_zero h12 h13)]
  field_simp [hρ₂, hρ₃]; ring

private lemma rogersTerm_shift_succ {d ρ₁ ρ₂ ρ₃ q : F} {k : ℕ}
    (hq : q ≠ 0) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hρ₃ : ρ₃ ≠ 0)
    (hqk : qPochhammer q q (k + 1) ≠ 0)
    (hdρ₁ : qPochhammer (d * q / ρ₁) q (k + 1) ≠ 0)
    (hdρ₂ : qPochhammer (d * q / ρ₂) q (k + 2) ≠ 0)
    (hdρ₃ : qPochhammer (d * q / ρ₃) q (k + 2) ≠ 0) :
    rogersTerm d ρ₁ ρ₂ ρ₃ q (k + 1) -
      ((1 - d * q) * (1 - d * q / (ρ₂ * ρ₃)) / ((1 - d * q / ρ₂) * (1 - d * q / ρ₃))) *
        rogersTerm (d * q) (ρ₁ * q) ρ₂ ρ₃ q (k + 1) =
      rogersTail d ρ₁ ρ₂ ρ₃ q (k + 1) - rogersTail d ρ₁ ρ₂ ρ₃ q k := by
  have hqk_eq : qPochhammer q q (k + 1) = qPochhammer q q k * (1 - q * q ^ k) :=
    TauCeti.qPochhammer_succ q q k
  have hd1_eq : qPochhammer (d * q / ρ₁) q (k + 1) =
      qPochhammer (d * q / ρ₁) q k * (1 - d * q * q ^ k / ρ₁) := by
    rw [TauCeti.qPochhammer_succ, div_mul_eq_mul_div]
  have hd2_succ : qPochhammer (d * q / ρ₂) q (k + 2) =
      qPochhammer (d * q / ρ₂) q (k + 1) * (1 - d * q ^ 2 * q ^ k / ρ₂) := by
    rw [TauCeti.qPochhammer_succ, pow_succ' q k,
      show d * q / ρ₂ * (q * q ^ k) = d * q ^ 2 * q ^ k / ρ₂ by ring]
  have hd3_succ : qPochhammer (d * q / ρ₃) q (k + 2) =
      qPochhammer (d * q / ρ₃) q (k + 1) * (1 - d * q ^ 2 * q ^ k / ρ₃) := by
    rw [TauCeti.qPochhammer_succ, pow_succ' q k,
      show d * q / ρ₃ * (q * q ^ k) = d * q ^ 2 * q ^ k / ρ₃ by ring]
  have hd2_left : qPochhammer (d * q / ρ₂) q (k + 2) =
      (1 - d * q / ρ₂) * qPochhammer (d * q * q / ρ₂) q (k + 1) := by
    rw [TauCeti.qPochhammer_succ_left, div_mul_eq_mul_div]
  have hd3_left : qPochhammer (d * q / ρ₃) q (k + 2) =
      (1 - d * q / ρ₃) * qPochhammer (d * q * q / ρ₃) q (k + 1) := by
    rw [TauCeti.qPochhammer_succ_left, div_mul_eq_mul_div]
  have h1q := right_ne_zero_of_mul (hqk_eq ▸ hqk)
  have h1d1 := right_ne_zero_of_mul (hd1_eq ▸ hdρ₁)
  have h1d2 := right_ne_zero_of_mul (hd2_succ ▸ hdρ₂)
  have h1d3 := right_ne_zero_of_mul (hd3_succ ▸ hdρ₃)
  have hq_k := left_ne_zero_of_mul (hqk_eq ▸ hqk)
  have hd1_k := left_ne_zero_of_mul (hd1_eq ▸ hdρ₁)
  have hd2_k1 := left_ne_zero_of_mul (hd2_succ ▸ hdρ₂)
  have hd3_k1 := left_ne_zero_of_mul (hd3_succ ▸ hdρ₃)
  have hd2_0 := left_ne_zero_of_mul (hd2_left ▸ hdρ₂)
  have hd2_sh := right_ne_zero_of_mul (hd2_left ▸ hdρ₂)
  have hd3_0 := left_ne_zero_of_mul (hd3_left ▸ hdρ₃)
  have hd3_sh := right_ne_zero_of_mul (hd3_left ▸ hdρ₃)
  have hz_eq : d * q * q / (ρ₁ * q * ρ₂ * ρ₃) = d * q / (ρ₁ * ρ₂ * ρ₃) := by
    field_simp [hq, hρ₁, hρ₂, hρ₃]
  have hd1_sh : d * q * q / (ρ₁ * q) = d * q / ρ₁ := by field_simp [hq, hρ₁]
  have hdq_shift : (1 - d * q) * qPochhammer (d * q * q) q k =
      qPochhammer (d * q) q k * (1 - d * q * q ^ k) := by
    rw [← TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ]
  have hpow2 : q ^ (2 * (k + 1)) = q ^ 2 * (q ^ k) ^ 2 := by
    rw [mul_add, pow_add, mul_comm 2 k, pow_mul]; ring
  set Pnum : F := qPochhammer (d * q) q k * qPochhammer (ρ₁ * q) q k *
    qPochhammer ρ₂ q (k + 1) * qPochhammer ρ₃ q (k + 1) * (d * q / (ρ₁ * ρ₂ * ρ₃)) ^ k
  set Pden : F := qPochhammer q q k * qPochhammer (d * q / ρ₁) q k *
    qPochhammer (d * q / ρ₂) q (k + 1) * qPochhammer (d * q / ρ₃) q (k + 1)
  have hPden : Pden ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hq_k hd1_k) hd2_k1) hd3_k1
  set P : F := Pnum / Pden
  set D : F := (1 - q * q ^ k) * (1 - d * q * q ^ k / ρ₁) *
    (1 - d * q ^ 2 * q ^ k / ρ₂) * (1 - d * q ^ 2 * q ^ k / ρ₃)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h1q h1d1) h1d2) h1d3
  have hPD : Pden * D ≠ 0 := mul_ne_zero hPden hD
  have hPD_mul : ∀ X : F, P / D * X = Pnum * X / (Pden * D) := fun X ↦ by
    dsimp only [P]; rw [div_div, div_mul_eq_mul_div]
  have hT1 : rogersTerm d ρ₁ ρ₂ ρ₃ q (k + 1) =
      P / D * ((1 - d * q ^ 2 * (q ^ k) ^ 2) * (1 - ρ₁) *
        (1 - d * q ^ 2 * q ^ k / ρ₂) * (1 - d * q ^ 2 * q ^ k / ρ₃) *
        (d * q / (ρ₁ * ρ₂ * ρ₃))) := by
    rw [hPD_mul]; simp only [rogersTerm, vwpFactor_succ]
    rw [hpow2, TauCeti.qPochhammer_succ_left ρ₁ q k, hqk_eq, hd1_eq,
      pow_succ (d * q / (ρ₁ * ρ₂ * ρ₃)) k, div_mul_div_comm, div_mul_eq_mul_div]
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hq_k h1q)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hd1_k h1d1) hd2_k1) hd3_k1)) hPD]
    dsimp only [Pnum, Pden, D]; ring
  have hT2 : ((1 - d * q) * (1 - d * q / (ρ₂ * ρ₃)) / ((1 - d * q / ρ₂) * (1 - d * q / ρ₃))) *
        rogersTerm (d * q) (ρ₁ * q) ρ₂ ρ₃ q (k + 1) =
      P / D * ((1 - d * q ^ 3 * (q ^ k) ^ 2) * (1 - d * q * q ^ k) *
        (1 - ρ₁ * q * q ^ k) * (1 - d * q / (ρ₂ * ρ₃)) * (d * q / (ρ₁ * ρ₂ * ρ₃))) := by
    rw [hPD_mul]; simp only [rogersTerm, vwpFactor_succ]
    rw [hz_eq, hd1_sh, hpow2, hqk_eq, hd1_eq, pow_succ (d * q / (ρ₁ * ρ₂ * ρ₃)) k,
      TauCeti.qPochhammer_succ (ρ₁ * q) q k,
      show 1 - d * q * (q ^ 2 * (q ^ k) ^ 2) = 1 - d * q ^ 3 * (q ^ k) ^ 2 by ring,
      div_mul_div_comm, div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc, div_div,
      mul_comm _ ((1 - d * q / ρ₂) * (1 - d * q / ρ₃))]
    have h2eq : (1 - d * q / ρ₂) * qPochhammer (d * q * q / ρ₂) q (k + 1) =
        qPochhammer (d * q / ρ₂) q (k + 1) * (1 - d * q ^ 2 * q ^ k / ρ₂) :=
      hd2_left.symm.trans hd2_succ
    have h3eq : (1 - d * q / ρ₃) * qPochhammer (d * q * q / ρ₃) q (k + 1) =
        qPochhammer (d * q / ρ₃) q (k + 1) * (1 - d * q ^ 2 * q ^ k / ρ₃) :=
      hd3_left.symm.trans hd3_succ
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hd2_0 hd3_0)
      (mul_ne_zero (mul_ne_zero hq_k h1q)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hd1_k h1d1) hd2_sh) hd3_sh))) hPD]
    have hL : (1 - d * q) * (1 - d * q / (ρ₂ * ρ₃)) *
        ((1 - d * q ^ 3 * (q ^ k) ^ 2) * qPochhammer (d * q * q) q k *
          (qPochhammer (ρ₁ * q) q k * (1 - ρ₁ * q * q ^ k) * qPochhammer ρ₂ q (k + 1) *
            qPochhammer ρ₃ q (k + 1)) *
          ((d * q / (ρ₁ * ρ₂ * ρ₃)) ^ k * (d * q / (ρ₁ * ρ₂ * ρ₃)))) * (Pden * D) =
        ((1 - d * q) * qPochhammer (d * q * q) q k) * (1 - d * q / (ρ₂ * ρ₃)) *
          (1 - d * q ^ 3 * (q ^ k) ^ 2) * qPochhammer (ρ₁ * q) q k * (1 - ρ₁ * q * q ^ k) *
          qPochhammer ρ₂ q (k + 1) * qPochhammer ρ₃ q (k + 1) *
          (d * q / (ρ₁ * ρ₂ * ρ₃)) ^ k * (d * q / (ρ₁ * ρ₂ * ρ₃)) * (Pden * D) := by ring
    have hR : (1 - d * q / ρ₂) * (1 - d * q / ρ₃) *
        (qPochhammer q q k * (1 - q * q ^ k) *
          (qPochhammer (d * q / ρ₁) q k * (1 - d * q * q ^ k / ρ₁) *
            qPochhammer (d * q * q / ρ₂) q (k + 1) *
            qPochhammer (d * q * q / ρ₃) q (k + 1))) =
        ((1 - d * q / ρ₂) * qPochhammer (d * q * q / ρ₂) q (k + 1)) *
          ((1 - d * q / ρ₃) * qPochhammer (d * q * q / ρ₃) q (k + 1)) *
          qPochhammer q q k * (1 - q * q ^ k) *
          qPochhammer (d * q / ρ₁) q k * (1 - d * q * q ^ k / ρ₁) := by ring
    rw [hL, hdq_shift, hR, h2eq, h3eq]; dsimp only [Pnum, Pden, D]; ring
  have hD1 : rogersTail d ρ₁ ρ₂ ρ₃ q (k + 1) =
      P / D * ((1 - d * q * q ^ k) * (1 - ρ₁ * q * q ^ k) * (1 - ρ₂ * q * q ^ k) *
        (1 - ρ₃ * q * q ^ k) * (d * q / (ρ₂ * ρ₃)) * (d * q / (ρ₁ * ρ₂ * ρ₃))) := by
    rw [hPD_mul]; simp only [rogersTail]
    rw [TauCeti.qPochhammer_succ (d * q) q k, TauCeti.qPochhammer_succ (ρ₁ * q) q k,
      TauCeti.qPochhammer_succ ρ₂ q (k + 1), TauCeti.qPochhammer_succ ρ₃ q (k + 1),
      hqk_eq, hd1_eq, hd2_succ, hd3_succ, pow_succ (d * q / (ρ₁ * ρ₂ * ρ₃)) k, pow_succ' q k,
      div_mul_eq_mul_div, div_mul_eq_mul_div]
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hq_k h1q)
      (mul_ne_zero hd1_k h1d1)) (mul_ne_zero hd2_k1 h1d2)) (mul_ne_zero hd3_k1 h1d3)) hPD]
    dsimp only [Pnum, Pden, D]; ring
  have hD0 : rogersTail d ρ₁ ρ₂ ρ₃ q k =
      P / D * ((1 - q * q ^ k) * (1 - d * q * q ^ k / ρ₁) *
        (1 - d * q ^ 2 * q ^ k / ρ₂) * (1 - d * q ^ 2 * q ^ k / ρ₃) * (d * q / (ρ₂ * ρ₃))) := by
    rw [show rogersTail d ρ₁ ρ₂ ρ₃ q k = P * (d * q / (ρ₂ * ρ₃)) by
        simp only [rogersTail, P, Pnum, Pden]; ring,
      show (1 - q * q ^ k) * (1 - d * q * q ^ k / ρ₁) * (1 - d * q ^ 2 * q ^ k / ρ₂) *
        (1 - d * q ^ 2 * q ^ k / ρ₃) = D from rfl, ← mul_assoc, div_mul_cancel₀ _ hD]
  rw [hT1, hT2, hD1, hD0, ← mul_sub, ← mul_sub, rogers_telescoping_poly hρ₁ hρ₂ hρ₃]

private lemma sum_rogersTerm_shift {d ρ₁ ρ₂ ρ₃ q : F}
    (hq : q ≠ 0) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hρ₃ : ρ₃ ≠ 0)
    (hq_ne : ∀ m : ℕ, qPochhammer q q m ≠ 0)
    (hdρ₁ : ∀ m : ℕ, qPochhammer (d * q / ρ₁) q m ≠ 0)
    (hdρ₂ : ∀ m : ℕ, qPochhammer (d * q / ρ₂) q m ≠ 0)
    (hdρ₃ : ∀ m : ℕ, qPochhammer (d * q / ρ₃) q m ≠ 0) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), rogersTerm d ρ₁ ρ₂ ρ₃ q n) -
      ((1 - d * q) * (1 - d * q / (ρ₂ * ρ₃)) / ((1 - d * q / ρ₂) * (1 - d * q / ρ₃))) *
        (∑ n ∈ Finset.range (N + 1), rogersTerm (d * q) (ρ₁ * q) ρ₂ ρ₃ q n) =
      rogersTail d ρ₁ ρ₂ ρ₃ q N := by
  induction N with
  | zero =>
    have h12 : 1 - d * q / ρ₂ ≠ 0 := by simpa using hdρ₂ 1
    have h13 : 1 - d * q / ρ₃ ≠ 0 := by simpa using hdρ₃ 1
    simpa only [zero_add, Finset.range_one, Finset.sum_singleton] using
      rogersTerm_shift_zero hρ₂ hρ₃ h12 h13
  | succ k ih =>
    rw [Finset.sum_range_succ (rogersTerm d ρ₁ ρ₂ ρ₃ q),
      Finset.sum_range_succ (rogersTerm (d * q) (ρ₁ * q) ρ₂ ρ₃ q), mul_add]
    have hstep := rogersTerm_shift_succ hq hρ₁ hρ₂ hρ₃ (hq_ne (k + 1)) (hdρ₁ (k + 1))
      (hdρ₂ (k + 2)) (hdρ₃ (k + 2))
    linear_combination ih + hstep

end VeryWellPoisedFactor

section RogersNonTerminating

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma norm_vwpFactor_le {d q : 𝕜} {D : ℝ} (hq : ‖q‖ < 1) (hd : ‖d‖ ≤ D) (n : ℕ) :
    ‖vwpFactor d q n‖ ≤
      max 1 ((1 + D) * Real.exp (D * ‖q‖ / (1 - ‖q‖)) *
        ((1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖)) := by
  have hq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let B_q : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖
  cases n with
  | zero => simp
  | succ r =>
    refine le_trans ?_ (le_max_right 1 _)
    rw [vwpFactor_succ, div_eq_mul_inv, norm_mul, norm_mul]
    have hD_nn : 0 ≤ D := (norm_nonneg d).trans hd
    have h1 : ‖1 - d * q ^ (2 * (r + 1))‖ ≤ 1 + D :=
      (norm_sub_le (1 : 𝕜) _).trans (by
        have hqp : ‖q‖ ^ (2 * (r + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
        rw [norm_one, norm_mul, norm_pow]
        linarith [mul_le_of_le_one_right (norm_nonneg d) hqp])
    have h2 : ‖qPochhammer (d * q) q r‖ ≤ Real.exp (D * ‖q‖ / (1 - ‖q‖)) := by
      refine (norm_qPochhammer_le_exp (d * q) hq r).trans (Real.exp_le_exp.mpr ?_)
      rw [norm_mul]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hd (norm_nonneg q)) (sub_nonneg.mpr hq.le)
    have h3 := norm_inv_qPochhammer_le hq hq_inf (r + 1)
    have hBq_nn : 0 ≤ B_q := by dsimp [B_q]; positivity
    gcongr

/-- Absolute summability of Rogers's pole-free 3-parameter non-terminating ${}_6\phi_5$ series. -/
theorem summable_norm_rogers_6phi5_poleFree {d ρ₁ ρ₂ ρ₃ q : 𝕜}
    (hq : ‖q‖ < 1) (hx : ‖d * q / (ρ₁ * ρ₂ * ρ₃)‖ < 1)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0)
    (hdρ₃ : qPochhammerInf (d * q / ρ₃) q ≠ 0) :
    Summable fun n : ℕ ↦
      ‖vwpFactor d q n *
          (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * qPochhammer ρ₃ q n /
            (qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n *
              qPochhammer (d * q / ρ₃) q n)) *
          (d * q / (ρ₁ * ρ₂ * ρ₃)) ^ n‖ := by
  let B_q : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖
  let C : ℝ := max 1 ((1 + ‖d‖) * Real.exp (‖d‖ * ‖q‖ / (1 - ‖q‖)) * B_q)
  let B₁ : ℝ := (1 + ‖d * q / ρ₁‖) * Real.exp (‖d * q / ρ₁‖ / (1 - ‖q‖)) /
    ‖qPochhammerInf (d * q / ρ₁) q‖
  let B₂ : ℝ := (1 + ‖d * q / ρ₂‖) * Real.exp (‖d * q / ρ₂‖ / (1 - ‖q‖)) /
    ‖qPochhammerInf (d * q / ρ₂) q‖
  let B₃ : ℝ := (1 + ‖d * q / ρ₃‖) * Real.exp (‖d * q / ρ₃‖ / (1 - ‖q‖)) /
    ‖qPochhammerInf (d * q / ρ₃) q‖
  let K : ℝ := C * Real.exp (‖ρ₁‖ / (1 - ‖q‖)) * Real.exp (‖ρ₂‖ / (1 - ‖q‖)) *
    Real.exp (‖ρ₃‖ / (1 - ‖q‖)) * B₁ * B₂ * B₃
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg _) hx).mul_left K)
  rw [div_eq_mul_inv, mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_mul, norm_mul, norm_pow]
  have h0 : ‖vwpFactor d q n‖ ≤ C := norm_vwpFactor_le hq le_rfl n
  have h1 := norm_qPochhammer_le_exp ρ₁ hq n
  have h2 := norm_qPochhammer_le_exp ρ₂ hq n
  have h3 := norm_qPochhammer_le_exp ρ₃ hq n
  have h4 := norm_inv_qPochhammer_le hq hdρ₁ n
  have h5 := norm_inv_qPochhammer_le hq hdρ₂ n
  have h6 := norm_inv_qPochhammer_le hq hdρ₃ n
  have hC_nn : 0 ≤ C := le_trans zero_le_one (le_max_left 1 _)
  have hB₁_nn : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hB₂_nn : 0 ≤ B₂ := by dsimp [B₂]; positivity
  have hB₃_nn : 0 ≤ B₃ := by dsimp [B₃]; positivity
  calc _ = (‖vwpFactor d q n‖ * ‖qPochhammer ρ₁ q n‖ * ‖qPochhammer ρ₂ q n‖ *
          ‖qPochhammer ρ₃ q n‖ * ‖(qPochhammer (d * q / ρ₁) q n)⁻¹‖ *
          ‖(qPochhammer (d * q / ρ₂) q n)⁻¹‖ * ‖(qPochhammer (d * q / ρ₃) q n)⁻¹‖) *
          ‖d * q / (ρ₁ * ρ₂ * ρ₃)‖ ^ n := by ring
    _ ≤ K * ‖d * q / (ρ₁ * ρ₂ * ρ₃)‖ ^ n := by dsimp [K]; gcongr

/-- Summability of Rogers's pole-free 3-parameter non-terminating ${}_6\phi_5$ series. -/
theorem summable_rogers_6phi5_poleFree {d ρ₁ ρ₂ ρ₃ q : 𝕜}
    (hq : ‖q‖ < 1) (hx : ‖d * q / (ρ₁ * ρ₂ * ρ₃)‖ < 1)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0)
    (hdρ₃ : qPochhammerInf (d * q / ρ₃) q ≠ 0) :
    Summable fun n : ℕ ↦
      vwpFactor d q n *
        (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * qPochhammer ρ₃ q n /
          (qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n *
            qPochhammer (d * q / ρ₃) q n)) *
        (d * q / (ρ₁ * ρ₂ * ρ₃)) ^ n :=
  (summable_norm_rogers_6phi5_poleFree hq hx hdρ₁ hdρ₂ hdρ₃).of_norm

private lemma tendsto_rogersTail_zero {d ρ₁ ρ₂ ρ₃ q : 𝕜}
    (hq : ‖q‖ < 1) (hx : ‖d * q / (ρ₁ * ρ₂ * ρ₃)‖ < 1)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0)
    (hdρ₃ : qPochhammerInf (d * q / ρ₃) q ≠ 0) :
    Filter.Tendsto (rogersTail d ρ₁ ρ₂ ρ₃ q) Filter.atTop (nhds 0) := by
  have hq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let B_q : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖
  let B₁ : ℝ := (1 + ‖d * q / ρ₁‖) * Real.exp (‖d * q / ρ₁‖ / (1 - ‖q‖)) /
    ‖qPochhammerInf (d * q / ρ₁) q‖
  let B₂ : ℝ := (1 + ‖d * q / ρ₂‖) * Real.exp (‖d * q / ρ₂‖ / (1 - ‖q‖)) /
    ‖qPochhammerInf (d * q / ρ₂) q‖
  let B₃ : ℝ := (1 + ‖d * q / ρ₃‖) * Real.exp (‖d * q / ρ₃‖ / (1 - ‖q‖)) /
    ‖qPochhammerInf (d * q / ρ₃) q‖
  let K : ℝ := Real.exp (‖d * q‖ / (1 - ‖q‖)) * Real.exp (‖ρ₁ * q‖ / (1 - ‖q‖)) *
    Real.exp (‖ρ₂‖ / (1 - ‖q‖)) * Real.exp (‖ρ₃‖ / (1 - ‖q‖)) *
    B_q * B₁ * B₂ * B₃ * ‖d * q / (ρ₂ * ρ₃)‖
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (g := fun n : ℕ ↦
    K * ‖d * q / (ρ₁ * ρ₂ * ρ₃)‖ ^ n) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_)
  · dsimp only [rogersTail]
    rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
    have h0 := norm_qPochhammer_le_exp (d * q) hq n
    have h1 := norm_qPochhammer_le_exp (ρ₁ * q) hq n
    have h2 := norm_qPochhammer_le_exp ρ₂ hq (n + 1)
    have h3 := norm_qPochhammer_le_exp ρ₃ hq (n + 1)
    have h4 := norm_inv_qPochhammer_le hq hq_inf n
    have h5 := norm_inv_qPochhammer_le hq hdρ₁ n
    have h6 := norm_inv_qPochhammer_le hq hdρ₂ (n + 1)
    have h7 := norm_inv_qPochhammer_le hq hdρ₃ (n + 1)
    have hBq_nn : 0 ≤ B_q := by dsimp [B_q]; positivity
    have hB₁_nn : 0 ≤ B₁ := by dsimp [B₁]; positivity
    have hB₂_nn : 0 ≤ B₂ := by dsimp [B₂]; positivity
    have hB₃_nn : 0 ≤ B₃ := by dsimp [B₃]; positivity
    calc _ = (‖qPochhammer (d * q) q n‖ * ‖qPochhammer (ρ₁ * q) q n‖ *
            ‖qPochhammer ρ₂ q (n + 1)‖ * ‖qPochhammer ρ₃ q (n + 1)‖ *
            ‖(qPochhammer q q n)⁻¹‖ * ‖(qPochhammer (d * q / ρ₁) q n)⁻¹‖ *
            ‖(qPochhammer (d * q / ρ₂) q (n + 1))⁻¹‖ *
            ‖(qPochhammer (d * q / ρ₃) q (n + 1))⁻¹‖ * ‖d * q / (ρ₂ * ρ₃)‖) *
            ‖d * q / (ρ₁ * ρ₂ * ρ₃)‖ ^ n := by ring
      _ ≤ K * ‖d * q / (ρ₁ * ρ₂ * ρ₃)‖ ^ n := by dsimp [K]; gcongr
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hx).const_mul K

private lemma tsum_rogersTerm_shift_one {d ρ₁ ρ₂ ρ₃ q : 𝕜}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hρ₃ : ρ₃ ≠ 0)
    (hx : ‖d * q / (ρ₁ * ρ₂ * ρ₃)‖ < 1)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0)
    (hdρ₃ : qPochhammerInf (d * q / ρ₃) q ≠ 0) :
    (∑' n : ℕ, rogersTerm d ρ₁ ρ₂ ρ₃ q n) =
      ((1 - d * q) * (1 - d * q / (ρ₂ * ρ₃)) / ((1 - d * q / ρ₂) * (1 - d * q / ρ₃))) *
        ∑' n : ℕ, rogersTerm (d * q) (ρ₁ * q) ρ₂ ρ₃ q n := by
  have hz_eq : d * q * q / (ρ₁ * q * ρ₂ * ρ₃) = d * q / (ρ₁ * ρ₂ * ρ₃) := by
    field_simp [hq0, hρ₁, hρ₂, hρ₃]
  have hd1_sh : d * q * q / (ρ₁ * q) = d * q / ρ₁ := by field_simp [hq0, hρ₁]
  have hd2_sh : qPochhammerInf (d * q * q / ρ₂) q ≠ 0 := by
    rw [show d * q * q / ρ₂ = d * q / ρ₂ * q ^ 1 by ring]
    exact qPochhammerInf_mul_pow_ne_zero hq hdρ₂ 1
  have hd3_sh : qPochhammerInf (d * q * q / ρ₃) q ≠ 0 := by
    rw [show d * q * q / ρ₃ = d * q / ρ₃ * q ^ 1 by ring]
    exact qPochhammerInf_mul_pow_ne_zero hq hdρ₃ 1
  have hsum1 : Summable (rogersTerm d ρ₁ ρ₂ ρ₃ q) :=
    summable_rogers_6phi5_poleFree hq hx hdρ₁ hdρ₂ hdρ₃
  have hsum2 : Summable (rogersTerm (d * q) (ρ₁ * q) ρ₂ ρ₃ q) :=
    summable_rogers_6phi5_poleFree hq (hz_eq.symm ▸ hx) (hd1_sh.symm ▸ hdρ₁) hd2_sh hd3_sh
  set fac : 𝕜 := (1 - d * q) * (1 - d * q / (ρ₂ * ρ₃)) / ((1 - d * q / ρ₂) * (1 - d * q / ρ₃))
  have hlim_sub : Filter.Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), rogersTerm d ρ₁ ρ₂ ρ₃ q n) -
        fac * (∑ n ∈ Finset.range (N + 1), rogersTerm (d * q) (ρ₁ * q) ρ₂ ρ₃ q n))
      Filter.atTop
      (nhds ((∑' n : ℕ, rogersTerm d ρ₁ ρ₂ ρ₃ q n) -
        fac * ∑' n : ℕ, rogersTerm (d * q) (ρ₁ * q) ρ₂ ρ₃ q n)) :=
    (hsum1.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).sub
      ((hsum2.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).const_mul fac)
  have hfun : (fun N : ℕ ↦ (∑ n ∈ Finset.range (N + 1), rogersTerm d ρ₁ ρ₂ ρ₃ q n) -
      fac * (∑ n ∈ Finset.range (N + 1), rogersTerm (d * q) (ρ₁ * q) ρ₂ ρ₃ q n)) =
      rogersTail d ρ₁ ρ₂ ρ₃ q :=
    funext fun N ↦ sum_rogersTerm_shift hq0 hρ₁ hρ₂ hρ₃
      (qPochhammer_self_ne_zero_of_norm_lt_one hq)
      (qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hdρ₁)
      (qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hdρ₂)
      (qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hdρ₃) N
  rw [hfun] at hlim_sub
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim_sub (tendsto_rogersTail_zero hq hx hdρ₁ hdρ₂ hdρ₃))

private lemma tsum_rogersTerm_shift_three {d ρ₁ ρ₂ ρ₃ q : 𝕜}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hρ₃ : ρ₃ ≠ 0)
    (hx : ‖d * q / (ρ₁ * ρ₂ * ρ₃)‖ < 1)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0)
    (hdρ₃ : qPochhammerInf (d * q / ρ₃) q ≠ 0) :
    (∑' n : ℕ, rogersTerm d ρ₁ ρ₂ ρ₃ q n) =
      (((1 - d * q) * (1 - d * q ^ 2) * (1 - d * q ^ 3)) *
        ((1 - d * q / (ρ₁ * ρ₂)) * (1 - d * q / (ρ₁ * ρ₃)) * (1 - d * q / (ρ₂ * ρ₃))) /
        (((1 - d * q / ρ₁) * (1 - d * q / ρ₁ * q)) *
          ((1 - d * q / ρ₂) * (1 - d * q / ρ₂ * q)) *
          ((1 - d * q / ρ₃) * (1 - d * q / ρ₃ * q)))) *
        ∑' n : ℕ, rogersTerm (d * q ^ 3) (ρ₁ * q) (ρ₂ * q) (ρ₃ * q) q n := by
  have hstep1 := tsum_rogersTerm_shift_one hq hq0 hρ₁ hρ₂ hρ₃ hx hdρ₁ hdρ₂ hdρ₃
  have hcyc1 : (∑' n : ℕ, rogersTerm (d * q) (ρ₁ * q) ρ₂ ρ₃ q n) =
      ∑' n : ℕ, rogersTerm (d * q) ρ₂ ρ₃ (ρ₁ * q) q n :=
    tsum_congr fun n ↦ rogersTerm_cycle (d * q) (ρ₁ * q) ρ₂ ρ₃ q n
  have hx2 : ‖d * q * q / (ρ₂ * ρ₃ * (ρ₁ * q))‖ < 1 := by
    rwa [show d * q * q / (ρ₂ * ρ₃ * (ρ₁ * q)) = d * q / (ρ₁ * ρ₂ * ρ₃) by
      field_simp [hq0, hρ₁, hρ₂, hρ₃]]
  have hd2_1 : qPochhammerInf (d * q * q / ρ₂) q ≠ 0 := by
    rw [show d * q * q / ρ₂ = d * q / ρ₂ * q ^ 1 by ring]
    exact qPochhammerInf_mul_pow_ne_zero hq hdρ₂ 1
  have hd3_1 : qPochhammerInf (d * q * q / ρ₃) q ≠ 0 := by
    rw [show d * q * q / ρ₃ = d * q / ρ₃ * q ^ 1 by ring]
    exact qPochhammerInf_mul_pow_ne_zero hq hdρ₃ 1
  have hd1_0 : qPochhammerInf (d * q * q / (ρ₁ * q)) q ≠ 0 := by
    rwa [show d * q * q / (ρ₁ * q) = d * q / ρ₁ by field_simp [hq0, hρ₁]]
  have hstep2 := tsum_rogersTerm_shift_one hq hq0 hρ₂ hρ₃ (mul_ne_zero hρ₁ hq0) hx2
    hd2_1 hd3_1 hd1_0
  have hcyc2 : (∑' n : ℕ, rogersTerm (d * q * q) (ρ₂ * q) ρ₃ (ρ₁ * q) q n) =
      ∑' n : ℕ, rogersTerm (d * q * q) ρ₃ (ρ₁ * q) (ρ₂ * q) q n :=
    tsum_congr fun n ↦ rogersTerm_cycle (d * q * q) (ρ₂ * q) ρ₃ (ρ₁ * q) q n
  have hx3 : ‖d * q * q * q / (ρ₃ * (ρ₁ * q) * (ρ₂ * q))‖ < 1 := by
    rwa [show d * q * q * q / (ρ₃ * (ρ₁ * q) * (ρ₂ * q)) = d * q / (ρ₁ * ρ₂ * ρ₃) by
      field_simp [hq0, hρ₁, hρ₂, hρ₃]]
  have hd3_2 : qPochhammerInf (d * q * q * q / ρ₃) q ≠ 0 := by
    rw [show d * q * q * q / ρ₃ = d * q / ρ₃ * q ^ 2 by ring]
    exact qPochhammerInf_mul_pow_ne_zero hq hdρ₃ 2
  have hd1_1 : qPochhammerInf (d * q * q * q / (ρ₁ * q)) q ≠ 0 := by
    rw [show d * q * q * q / (ρ₁ * q) = d * q / ρ₁ * q ^ 1 by field_simp [hq0, hρ₁]]
    exact qPochhammerInf_mul_pow_ne_zero hq hdρ₁ 1
  have hd2_1' : qPochhammerInf (d * q * q * q / (ρ₂ * q)) q ≠ 0 := by
    rw [show d * q * q * q / (ρ₂ * q) = d * q / ρ₂ * q ^ 1 by field_simp [hq0, hρ₂]]
    exact qPochhammerInf_mul_pow_ne_zero hq hdρ₂ 1
  have hstep3 := tsum_rogersTerm_shift_one hq hq0 hρ₃ (mul_ne_zero hρ₁ hq0) (mul_ne_zero hρ₂ hq0)
    hx3 hd3_2 hd1_1 hd2_1'
  have hcyc3 : (∑' n : ℕ, rogersTerm (d * q * q * q) (ρ₃ * q) (ρ₁ * q) (ρ₂ * q) q n) =
      ∑' n : ℕ, rogersTerm (d * q ^ 3) (ρ₁ * q) (ρ₂ * q) (ρ₃ * q) q n :=
    tsum_congr fun n ↦ by
      rw [show d * q * q * q = d * q ^ 3 by ring]
      exact rogersTerm_cycle (d * q ^ 3) (ρ₃ * q) (ρ₁ * q) (ρ₂ * q) q n
  rw [hstep1, hcyc1, hstep2, hcyc2, hstep3, hcyc3, ← mul_assoc, ← mul_assoc]
  congr 1
  have h3a : d * q * q * q = d * q ^ 3 := by ring
  have h2a : d * q * q = d * q ^ 2 := by ring
  have h12 : d * q * q * q / (ρ₁ * q * (ρ₂ * q)) = d * q / (ρ₁ * ρ₂) := by
    field_simp [hq0, hρ₁, hρ₂]
  have h13 : d * q * q / (ρ₃ * (ρ₁ * q)) = d * q / (ρ₁ * ρ₃) := by
    field_simp [hq0, hρ₁, hρ₃]
  have hr1 : d * q * q / (ρ₁ * q) = d * q / ρ₁ := by field_simp [hq0, hρ₁]
  have hr1q : d * q * q * q / (ρ₁ * q) = d * q / ρ₁ * q := by field_simp [hq0, hρ₁]
  have hr2q : d * q * q * q / (ρ₂ * q) = d * q / ρ₂ * q := by field_simp [hq0, hρ₂]
  have hr3q : d * q * q / ρ₃ = d * q / ρ₃ * q := by ring
  rw [h12, h13, hr1, hr1q, hr2q, hr3q, h3a, h2a, div_mul_div_comm, div_mul_div_comm]
  congr 1 <;> ring

private lemma tsum_rogersTerm_iter {d ρ₁ ρ₂ ρ₃ q : 𝕜}
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hρ₃ : ρ₃ ≠ 0)
    (hx : ‖d * q / (ρ₁ * ρ₂ * ρ₃)‖ < 1)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0)
    (hdρ₃ : qPochhammerInf (d * q / ρ₃) q ≠ 0) (m : ℕ) :
    (∑' n : ℕ, rogersTerm d ρ₁ ρ₂ ρ₃ q n) =
      (qPochhammer (d * q) q (3 * m) * qPochhammer (d * q / (ρ₁ * ρ₂)) q m *
          qPochhammer (d * q / (ρ₁ * ρ₃)) q m * qPochhammer (d * q / (ρ₂ * ρ₃)) q m /
        (qPochhammer (d * q / ρ₁) q (2 * m) * qPochhammer (d * q / ρ₂) q (2 * m) *
          qPochhammer (d * q / ρ₃) q (2 * m))) *
        ∑' n : ℕ, rogersTerm (d * q ^ (3 * m)) (ρ₁ * q ^ m) (ρ₂ * q ^ m) (ρ₃ * q ^ m) q n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hqm : q ^ m ≠ 0 := pow_ne_zero m hq0
    have hq3m : q ^ (3 * m) = q ^ m * q ^ m * q ^ m := by
      rw [← pow_add, ← pow_add, show m + m + m = 3 * m by omega]
    have hq2m : q ^ (2 * m) = q ^ m * q ^ m := by rw [← pow_add, show m + m = 2 * m by omega]
    have hxm : ‖d * q ^ (3 * m) * q / (ρ₁ * q ^ m * (ρ₂ * q ^ m) * (ρ₃ * q ^ m))‖ < 1 := by
      rwa [show d * q ^ (3 * m) * q / (ρ₁ * q ^ m * (ρ₂ * q ^ m) * (ρ₃ * q ^ m)) =
        d * q / (ρ₁ * ρ₂ * ρ₃) by rw [hq3m]; field_simp [hqm, hρ₁, hρ₂, hρ₃]]
    have heq1 : d * q ^ (3 * m) * q / (ρ₁ * q ^ m) = d * q / ρ₁ * q ^ (2 * m) := by
      rw [hq3m, hq2m]; field_simp [hqm, hρ₁]
    have heq2 : d * q ^ (3 * m) * q / (ρ₂ * q ^ m) = d * q / ρ₂ * q ^ (2 * m) := by
      rw [hq3m, hq2m]; field_simp [hqm, hρ₂]
    have heq3 : d * q ^ (3 * m) * q / (ρ₃ * q ^ m) = d * q / ρ₃ * q ^ (2 * m) := by
      rw [hq3m, hq2m]; field_simp [hqm, hρ₃]
    have hsh := tsum_rogersTerm_shift_three hq hq0 (mul_ne_zero hρ₁ hqm) (mul_ne_zero hρ₂ hqm)
      (mul_ne_zero hρ₃ hqm) hxm
      (heq1.symm ▸ qPochhammerInf_mul_pow_ne_zero hq hdρ₁ (2 * m))
      (heq2.symm ▸ qPochhammerInf_mul_pow_ne_zero hq hdρ₂ (2 * m))
      (heq3.symm ▸ qPochhammerInf_mul_pow_ne_zero hq hdρ₃ (2 * m))
    rw [ih, hsh, ← mul_assoc]
    refine congrArg₂ (· * ·) ?_ ?_
    · have hp3 : qPochhammer (d * q) q (3 * (m + 1)) =
          qPochhammer (d * q) q (3 * m) *
            ((1 - d * q ^ (3 * m) * q) * (1 - d * q ^ (3 * m) * q ^ 2) *
              (1 - d * q ^ (3 * m) * q ^ 3)) := by
        rw [show 3 * (m + 1) = ((3 * m + 1) + 1) + 1 by omega, TauCeti.qPochhammer_succ,
          TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ,
          pow_succ q (3 * m + 1), pow_succ q (3 * m)]
        ring
      have hp2 : ∀ a : 𝕜, qPochhammer a q (2 * (m + 1)) =
          qPochhammer a q (2 * m) * ((1 - a * q ^ (2 * m)) * (1 - a * q ^ (2 * m) * q)) :=
        fun a ↦ by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, TauCeti.qPochhammer_succ,
            TauCeti.qPochhammer_succ, pow_succ q (2 * m)]
          ring
      have heq12 : d * q ^ (3 * m) * q / (ρ₁ * q ^ m * (ρ₂ * q ^ m)) =
          d * q / (ρ₁ * ρ₂) * q ^ m := by rw [hq3m]; field_simp [hqm, hρ₁, hρ₂]
      have heq13 : d * q ^ (3 * m) * q / (ρ₁ * q ^ m * (ρ₃ * q ^ m)) =
          d * q / (ρ₁ * ρ₃) * q ^ m := by rw [hq3m]; field_simp [hqm, hρ₁, hρ₃]
      have heq23 : d * q ^ (3 * m) * q / (ρ₂ * q ^ m * (ρ₃ * q ^ m)) =
          d * q / (ρ₂ * ρ₃) * q ^ m := by rw [hq3m]; field_simp [hqm, hρ₂, hρ₃]
      rw [hp3, hp2 (d * q / ρ₁), hp2 (d * q / ρ₂), hp2 (d * q / ρ₃),
        TauCeti.qPochhammer_succ (d * q / (ρ₁ * ρ₂)) q m,
        TauCeti.qPochhammer_succ (d * q / (ρ₁ * ρ₃)) q m,
        TauCeti.qPochhammer_succ (d * q / (ρ₂ * ρ₃)) q m,
        heq12, heq13, heq23, heq1, heq2, heq3, div_mul_div_comm]
      congr 1 <;> ring
    · rw [show d * q ^ (3 * m) * q ^ 3 = d * q ^ (3 * (m + 1)) by
          rw [mul_add, mul_one, pow_add]; ring,
        mul_assoc ρ₁, mul_assoc ρ₂, mul_assoc ρ₃, ← pow_succ]

/-- **Pole-free Rogers's non-terminating very-well-poised ${}_6\phi_5$ summation** over any
complete normed field `𝕜`: valid even at $d = 1$ using `QCalculus.vwpFactor`, requiring only
$\lVert q \rVert < 1$, $\lVert d q / (\rho_1 \rho_2 \rho_3) \rVert < 1$, and nonvanishing
denominator products $(d q / \rho_i; q)_\infty \ne 0$. -/
theorem tsum_rogers_6phi5_poleFree {d ρ₁ ρ₂ ρ₃ q : 𝕜}
    (hq : ‖q‖ < 1) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hρ₃ : ρ₃ ≠ 0)
    (hx : ‖d * q / (ρ₁ * ρ₂ * ρ₃)‖ < 1)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0)
    (hdρ₃ : qPochhammerInf (d * q / ρ₃) q ≠ 0) :
    (∑' n : ℕ,
        vwpFactor d q n *
          (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * qPochhammer ρ₃ q n /
            (qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n *
              qPochhammer (d * q / ρ₃) q n)) *
          (d * q / (ρ₁ * ρ₂ * ρ₃)) ^ n) =
      (qPochhammerInf (d * q) q * qPochhammerInf (d * q / (ρ₁ * ρ₂)) q *
          qPochhammerInf (d * q / (ρ₁ * ρ₃)) q * qPochhammerInf (d * q / (ρ₂ * ρ₃)) q) /
        (qPochhammerInf (d * q / ρ₁) q * qPochhammerInf (d * q / ρ₂) q *
          qPochhammerInf (d * q / ρ₃) q * qPochhammerInf (d * q / (ρ₁ * ρ₂ * ρ₃)) q) := by
  by_cases hq0 : q = 0
  · subst hq0; rw [tsum_eq_single 0]; · simp
    · intro n hn; simp [zero_pow hn]
  · change (∑' n : ℕ, rogersTerm d ρ₁ ρ₂ ρ₃ q n) = _
    have hq_zero : Filter.Tendsto (fun k : ℕ ↦ q ^ k) Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa only [norm_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)
    have h3m_top : Filter.Tendsto (fun m : ℕ ↦ 3 * m) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
    have h2m_top : Filter.Tendsto (fun m : ℕ ↦ 2 * m) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
    have hpref_lim : Filter.Tendsto
        (fun m : ℕ ↦
          qPochhammer (d * q) q (3 * m) * qPochhammer (d * q / (ρ₁ * ρ₂)) q m *
              qPochhammer (d * q / (ρ₁ * ρ₃)) q m * qPochhammer (d * q / (ρ₂ * ρ₃)) q m /
            (qPochhammer (d * q / ρ₁) q (2 * m) * qPochhammer (d * q / ρ₂) q (2 * m) *
              qPochhammer (d * q / ρ₃) q (2 * m)))
        Filter.atTop
        (nhds ((qPochhammerInf (d * q) q * qPochhammerInf (d * q / (ρ₁ * ρ₂)) q *
            qPochhammerInf (d * q / (ρ₁ * ρ₃)) q * qPochhammerInf (d * q / (ρ₂ * ρ₃)) q) /
          (qPochhammerInf (d * q / ρ₁) q * qPochhammerInf (d * q / ρ₂) q *
            qPochhammerInf (d * q / ρ₃) q))) :=
      ((((TauCeti.tendsto_qPochhammer hq (d * q)).comp h3m_top).mul
          (TauCeti.tendsto_qPochhammer hq (d * q / (ρ₁ * ρ₂)))).mul
          (TauCeti.tendsto_qPochhammer hq (d * q / (ρ₁ * ρ₃)))).mul
          (TauCeti.tendsto_qPochhammer hq (d * q / (ρ₂ * ρ₃))) |>.div
        ((((TauCeti.tendsto_qPochhammer hq (d * q / ρ₁)).comp h2m_top).mul
            ((TauCeti.tendsto_qPochhammer hq (d * q / ρ₂)).comp h2m_top)).mul
            ((TauCeti.tendsto_qPochhammer hq (d * q / ρ₃)).comp h2m_top))
        (mul_ne_zero (mul_ne_zero hdρ₁ hdρ₂) hdρ₃)
    have hterm_simp : ∀ m n : ℕ,
        rogersTerm (d * q ^ (3 * m)) (ρ₁ * q ^ m) (ρ₂ * q ^ m) (ρ₃ * q ^ m) q n =
          vwpFactor (d * q ^ (3 * m)) q n *
            (qPochhammer (ρ₁ * q ^ m) q n * qPochhammer (ρ₂ * q ^ m) q n *
                qPochhammer (ρ₃ * q ^ m) q n /
              (qPochhammer (d * q / ρ₁ * q ^ (2 * m)) q n *
                qPochhammer (d * q / ρ₂ * q ^ (2 * m)) q n *
                qPochhammer (d * q / ρ₃ * q ^ (2 * m)) q n)) *
            (d * q / (ρ₁ * ρ₂ * ρ₃)) ^ n := fun m n ↦ by
      have hqm : q ^ m ≠ 0 := pow_ne_zero m hq0
      have hq3m : q ^ (3 * m) = q ^ m * q ^ m * q ^ m := by
        rw [← pow_add, ← pow_add, show m + m + m = 3 * m by omega]
      have hq2m : q ^ (2 * m) = q ^ m * q ^ m := by rw [← pow_add, show m + m = 2 * m by omega]
      simp only [rogersTerm]
      rw [show d * q ^ (3 * m) * q / (ρ₁ * q ^ m) = d * q / ρ₁ * q ^ (2 * m) by
          rw [hq3m, hq2m]; field_simp [hqm, hρ₁],
        show d * q ^ (3 * m) * q / (ρ₂ * q ^ m) = d * q / ρ₂ * q ^ (2 * m) by
          rw [hq3m, hq2m]; field_simp [hqm, hρ₂],
        show d * q ^ (3 * m) * q / (ρ₃ * q ^ m) = d * q / ρ₃ * q ^ (2 * m) by
          rw [hq3m, hq2m]; field_simp [hqm, hρ₃],
        show d * q ^ (3 * m) * q / (ρ₁ * q ^ m * (ρ₂ * q ^ m) * (ρ₃ * q ^ m)) =
          d * q / (ρ₁ * ρ₂ * ρ₃) by rw [hq3m]; field_simp [hqm, hρ₁, hρ₂, hρ₃]]
    let B_q : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖
    let C_d : ℝ := max 1 ((1 + ‖d‖) * Real.exp (‖d‖ * ‖q‖ / (1 - ‖q‖)) * B_q)
    let invBd : 𝕜 → ℝ := fun a ↦ Real.exp (‖a‖ / (1 - ‖q‖)) *
      ((1 + ‖a‖) * Real.exp (‖a‖ / (1 - ‖q‖)) / ‖qPochhammerInf a q‖)
    let M : ℝ := C_d * Real.exp (‖ρ₁‖ / (1 - ‖q‖)) * Real.exp (‖ρ₂‖ / (1 - ‖q‖)) *
      Real.exp (‖ρ₃‖ / (1 - ‖q‖)) * invBd (d * q / ρ₁) * invBd (d * q / ρ₂) * invBd (d * q / ρ₃)
    have hinv_bd : ∀ (a : 𝕜) (ha : qPochhammerInf a q ≠ 0) (m n : ℕ),
        ‖(qPochhammer (a * q ^ (2 * m)) q n)⁻¹‖ ≤ invBd a := fun a ha m n ↦ by
      have hadd := TauCeti.qPochhammer_add a q (2 * m) n
      have hne := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq ha (2 * m + n)
      have hinv : (qPochhammer (a * q ^ (2 * m)) q n)⁻¹ =
          qPochhammer a q (2 * m) * (qPochhammer a q (2 * m + n))⁻¹ := by
        rw [eq_comm, mul_inv_eq_iff_eq_mul₀ hne, hadd]
        field_simp [right_ne_zero_of_mul (hadd ▸ hne)]
      rw [hinv, norm_mul]
      exact mul_le_mul (norm_qPochhammer_le_exp a hq (2 * m))
        (norm_inv_qPochhammer_le hq ha (2 * m + n)) (norm_nonneg _) (Real.exp_nonneg _)
    have hinner_lim : Filter.Tendsto
        (fun m : ℕ ↦ ∑' n : ℕ, rogersTerm (d * q ^ (3 * m))
          (ρ₁ * q ^ m) (ρ₂ * q ^ m) (ρ₃ * q ^ m) q n)
        Filter.atTop
        (nhds (∑' n : ℕ, (d * q / (ρ₁ * ρ₂ * ρ₃)) ^ n / qPochhammer q q n)) := by
      refine tendsto_tsum_of_dominated_convergence
        ((summable_geometric_of_lt_one (norm_nonneg _) hx).mul_left M)
        (fun n ↦ ?_) (Filter.Eventually.of_forall fun m n ↦ ?_)
      · have hq3_lim : Filter.Tendsto (fun m : ℕ ↦ d * q ^ (3 * m)) Filter.atTop (nhds 0) := by
          simpa using (hq_zero.comp h3m_top).const_mul d
        have hq2_lim : Filter.Tendsto (fun m : ℕ ↦ q ^ (2 * m)) Filter.atTop (nhds 0) :=
          hq_zero.comp h2m_top
        have hvwp : Filter.Tendsto (fun m : ℕ ↦ vwpFactor (d * q ^ (3 * m)) q n) Filter.atTop
            (nhds (1 / qPochhammer q q n)) := by
          cases n with
          | zero => simp
          | succ r =>
            simp only [vwpFactor_succ]
            have h1 : Filter.Tendsto (fun m : ℕ ↦ 1 - d * q ^ (3 * m) * q ^ (2 * (r + 1)))
                Filter.atTop (nhds 1) := by
              simpa using tendsto_const_nhds.sub (hq3_lim.mul_const (q ^ (2 * (r + 1))))
            have h2 := tendsto_qPochhammer_of_tendsto_zero q r
              (by simpa using hq3_lim.mul_const q)
            simpa using (h1.mul h2).div_const (qPochhammer q q (r + 1))
        have hr : ∀ ρ : 𝕜, Filter.Tendsto (fun m : ℕ ↦ qPochhammer (ρ * q ^ m) q n) Filter.atTop
            (nhds 1) := fun ρ ↦
          tendsto_qPochhammer_of_tendsto_zero q n (by simpa using hq_zero.const_mul ρ)
        have hd : ∀ a : 𝕜, Filter.Tendsto (fun m : ℕ ↦ qPochhammer (a * q ^ (2 * m)) q n)
            Filter.atTop (nhds 1) := fun a ↦
          tendsto_qPochhammer_of_tendsto_zero q n (by simpa using hq2_lim.const_mul a)
        have hfrac : Filter.Tendsto
            (fun m : ℕ ↦ qPochhammer (ρ₁ * q ^ m) q n * qPochhammer (ρ₂ * q ^ m) q n *
                qPochhammer (ρ₃ * q ^ m) q n /
              (qPochhammer (d * q / ρ₁ * q ^ (2 * m)) q n *
                qPochhammer (d * q / ρ₂ * q ^ (2 * m)) q n *
                qPochhammer (d * q / ρ₃ * q ^ (2 * m)) q n))
            Filter.atTop (nhds 1) := by
          have h := (((hr ρ₁).mul (hr ρ₂)).mul (hr ρ₃)).div
            (((hd (d * q / ρ₁)).mul (hd (d * q / ρ₂))).mul (hd (d * q / ρ₃))) (by norm_num)
          rw [mul_one, mul_one, div_one] at h; exact h.congr fun _ ↦ rfl
        have hlim := ((hvwp.mul hfrac).mul_const ((d * q / (ρ₁ * ρ₂ * ρ₃)) ^ n))
        rw [mul_one, one_div_mul_eq_div] at hlim
        exact hlim.congr fun m ↦ (hterm_simp m n).symm
      · rw [hterm_simp m n, div_eq_mul_inv, mul_inv, mul_inv, norm_mul, norm_mul, norm_mul,
          norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
        have hd_le : ‖d * q ^ (3 * m)‖ ≤ ‖d‖ := by
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_right (norm_nonneg d) (pow_le_one₀ (norm_nonneg q) hq.le)
        have h0 : ‖vwpFactor (d * q ^ (3 * m)) q n‖ ≤ C_d := norm_vwpFactor_le hq hd_le n
        have hρ_le : ∀ ρ : 𝕜, ‖qPochhammer (ρ * q ^ m) q n‖ ≤ Real.exp (‖ρ‖ / (1 - ‖q‖)) :=
          fun ρ ↦ (norm_qPochhammer_le_exp (ρ * q ^ m) hq n).trans (Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (by
              rw [norm_mul, norm_pow]
              exact mul_le_of_le_one_right (norm_nonneg ρ) (pow_le_one₀ (norm_nonneg q) hq.le))
              (sub_nonneg.mpr hq.le)))
        have h1 := hρ_le ρ₁; have h2 := hρ_le ρ₂; have h3 := hρ_le ρ₃
        have h4 := hinv_bd (d * q / ρ₁) hdρ₁ m n
        have h5 := hinv_bd (d * q / ρ₂) hdρ₂ m n
        have h6 := hinv_bd (d * q / ρ₃) hdρ₃ m n
        have hCd_nn : 0 ≤ C_d := le_trans zero_le_one (le_max_left 1 _)
        have hinv_nn : ∀ a : 𝕜, 0 ≤ invBd a := fun a ↦ by dsimp [invBd]; positivity
        have hB₁_nn := hinv_nn (d * q / ρ₁); have hB₂_nn := hinv_nn (d * q / ρ₂)
        have hB₃_nn := hinv_nn (d * q / ρ₃)
        calc _ = (‖vwpFactor (d * q ^ (3 * m)) q n‖ * ‖qPochhammer (ρ₁ * q ^ m) q n‖ *
                ‖qPochhammer (ρ₂ * q ^ m) q n‖ * ‖qPochhammer (ρ₃ * q ^ m) q n‖ *
                ‖(qPochhammer (d * q / ρ₁ * q ^ (2 * m)) q n)⁻¹‖ *
                ‖(qPochhammer (d * q / ρ₂ * q ^ (2 * m)) q n)⁻¹‖ *
                ‖(qPochhammer (d * q / ρ₃ * q ^ (2 * m)) q n)⁻¹‖) *
                ‖d * q / (ρ₁ * ρ₂ * ρ₃)‖ ^ n := by ring
          _ ≤ M * ‖d * q / (ρ₁ * ρ₂ * ρ₃)‖ ^ n := by dsimp [M]; gcongr
    rw [tsum_inv_qPochhammer_mul_pow hq hx] at hinner_lim
    have hprod_lim := (hpref_lim.mul hinner_lim).congr fun m ↦
      (tsum_rogersTerm_iter hq hq0 hρ₁ hρ₂ hρ₃ hx hdρ₁ hdρ₂ hdρ₃ m).symm
    have heq := tendsto_nhds_unique tendsto_const_nhds hprod_lim
    rwa [div_mul_div_comm, mul_one] at heq

/-- Summability of Rogers's 3-parameter non-terminating ${}_6\phi_5$ series when `1 - d ≠ 0`. -/
theorem summable_rogers_6phi5 {d ρ₁ ρ₂ ρ₃ q : 𝕜}
    (hd : 1 - d ≠ 0) (hq : ‖q‖ < 1) (hx : ‖d * q / (ρ₁ * ρ₂ * ρ₃)‖ < 1)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0)
    (hdρ₃ : qPochhammerInf (d * q / ρ₃) q ≠ 0) :
    Summable fun n : ℕ ↦
      ((1 - d * q ^ (2 * n)) / (1 - d)) *
        (qPochhammer d q n * qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * qPochhammer ρ₃ q n /
          (qPochhammer q q n * qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n *
            qPochhammer (d * q / ρ₃) q n)) *
        (d * q / (ρ₁ * ρ₂ * ρ₃)) ^ n :=
  (summable_rogers_6phi5_poleFree hq hx hdρ₁ hdρ₂ hdρ₃).congr fun n ↦ by
    rw [vwpFactor_eq_of_one_sub_ne_zero hd n]; ring

/-- **Rogers's non-terminating very-well-poised ${}_6\phi_5$ summation** over any complete normed
field `𝕜` when `1 - d ≠ 0`. -/
theorem tsum_rogers_6phi5 {d ρ₁ ρ₂ ρ₃ q : 𝕜}
    (hd : 1 - d ≠ 0) (hq : ‖q‖ < 1) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0) (hρ₃ : ρ₃ ≠ 0)
    (hx : ‖d * q / (ρ₁ * ρ₂ * ρ₃)‖ < 1)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0)
    (hdρ₃ : qPochhammerInf (d * q / ρ₃) q ≠ 0) :
    (∑' n : ℕ,
        ((1 - d * q ^ (2 * n)) / (1 - d)) *
          (qPochhammer d q n * qPochhammer ρ₁ q n * qPochhammer ρ₂ q n * qPochhammer ρ₃ q n /
            (qPochhammer q q n * qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n *
              qPochhammer (d * q / ρ₃) q n)) *
          (d * q / (ρ₁ * ρ₂ * ρ₃)) ^ n) =
      (qPochhammerInf (d * q) q * qPochhammerInf (d * q / (ρ₁ * ρ₂)) q *
          qPochhammerInf (d * q / (ρ₁ * ρ₃)) q * qPochhammerInf (d * q / (ρ₂ * ρ₃)) q) /
        (qPochhammerInf (d * q / ρ₁) q * qPochhammerInf (d * q / ρ₂) q *
          qPochhammerInf (d * q / ρ₃) q * qPochhammerInf (d * q / (ρ₁ * ρ₂ * ρ₃)) q) := by
  rw [← tsum_rogers_6phi5_poleFree hq hρ₁ hρ₂ hρ₃ hx hdρ₁ hdρ₂ hdρ₃]
  exact tsum_congr fun n ↦ by rw [vwpFactor_eq_of_one_sub_ne_zero hd n]; ring

/-- Concrete non-vacuity witness for Rogers's pole-free 3-parameter ${}_6\phi_5$ summation at the
pole locus $d = 1$ with $(\rho_1, \rho_2, \rho_3, q) = (-2, -2, -2, 1 / 2)$ on $\mathbb{R}$,
showing the 4-over-4 infinite product evaluation and nonvanishing sum. -/
theorem tsum_rogers_6phi5_poleFree_witness :
    (∑' n : ℕ,
        vwpFactor (1 : ℝ) (1 / 2) n *
          (qPochhammer (-2 : ℝ) (1 / 2) n * qPochhammer (-2 : ℝ) (1 / 2) n *
              qPochhammer (-2 : ℝ) (1 / 2) n /
            (qPochhammer (-1 / 4 : ℝ) (1 / 2) n * qPochhammer (-1 / 4 : ℝ) (1 / 2) n *
              qPochhammer (-1 / 4 : ℝ) (1 / 2) n)) *
          (-1 / 16 : ℝ) ^ n) =
      (qPochhammerInf (1 / 2 : ℝ) (1 / 2) * qPochhammerInf (1 / 8) (1 / 2) *
          qPochhammerInf (1 / 8) (1 / 2) * qPochhammerInf (1 / 8) (1 / 2)) /
        (qPochhammerInf (-1 / 4 : ℝ) (1 / 2) * qPochhammerInf (-1 / 4 : ℝ) (1 / 2) *
          qPochhammerInf (-1 / 4 : ℝ) (1 / 2) * qPochhammerInf (-1 / 16 : ℝ) (1 / 2)) ∧
      ((qPochhammerInf (1 / 2 : ℝ) (1 / 2) * qPochhammerInf (1 / 8) (1 / 2) *
          qPochhammerInf (1 / 8) (1 / 2) * qPochhammerInf (1 / 8) (1 / 2)) /
        (qPochhammerInf (-1 / 4 : ℝ) (1 / 2) * qPochhammerInf (-1 / 4 : ℝ) (1 / 2) *
          qPochhammerInf (-1 / 4 : ℝ) (1 / 2) * qPochhammerInf (-1 / 16 : ℝ) (1 / 2))) ≠ 0 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hne : ∀ a : ℝ, ‖a‖ < 1 → qPochhammerInf a (1 / 2) ≠ 0 :=
    fun _ ha ↦ TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha
  have hdρ := hne ((1 : ℝ) * (1 / 2) / (-2)) (by norm_num)
  have h := tsum_rogers_6phi5_poleFree (d := (1 : ℝ)) (ρ₁ := -2) (ρ₂ := -2) (ρ₃ := -2)
    (q := 1 / 2) hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdρ hdρ hdρ
  rw [show (1 : ℝ) * (1 / 2) / (-2) = -1 / 4 by norm_num,
    show (1 : ℝ) * (1 / 2) / ((-2) * (-2)) = 1 / 8 by norm_num,
    show (1 : ℝ) * (1 / 2) / ((-2) * (-2) * (-2)) = -1 / 16 by norm_num,
    show (1 : ℝ) * (1 / 2) = 1 / 2 by norm_num] at h
  have h12 := hne (1 / 2) (by norm_num); have h18 := hne (1 / 8) (by norm_num)
  have h14 := hne (-1 / 4) (by norm_num); have h116 := hne (-1 / 16) (by norm_num)
  refine ⟨h, div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h12 h18) h18) h18)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero h14 h14) h14) h116)⟩

end RogersNonTerminating

/-! ### Confluent very-well-poised ${}_5\phi_5$ summation with unrestricted argument ratio -/

section ConfluentFivePhiFive

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma summable_deltaBaileyAlpha_mul_pow_unrestricted {d q : 𝕜} (hq : ‖q‖ < 1) (w : 𝕜) :
    Summable fun r : ℕ ↦ ‖deltaBaileyAlpha d q r‖ * ‖w‖ ^ r := by
  have hq_inf := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let B_q : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖
  let C : ℝ := max 1 ((1 + ‖d‖) * Real.exp (‖d * q‖ / (1 - ‖q‖)) * B_q)
  have hlim : Filter.Tendsto (fun r : ℕ ↦ ‖q‖ ^ r * ‖w‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).mul_const ‖w‖
  have hgeom : Summable fun r : ℕ ↦ ‖q‖ ^ (r.choose 2) * ‖w‖ ^ r := by
    refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
    filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with r hr
    have hnn : 0 ≤ ‖q‖ ^ (r.choose 2) * ‖w‖ ^ r := by positivity
    have hnn1 : 0 ≤ ‖q‖ ^ ((r + 1).choose 2) * ‖w‖ ^ (r + 1) := by positivity
    rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn, choose_two_succ, pow_add, pow_succ]
    calc _ = (‖q‖ ^ r * ‖w‖) * (‖q‖ ^ (r.choose 2) * ‖w‖ ^ r) := by ring
      _ ≤ (1 / 2) * (‖q‖ ^ (r.choose 2) * ‖w‖ ^ r) := mul_le_mul_of_nonneg_right hr.le hnn
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun r ↦ ?_) (hgeom.mul_left C)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg w) r)
  cases r with
  | zero => simp [C]
  | succ r =>
    have hch : (r + 1) * r / 2 = (r + 1).choose 2 := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
    rw [deltaBaileyAlpha_succ, hch, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_pow (-1 : 𝕜), norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have h2 : ‖1 - d * q ^ (2 * (r + 1))‖ ≤ 1 + ‖d‖ :=
      (norm_sub_le (1 : 𝕜) _).trans (by
        have hqp : ‖q‖ ^ (2 * (r + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
        rw [norm_one, norm_mul, norm_pow]; linarith [mul_le_of_le_one_right (norm_nonneg d) hqp])
    have h3 := norm_qPochhammer_le_exp (d * q) hq r
    have h4 := norm_inv_qPochhammer_le hq hq_inf (r + 1)
    have hBq_nn : 0 ≤ B_q := by dsimp [B_q]; positivity
    have hbd : ‖1 - d * q ^ (2 * (r + 1))‖ * ‖qPochhammer (d * q) q r‖ *
        ‖(qPochhammer q q (r + 1))⁻¹‖ ≤ C :=
      (by gcongr : _ ≤ (1 + ‖d‖) * Real.exp (‖d * q‖ / (1 - ‖q‖)) * B_q).trans (le_max_right 1 _)
    calc ‖q‖ ^ (r + 1).choose 2 * ‖1 - d * q ^ (2 * (r + 1))‖ *
            ‖qPochhammer (d * q) q r‖ * ‖(qPochhammer q q (r + 1))⁻¹‖
        = (‖1 - d * q ^ (2 * (r + 1))‖ * ‖qPochhammer (d * q) q r‖ *
            ‖(qPochhammer q q (r + 1))⁻¹‖) * ‖q‖ ^ (r + 1).choose 2 := by ring
      _ ≤ C * ‖q‖ ^ (r + 1).choose 2 :=
          mul_le_mul_of_nonneg_right hbd (pow_nonneg (norm_nonneg q) _)

/-- Absolute summability of the confluent very-well-poised ${}_5\phi_5$ series for arbitrary
argument ratio $d q / (\rho_1 \rho_2)$ (requiring no norm bound on $d q / (\rho_1 \rho_2)$). -/
theorem summable_norm_confluent_5phi5_poleFree {d ρ₁ ρ₂ q : 𝕜}
    (hq : ‖q‖ < 1)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0) :
    Summable fun n : ℕ ↦
      ‖deltaBaileyAlpha d q n *
          (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n /
            (qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n)) *
          (d * q / (ρ₁ * ρ₂)) ^ n‖ := by
  let B₁ : ℝ := (1 + ‖d * q / ρ₁‖) * Real.exp (‖d * q / ρ₁‖ / (1 - ‖q‖)) /
    ‖qPochhammerInf (d * q / ρ₁) q‖
  let B₂ : ℝ := (1 + ‖d * q / ρ₂‖) * Real.exp (‖d * q / ρ₂‖ / (1 - ‖q‖)) /
    ‖qPochhammerInf (d * q / ρ₂) q‖
  let K : ℝ := Real.exp (‖ρ₁‖ / (1 - ‖q‖)) * Real.exp (‖ρ₂‖ / (1 - ‖q‖)) * B₁ * B₂
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_deltaBaileyAlpha_mul_pow_unrestricted (d := d) hq
      (d * q / (ρ₁ * ρ₂))).mul_left K)
  rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
  have h1 := norm_qPochhammer_le_exp ρ₁ hq n
  have h2 := norm_qPochhammer_le_exp ρ₂ hq n
  have h3 := norm_inv_qPochhammer_le hq hdρ₁ n
  have h4 := norm_inv_qPochhammer_le hq hdρ₂ n
  have hB₁_nn : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hB₂_nn : 0 ≤ B₂ := by dsimp [B₂]; positivity
  calc _ = (‖qPochhammer ρ₁ q n‖ * ‖qPochhammer ρ₂ q n‖ *
          ‖(qPochhammer (d * q / ρ₁) q n)⁻¹‖ * ‖(qPochhammer (d * q / ρ₂) q n)⁻¹‖) *
          (‖deltaBaileyAlpha d q n‖ * ‖d * q / (ρ₁ * ρ₂)‖ ^ n) := by ring
    _ ≤ K * (‖deltaBaileyAlpha d q n‖ * ‖d * q / (ρ₁ * ρ₂)‖ ^ n) := by dsimp [K]; gcongr

/-- Summability of the pole-free confluent very-well-poised ${}_5\phi_5$ series for arbitrary
argument ratio $d q / (\rho_1 \rho_2)$. -/
theorem summable_confluent_5phi5_poleFree {d ρ₁ ρ₂ q : 𝕜}
    (hq : ‖q‖ < 1)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0) :
    Summable fun n : ℕ ↦
      deltaBaileyAlpha d q n *
        (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n /
          (qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n)) *
        (d * q / (ρ₁ * ρ₂)) ^ n :=
  (summable_norm_confluent_5phi5_poleFree hq hdρ₁ hdρ₂).of_norm

/-- **Pole-free confluent very-well-poised ${}_5\phi_5$ summation** over any complete normed field
`𝕜`: valid for all `d` (including $d = 1$) and for **arbitrary** nonzero
$\rho_1, \rho_2 \in \mathbb{K}$ without requiring $\|d q / (\rho_1 \rho_2)\| < 1$. -/
theorem tsum_confluent_5phi5_poleFree {d ρ₁ ρ₂ q : 𝕜}
    (hq : ‖q‖ < 1) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    (hdq : qPochhammerInf (d * q) q ≠ 0)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0) :
    (∑' n : ℕ,
        deltaBaileyAlpha d q n *
          (qPochhammer ρ₁ q n * qPochhammer ρ₂ q n /
            (qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n)) *
          (d * q / (ρ₁ * ρ₂)) ^ n) =
      (qPochhammerInf (d * q) q * qPochhammerInf (d * q / (ρ₁ * ρ₂)) q) /
        (qPochhammerInf (d * q / ρ₁) q * qPochhammerInf (d * q / ρ₂) q) := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  · let term : ℕ → 𝕜 := fun x ↦
      deltaBaileyAlpha d q x *
        (qPochhammer ρ₁ q x * qPochhammer ρ₂ q x /
          (qPochhammer (d * q / ρ₁) q x * qPochhammer (d * q / ρ₂) q x)) *
        (d * q / (ρ₁ * ρ₂)) ^ x
    let L : ℕ → ℕ → 𝕜 := fun N x ↦
      if x ≤ N then
        term x * (qPochhammer (q ^ (N - x + 1)) q x / qPochhammer (d * q ^ (N + 1)) q x)
      else 0
    have hsum_N : ∀ N : ℕ,
        (∑' x : ℕ, L N x) =
          qPochhammer (d * q) q N * qPochhammer (d * q / (ρ₁ * ρ₂)) q N /
            (qPochhammer (d * q / ρ₁) q N * qPochhammer (d * q / ρ₂) q N) := fun N ↦ by
      have hL_sum : (∑' x : ℕ, L N x) = ∑ x ∈ Finset.range (N + 1), L N x :=
        tsum_eq_sum fun x hx ↦ by
          have hnx : ¬ x ≤ N := by simp only [Finset.mem_range, not_lt] at hx; omega
          dsimp only [L]; simp only [hnx, ↓reduceIte]
      have hqN := qPochhammer_self_ne_zero_of_norm_lt_one hq N
      have hd2N := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hdq (2 * N)
      have hdρ₁N := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hdρ₁ N
      have hdρ₂N := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hdρ₂ N
      rw [hL_sum, ← sum_jackson_6phi5_poleFree hρ₁ hρ₂ hq0 hqN hd2N hdρ₁N hdρ₂N]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxN : x ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
      dsimp only [L, term]; simp only [hxN, ↓reduceIte]
      have hqNx := qPochhammer_ne_zero_of_le_field (Nat.sub_le N x) hqN
      have hqN_split : qPochhammer q q N =
          qPochhammer q q (N - x) * qPochhammer (q ^ (N - x + 1)) q x := by
        rw [pow_succ' q (N - x), ← TauCeti.qPochhammer_add q q (N - x) x,
          Nat.sub_add_cancel hxN]
      have hd_nx : qPochhammer (d * q) q (N + x) =
          qPochhammer (d * q) q N * qPochhammer (d * q ^ (N + 1)) q x := by
        rw [TauCeti.qPochhammer_add (d * q) q N x, mul_assoc d q (q ^ N), ← pow_succ' q N]
      have hdNx_tail := right_ne_zero_of_mul
        (hd_nx ▸ qPochhammer_ne_zero_of_le_field (by omega : N + x ≤ 2 * N) hd2N)
      have hd1x_ne := qPochhammer_ne_zero_of_le_field hxN hdρ₁N
      have hd2x_ne := qPochhammer_ne_zero_of_le_field hxN hdρ₂N
      have hpow_arg : (d * q ^ (N + 1) / (ρ₁ * ρ₂)) ^ x =
          q ^ (N * x) * (d * q / (ρ₁ * ρ₂)) ^ x := by
        rw [pow_succ' q N, show d * (q * q ^ N) / (ρ₁ * ρ₂) = q ^ N * (d * q / (ρ₁ * ρ₂)) by ring,
          mul_pow, ← pow_mul]
      rw [qPochhammer_inv_pow_eq hq0 hxN hqNx, hqN_split, hpow_arg]
      have hsq1 : (-1 : 𝕜) ^ x * (-1 : 𝕜) ^ x = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      field_simp [hqNx, hdNx_tail, hd1x_ne, hd2x_ne,
        pow_ne_zero (x.choose 2) hq0, pow_ne_zero (N * x) hq0]
      linear_combination
        deltaBaileyAlpha d q x * qPochhammer ρ₁ q x * qPochhammer ρ₂ q x *
          qPochhammer (q ^ (N - x + 1)) q x * (d * q / (ρ₁ * ρ₂)) ^ x * (-hsq1)
    let B_dq : ℝ := (1 + ‖d * q‖) * Real.exp (‖d * q‖ / (1 - ‖q‖)) / ‖qPochhammerInf (d * q) q‖
    let M : ℝ := Real.exp (1 / (1 - ‖q‖)) * (Real.exp (‖d * q‖ / (1 - ‖q‖)) * B_dq)
    have hlim_lhs : Filter.Tendsto (fun N : ℕ ↦ ∑' x : ℕ, L N x) Filter.atTop
        (nhds (∑' x : ℕ, term x)) := by
      refine tendsto_tsum_of_dominated_convergence
        ((summable_norm_confluent_5phi5_poleFree hq hdρ₁ hdρ₂).mul_left M)
        (fun x ↦ ?_) (Filter.Eventually.of_forall fun N x ↦ ?_)
      · have hsub1 : Filter.Tendsto (fun N : ℕ ↦ N - x + 1) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨m + x, fun N hN ↦ by omega⟩
        have hsucc : Filter.Tendsto (fun N : ℕ ↦ N + 1) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨m, fun N hN ↦ by omega⟩
        have hq_zero : Filter.Tendsto (fun m : ℕ ↦ q ^ m) Filter.atTop (nhds 0) :=
          tendsto_zero_iff_norm_tendsto_zero.mpr (by
            simpa only [norm_pow] using
              tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)
        have hnum := tendsto_qPochhammer_of_tendsto_zero q x (hq_zero.comp hsub1)
        have hden := tendsto_qPochhammer_of_tendsto_zero q x
          (by simpa using (hq_zero.comp hsucc).const_mul d)
        have hfrac : Filter.Tendsto
            (fun N : ℕ ↦ qPochhammer (q ^ (N - x + 1)) q x / qPochhammer (d * q ^ (N + 1)) q x)
            Filter.atTop (nhds 1) := by
          have hdiv := hnum.div hden one_ne_zero
          rwa [div_one] at hdiv
        have hev : ∀ᶠ N : ℕ in Filter.atTop,
            L N x = term x *
              (qPochhammer (q ^ (N - x + 1)) q x / qPochhammer (d * q ^ (N + 1)) q x) :=
          Filter.eventually_atTop.mpr ⟨x, fun N hN ↦ by dsimp only [L]; simp only [hN, ↓reduceIte]⟩
        have hmul_lim : Filter.Tendsto
            (fun N : ℕ ↦ term x *
              (qPochhammer (q ^ (N - x + 1)) q x / qPochhammer (d * q ^ (N + 1)) q x))
            Filter.atTop (nhds (term x)) := by
          have hm := hfrac.const_mul (term x)
          rwa [mul_one] at hm
        exact hmul_lim.congr' (hev.mono fun N h ↦ h.symm)
      · dsimp only [L]; split_ifs with hxN
        · have hnum_le : ‖qPochhammer (q ^ (N - x + 1)) q x‖ ≤ Real.exp (1 / (1 - ‖q‖)) := by
            refine (norm_qPochhammer_le_exp (q ^ (N - x + 1)) hq x).trans (Real.exp_le_exp.mpr ?_)
            have hqp : ‖q ^ (N - x + 1)‖ ≤ 1 := by
              rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
            exact div_le_div_of_nonneg_right hqp (sub_nonneg.mpr hq.le)
          have hd_nx : qPochhammer (d * q) q (N + x) =
              qPochhammer (d * q) q N * qPochhammer (d * q ^ (N + 1)) q x := by
            rw [TauCeti.qPochhammer_add (d * q) q N x, mul_assoc d q (q ^ N), ← pow_succ' q N]
          have hdNx_ne := qPochhammer_ne_zero_of_qPochhammerInf_ne_zero hq hdq (N + x)
          have hinv_eq : (qPochhammer (d * q ^ (N + 1)) q x)⁻¹ =
              qPochhammer (d * q) q N * (qPochhammer (d * q) q (N + x))⁻¹ := by
            have htail_ne := right_ne_zero_of_mul (hd_nx ▸ hdNx_ne)
            rw [eq_comm, mul_inv_eq_iff_eq_mul₀ hdNx_ne, hd_nx]
            field_simp [htail_ne]
          have hden_le : ‖(qPochhammer (d * q ^ (N + 1)) q x)⁻¹‖ ≤
              Real.exp (‖d * q‖ / (1 - ‖q‖)) * B_dq := by
            rw [hinv_eq, norm_mul]
            exact mul_le_mul (norm_qPochhammer_le_exp (d * q) hq N)
              (norm_inv_qPochhammer_le hq hdq (N + x)) (norm_nonneg _) (Real.exp_nonneg _)
          rw [norm_mul (term x), div_eq_mul_inv (qPochhammer (q ^ (N - x + 1)) q x),
            norm_mul (qPochhammer (q ^ (N - x + 1)) q x), mul_comm ‖term x‖]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hnum_le hden_le (norm_nonneg _) (Real.exp_nonneg _))
            (norm_nonneg (term x))
        · rw [norm_zero]
          have hB_nn : 0 ≤ B_dq := by dsimp [B_dq]; positivity
          have hM_nn : 0 ≤ M := by dsimp [M]; positivity
          positivity
    have hlim_rhs : Filter.Tendsto
        (fun N : ℕ ↦ qPochhammer (d * q) q N * qPochhammer (d * q / (ρ₁ * ρ₂)) q N /
          (qPochhammer (d * q / ρ₁) q N * qPochhammer (d * q / ρ₂) q N))
        Filter.atTop
        (nhds ((qPochhammerInf (d * q) q * qPochhammerInf (d * q / (ρ₁ * ρ₂)) q) /
          (qPochhammerInf (d * q / ρ₁) q * qPochhammerInf (d * q / ρ₂) q))) :=
      ((TauCeti.tendsto_qPochhammer hq (d * q)).mul
        (TauCeti.tendsto_qPochhammer hq (d * q / (ρ₁ * ρ₂)))).div
        ((TauCeti.tendsto_qPochhammer hq (d * q / ρ₁)).mul
          (TauCeti.tendsto_qPochhammer hq (d * q / ρ₂)))
        (mul_ne_zero hdρ₁ hdρ₂)
    exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr fun N ↦ (hsum_N N).symm)

/-- Summability of the confluent very-well-poised ${}_5\phi_5$ series when `1 - d ≠ 0`, with no
norm restriction on $d q / (\rho_1 \rho_2)$. -/
theorem summable_confluent_5phi5 {d ρ₁ ρ₂ q : 𝕜}
    (hd : 1 - d ≠ 0) (hq : ‖q‖ < 1)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0) :
    Summable fun n : ℕ ↦
      ((1 - d * q ^ (2 * n)) / (1 - d)) *
        (qPochhammer d q n * qPochhammer ρ₁ q n * qPochhammer ρ₂ q n /
          (qPochhammer q q n * qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n)) *
        ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) * (d * q / (ρ₁ * ρ₂)) ^ n :=
  (summable_confluent_5phi5_poleFree hq hdρ₁ hdρ₂).congr fun n ↦ by
    rw [deltaBaileyAlpha_eq_of_one_sub_ne_zero hd n]; ring

/-- **Confluent very-well-poised ${}_5\phi_5$ summation** over any complete normed field `𝕜` when
`1 - d ≠ 0`, valid for arbitrary nonzero $\rho_1, \rho_2 \in \mathbb{K}$ without requiring
$\|d q / (\rho_1 \rho_2)\| < 1$. -/
theorem tsum_confluent_5phi5 {d ρ₁ ρ₂ q : 𝕜}
    (hd : 1 - d ≠ 0) (hq : ‖q‖ < 1) (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    (hdq : qPochhammerInf (d * q) q ≠ 0)
    (hdρ₁ : qPochhammerInf (d * q / ρ₁) q ≠ 0)
    (hdρ₂ : qPochhammerInf (d * q / ρ₂) q ≠ 0) :
    (∑' n : ℕ,
        ((1 - d * q ^ (2 * n)) / (1 - d)) *
          (qPochhammer d q n * qPochhammer ρ₁ q n * qPochhammer ρ₂ q n /
            (qPochhammer q q n * qPochhammer (d * q / ρ₁) q n * qPochhammer (d * q / ρ₂) q n)) *
          ((-1 : 𝕜) ^ n * q ^ (n.choose 2)) * (d * q / (ρ₁ * ρ₂)) ^ n) =
      (qPochhammerInf (d * q) q * qPochhammerInf (d * q / (ρ₁ * ρ₂)) q) /
        (qPochhammerInf (d * q / ρ₁) q * qPochhammerInf (d * q / ρ₂) q) := by
  rw [← tsum_confluent_5phi5_poleFree hq hρ₁ hρ₂ hdq hdρ₁ hdρ₂]
  exact tsum_congr fun n ↦ by rw [deltaBaileyAlpha_eq_of_one_sub_ne_zero hd n]; ring

/-- Concrete non-vacuity witness for the confluent ${}_5\phi_5$ summation outside the unit disk
at $(d, \rho_1, \rho_2, q) = (1, -1 / 3, 1 / 3, 1 / 2)$ on $\mathbb{R}$, where the argument ratio
has $|d q / (\rho_1 \rho_2)| = |-9 / 2| = 9 / 2 > 1$ and the sum is nonzero. -/
theorem tsum_confluent_5phi5_poleFree_witness :
    (∑' n : ℕ,
        deltaBaileyAlpha (1 : ℝ) (1 / 2) n *
          (qPochhammer (-1 / 3 : ℝ) (1 / 2) n * qPochhammer (1 / 3 : ℝ) (1 / 2) n /
            (qPochhammer (-3 / 2 : ℝ) (1 / 2) n * qPochhammer (3 / 2 : ℝ) (1 / 2) n)) *
          (-9 / 2 : ℝ) ^ n) =
      qPochhammerInf (1 / 2 : ℝ) (1 / 2) * qPochhammerInf (-9 / 2) (1 / 2) /
        (qPochhammerInf (-3 / 2 : ℝ) (1 / 2) * qPochhammerInf (3 / 2 : ℝ) (1 / 2)) ∧
      1 < ‖(-9 / 2 : ℝ)‖ ∧
      (qPochhammerInf (1 / 2 : ℝ) (1 / 2) * qPochhammerInf (-9 / 2) (1 / 2) /
        (qPochhammerInf (-3 / 2 : ℝ) (1 / 2) * qPochhammerInf (3 / 2 : ℝ) (1 / 2))) ≠ 0 := by
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hdq : qPochhammerInf ((1 : ℝ) * (1 / 2)) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  have hneg32 : qPochhammerInf (-3 / 2 : ℝ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ by
      have : (-3 / 2 : ℝ) * (1 / 2) ^ k < 0 :=
        mul_neg_of_neg_of_pos (by norm_num) (pow_pos (by norm_num) k)
      linarith
  have hneg92 : qPochhammerInf (-9 / 2 : ℝ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq fun k hk ↦ by
      have : (-9 / 2 : ℝ) * (1 / 2) ^ k < 0 :=
        mul_neg_of_neg_of_pos (by norm_num) (pow_pos (by norm_num) k)
      linarith
  have hpos32 : qPochhammerInf (3 / 2 : ℝ) (1 / 2) ≠ 0 := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq (3 / 2 : ℝ),
      show (3 / 2 : ℝ) * (1 / 2) = 3 / 4 by norm_num]
    exact mul_ne_zero (by norm_num)
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num))
  have hdρ₁ : qPochhammerInf ((1 : ℝ) * (1 / 2) / (-1 / 3)) (1 / 2) ≠ 0 := by
    rwa [show (1 : ℝ) * (1 / 2) / (-1 / 3) = -3 / 2 by norm_num]
  have hdρ₂ : qPochhammerInf ((1 : ℝ) * (1 / 2) / (1 / 3)) (1 / 2) ≠ 0 := by
    rwa [show (1 : ℝ) * (1 / 2) / (1 / 3) = 3 / 2 by norm_num]
  have h := tsum_confluent_5phi5_poleFree (d := (1 : ℝ)) (ρ₁ := -1 / 3) (ρ₂ := 1 / 3) (q := 1 / 2)
    hq (by norm_num) (by norm_num) hdq hdρ₁ hdρ₂
  rw [show (1 : ℝ) * (1 / 2) / (-1 / 3) = -3 / 2 by norm_num,
    show (1 : ℝ) * (1 / 2) / (1 / 3) = 3 / 2 by norm_num,
    show (1 : ℝ) * (1 / 2) / ((-1 / 3) * (1 / 3)) = -9 / 2 by norm_num,
    show (1 : ℝ) * (1 / 2) = 1 / 2 by norm_num] at h
  have hdq' : qPochhammerInf (1 / 2 : ℝ) (1 / 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num)
  exact ⟨h, by norm_num, div_ne_zero (mul_ne_zero hdq' hneg92) (mul_ne_zero hneg32 hpos32)⟩

end ConfluentFivePhiFive

end QCalculus
