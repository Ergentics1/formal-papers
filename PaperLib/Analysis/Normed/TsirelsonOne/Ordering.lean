module

public import PaperLib.Analysis.Normed.TsirelsonOne.AntiEuclidean
public import PaperLib.Analysis.Normed.TsirelsonOne.Concentration
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Matrix.Grothendieck

/-!
# Median Ordering, Tail `ℓ¹` Domination, and Weak `ℓ¹` in `T`

For a normalized unconditional Schauder basis `u` of `TsirelsonSpace 𝕜` (`p = 1`), we prove:
1. Real-part biorthogonal matrix `biorthRe u n j = Re (u n j * u.coord n (basisVec 𝕜 1 j))`,
   median index `medianIdx1 u n`, counting bound `card_medianIdx1_le`, and lex-rank bijection
   `permEquiv1 u : ℕ ≃ ℕ`.
2. Tail `ℓ¹` domination (`sum_norm_le_of_tail_medianIdx1`) via `exists_tail_l1_approx` and
   Grothendieck's inequality, and Weak `ℓ¹` (`sum_norm_sq_le_max_mul_norm`) via decreasing
   rearrangement.
-/

public section

open Filter Function
open Set hiding restrict restrict_apply
open scoped BigOperators ENNReal NNReal InnerProductSpace

open Tsirelson

namespace PaperLib.TsirelsonOne

section OneOrdering

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### Part 1: Real-Part Biorthogonal Matrix, Median Index, and Lex-Rank Permutation -/

/-- The `(n, j)` biorthogonal weight `‖u n j‖ * ‖u.coord n (basisVec 𝕜 1 j)‖` in
`TsirelsonSpace 𝕜`. -/
@[expose] noncomputable def biorthWeight1
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) (n j : ℕ) : ℝ :=
  ‖u n j‖ * ‖u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j)‖

/-- Definitional equation for `biorthWeight1`. -/
theorem biorthWeight1_eq (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) (n j : ℕ) :
    biorthWeight1 u n j = ‖u n j‖ * ‖u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j)‖ := rfl

/-- Real-part biorthogonal entry `Re (u n j * u.coord n (basisVec 𝕜 1 j))`. -/
@[expose] noncomputable def biorthRe
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) (n j : ℕ) : ℝ :=
  RCLike.re (u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j))

/-- Definitional equation for `biorthRe`. -/
theorem biorthRe_eq (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) (n j : ℕ) :
    biorthRe u n j = RCLike.re (u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j)) := rfl

@[simp]
theorem biorthWeight1_nonneg (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) (n j : ℕ) :
    0 ≤ biorthWeight1 u n j :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem abs_biorthRe_le_biorthWeight1 (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    (n j : ℕ) : |biorthRe u n j| ≤ biorthWeight1 u n j := by
  simpa only [biorthRe, biorthWeight1, norm_mul] using
    RCLike.abs_re_le_norm (u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j))

theorem biorthRe_le_biorthWeight1 (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    (n j : ℕ) : biorthRe u n j ≤ biorthWeight1 u n j :=
  (le_abs_self _).trans (abs_biorthRe_le_biorthWeight1 u n j)

private noncomputable def unitPhase1 (z : 𝕜) : 𝕜 :=
  if z = 0 then 0 else starRingEnd 𝕜 z / (‖z‖ : 𝕜)

private lemma norm_unitPhase1_le_one (z : 𝕜) : ‖unitPhase1 z‖ ≤ 1 := by
  unfold unitPhase1; split_ifs with hz
  · simp
  · have hpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 hz
    rw [norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_pos hpos, div_self hpos.ne']

private lemma unitPhase1_mul_eq_norm (z : 𝕜) : unitPhase1 z * z = (‖z‖ : 𝕜) := by
  unfold unitPhase1; split_ifs with hz
  · simp [hz]
  · have hpos : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 hz
    have hne : (‖z‖ : 𝕜) ≠ 0 := by exact_mod_cast hpos.ne'
    calc (starRingEnd 𝕜 z / (‖z‖ : 𝕜)) * z
        = (starRingEnd 𝕜 z * z) / (‖z‖ : 𝕜) := by rw [div_mul_eq_mul_div]
      _ = ((‖z‖ : 𝕜) ^ 2) / (‖z‖ : 𝕜) := by rw [RCLike.conj_mul]
      _ = (‖z‖ : 𝕜) := by rw [sq, mul_div_cancel_left₀ _ hne]

/-- Every finite row sum of `biorthWeight1 u` is at most `u.nnNormProjBound`. -/
theorem sum_biorthWeight1_row_le (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    (hu : u.IsNormalized) (n : ℕ) (s : Finset ℕ) :
    ∑ j ∈ s, biorthWeight1 u n j ≤ (u.nnNormProjBound : ℝ) := by
  let c (j : ℕ) : 𝕜 := u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j)
  let θ (j : ℕ) : 𝕜 := unitPhase1 (c j)
  let y : TsirelsonSpace 𝕜 :=
    ∑ j ∈ s, (θ j * u n j) • TsirelsonConvexified.basisVec 𝕜 1 j
  have hy_coord (k : ℕ) : y k = if k ∈ s then θ k * u n k else 0 := by
    simp only [y, TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply,
      TsirelsonConvexified.basisVec_apply, Pi.single_apply]
    by_cases hk : k ∈ s
    · rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro j _ hjk; simp [hjk.symm]
      · intro h; exact absurd hk h
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj ↦ by simp [show k ≠ j from fun h ↦ hk (h ▸ hj)]
  have hy_norm : ‖y‖ ≤ 1 := by
    calc ‖y‖ ≤ ‖u n‖ := TsirelsonConvexified.norm_le_of_norm_coord_le fun k ↦ by
          rw [hy_coord k]; split_ifs
          · rw [norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (norm_unitPhase1_le_one _)
          · simp
      _ = 1 := GeneralSchauderBasis.isNormalized_iff.1 hu n
  have hval : u.coord n y = ((∑ j ∈ s, biorthWeight1 u n j : ℝ) : 𝕜) := by
    simp only [y, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc θ j * u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j)
        = θ j * c j := by simp only [c, mul_assoc]
      _ = (‖c j‖ : 𝕜) := unitPhase1_mul_eq_norm (c j)
      _ = (biorthWeight1 u n j : 𝕜) := by simp only [c, biorthWeight1, norm_mul]
  have hnn : 0 ≤ ∑ j ∈ s, biorthWeight1 u n j :=
    Finset.sum_nonneg fun j _ ↦ biorthWeight1_nonneg u n j
  calc ∑ j ∈ s, biorthWeight1 u n j
      = ‖((∑ j ∈ s, biorthWeight1 u n j : ℝ) : 𝕜)‖ := by
        rw [RCLike.norm_ofReal, abs_of_nonneg hnn]
    _ = ‖u.coord n y‖ := by rw [hval]
    _ ≤ ‖u.coord n‖ * ‖y‖ := (u.coord n).le_opNorm y
    _ ≤ (u.nnNormProjBound : ℝ) * 1 :=
        mul_le_mul (norm_coord_le_one u hu n) hy_norm (norm_nonneg y) (NNReal.coe_nonneg _)
    _ = (u.nnNormProjBound : ℝ) := mul_one _

/-- Every row of `biorthWeight1 u` is summable. -/
theorem summable_biorthWeight1_row (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    (hu : u.IsNormalized) (n : ℕ) : Summable (fun j ↦ biorthWeight1 u n j) :=
  summable_of_sum_le (fun j ↦ biorthWeight1_nonneg u n j)
    (fun s ↦ sum_biorthWeight1_row_le u hu n s)

/-- Every row of `biorthRe u` is summable. -/
theorem summable_biorthRe_row (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    (hu : u.IsNormalized) (n : ℕ) : Summable (fun j ↦ biorthRe u n j) :=
  Summable.of_norm_bounded (summable_biorthWeight1_row u hu n)
    fun j ↦ by simpa only [Real.norm_eq_abs] using abs_biorthRe_le_biorthWeight1 u n j

/-- The biorthogonal expansion `∑' j, u n j * u.coord n (basisVec 𝕜 1 j) = 1`. -/
theorem hasSum_biorthTerm1 (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) (n : ℕ) :
    HasSum (fun j ↦ u n j * u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j)) 1 := by
  have hexp := (TsirelsonConvexified.unconditionalBasis 𝕜 1).expansion (u n)
  have h1 := hexp.map (u.coord n) (u.coord n).continuous
  have hortho : u.coord n (u n) = 1 := by simpa using u.ortho n n
  rw [hortho] at h1
  refine h1.congr_fun fun j ↦ ?_
  simp [TsirelsonConvexified.unconditionalBasis_coord,
    TsirelsonConvexified.unconditionalBasis_apply, TsirelsonConvexified.coordCLM_apply]

/-- The real-part biorthogonal row sums to `1`. -/
theorem hasSum_biorthRe (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) (n : ℕ) :
    HasSum (fun j ↦ biorthRe u n j) 1 := by
  have h := (hasSum_biorthTerm1 u n).map RCLike.reCLM RCLike.reCLM.continuous
  rw [RCLike.reCLM_apply, RCLike.one_re] at h
  exact h.congr_fun fun j ↦ rfl

@[simp]
theorem tsum_biorthRe_eq_one (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) (n : ℕ) :
    ∑' j, biorthRe u n j = 1 :=
  (hasSum_biorthRe u n).tsum_eq

/-- Every finite column sum of `biorthWeight1 u` is at most `4 * u.nnNormProjBound`. -/
theorem sum_biorthWeight1_col_le (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    (j : ℕ) (s : Finset ℕ) :
    ∑ n ∈ s, biorthWeight1 u n j ≤ 4 * (u.nnNormProjBound : ℝ) := by
  let c (n : ℕ) : 𝕜 := u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j) * u n j
  let θ (n : ℕ) : 𝕜 := unitPhase1 (c n)
  let z : TsirelsonSpace 𝕜 :=
    ∑ n ∈ s, θ n • u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j) • u n
  have hz_norm : ‖z‖ ≤ 4 * (u.nnNormProjBound : ℝ) := by
    have h := norm_uncond_multiplier_le u s θ zero_le_one
      (fun n _ ↦ norm_unitPhase1_le_one (c n)) (TsirelsonConvexified.basisVec 𝕜 1 j)
    rw [TsirelsonConvexified.norm_basisVec, mul_one, mul_one] at h
    exact h
  have hz_j : z j = ((∑ n ∈ s, biorthWeight1 u n j : ℝ) : 𝕜) := by
    simp only [z, TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply]
    push_cast
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    calc θ n * (u.coord n (TsirelsonConvexified.basisVec 𝕜 1 j) * u n j)
        = θ n * c n := rfl
      _ = (‖c n‖ : 𝕜) := unitPhase1_mul_eq_norm (c n)
      _ = (biorthWeight1 u n j : 𝕜) := by simp only [c, biorthWeight1, norm_mul, mul_comm]
  have hnn : 0 ≤ ∑ n ∈ s, biorthWeight1 u n j :=
    Finset.sum_nonneg fun n _ ↦ biorthWeight1_nonneg u n j
  calc ∑ n ∈ s, biorthWeight1 u n j
      = ‖((∑ n ∈ s, biorthWeight1 u n j : ℝ) : 𝕜)‖ := by
        rw [RCLike.norm_ofReal, abs_of_nonneg hnn]
    _ = ‖z j‖ := by rw [hz_j]
    _ ≤ ‖z‖ := TsirelsonConvexified.coord_norm_le_norm z j
    _ ≤ 4 * (u.nnNormProjBound : ℝ) := hz_norm

private lemma exists_medianIdx1 (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) (n : ℕ) :
    ∃ k : ℕ, (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.range (k + 1), biorthRe u n j := by
  have htend := (hasSum_biorthRe u n).tendsto_sum_nat
  have hev : ∀ᶠ k in atTop, (1 / 2 : ℝ) < ∑ j ∈ Finset.range k, biorthRe u n j :=
    htend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨k, hk⟩ := (hev.and (eventually_ge_atTop 1)).exists
  exact ⟨k - 1, by rw [Nat.sub_add_cancel hk.2]; exact hk.1.le⟩

/-- The real-part median coordinate `medianIdx1 u n : ℕ`: the least `k` such that
`(1 / 2 : ℝ) ≤ ∑ j ∈ Finset.range (k + 1), biorthRe u n j`. -/
noncomputable def medianIdx1 (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) (n : ℕ) : ℕ :=
  Nat.find (exists_medianIdx1 u n)

theorem half_le_sum_biorthRe_left (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) (n : ℕ) :
    (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.range (medianIdx1 u n + 1), biorthRe u n j :=
  Nat.find_spec (exists_medianIdx1 u n)

/-- Every prefix sum strictly before or at `M ≤ medianIdx1 u n` is `< 1 / 2`. -/
theorem sum_biorthRe_range_lt_half_of_le (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    {n M : ℕ} (hM : M ≤ medianIdx1 u n) :
    ∑ j ∈ Finset.range M, biorthRe u n j < 1 / 2 := by
  cases M with
  | zero => simp
  | succ k =>
    have hlt : k < medianIdx1 u n := by omega
    exact lt_of_not_ge (Nat.find_min (exists_medianIdx1 u n) hlt)

theorem half_le_tsum_biorthRe_left (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    (n : ℕ) :
    (1 / 2 : ℝ) ≤ ∑' j, if j ≤ medianIdx1 u n then biorthRe u n j else 0 := by
  have heq : (∑' j, if j ≤ medianIdx1 u n then biorthRe u n j else 0) =
      ∑ j ∈ Finset.range (medianIdx1 u n + 1), biorthRe u n j := by
    rw [tsum_eq_sum (s := Finset.range (medianIdx1 u n + 1))]
    · exact Finset.sum_congr rfl fun j hj ↦ by simp [Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)]
    · intro j hj
      simp [show ¬ j ≤ medianIdx1 u n from fun h ↦ hj (Finset.mem_range.2 (Nat.lt_succ_of_le h))]
  rw [heq]; exact half_le_sum_biorthRe_left u n

/-- For ANY `M ≤ medianIdx1 u n`, the tail sum of `biorthRe u n` on `{j | M ≤ j}` is `≥ 1 / 2`. -/
theorem half_le_tsum_biorthRe_tail (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    (hu : u.IsNormalized) {n M : ℕ} (hM : M ≤ medianIdx1 u n) :
    (1 / 2 : ℝ) ≤ ∑' j, if M ≤ j then biorthRe u n j else 0 := by
  have hsum := summable_biorthRe_row u hu n
  have hsum_lt : Summable (fun j ↦ if j < M then biorthRe u n j else 0) :=
    Summable.of_norm_bounded (summable_biorthWeight1_row u hu n) fun j ↦ by
      split_ifs
      · simpa only [Real.norm_eq_abs] using abs_biorthRe_le_biorthWeight1 u n j
      · simp
  have hsum_ge : Summable (fun j ↦ if M ≤ j then biorthRe u n j else 0) :=
    Summable.of_norm_bounded (summable_biorthWeight1_row u hu n) fun j ↦ by
      split_ifs
      · simpa only [Real.norm_eq_abs] using abs_biorthRe_le_biorthWeight1 u n j
      · simp
  have hsplit : (fun j ↦ biorthRe u n j) =
      fun j ↦ (if j < M then biorthRe u n j else 0) + (if M ≤ j then biorthRe u n j else 0) := by
    ext j; by_cases h : j < M <;> simp [h, not_le.2, not_lt.1]
  have htsum_eq : ∑' j, biorthRe u n j =
      (∑ j ∈ Finset.range M, biorthRe u n j) + ∑' j, if M ≤ j then biorthRe u n j else 0 := by
    conv_lhs => rw [hsplit]
    rw [hsum_lt.tsum_add hsum_ge]
    congr 1
    rw [tsum_eq_sum (s := Finset.range M)]
    · exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_range.1 hj]
    · intro j hj; simp [Finset.mem_range.not.1 hj]
  have h1 := tsum_biorthRe_eq_one u n
  have h2 := sum_biorthRe_range_lt_half_of_le u hM
  linarith

/-- The projection bound of any unconditional basis of `TsirelsonSpace 𝕜` is at least `1`. -/
theorem one_le_nnnormProjBound_one (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) :
    (1 : ℝ) ≤ (u.nnNormProjBound : ℝ) := by
  have hproj : u.proj {0} (u 0) = u 0 := by simp [u.ortho 0 0]
  have hne : u 0 ≠ 0 := by
    intro h0
    have h1 : u.coord 0 (u 0) = 1 := by simpa using u.ortho 0 0
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hpos : 0 < ‖u 0‖ := norm_pos_iff.2 hne
  have hle : ‖u 0‖ ≤ (u.nnNormProjBound : ℝ) * ‖u 0‖ := by
    calc ‖u 0‖ = ‖u.proj {0} (u 0)‖ := by rw [hproj]
      _ ≤ ‖u.proj {0}‖ * ‖u 0‖ := (u.proj {0}).le_opNorm (u 0)
      _ ≤ (u.nnNormProjBound : ℝ) * ‖u 0‖ :=
          mul_le_mul_of_nonneg_right (u.norm_proj_le_nnNormProjBound {0}) (norm_nonneg _)
  exact le_of_mul_le_mul_right (by simpa using hle) hpos

/-- Integer counting constant `⌈8 * K_u⌉` for `TsirelsonSpace 𝕜`. -/
@[expose] noncomputable def countFactor1 (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) :
    ℕ :=
  Nat.ceil (8 * (u.nnNormProjBound : ℝ))

theorem one_le_countFactor1 (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) :
    1 ≤ countFactor1 u := by
  have hK := one_le_nnnormProjBound_one u
  exact Nat.one_le_iff_ne_zero.2 fun h0 ↦ by
    have hle : 8 * (u.nnNormProjBound : ℝ) ≤ (countFactor1 u : ℝ) := Nat.le_ceil _
    rw [h0, Nat.cast_zero] at hle; linarith

/-- **Counting bound**: at most `countFactor1 u * (M + 1)` indices have `medianIdx1 u n ≤ M`. -/
theorem card_medianIdx1_le (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    (M : ℕ) (s : Finset ℕ) (hs : ∀ n ∈ s, medianIdx1 u n ≤ M) :
    s.card ≤ countFactor1 u * (M + 1) := by
  have hreal : (s.card : ℝ) ≤ 8 * (u.nnNormProjBound : ℝ) * ((M : ℝ) + 1) := by
    have h1 : (1 / 2 : ℝ) * (s.card : ℝ) ≤
        ∑ n ∈ s, ∑ j ∈ Finset.range (M + 1), biorthWeight1 u n j := by
      calc (1 / 2 : ℝ) * (s.card : ℝ)
          = ∑ _n ∈ s, (1 / 2 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ n ∈ s, ∑ j ∈ Finset.range (medianIdx1 u n + 1), biorthRe u n j :=
            Finset.sum_le_sum fun n _ ↦ half_le_sum_biorthRe_left u n
        _ ≤ ∑ n ∈ s, ∑ j ∈ Finset.range (medianIdx1 u n + 1), biorthWeight1 u n j :=
            Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun j _ ↦ biorthRe_le_biorthWeight1 u n j
        _ ≤ ∑ n ∈ s, ∑ j ∈ Finset.range (M + 1), biorthWeight1 u n j :=
            Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.succ_le_succ (hs n hn)))
              fun j _ _ ↦ biorthWeight1_nonneg u n j
    have h2 : ∑ n ∈ s, ∑ j ∈ Finset.range (M + 1), biorthWeight1 u n j ≤
        ((M : ℝ) + 1) * (4 * (u.nnNormProjBound : ℝ)) := by
      rw [Finset.sum_comm]
      calc ∑ j ∈ Finset.range (M + 1), ∑ n ∈ s, biorthWeight1 u n j
          ≤ ∑ _j ∈ Finset.range (M + 1), (4 * (u.nnNormProjBound : ℝ)) :=
            Finset.sum_le_sum fun j _ ↦ sum_biorthWeight1_col_le u j s
        _ = ((M : ℝ) + 1) * (4 * (u.nnNormProjBound : ℝ)) := by simp [Nat.cast_add]
    linarith
  have hnat : (s.card : ℝ) ≤ ((countFactor1 u * (M + 1) : ℕ) : ℝ) := by
    push_cast
    exact hreal.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  exact_mod_cast hnat

theorem finite_medianIdx1_le (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) (M : ℕ) :
    {k : ℕ | medianIdx1 u k ≤ M}.Finite := by
  by_contra hinf
  have hinf' : {k : ℕ | medianIdx1 u k ≤ M}.Infinite := hinf
  obtain ⟨s, hs_sub, hs_card⟩ := hinf'.exists_subset_card_eq (countFactor1 u * (M + 1) + 1)
  have hle := card_medianIdx1_le u M s fun n hn ↦ hs_sub hn
  omega

private def lexLt1 (m : ℕ → ℕ) (a b : ℕ) : Prop :=
  m a < m b ∨ (m a = m b ∧ a < b)

private instance instDecidableLexLt1 (m : ℕ → ℕ) (a b : ℕ) : Decidable (lexLt1 m a b) :=
  inferInstanceAs (Decidable (m a < m b ∨ (m a = m b ∧ a < b)))

private noncomputable def rankSet1 (m : ℕ → ℕ) (hm : ∀ M, {k : ℕ | m k ≤ M}.Finite) (n : ℕ) :
    Finset ℕ :=
  (hm (m n)).toFinset.filter (fun k ↦ lexLt1 m k n)

private lemma mem_rankSet1 {m : ℕ → ℕ} {hm : ∀ M, {k : ℕ | m k ≤ M}.Finite} {k n : ℕ} :
    k ∈ rankSet1 m hm n ↔ lexLt1 m k n := by
  simp only [rankSet1, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with hlt | ⟨heq, _⟩ <;> [exact hlt.le; exact heq.le], h⟩⟩

private noncomputable def lexRank1 (m : ℕ → ℕ) (hm : ∀ M, {k : ℕ | m k ≤ M}.Finite) (n : ℕ) : ℕ :=
  (rankSet1 m hm n).card

private lemma lexRank1_lt_of_lexLt1 {m : ℕ → ℕ} {hm : ∀ M, {k : ℕ | m k ≤ M}.Finite}
    {a b : ℕ} (hab : lexLt1 m a b) : lexRank1 m hm a < lexRank1 m hm b := by
  refine Finset.card_lt_card ⟨fun k hk ↦ ?_, fun hsub ↦ ?_⟩
  · rw [mem_rankSet1] at hk ⊢
    rcases hk with h1 | ⟨h1, h2⟩ <;> rcases hab with h3 | ⟨h3, h4⟩
    · exact Or.inl (lt_trans h1 h3)
    · exact Or.inl (h3 ▸ h1)
    · exact Or.inl (h1.symm ▸ h3)
    · exact Or.inr ⟨h1.trans h3, lt_trans h2 h4⟩
  · have ha : a ∈ rankSet1 m hm a := hsub (mem_rankSet1.2 hab)
    rw [mem_rankSet1] at ha
    rcases ha with hlt | ⟨_, hlt⟩ <;> exact lt_irrefl _ hlt

private lemma lexRank1_injective {m : ℕ → ℕ} (hm : ∀ M, {k : ℕ | m k ≤ M}.Finite) :
    Function.Injective (lexRank1 m hm) := by
  intro a b hab; by_contra hne
  rcases lt_trichotomy (m a) (m b) with h | h | h
  · exact (lexRank1_lt_of_lexLt1 (Or.inl h)).ne hab
  · rcases lt_trichotomy a b with h' | h' | h'
    · exact (lexRank1_lt_of_lexLt1 (Or.inr ⟨h, h'⟩)).ne hab
    · exact hne h'
    · exact (lexRank1_lt_of_lexLt1 (Or.inr ⟨h.symm, h'⟩)).ne hab.symm
  · exact (lexRank1_lt_of_lexLt1 (Or.inl h)).ne hab.symm

private lemma lexRank1_surjective {m : ℕ → ℕ} (hm : ∀ M, {k : ℕ | m k ≤ M}.Finite) :
    Function.Surjective (lexRank1 m hm) := by
  classical
  intro r
  have hex : ∃ n, r ≤ lexRank1 m hm n := by
    by_contra hall; push Not at hall
    have hcard : (Finset.range (r + 1)).card ≤ (Finset.range r).card :=
      Finset.card_le_card_of_injOn (lexRank1 m hm)
        (fun k _ ↦ Finset.mem_range.2 (hall k)) (fun a _ b _ h ↦ lexRank1_injective hm h)
    simp at hcard
  have hexM : ∃ M, ∃ k, r ≤ lexRank1 m hm k ∧ m k = M := by
    obtain ⟨n₀, hn₀⟩ := hex; exact ⟨m n₀, n₀, hn₀, rfl⟩
  let Mstar := Nat.find hexM
  have hMstar : ∃ k, r ≤ lexRank1 m hm k ∧ m k = Mstar := Nat.find_spec hexM
  let nstar := Nat.find hMstar
  have hnstar : r ≤ lexRank1 m hm nstar ∧ m nstar = Mstar := Nat.find_spec hMstar
  have hmin : ∀ k, lexLt1 m k nstar → lexRank1 m hm k < r := by
    intro k hk; by_contra hge; push Not at hge
    rcases hk with hlt | ⟨heq, hlt⟩
    · exact Nat.find_min hexM (by change m k < Mstar; rw [← hnstar.2]; exact hlt) ⟨k, hge, rfl⟩
    · exact Nat.find_min hMstar hlt ⟨hge, heq.trans hnstar.2⟩
  have hle : lexRank1 m hm nstar ≤ r := by
    have hcard : (rankSet1 m hm nstar).card ≤ (Finset.range r).card :=
      Finset.card_le_card_of_injOn (lexRank1 m hm)
        (fun k hk ↦ Finset.mem_range.2 (hmin k (mem_rankSet1.1 hk)))
        (fun a _ b _ h ↦ lexRank1_injective hm h)
    simpa [lexRank1] using hcard
  exact ⟨nstar, le_antisymm hle hnstar.1⟩

/-- The lexicographic-rank bijection `permEquiv1 u : ℕ ≃ ℕ` sending each index `n` to its rank
under the lexicographic order on `(medianIdx1 u n, n)`, so `(permEquiv1 u).symm` lists indices by
nondecreasing `medianIdx1 u` (breaking ties by index). -/
noncomputable def permEquiv1 (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) : ℕ ≃ ℕ :=
  Equiv.ofBijective (lexRank1 (medianIdx1 u) (finite_medianIdx1_le u))
    ⟨lexRank1_injective (finite_medianIdx1_le u), lexRank1_surjective (finite_medianIdx1_le u)⟩

theorem permEquiv1_lt_of_medianIdx1_lt (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    {a b : ℕ} (h : medianIdx1 u a < medianIdx1 u b) :
    permEquiv1 u a < permEquiv1 u b :=
  lexRank1_lt_of_lexLt1 (Or.inl h)

theorem medianIdx1_mono_permEquiv1_symm (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    medianIdx1 u ((permEquiv1 u).symm k₁) ≤ medianIdx1 u ((permEquiv1 u).symm k₂) := by
  by_contra hlt; push Not at hlt
  have h1 := permEquiv1_lt_of_medianIdx1_lt u hlt
  simp only [Equiv.apply_symm_apply] at h1; omega

theorem permEquiv1_add_one_le (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) (n : ℕ) :
    permEquiv1 u n + 1 ≤ countFactor1 u * (medianIdx1 u n + 1) := by
  let S : Finset ℕ := insert n (rankSet1 (medianIdx1 u) (finite_medianIdx1_le u) n)
  have hnotmem : n ∉ rankSet1 (medianIdx1 u) (finite_medianIdx1_le u) n := by
    rw [mem_rankSet1]; rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h
  have hcard : S.card = permEquiv1 u n + 1 := by
    rw [Finset.card_insert_of_notMem hnotmem]; rfl
  rw [← hcard]
  refine card_medianIdx1_le u (medianIdx1 u n) S fun k hk ↦ ?_
  rcases Finset.mem_insert.1 hk with rfl | hk'
  · exact le_rfl
  · rcases mem_rankSet1.1 hk' with hlt | ⟨heq, _⟩ <;> [exact hlt.le; exact heq.le]

/-! ### Part 2: Tail `ℓ¹` Domination (`L₁-TAIL`) and Weak `ℓ¹` (`W-ℓ₁`) -/

private lemma four_mul_le_two_pow {n : ℕ} (hn : 4 ≤ n) : 4 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h4 : 4 ≤ 2 ^ k := le_trans (by omega : 4 ≤ 4 * k) ih
    rw [pow_succ, mul_two]; omega

/-- **Tail `ℓ¹` Domination (`L₁-TAIL`)**: for any normalized unconditional basis `u` of
`TsirelsonSpace 𝕜`, there exists `C_tail > 0` such that whenever `1 ≤ N`, `A.card ≤ N`, and
`∀ n ∈ A, N ≤ medianIdx1 u n`, we have `∑ n ∈ A, ‖a n‖ ≤ C_tail * ‖∑ n ∈ A, a n • u n‖`. -/
theorem sum_norm_le_of_tail_medianIdx1
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) (hu : u.IsNormalized) :
    ∃ C_tail > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ (A : Finset ℕ), A.card ≤ N →
      (∀ n ∈ A, N ≤ medianIdx1 u n) → ∀ (a : ℕ → 𝕜),
        ∑ n ∈ A, ‖a n‖ ≤ C_tail * ‖∑ n ∈ A, a n • u n‖ := by
  classical
  set K : ℝ := (u.nnNormProjBound : ℝ)
  have hK1 : 1 ≤ K := one_le_nnnormProjBound_one u
  set C₂ : ℝ := 4324 * K ^ 2
  have hC₂_pos : 0 < C₂ := by positivity
  set r : ℕ := Nat.ceil (15360 * C₂) + 2
  set N₀ : ℕ := r + 4
  let C_tail : ℝ := max ((N₀ : ℝ) * K) (30720 * C₂ * K)
  refine ⟨C_tail, by positivity, fun {N} hN A hAN hmed a ↦ ?_⟩
  set x : TsirelsonSpace 𝕜 := ∑ n ∈ A, a n • u n
  have hcoord_x (n : ℕ) (hn : n ∈ A) : u.coord n x = a n := by
    simp only [x, map_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single n]
    · simp [u.ortho n n]
    · intro k _ hkn; simp [u.ortho n k, Ne.symm hkn]
    · intro h; exact absurd hn h
  -- Small `N < N₀`: trivial coordinate bound.
  by_cases hsmall : N < N₀
  · calc ∑ n ∈ A, ‖a n‖
        ≤ ∑ _n ∈ A, K * ‖x‖ := Finset.sum_le_sum fun n hn ↦ by
          rw [← hcoord_x n hn]
          exact ((u.coord n).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (norm_coord_le_one u hu n) (norm_nonneg _))
      _ = (A.card : ℝ) * (K * ‖x‖) := by simp
      _ ≤ (N₀ : ℝ) * (K * ‖x‖) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (hAN.trans hsmall.le)) (by positivity)
      _ = ((N₀ : ℝ) * K) * ‖x‖ := by ring
      _ ≤ C_tail * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  -- Large `N ≥ N₀`: apply `exists_tail_l1_approx` + Grothendieck's inequality.
  have hN_ge : N₀ ≤ N := not_lt.1 hsmall
  set M : ℕ := A.card
  by_cases hM0 : M = 0
  · have hA0 : A = ∅ := Finset.card_eq_zero.1 hM0
    subst hA0; simp only [Finset.sum_empty]; positivity
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 hM0
  set L : ℕ := r * N
  have hL1 : 1 ≤ L := Nat.mul_pos (by omega) hN
  have hL2 : L ^ 2 ≤ 2 ^ (2 ^ N) := by
    have hr_lt : r < 2 ^ r := Nat.lt_two_pow_self
    have hN_lt : N < 2 ^ N := Nat.lt_two_pow_self
    have hL_le : L ≤ 2 ^ (r + N) := by
      rw [pow_add]; exact (Nat.mul_le_mul hr_lt.le hN_lt.le)
    have hexp : 2 * (r + N) ≤ 2 ^ N := by
      have h4N : 4 * N ≤ 2 ^ N := four_mul_le_two_pow (by omega)
      omega
    calc L ^ 2 ≤ (2 ^ (r + N)) ^ 2 := Nat.pow_le_pow_left hL_le 2
      _ = 2 ^ (2 * (r + N)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (2 ^ N) := Nat.pow_le_pow_right (by norm_num) hexp
  let φ : Fin M ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let P_lt := (TsirelsonConvexified.unconditionalBasis 𝕜 1).proj (Finset.range N)
  let y (m : Fin M) : TsirelsonSpace 𝕜 := u (φ m).1 - P_lt (u (φ m).1)
  have hPlt_coord (z : TsirelsonSpace 𝕜) (j : ℕ) :
      (P_lt z) j = if j < N then z j else 0 := by
    simp only [P_lt, GeneralSchauderBasis.proj_apply,
      TsirelsonConvexified.unconditionalBasis_coord,
      TsirelsonConvexified.unconditionalBasis_apply, TsirelsonConvexified.coordCLM_apply,
      TsirelsonConvexified.finset_sum_apply, TsirelsonConvexified.smul_apply,
      TsirelsonConvexified.basisVec_apply, Pi.single_apply]
    by_cases hj : j < N
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro k _ hkj; simp [hkj.symm]
      · intro h; exact absurd (Finset.mem_range.2 hj) h
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp [show j ≠ k from fun h ↦ hj (h ▸ Finset.mem_range.1 hk)]
  have hsub_Plt_norm (z : TsirelsonSpace 𝕜) : ‖z - P_lt z‖ ≤ ‖z‖ := by
    refine TsirelsonConvexified.norm_le_of_norm_coord_le fun j ↦ ?_
    rw [TsirelsonConvexified.sub_apply, hPlt_coord]
    split_ifs <;> simp
  have hy_tail (m : Fin M) (j : ℕ) (hj : j < N) : y m j = 0 := by
    simp [y, TsirelsonConvexified.sub_apply, hPlt_coord, hj]
  have hy_norm (m : Fin M) : ‖y m‖ ≤ 1 :=
    (hsub_Plt_norm (u (φ m).1)).trans_eq (GeneralSchauderBasis.isNormalized_iff.1 hu (φ m).1)
  have hre_y (m : Fin M) : (1 / 2 : ℝ) ≤ RCLike.re (u.coord (φ m).1 (y m)) := by
    have hval : u.coord (φ m).1 (y m) =
        1 - ∑ j ∈ Finset.range N,
          u (φ m).1 j * u.coord (φ m).1 (TsirelsonConvexified.basisVec 𝕜 1 j) := by
      simp only [y, map_sub, P_lt, GeneralSchauderBasis.proj_apply, map_sum, map_smul,
        smul_eq_mul, TsirelsonConvexified.unconditionalBasis_coord,
        TsirelsonConvexified.unconditionalBasis_apply, TsirelsonConvexified.coordCLM_apply]
      rw [show u.coord (φ m).1 (u (φ m).1) = 1 by simpa using u.ortho (φ m).1 (φ m).1]
    rw [hval, map_sub, RCLike.one_re, map_sum]
    have hlt := sum_biorthRe_range_lt_half_of_le u (hmed (φ m).1 (φ m).2)
    dsimp only [biorthRe] at hlt
    linarith
  obtain ⟨Γ, hFΓ, hDΓ, e, Y, he_norm, herr, hl1⟩ :=
    exists_tail_l1_approx hN hAN hL1 hL2 y hy_tail
  have hsum_y_le : ∑ m : Fin M, ‖y m‖ ≤ (M : ℝ) := by
    calc ∑ m : Fin M, ‖y m‖ ≤ ∑ _m : Fin M, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ hy_norm m
      _ = (M : ℝ) := by simp
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL_ge : 15360 * C₂ * (M : ℝ) ≤ (L : ℝ) := by
    have hr_ge : 15360 * C₂ ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [r]; push_cast; linarith)
    have hMN_r : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hAN
    have hL_eq : (L : ℝ) = (r : ℝ) * (N : ℝ) := by dsimp only [L]; push_cast; rfl
    rw [hL_eq]; nlinarith
  have herr_le (m : Fin M) : ‖y m - ∑ γ : Γ, Y m γ • e γ‖ ≤ 2 * (M : ℝ) / (L : ℝ) := by
    have h1 := herr m
    calc ‖y m - ∑ γ : Γ, Y m γ • e γ‖
        ≤ (2 / (L : ℝ)) * (M : ℝ) :=
          h1.trans (mul_le_mul_of_nonneg_left hsum_y_le (by positivity))
      _ = 2 * (M : ℝ) / (L : ℝ) := by ring
  have hre_approx (m : Fin M) :
      (1 / 4 : ℝ) ≤ RCLike.re (∑ γ : Γ, Y m γ * u.coord (φ m).1 (e γ)) := by
    have hdiff : ‖u.coord (φ m).1 (y m) - ∑ γ : Γ, Y m γ * u.coord (φ m).1 (e γ)‖ ≤ 1 / 4 := by
      have hEq : u.coord (φ m).1 (y m) - ∑ γ : Γ, Y m γ * u.coord (φ m).1 (e γ) =
          u.coord (φ m).1 (y m - ∑ γ : Γ, Y m γ • e γ) := by
        simp [map_sub, map_sum, map_smul, smul_eq_mul]
      rw [hEq]
      calc ‖u.coord (φ m).1 (y m - ∑ γ : Γ, Y m γ • e γ)‖
          ≤ K * ‖y m - ∑ γ : Γ, Y m γ • e γ‖ :=
            ((u.coord (φ m).1).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (norm_coord_le_one u hu _) (norm_nonneg _))
        _ ≤ K * (2 * (M : ℝ) / (L : ℝ)) := mul_le_mul_of_nonneg_left (herr_le m) (by positivity)
        _ ≤ 1 / 4 := by
            rw [mul_div_assoc', div_le_iff₀ hLpos]
            have hK_le : K ≤ C₂ := by dsimp only [C₂]; nlinarith
            nlinarith
    have habs : |RCLike.re (u.coord (φ m).1 (y m)) -
        RCLike.re (∑ γ : Γ, Y m γ * u.coord (φ m).1 (e γ))| ≤ 1 / 4 := by
      rw [← map_sub]
      exact (RCLike.abs_re_le_norm _).trans hdiff
    linarith [(abs_le.1 habs).2, hre_y m]
  -- Apply Grothendieck's inequality to `Z m γ = a (φ m).1 * Y m γ`.
  set S : ℝ := ∑ n ∈ A, ‖a n‖
  have hS_eq : S = ∑ m : Fin M, ‖a (φ m).1‖ := by
    dsimp only [S]; rw [← Finset.sum_coe_sort A (fun n ↦ ‖a n‖), ← Equiv.sum_comp φ]
  let Z : Matrix (Fin M) Γ 𝕜 := Matrix.of fun m γ ↦ a (φ m).1 * Y m γ
  let uVec : Fin M → EuclideanSpace 𝕜 (Fin M) :=
    fun m ↦ EuclideanSpace.single m (starRingEnd 𝕜 (unitPhase1 (a (φ m).1)))
  let vVec : Γ → EuclideanSpace 𝕜 (Fin M) :=
    fun γ ↦ ((C₂ : 𝕜)⁻¹) • WithLp.toLp 2 (fun m : Fin M ↦ u.coord (φ m).1 (e γ))
  have hu_norm (m : Fin M) : ‖uVec m‖ ≤ 1 := by
    have hsq : ‖uVec m‖ ^ 2 ≤ 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single m]
      · simp only [uVec]
        rw [show (EuclideanSpace.single m
            ((starRingEnd 𝕜) (unitPhase1 (a (φ m).1)))).ofLp m =
            (starRingEnd 𝕜) (unitPhase1 (a (φ m).1)) by simp, RCLike.norm_conj]
        exact pow_le_one₀ (norm_nonneg _) (norm_unitPhase1_le_one _)
      · intro m' _ hm'; simp [uVec, hm']
      · intro h; exact absurd (Finset.mem_univ _) h
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 hsq
  have hv_norm (γ : Γ) : ‖vVec γ‖ ≤ 1 := by
    have hpart := sqrt_sum_norm_partition_le_one u A (fun n ↦ u.coord n (e γ)) (fun i ↦ φ.symm i)
    dsimp only at hpart
    have hsum_eq : ∑ m : Fin M, ‖u.coord (φ m).1 (e γ)‖ ^ 2 =
        ∑ r : Fin M, ‖∑ i ∈ Finset.univ.filter (fun i : A ↦ φ.symm i = r),
          u.coord i.1 (e γ) • u i.1‖ ^ 2 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hfilt : Finset.univ.filter (fun i : A ↦ φ.symm i = r) = {φ r} := by
        ext i; simp [Equiv.symm_apply_eq]
      rw [hfilt, Finset.sum_singleton, norm_smul,
        GeneralSchauderBasis.isNormalized_iff.1 hu (φ r).1, mul_one]
    have hproj_eq : ∑ n ∈ A, u.coord n (e γ) • u n = u.proj A (e γ) :=
      (GeneralSchauderBasis.proj_apply u A (e γ)).symm
    have hproj_le : ‖u.proj A (e γ)‖ ≤ K := by
      calc ‖u.proj A (e γ)‖ ≤ K * ‖e γ‖ := ((u.proj A).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (u.norm_proj_le_nnNormProjBound A) (norm_nonneg _))
        _ = K := by rw [he_norm γ, mul_one]
    have htoLp_le : ‖WithLp.toLp 2 (fun m : Fin M ↦ u.coord (φ m).1 (e γ))‖ ≤ C₂ := by
      rw [PiLp.norm_eq_of_L2, hsum_eq]
      exact hpart.trans (by
        rw [hproj_eq]
        calc 4324 * K * ‖u.proj A (e γ)‖ ≤ 4324 * K * K :=
              mul_le_mul_of_nonneg_left hproj_le (by positivity)
          _ = C₂ := by dsimp only [C₂]; ring)
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hC₂_pos,
      inv_mul_le_iff₀ hC₂_pos, mul_one]
    exact htoLp_le
  have hbilin : ∀ (s : Fin M → 𝕜) (t : Γ → 𝕜), (∀ m, ‖s m‖ ≤ 1) → (∀ γ, ‖t γ‖ ≤ 1) →
      ‖∑ m : Fin M, ∑ γ : Γ, Z m γ * s m * t γ‖ ≤
        60 * (4 * K * ‖x‖ + (2 * (M : ℝ) / (L : ℝ)) * S) := by
    intro s t hs ht
    have h1 : ‖∑ m : Fin M, ∑ γ : Γ, Z m γ * s m * t γ‖ ≤
        ∑ γ : Γ, ‖∑ m : Fin M, (s m * a (φ m).1) * Y m γ‖ := by
      rw [Finset.sum_comm]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ ↦ ?_)
      have hfac : ∑ m : Fin M, Z m γ * s m * t γ =
          (∑ m : Fin M, (s m * a (φ m).1) * Y m γ) * t γ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [Z, Matrix.of_apply]; ring
      rw [hfac, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (ht γ)
    have h2 : ∑ γ : Γ, ‖∑ m : Fin M, (s m * a (φ m).1) * Y m γ‖ ≤
        60 * ‖∑ m : Fin M, (s m * a (φ m).1) • ∑ γ : Γ, Y m γ • e γ‖ := by
      have hEq : ∑ γ : Γ, (∑ m : Fin M, (s m * a (φ m).1) * Y m γ) • e γ =
          ∑ m : Fin M, (s m * a (φ m).1) • ∑ γ : Γ, Y m γ • e γ := by
        simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]; exact Finset.sum_comm
      rw [← hEq]; exact hl1 _
    have hy_sum_le : ‖∑ m : Fin M, (s m * a (φ m).1) • y m‖ ≤ 4 * K * ‖x‖ := by
      have hEq : ∑ m : Fin M, (s m * a (φ m).1) • y m =
          (∑ m : Fin M, (s m * a (φ m).1) • u (φ m).1) -
            P_lt (∑ m : Fin M, (s m * a (φ m).1) • u (φ m).1) := by
        simp only [y, smul_sub, Finset.sum_sub_distrib, map_sum, map_smul]
      rw [hEq]
      refine (hsub_Plt_norm _).trans ?_
      let s' (n : ℕ) : 𝕜 := if hn : n ∈ A then s (φ.symm ⟨n, hn⟩) else 0
      have hs' (n : ℕ) (hn : n ∈ A) : ‖s' n‖ ≤ 1 := by simp [s', hn, hs]
      have hrew : ∑ m : Fin M, (s m * a (φ m).1) • u (φ m).1 =
          ∑ n ∈ A, s' n • u.coord n x • u n := by
        rw [← Finset.sum_coe_sort A (fun n ↦ s' n • u.coord n x • u n), ← Equiv.sum_comp φ]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hcoord_x (φ m).1 (φ m).2, mul_smul]
        simp [s', (φ m).2]
      rw [hrew]
      simpa only [mul_one] using norm_uncond_multiplier_le u A s' zero_le_one hs' x
    have herr_sum : ‖(∑ m : Fin M, (s m * a (φ m).1) • ∑ γ : Γ, Y m γ • e γ) -
        ∑ m : Fin M, (s m * a (φ m).1) • y m‖ ≤ (2 * (M : ℝ) / (L : ℝ)) * S := by
      have hsub : (∑ m : Fin M, (s m * a (φ m).1) • ∑ γ : Γ, Y m γ • e γ) -
          ∑ m : Fin M, (s m * a (φ m).1) • y m =
          ∑ m : Fin M, (s m * a (φ m).1) • ((∑ γ : Γ, Y m γ • e γ) - y m) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ (smul_sub _ _ _).symm
      rw [hsub, hS_eq, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
      rw [norm_smul, norm_mul, norm_sub_rev]
      calc ‖s m‖ * ‖a (φ m).1‖ * ‖y m - ∑ γ : Γ, Y m γ • e γ‖
          ≤ 1 * ‖a (φ m).1‖ * (2 * (M : ℝ) / (L : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hs m) (norm_nonneg _))
              (herr_le m) (norm_nonneg _) (by positivity)
        _ = 2 * (M : ℝ) / (L : ℝ) * ‖a (φ m).1‖ := by ring
    have htri : ‖∑ m : Fin M, (s m * a (φ m).1) • ∑ γ : Γ, Y m γ • e γ‖ ≤
        4 * K * ‖x‖ + (2 * (M : ℝ) / (L : ℝ)) * S := by
      have := norm_sub_norm_le
        (∑ m : Fin M, (s m * a (φ m).1) • ∑ γ : Γ, Y m γ • e γ)
        (∑ m : Fin M, (s m * a (φ m).1) • y m)
      linarith
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left htri (by norm_num))
  have hgroth := Matrix.norm_sum_sum_mul_inner_le_sixteen_mul Z hbilin hu_norm hv_norm
  have hinner_eq : ∑ m : Fin M, ∑ γ : Γ, Z m γ * ⟪uVec m, vVec γ⟫_𝕜 =
      ((C₂ : 𝕜)⁻¹) * ∑ m : Fin M,
        (‖a (φ m).1‖ : 𝕜) * ∑ γ : Γ, Y m γ * u.coord (φ m).1 (e γ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hip : ⟪uVec m, vVec γ⟫_𝕜 =
        ((C₂ : 𝕜)⁻¹) * unitPhase1 (a (φ m).1) * u.coord (φ m).1 (e γ) := by
      dsimp only [uVec, vVec]
      rw [inner_smul_right, EuclideanSpace.inner_single_left, starRingEnd_self_apply]
      change ((C₂ : 𝕜)⁻¹) * (unitPhase1 (a (φ m).1) * u.coord (φ m).1 (e γ)) = _
      ring
    rw [hip]; dsimp only [Z, Matrix.of_apply]
    have hup := unitPhase1_mul_eq_norm (a (φ m).1)
    calc a (φ m).1 * Y m γ * (((C₂ : 𝕜)⁻¹) * unitPhase1 (a (φ m).1) * u.coord (φ m).1 (e γ))
        = ((C₂ : 𝕜)⁻¹) * ((unitPhase1 (a (φ m).1) * a (φ m).1) *
            (Y m γ * u.coord (φ m).1 (e γ))) := by ring
      _ = ((C₂ : 𝕜)⁻¹) * ((‖a (φ m).1‖ : 𝕜) * (Y m γ * u.coord (φ m).1 (e γ))) := by rw [hup]
  have hlhs_ge : (4 * C₂)⁻¹ * S ≤ ‖∑ m : Fin M, ∑ γ : Γ, Z m γ * ⟪uVec m, vVec γ⟫_𝕜‖ := by
    rw [hinner_eq, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hC₂_pos]
    have hsum_re : (1 / 4 : ℝ) * S ≤
        RCLike.re (∑ m : Fin M, (‖a (φ m).1‖ : 𝕜) * ∑ γ : Γ, Y m γ * u.coord (φ m).1 (e γ)) := by
      rw [map_sum, hS_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [RCLike.re_ofReal_mul]
      calc (1 / 4 : ℝ) * ‖a (φ m).1‖ = ‖a (φ m).1‖ * (1 / 4 : ℝ) := mul_comm _ _
        _ ≤ ‖a (φ m).1‖ * RCLike.re (∑ γ : Γ, Y m γ * u.coord (φ m).1 (e γ)) :=
            mul_le_mul_of_nonneg_left (hre_approx m) (norm_nonneg _)
    have hsum_norm : (1 / 4 : ℝ) * S ≤
        ‖∑ m : Fin M, (‖a (φ m).1‖ : 𝕜) * ∑ γ : Γ, Y m γ * u.coord (φ m).1 (e γ)‖ :=
      hsum_re.trans ((le_abs_self _).trans (RCLike.abs_re_le_norm _))
    calc (4 * C₂)⁻¹ * S = C₂⁻¹ * ((1 / 4 : ℝ) * S) := by ring
      _ ≤ C₂⁻¹ * ‖∑ m : Fin M, (‖a (φ m).1‖ : 𝕜) * ∑ γ : Γ, Y m γ * u.coord (φ m).1 (e γ)‖ :=
          mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.2 hC₂_pos.le)
  have hcomb : S ≤ 15360 * C₂ * K * ‖x‖ + (7680 * C₂ * (M : ℝ) / (L : ℝ)) * S := by
    have h1 := hlhs_ge.trans hgroth
    have h2 : S ≤ 4 * C₂ * (16 * (60 * (4 * K * ‖x‖ + (2 * (M : ℝ) / (L : ℝ)) * S))) := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * C₂ by positivity)
      rwa [← mul_assoc, mul_inv_cancel₀ (by positivity : (4 * C₂) ≠ 0), one_mul] at this
    calc S ≤ 4 * C₂ * (16 * (60 * (4 * K * ‖x‖ + (2 * (M : ℝ) / (L : ℝ)) * S))) := h2
      _ = 15360 * C₂ * K * ‖x‖ + (7680 * C₂ * (M : ℝ) / (L : ℝ)) * S := by ring
  have hcoef_le : 7680 * C₂ * (M : ℝ) / (L : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hLpos]; linarith
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hS_le : S ≤ 30720 * C₂ * K * ‖x‖ := by
    have hhalf : (7680 * C₂ * (M : ℝ) / (L : ℝ)) * S ≤ (1 / 2 : ℝ) * S :=
      mul_le_mul_of_nonneg_right hcoef_le hS_nn
    linarith
  exact hS_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

private lemma sum_dyadic_min_sq_le {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (N : ℕ) :
    ∑ r ∈ Finset.range N, (2 : ℝ) ^ r * (min B (R / (2 : ℝ) ^ r)) ^ 2 ≤ 4 * B * R := by
  by_cases hB0 : B = 0
  · subst hB0
    have h0 : ∀ r ∈ Finset.range N, (2 : ℝ) ^ r * (min 0 (R / (2 : ℝ) ^ r)) ^ 2 = 0 := by
      intro r _; rw [min_eq_left (div_nonneg hR (by positivity))]; simp
    rw [Finset.sum_eq_zero h0]; simp
  by_cases hR0 : R = 0
  · subst hR0
    have h0 : ∀ r ∈ Finset.range N, (2 : ℝ) ^ r * (min B (0 / (2 : ℝ) ^ r)) ^ 2 = 0 := by
      intro r _; rw [zero_div, min_eq_right hB]; simp
    rw [Finset.sum_eq_zero h0]; simp
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
  have hgeom_inv (a k : ℕ) :
      ∑ r ∈ Finset.Ico a (a + k), ((1 / 2 : ℝ) ^ r) ≤ 2 * (1 / 2 : ℝ) ^ a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, Finset.sum_Ico_succ_top (by omega)]
      have hstep : ∑ r ∈ Finset.Ico a (a + k), ((1 / 2 : ℝ) ^ r) + (1 / 2 : ℝ) ^ (a + k) =
          (1 / 2 : ℝ) ^ a * (2 - (1 / 2 : ℝ) ^ k) := by
        clear ih
        induction k with
        | zero => simp; ring
        | succ m ihm =>
          rw [Nat.add_succ, Finset.sum_Ico_succ_top (by omega), ihm]
          rw [pow_add, pow_succ]; ring
      rw [hstep]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
      have ha : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ a := by positivity
      nlinarith
  by_cases hRB : R < B
  · calc ∑ r ∈ Finset.range N, (2 : ℝ) ^ r * (min B (R / (2 : ℝ) ^ r)) ^ 2
        ≤ ∑ r ∈ Finset.range N, (2 : ℝ) ^ r * (R / (2 : ℝ) ^ r) ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_min hB (div_nonneg hR (by positivity))) (min_le_right _ _) 2)
            (by positivity)
      _ = R ^ 2 * ∑ r ∈ Finset.Ico 0 (0 + N), ((1 / 2 : ℝ) ^ r) := by
          rw [zero_add, Nat.Ico_zero_eq_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          have h2 : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
          rw [div_pow, one_div, inv_pow]; field_simp [h2.ne']
      _ ≤ R ^ 2 * (2 * (1 / 2 : ℝ) ^ 0) :=
          mul_le_mul_of_nonneg_left (hgeom_inv 0 N) (sq_nonneg R)
      _ = 2 * R ^ 2 := by ring
      _ ≤ 4 * B * R := by nlinarith
  have hBR : B ≤ R := not_lt.1 hRB
  set q : ℕ := Nat.floor (R / B)
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 fun h0 ↦ by
    have h1 : (1 : ℝ) ≤ R / B := (one_le_div hBpos).2 hBR
    have h2 : 1 ≤ q := Nat.le_floor (by simpa using h1)
    omega
  set r₀ : ℕ := Nat.log 2 q
  have hr0_le : (2 : ℝ) ^ r₀ ≤ R / B := by
    have h1 : 2 ^ r₀ ≤ q := Nat.pow_log_le_self 2 (by omega)
    exact (by exact_mod_cast h1 : (2 : ℝ) ^ r₀ ≤ (q : ℝ)).trans
      (Nat.floor_le (div_nonneg hR hB))
  have hr0_gt : R / B < (2 : ℝ) ^ (r₀ + 1) := by
    have h1 : q < 2 ^ (r₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have h2 : R / B < (q : ℝ) + 1 := Nat.lt_floor_add_one (R / B)
    have h3 : (q : ℝ) + 1 ≤ (2 : ℝ) ^ (r₀ + 1) := by exact_mod_cast h1
    linarith
  let f (r : ℕ) : ℝ := (2 : ℝ) ^ r * (min B (R / (2 : ℝ) ^ r)) ^ 2
  have hf_nn (r : ℕ) : 0 ≤ f r := by positivity
  have hsplit : ∑ r ∈ Finset.range N, f r ≤
      ∑ r ∈ Finset.range (r₀ + 1), f r + ∑ r ∈ Finset.Ico (r₀ + 1) (r₀ + 1 + N), f r := by
    have hsub : Finset.range N ⊆ Finset.range (r₀ + 1) ∪ Finset.Ico (r₀ + 1) (r₀ + 1 + N) := by
      intro r hr; rw [Finset.mem_range] at hr
      rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hunion : ∑ r ∈ Finset.range (r₀ + 1) ∪ Finset.Ico (r₀ + 1) (r₀ + 1 + N), f r ≤
        ∑ r ∈ Finset.range (r₀ + 1), f r + ∑ r ∈ Finset.Ico (r₀ + 1) (r₀ + 1 + N), f r := by
      have h := Finset.sum_union_inter (s₁ := Finset.range (r₀ + 1))
        (s₂ := Finset.Ico (r₀ + 1) (r₀ + 1 + N)) (f := f)
      have hnn : 0 ≤ ∑ r ∈ Finset.range (r₀ + 1) ∩ Finset.Ico (r₀ + 1) (r₀ + 1 + N), f r :=
        Finset.sum_nonneg fun r _ ↦ hf_nn r
      linarith
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ hf_nn r).trans hunion
  have hleft : ∑ r ∈ Finset.range (r₀ + 1), f r ≤ 2 * B * R := by
    have hgeom2 : ∀ k : ℕ, ∑ r ∈ Finset.range k, (2 : ℝ) ^ r = (2 : ℝ) ^ k - 1 := by
      intro k; induction k with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, ihm, pow_succ]; ring
    calc ∑ r ∈ Finset.range (r₀ + 1), f r
        ≤ ∑ r ∈ Finset.range (r₀ + 1), (2 : ℝ) ^ r * B ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_min hB (div_nonneg hR (by positivity))) (min_le_left _ _) 2)
            (by positivity)
      _ = ((2 : ℝ) ^ (r₀ + 1) - 1) * B ^ 2 := by rw [← Finset.sum_mul, hgeom2]
      _ ≤ 2 * (2 : ℝ) ^ r₀ * B ^ 2 := by rw [pow_succ]; nlinarith [sq_nonneg B]
      _ ≤ 2 * (R / B) * B ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hr0_le (by norm_num)) (sq_nonneg B)
      _ = 2 * B * R := by field_simp [hBpos.ne']
  have hright : ∑ r ∈ Finset.Ico (r₀ + 1) (r₀ + 1 + N), f r ≤ 2 * B * R := by
    calc ∑ r ∈ Finset.Ico (r₀ + 1) (r₀ + 1 + N), f r
        ≤ ∑ r ∈ Finset.Ico (r₀ + 1) (r₀ + 1 + N), (2 : ℝ) ^ r * (R / (2 : ℝ) ^ r) ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_min hB (div_nonneg hR (by positivity))) (min_le_right _ _) 2)
            (by positivity)
      _ = R ^ 2 * ∑ r ∈ Finset.Ico (r₀ + 1) (r₀ + 1 + N), ((1 / 2 : ℝ) ^ r) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          have h2 : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
          rw [div_pow, one_div, inv_pow]; field_simp [h2.ne']
      _ ≤ R ^ 2 * (2 * (1 / 2 : ℝ) ^ (r₀ + 1)) :=
          mul_le_mul_of_nonneg_left (hgeom_inv (r₀ + 1) N) (sq_nonneg R)
      _ = 2 * R ^ 2 / (2 : ℝ) ^ (r₀ + 1) := by rw [one_div, inv_pow]; ring
      _ ≤ 2 * R ^ 2 / (R / B) :=
          div_le_div_of_nonneg_left (by positivity) (div_pos hRpos hBpos) hr0_gt.le
      _ = 2 * B * R := by field_simp [hBpos.ne', hRpos.ne']
  linarith

/-- **Weak `ℓ¹` (`W-ℓ₁`)**: for every normalized unconditional basis `u` of `TsirelsonSpace 𝕜`,
there exists `C_wl1 > 0` such that whenever `0 ≤ B` and `∀ n ∈ A, ‖a n‖ ≤ B`,
`∑ n ∈ A, ‖a n‖ ^ 2 ≤ C_wl1 * B * ‖∑ n ∈ A, a n • u n‖`. -/
theorem sum_norm_sq_le_max_mul_norm
    (u : UnconditionalSchauderBasis ℕ 𝕜 (TsirelsonSpace 𝕜)) (hu : u.IsNormalized) :
    ∃ C_wl1 > 0, ∀ (A : Finset ℕ) (a : ℕ → 𝕜) {B : ℝ}, 0 ≤ B →
      (∀ n ∈ A, ‖a n‖ ≤ B) →
        ∑ n ∈ A, ‖a n‖ ^ 2 ≤ C_wl1 * B * ‖∑ n ∈ A, a n • u n‖ := by
  classical
  obtain ⟨C_tail, hCtail_pos, htail⟩ := sum_norm_le_of_tail_medianIdx1 u hu
  set K : ℝ := (u.nnNormProjBound : ℝ)
  have hK1 : 1 ≤ K := one_le_nnnormProjBound_one u
  set D : ℕ := countFactor1 u
  have hD1 : 1 ≤ D := one_le_countFactor1 u
  let C_wl1 : ℝ := 2 * (D : ℝ) * K + 8 * (D : ℝ) * C_tail * K
  refine ⟨C_wl1, by positivity, fun A a {B} hB haB ↦ ?_⟩
  set x : TsirelsonSpace 𝕜 := ∑ n ∈ A, a n • u n
  set k : ℕ := A.card
  let e₀ : Fin k ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let p : Equiv.Perm (Fin k) := Tuple.sort (fun i : Fin k ↦ OrderDual.toDual ‖a (e₀ i).1‖)
  let σ : Fin k ≃ A := p.trans e₀
  have hσ_anti : ∀ {i j : Fin k}, i ≤ j → ‖a (σ j).1‖ ≤ ‖a (σ i).1‖ := fun {i j} hij ↦
    Tuple.monotone_sort (fun r : Fin k ↦ OrderDual.toDual ‖a (e₀ r).1‖) hij
  have hsum_eq : ∑ n ∈ A, ‖a n‖ ^ 2 = ∑ i : Fin k, ‖a (σ i).1‖ ^ 2 := by
    rw [← Finset.sum_coe_sort A (fun n ↦ ‖a n‖ ^ 2), ← Equiv.sum_comp σ]
  rw [hsum_eq]
  have hcoord_le (n : ℕ) (hn : n ∈ A) : ‖a n‖ ≤ K * ‖x‖ := by
    have hEq : u.coord n x = a n := by
      simp only [x, map_sum, map_smul, smul_eq_mul]
      rw [Finset.sum_eq_single n]
      · simp [u.ortho n n]
      · intro m _ hmn; simp [u.ortho n m, Ne.symm hmn]
      · intro h; exact absurd hn h
    rw [← hEq]
    exact ((u.coord n).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (norm_coord_le_one u hu n) (norm_nonneg _))
  -- Split `Fin k` into `I_init = {i | i.1 < 2 * D}` and dyadic blocks `I_r`.
  let I_init : Finset (Fin k) := Finset.univ.filter fun i : Fin k ↦ i.1 < 2 * D
  let I_blk (r : ℕ) : Finset (Fin k) :=
    Finset.univ.filter fun i : Fin k ↦ 2 * D * 2 ^ r ≤ i.1 ∧ i.1 < 2 * D * 2 ^ (r + 1)
  have hcover : (Finset.univ : Finset (Fin k)) ⊆
      I_init ∪ (Finset.range (k + 1)).biUnion I_blk := by
    intro i _
    rw [Finset.mem_union]
    by_cases hi : i.1 < 2 * D
    · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
    · right; rw [Finset.mem_biUnion]
      have hge : 1 ≤ i.1 / (2 * D) := Nat.div_pos (not_lt.1 hi) (by omega)
      set r : ℕ := Nat.log 2 (i.1 / (2 * D))
      have hr_lt : r < k + 1 := by
        have h1 : 2 ^ r ≤ i.1 / (2 * D) := Nat.pow_log_le_self 2 (by omega)
        have h2 : r < 2 ^ r := Nat.lt_two_pow_self
        have h3 : i.1 / (2 * D) ≤ i.1 := Nat.div_le_self _ _
        omega
      refine ⟨r, Finset.mem_range.2 hr_lt, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · have h1 : 2 ^ r ≤ i.1 / (2 * D) := Nat.pow_log_le_self 2 (by omega)
        calc 2 * D * 2 ^ r ≤ 2 * D * (i.1 / (2 * D)) := Nat.mul_le_mul_left _ h1
          _ ≤ i.1 := Nat.mul_div_le i.1 (2 * D)
      · have h1 : i.1 / (2 * D) < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
        have h2 : i.1 < 2 * D * (i.1 / (2 * D) + 1) := by
          have := Nat.lt_mul_div_succ i.1 (by omega : 0 < 2 * D)
          linarith
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left _ h1)
  have hinit_le : ∑ i ∈ I_init, ‖a (σ i).1‖ ^ 2 ≤ 2 * (D : ℝ) * K * B * ‖x‖ := by
    have hcard_init : I_init.card ≤ 2 * D := by
      have hle : I_init.card ≤ (Finset.range (2 * D)).card :=
        Finset.card_le_card_of_injOn Fin.val
          (fun i hi ↦ Finset.mem_range.2 (Finset.mem_filter.1 hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
      simpa using hle
    calc ∑ i ∈ I_init, ‖a (σ i).1‖ ^ 2
        ≤ ∑ _i ∈ I_init, B * (K * ‖x‖) := Finset.sum_le_sum fun i _ ↦ by
          rw [sq]
          exact mul_le_mul (haB (σ i).1 (σ i).2) (hcoord_le (σ i).1 (σ i).2)
            (norm_nonneg _) hB
      _ = (I_init.card : ℝ) * (B * (K * ‖x‖)) := by simp
      _ ≤ (2 * (D : ℝ)) * (B * (K * ‖x‖)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_init) (by positivity)
      _ = 2 * (D : ℝ) * K * B * ‖x‖ := by ring
  set R : ℝ := C_tail * K * ‖x‖
  have hblk_le (r : ℕ) :
      ∑ i ∈ I_blk r, ‖a (σ i).1‖ ^ 2 ≤
        2 * (D : ℝ) * ((2 : ℝ) ^ r * (min B (R / (2 : ℝ) ^ r)) ^ 2) := by
    by_cases hemp : I_blk r = ∅
    · rw [hemp, Finset.sum_empty]; positivity
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.2 hemp
    have hi₀_ge : 2 * D * 2 ^ r ≤ i₀.1 := (Finset.mem_filter.1 hi₀).2.1
    have h2D_lt_k : 2 * D * 2 ^ r < k := lt_of_le_of_lt hi₀_ge i₀.2
    -- Prefix `T_r = {j | j.1 < 2 * D * 2 ^ r}` has cardinality `2 * D * 2 ^ r`.
    let T_r : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ j.1 < 2 * D * 2 ^ r
    have hTr_card : T_r.card = 2 * D * 2 ^ r := by
      have hbij : T_r.card = (Finset.range (2 * D * 2 ^ r)).card :=
        Finset.card_bij (fun j _ ↦ j.1)
          (fun j hj ↦ Finset.mem_range.2 (Finset.mem_filter.1 hj).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, lt_trans (Finset.mem_range.1 hm) h2D_lt_k⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hm⟩, rfl⟩)
      simpa using hbij
    let T_lo : Finset (Fin k) := T_r.filter fun j ↦ medianIdx1 u (σ j).1 < 2 ^ r
    let T_hi : Finset (Fin k) := T_r.filter fun j ↦ 2 ^ r ≤ medianIdx1 u (σ j).1
    have hTlo_card : T_lo.card ≤ D * 2 ^ r := by
      let S_lo : Finset ℕ := T_lo.image fun j ↦ (σ j).1
      have hcard_eq : S_lo.card = T_lo.card := Finset.card_image_of_injective T_lo
        (fun a b h ↦ σ.injective (Subtype.ext h))
      rw [← hcard_eq]
      have h1 := card_medianIdx1_le u (2 ^ r - 1) S_lo fun n hn ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hn
        have hlt := (Finset.mem_filter.1 hj).2
        have h2pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
        omega
      have h2pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      rwa [Nat.sub_add_cancel h2pos] at h1
    have hThi_card : 2 ^ r ≤ T_hi.card := by
      have hsum : T_lo.card + T_hi.card = T_r.card := by
        have hdisj : Disjoint T_lo T_hi := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ by omega
        have hunion : T_lo ∪ T_hi = T_r := by
          ext j; simp only [Finset.mem_union, T_lo, T_hi, Finset.mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases hm : medianIdx1 u (σ j).1 < 2 ^ r
            · exact Or.inl ⟨h, hm⟩
            · exact Or.inr ⟨h, not_lt.1 hm⟩
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have h2D : 2 * D * 2 ^ r = D * 2 ^ r + D * 2 ^ r := by ring
      have h1 : D * 2 ^ r ≤ T_hi.card := by omega
      exact (Nat.le_mul_of_pos_left (2 ^ r) hD1).trans h1
    obtain ⟨E_r, hEr_sub, hEr_card⟩ := Finset.exists_subset_card_eq hThi_card
    let A_r : Finset ℕ := E_r.image fun j ↦ (σ j).1
    have hAr_card : A_r.card = 2 ^ r := by
      rw [Finset.card_image_of_injective _ (fun a b h ↦ σ.injective (Subtype.ext h)), hEr_card]
    have hAr_sub : A_r ⊆ A := fun n hn ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hn; exact (σ j).2
    have hAr_med : ∀ n ∈ A_r, 2 ^ r ≤ medianIdx1 u n := fun n hn ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hn
      exact (Finset.mem_filter.1 (hEr_sub hj)).2
    have htail_r : ∑ n ∈ A_r, ‖a n‖ ≤ R := by
      have h1 := htail (Nat.one_le_pow r 2 (by norm_num)) A_r hAr_card.le hAr_med a
      have hproj : ∑ n ∈ A_r, a n • u n = u.proj A_r x := by
        simp only [GeneralSchauderBasis.proj_apply]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hEq : u.coord n x = a n := by
          simp only [x, map_sum, map_smul, smul_eq_mul]
          rw [Finset.sum_eq_single n]
          · simp [u.ortho n n]
          · intro m _ hmn; simp [u.ortho n m, Ne.symm hmn]
          · intro h; exact absurd (hAr_sub hn) h
        rw [hEq]
      rw [hproj] at h1
      calc ∑ n ∈ A_r, ‖a n‖ ≤ C_tail * ‖u.proj A_r x‖ := h1
        _ ≤ C_tail * (K * ‖x‖) := mul_le_mul_of_nonneg_left
            (((u.proj A_r).le_opNorm x).trans
              (mul_le_mul_of_nonneg_right (u.norm_proj_le_nnNormProjBound A_r) (norm_nonneg _)))
            hCtail_pos.le
        _ = R := by dsimp only [R]; ring
    have hi_le (i : Fin k) (hi : i ∈ I_blk r) : ‖a (σ i).1‖ ≤ min B (R / (2 : ℝ) ^ r) := by
      refine le_min (haB (σ i).1 (σ i).2) ?_
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)]
      have hle_sum : (2 : ℝ) ^ r * ‖a (σ i).1‖ ≤ ∑ n ∈ A_r, ‖a n‖ := by
        calc (2 : ℝ) ^ r * ‖a (σ i).1‖
            = ∑ _j ∈ E_r, ‖a (σ i).1‖ := by simp [hEr_card]
          _ ≤ ∑ j ∈ E_r, ‖a (σ j).1‖ := Finset.sum_le_sum fun j hj ↦ by
              have hj_lt : j.1 < 2 * D * 2 ^ r :=
                (Finset.mem_filter.1 (Finset.mem_filter.1 (hEr_sub hj)).1).2
              have hi_ge : 2 * D * 2 ^ r ≤ i.1 := (Finset.mem_filter.1 hi).2.1
              exact hσ_anti (show j ≤ i from Nat.le_of_lt (lt_of_lt_of_le hj_lt hi_ge))
          _ = ∑ n ∈ A_r, ‖a n‖ := by
              dsimp only [A_r]
              exact (Finset.sum_image (f := fun n ↦ ‖a n‖)
                (fun a b _ _ h ↦ σ.injective (Subtype.ext h))).symm
      rw [mul_comm]
      exact hle_sum.trans htail_r
    have hcard_blk : (I_blk r).card ≤ 2 * D * 2 ^ r := by
      have hle : (I_blk r).card ≤ (Finset.Ico (2 * D * 2 ^ r) (2 * D * 2 ^ (r + 1))).card :=
        Finset.card_le_card_of_injOn Fin.val
          (fun i hi ↦ Finset.mem_Ico.2 (Finset.mem_filter.1 hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
      rw [Nat.card_Ico, pow_succ] at hle
      have hsub : 2 * D * (2 ^ r * 2) - 2 * D * 2 ^ r = 2 * D * 2 ^ r := by
        rw [show 2 * D * (2 ^ r * 2) = 2 * D * 2 ^ r + 2 * D * 2 ^ r by ring]; omega
      omega
    calc ∑ i ∈ I_blk r, ‖a (σ i).1‖ ^ 2
        ≤ ∑ _i ∈ I_blk r, (min B (R / (2 : ℝ) ^ r)) ^ 2 :=
          Finset.sum_le_sum fun i hi ↦ pow_le_pow_left₀ (norm_nonneg _) (hi_le i hi) 2
      _ = ((I_blk r).card : ℝ) * (min B (R / (2 : ℝ) ^ r)) ^ 2 := by simp
      _ ≤ (2 * (D : ℝ) * (2 : ℝ) ^ r) * (min B (R / (2 : ℝ) ^ r)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_blk) (sq_nonneg _)
      _ = 2 * (D : ℝ) * ((2 : ℝ) ^ r * (min B (R / (2 : ℝ) ^ r)) ^ 2) := by ring
  have hdisj_blk : Set.PairwiseDisjoint (↑(Finset.range (k + 1))) I_blk := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.2 fun i h1 h2 ↦ ?_
    have ⟨h1l, h1u⟩ := (Finset.mem_filter.1 h1).2
    have ⟨h2l, h2u⟩ := (Finset.mem_filter.1 h2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (r₁ + 1) ≤ 2 ^ r₂ := Nat.pow_le_pow_right (by norm_num) hlt
      have hmul : 2 * D * 2 ^ (r₁ + 1) ≤ 2 * D * 2 ^ r₂ := Nat.mul_le_mul_left _ hpow
      omega
    · have hpow : 2 ^ (r₂ + 1) ≤ 2 ^ r₁ := Nat.pow_le_pow_right (by norm_num) hgt
      have hmul : 2 * D * 2 ^ (r₂ + 1) ≤ 2 * D * 2 ^ r₁ := Nat.mul_le_mul_left _ hpow
      omega
  have hunion_le : ∑ i ∈ I_init ∪ (Finset.range (k + 1)).biUnion I_blk, ‖a (σ i).1‖ ^ 2 ≤
      ∑ i ∈ I_init, ‖a (σ i).1‖ ^ 2 +
        ∑ i ∈ (Finset.range (k + 1)).biUnion I_blk, ‖a (σ i).1‖ ^ 2 := by
    have h := Finset.sum_union_inter (s₁ := I_init)
      (s₂ := (Finset.range (k + 1)).biUnion I_blk) (f := fun i ↦ ‖a (σ i).1‖ ^ 2)
    have hnn : 0 ≤ ∑ i ∈ I_init ∩ (Finset.range (k + 1)).biUnion I_blk, ‖a (σ i).1‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  calc ∑ i : Fin k, ‖a (σ i).1‖ ^ 2
      ≤ ∑ i ∈ I_init ∪ (Finset.range (k + 1)).biUnion I_blk, ‖a (σ i).1‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ sq_nonneg _
    _ ≤ ∑ i ∈ I_init, ‖a (σ i).1‖ ^ 2 +
          ∑ i ∈ (Finset.range (k + 1)).biUnion I_blk, ‖a (σ i).1‖ ^ 2 := hunion_le
    _ = ∑ i ∈ I_init, ‖a (σ i).1‖ ^ 2 +
          ∑ r ∈ Finset.range (k + 1), ∑ i ∈ I_blk r, ‖a (σ i).1‖ ^ 2 := by
        rw [Finset.sum_biUnion hdisj_blk]
    _ ≤ 2 * (D : ℝ) * K * B * ‖x‖ +
          ∑ r ∈ Finset.range (k + 1),
            2 * (D : ℝ) * ((2 : ℝ) ^ r * (min B (R / (2 : ℝ) ^ r)) ^ 2) :=
        add_le_add hinit_le (Finset.sum_le_sum fun r _ ↦ hblk_le r)
    _ = 2 * (D : ℝ) * K * B * ‖x‖ +
          2 * (D : ℝ) * ∑ r ∈ Finset.range (k + 1),
            (2 : ℝ) ^ r * (min B (R / (2 : ℝ) ^ r)) ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ 2 * (D : ℝ) * K * B * ‖x‖ + 2 * (D : ℝ) * (4 * B * R) :=
        add_le_add_right (mul_le_mul_of_nonneg_left
          (sum_dyadic_min_sq_le hB (by positivity) (k + 1)) (by positivity)) _
    _ = C_wl1 * B * ‖x‖ := by dsimp only [C_wl1, R]; ring

end OneOrdering

end PaperLib.TsirelsonOne
