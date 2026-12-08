module

public import PaperLib.Probability.Concentration.KmtBoundedTree

/-!
# Stage 1 Bounded Tree Coupling: Prefix Deviations and Path Block Potential

This module develops the deterministic path-level inequalities and block-partition potential used
to analyze the even-odd tree coupling from `KmtBoundedTree.lean`:

* `prefixSum` and `bridgePrefixDev`: centered bridge prefix deviation
  `∑_{i < r} x_i - (r/n) ∑ x_i - ∑_{i < r} z_i`, with root recombination
  (`abs_prefixSum_sub_addRootVec_le`) and one-step recursion bounds at odd (`2k + 1`) and even
  (`2k`) tree nodes (`bridgePrefixDev_odd_le`, `bridgePrefixDev_even_le_left`,
  `bridgePrefixDev_even_le_right`).
* `treeBlocks` and `treeQuadPot`: the `O(log n)` disjoint-block partition of `[0, n)` along the
  root-to-leaf path for a prefix `r`, its structural invariants (`treeBlocks_valid`), one-step
  even/odd decompositions (`treeQuadPot_even_le_eq`, `treeQuadPot_even_gt_eq`,
  `treeQuadPot_odd_ge`), and the non-compounding quadratic potential bound
  `treeQuadPot_le_parseval` via `geom_parseval_sq_sum_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-! ### Section 1: Prefix Deviations and One-Step Tree Inequalities -/

section PrefixDev

/-- Prefix sum of the first `r` coordinates of `x : Fin n → ℝ`. -/
def prefixSum (n r : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n with i.1 < r, x i

lemma prefixSum_def (n r : ℕ) (x : Fin n → ℝ) :
    prefixSum n r x = ∑ i : Fin n with i.1 < r, x i := rfl

lemma prefixSum_zero (n : ℕ) (x : Fin n → ℝ) : prefixSum n 0 x = 0 := by
  simp [prefixSum_def]

lemma prefixSum_ge {n r : ℕ} (hr : n ≤ r) (x : Fin n → ℝ) :
    prefixSum n r x = ∑ i : Fin n, x i := by
  rw [prefixSum_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp [lt_of_lt_of_le i.isLt hr]

lemma measurable_prefixSum (n r : ℕ) : Measurable (prefixSum n r) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i

/-- Bridge prefix deviation of `z` from the centered partial sum of `x` at prefix `r`. -/
noncomputable def bridgePrefixDev (n r : ℕ) (x z : Fin n → ℝ) : ℝ :=
  prefixSum n r x - ((r : ℝ) / (n : ℝ)) * (∑ i : Fin n, x i) - prefixSum n r z

lemma bridgePrefixDev_def (n r : ℕ) (x z : Fin n → ℝ) :
    bridgePrefixDev n r x z =
      prefixSum n r x - ((r : ℝ) / (n : ℝ)) * (∑ i : Fin n, x i) - prefixSum n r z := rfl

lemma measurable_bridgePrefixDev_snd (n r : ℕ) (x : Fin n → ℝ) :
    Measurable (fun z : Fin n → ℝ ↦ bridgePrefixDev n r x z) :=
  measurable_const.sub (measurable_prefixSum n r)

lemma bridgePrefixDev_zero_left {n r : ℕ} (hn : n ≤ 1) (hr : r ≤ n) (x : Fin n → ℝ) :
    bridgePrefixDev n r x (fun _ ↦ 0) = 0 := by
  interval_cases n
  · have hr0 : r = 0 := by omega
    subst hr0
    simp [bridgePrefixDev_def, prefixSum_def]
  · interval_cases r
    · simp [bridgePrefixDev_def, prefixSum_def]
    · simp [bridgePrefixDev_def, prefixSum_ge (le_refl 1)]

lemma bridgePrefixDev_full {n : ℕ} (hn : 1 ≤ n) (x z : Fin n → ℝ)
    (hz : ∑ i : Fin n, z i = 0) :
    bridgePrefixDev n n x z = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [bridgePrefixDev_def, prefixSum_ge (le_refl n), prefixSum_ge (le_refl n), hz,
    div_self hn_ne, one_mul, sub_self, sub_zero]

private lemma card_fin_lt {n r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < r).card = r := by
  have hbij : (Finset.univ.filter fun i : Fin n ↦ i.1 < r).card = (Finset.range r).card := by
    refine Finset.card_bij (fun i _ ↦ i.1) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_range.mpr hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro j hj
      have hlt : j < r := Finset.mem_range.mp hj
      exact ⟨⟨j, by omega⟩, by simp [hlt], rfl⟩
  simpa using hbij

/-- Root recombination identity: for a zero-sum bridge `z`, prefix deviation of `addRootVec n`
splits into `bridgePrefixDev` plus `(r / n)` times the root sum deviation. -/
lemma abs_prefixSum_sub_addRootVec_le {n r : ℕ} (hn : 1 ≤ n) (hr : r ≤ n)
    (x z : Fin n → ℝ) (w₀ : ℝ) :
    |prefixSum n r x - prefixSum n r (addRootVec n (z, w₀))| ≤
      |bridgePrefixDev n r x z| + |(∑ i : Fin n, x i) - w₀| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpw : prefixSum n r (addRootVec n (z, w₀)) =
      prefixSum n r z + ((r : ℝ) / (n : ℝ)) * w₀ := by
    rw [prefixSum_def, prefixSum_def]
    simp_rw [addRootVec_apply, Finset.sum_add_distrib, Finset.sum_const, card_fin_lt hr,
      nsmul_eq_mul]
    ring
  have hsplit : prefixSum n r x - prefixSum n r (addRootVec n (z, w₀)) =
      bridgePrefixDev n r x z + ((r : ℝ) / (n : ℝ)) * ((∑ i : Fin n, x i) - w₀) := by
    rw [hpw, bridgePrefixDev_def]; ring
  have hcoeff_nonneg : 0 ≤ (r : ℝ) / (n : ℝ) := by positivity
  have hcoeff_le : (r : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]; exact_mod_cast hr
  rw [hsplit]
  calc |bridgePrefixDev n r x z + ((r : ℝ) / (n : ℝ)) * ((∑ i, x i) - w₀)|
      ≤ |bridgePrefixDev n r x z| + |((r : ℝ) / (n : ℝ)) * ((∑ i, x i) - w₀)| :=
        abs_add_le _ _
    _ = |bridgePrefixDev n r x z| + ((r : ℝ) / (n : ℝ)) * |(∑ i, x i) - w₀| := by
        rw [abs_mul, abs_of_nonneg hcoeff_nonneg]
    _ ≤ |bridgePrefixDev n r x z| + 1 * |(∑ i, x i) - w₀| := by
        gcongr
    _ = |bridgePrefixDev n r x z| + |(∑ i, x i) - w₀| := by ring

private lemma prefixSum_initVec {k r : ℕ} (hr : r ≤ 2 * k) (x : Fin (2 * k + 1) → ℝ) :
    prefixSum (2 * k + 1) r x = prefixSum (2 * k) r (initVec k x) := by
  rw [prefixSum_def, prefixSum_def]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.1, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.1, by omega⟩, by simp [hj], Fin.ext rfl⟩
  · intro i _; rfl

private lemma sum_odd_eq_init_add_last (k : ℕ) (x : Fin (2 * k + 1) → ℝ) :
    ∑ i : Fin (2 * k + 1), x i = (∑ i : Fin (2 * k), initVec k x i) + x (Fin.last (2 * k)) := by
  rw [Fin.sum_univ_castSucc]
  rfl

/-- Odd-node prefix deviation bound for `combineOdd k (zI, ζ)` when `r ≤ 2 * k`. -/
lemma bridgePrefixDev_odd_le {k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ 2 * k)
    (x : Fin (2 * k + 1) → ℝ) (zI : Fin (2 * k) → ℝ) (ζ : ℝ) :
    |bridgePrefixDev (2 * k + 1) r x (combineOdd k (zI, ζ))| ≤
      |bridgePrefixDev (2 * k) r (initVec k x) zI| + |ζ| +
        |∑ i : Fin (2 * k), initVec k x i| / (2 * k + 1 : ℝ) + |x (Fin.last (2 * k))| := by
  have h2k_pos : (0 : ℝ) < (2 * k : ℝ) := by positivity
  have h2k1_pos : (0 : ℝ) < (2 * k + 1 : ℝ) := by positivity
  have hp_z : prefixSum (2 * k + 1) r (combineOdd k (zI, ζ)) =
      prefixSum (2 * k) r zI + ((r : ℝ) / (2 * k : ℝ)) * ζ := by
    rw [prefixSum_initVec hr, prefixSum_def, prefixSum_def]
    have hpt (i : Fin (2 * k)) :
        initVec k (combineOdd k (zI, ζ)) i = zI i + ((2 * k : ℝ)⁻¹) * ζ :=
      combineOdd_lt hk (zI, ζ) i.isLt
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, card_fin_lt hr, nsmul_eq_mul]
    ring
  have hident : bridgePrefixDev (2 * k + 1) r x (combineOdd k (zI, ζ)) =
      bridgePrefixDev (2 * k) r (initVec k x) zI +
        ((r : ℝ) / ((2 * k : ℝ) * (2 * k + 1 : ℝ))) * (∑ i : Fin (2 * k), initVec k x i) -
        ((r : ℝ) / (2 * k + 1 : ℝ)) * x (Fin.last (2 * k)) -
        ((r : ℝ) / (2 * k : ℝ)) * ζ := by
    rw [bridgePrefixDev_def, bridgePrefixDev_def, prefixSum_initVec hr, hp_z,
      sum_odd_eq_init_add_last]
    push_cast
    field_simp [h2k_pos.ne', h2k1_pos.ne']
    ring
  have hr_le : (r : ℝ) ≤ (2 * k : ℝ) := by exact_mod_cast hr
  have hc1_nonneg : 0 ≤ (r : ℝ) / ((2 * k : ℝ) * (2 * k + 1 : ℝ)) := by positivity
  have hc1_le : (r : ℝ) / ((2 * k : ℝ) * (2 * k + 1 : ℝ)) ≤ 1 / (2 * k + 1 : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos h2k_pos h2k1_pos) h2k1_pos]
    nlinarith
  have hc2_nonneg : 0 ≤ (r : ℝ) / (2 * k + 1 : ℝ) := by positivity
  have hc2_le : (r : ℝ) / (2 * k + 1 : ℝ) ≤ 1 := by
    rw [div_le_one h2k1_pos]; linarith
  have hc3_nonneg : 0 ≤ (r : ℝ) / (2 * k : ℝ) := by positivity
  have hc3_le : (r : ℝ) / (2 * k : ℝ) ≤ 1 := by
    rw [div_le_one h2k_pos]; exact hr_le
  rw [hident]
  have htri : ∀ a b c d : ℝ, |a + b - c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
    calc |a + b - c - d| ≤ |a + b - c| + |d| := abs_sub _ _
      _ ≤ |a + b| + |c| + |d| := by linarith [abs_sub (a + b) c]
      _ ≤ |a| + |b| + |c| + |d| := by linarith [abs_add_le a b]
  have h1 := htri (bridgePrefixDev (2 * k) r (initVec k x) zI)
    (((r : ℝ) / ((2 * k : ℝ) * (2 * k + 1 : ℝ))) * (∑ i : Fin (2 * k), initVec k x i))
    (((r : ℝ) / (2 * k + 1 : ℝ)) * x (Fin.last (2 * k)))
    (((r : ℝ) / (2 * k : ℝ)) * ζ)
  rw [abs_mul, abs_of_nonneg hc1_nonneg, abs_mul, abs_of_nonneg hc2_nonneg,
    abs_mul, abs_of_nonneg hc3_nonneg] at h1
  have hb1 : (r : ℝ) / ((2 * k : ℝ) * (2 * k + 1 : ℝ)) * |∑ i : Fin (2 * k), initVec k x i| ≤
      |∑ i : Fin (2 * k), initVec k x i| / (2 * k + 1 : ℝ) := by
    calc _ ≤ (1 / (2 * k + 1 : ℝ)) * |∑ i : Fin (2 * k), initVec k x i| := by gcongr
      _ = _ := by ring
  have hb2 : (r : ℝ) / (2 * k + 1 : ℝ) * |x (Fin.last (2 * k))| ≤ |x (Fin.last (2 * k))| := by
    calc _ ≤ 1 * |x (Fin.last (2 * k))| := by gcongr
      _ = _ := one_mul _
  have hb3 : (r : ℝ) / (2 * k : ℝ) * |ζ| ≤ |ζ| := by
    calc _ ≤ 1 * |ζ| := by gcongr
      _ = _ := one_mul _
  linarith

private lemma sum_even_eq_left_add_right (k : ℕ) (x : Fin (2 * k) → ℝ) :
    ∑ i : Fin (2 * k), x i = (∑ j : Fin k, leftVec k x j) + (∑ j : Fin k, rightVec k x j) := by
  rw [← Equiv.sum_comp (finCongr (by omega : k + k = 2 * k)), Fin.sum_univ_add]
  congr 1

private lemma prefixSum_even_le {k r : ℕ} (hr : r ≤ k) (x : Fin (2 * k) → ℝ) :
    prefixSum (2 * k) r x = prefixSum k r (leftVec k x) := by
  rw [prefixSum_def, prefixSum_def]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.1, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.1, by omega⟩, by simp [hj], Fin.ext rfl⟩
  · intro i _; rfl

private lemma prefixSum_even_ge {k r : ℕ} (hr1 : k ≤ r) (_hr2 : r ≤ 2 * k) (x : Fin (2 * k) → ℝ) :
    prefixSum (2 * k) r x =
      (∑ j : Fin k, leftVec k x j) + prefixSum k (r - k) (rightVec k x) := by
  rw [prefixSum_def]
  have hsplit : (Finset.univ.filter fun i : Fin (2 * k) ↦ i.1 < r) =
      (Finset.univ.filter fun i : Fin (2 * k) ↦ i.1 < k) ∪
      (Finset.univ.filter fun i : Fin (2 * k) ↦ k ≤ i.1 ∧ i.1 < r) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin (2 * k) ↦ i.1 < k)
      (Finset.univ.filter fun i : Fin (2 * k) ↦ k ≤ i.1 ∧ i.1 < r) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  · have hL := prefixSum_even_le (k := k) (r := k) (le_refl k) x
    rw [prefixSum_ge (le_refl k)] at hL
    exact hL
  · rw [prefixSum_def]
    refine Finset.sum_bij (fun i hi ↦ ⟨i.1 - k, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have hv : i₁.1 - k = i₂.1 - k := congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨k + j.1, by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [rightVec_apply]
      congr 1
      exact Fin.ext (by dsimp; omega)

/-- Even-node prefix deviation bound for `combineEven k ((zL, zR), v)` when `r ≤ k`. -/
lemma bridgePrefixDev_even_le_left {k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ k)
    (x : Fin (2 * k) → ℝ) (zL zR : Fin k → ℝ) (v : ℝ) :
    |bridgePrefixDev (2 * k) r x (combineEven k ((zL, zR), v))| ≤
      |bridgePrefixDev k r (leftVec k x) zL| +
        |((∑ j : Fin k, leftVec k x j) - (∑ j : Fin k, rightVec k x j)) - v| := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_z : prefixSum (2 * k) r (combineEven k ((zL, zR), v)) =
      prefixSum k r zL + ((r : ℝ) / (2 * k : ℝ)) * v := by
    rw [prefixSum_even_le hr, prefixSum_def, prefixSum_def]
    have hpt (j : Fin k) :
        leftVec k (combineEven k ((zL, zR), v)) j = zL j + ((2 * k : ℝ)⁻¹) * v :=
      combineEven_lt ((zL, zR), v) j.isLt
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, card_fin_lt hr, nsmul_eq_mul]
    ring
  have hident : bridgePrefixDev (2 * k) r x (combineEven k ((zL, zR), v)) =
      bridgePrefixDev k r (leftVec k x) zL +
        ((r : ℝ) / (2 * k : ℝ)) *
          (((∑ j : Fin k, leftVec k x j) - (∑ j : Fin k, rightVec k x j)) - v) := by
    rw [bridgePrefixDev_def, bridgePrefixDev_def, prefixSum_even_le hr, hp_z,
      sum_even_eq_left_add_right]
    push_cast
    field_simp [hk_pos.ne']
    ring
  have hc_nonneg : 0 ≤ (r : ℝ) / (2 * k : ℝ) := by positivity
  have hc_le : (r : ℝ) / (2 * k : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr
    linarith
  rw [hident]
  calc |bridgePrefixDev k r (leftVec k x) zL +
        ((r : ℝ) / (2 * k : ℝ)) *
          (((∑ j, leftVec k x j) - (∑ j, rightVec k x j)) - v)|
      ≤ |bridgePrefixDev k r (leftVec k x) zL| +
        |((r : ℝ) / (2 * k : ℝ)) *
          (((∑ j, leftVec k x j) - (∑ j, rightVec k x j)) - v)| := abs_add_le _ _
    _ = |bridgePrefixDev k r (leftVec k x) zL| +
        ((r : ℝ) / (2 * k : ℝ)) *
          |((∑ j, leftVec k x j) - (∑ j, rightVec k x j)) - v| := by
        rw [abs_mul, abs_of_nonneg hc_nonneg]
    _ ≤ |bridgePrefixDev k r (leftVec k x) zL| +
        1 * |((∑ j, leftVec k x j) - (∑ j, rightVec k x j)) - v| := by gcongr
    _ = _ := by ring

/-- Even-node prefix deviation bound for `combineEven k ((zL, zR), v)` when `k ≤ r ≤ 2 * k`
and `∑ zL = 0`. -/
lemma bridgePrefixDev_even_le_right {k r : ℕ} (hk : 1 ≤ k) (hr1 : k ≤ r) (hr2 : r ≤ 2 * k)
    (x : Fin (2 * k) → ℝ) (zL zR : Fin k → ℝ) (hzL : ∑ j : Fin k, zL j = 0) (v : ℝ) :
    |bridgePrefixDev (2 * k) r x (combineEven k ((zL, zR), v))| ≤
      |bridgePrefixDev k (r - k) (rightVec k x) zR| +
        |((∑ j : Fin k, leftVec k x j) - (∑ j : Fin k, rightVec k x j)) - v| := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsumL : ∑ j : Fin k, leftVec k (combineEven k ((zL, zR), v)) j = v / 2 := by
    have hpt (j : Fin k) :
        leftVec k (combineEven k ((zL, zR), v)) j = zL j + ((2 * k : ℝ)⁻¹) * v :=
      combineEven_lt ((zL, zR), v) j.isLt
    simp_rw [hpt, Finset.sum_add_distrib, hzL, zero_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk_pos.ne']
  have hp_zR : prefixSum k (r - k) (rightVec k (combineEven k ((zL, zR), v))) =
      prefixSum k (r - k) zR - (((r - k : ℕ) : ℝ) / (2 * k : ℝ)) * v := by
    rw [prefixSum_def, prefixSum_def]
    have hpt (j : Fin k) :
        rightVec k (combineEven k ((zL, zR), v)) j = zR j - ((2 * k : ℝ)⁻¹) * v := by
      have hge : ¬ (k + j.1 < k) := by omega
      have h1 := combineEven_ge ((zL, zR), v) (i := ⟨k + j.1, by omega⟩) hge
      have hfin : (⟨k + j.1 - k, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
      simpa [rightVec_apply, hfin] using h1
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, card_fin_lt (by omega : r - k ≤ k),
      nsmul_eq_mul]
    ring
  have hsub_cast : ((r - k : ℕ) : ℝ) = (r : ℝ) - (k : ℝ) := Nat.cast_sub hr1
  have hident : bridgePrefixDev (2 * k) r x (combineEven k ((zL, zR), v)) =
      bridgePrefixDev k (r - k) (rightVec k x) zR +
        ((2 * (k : ℝ) - (r : ℝ)) / (2 * k : ℝ)) *
          (((∑ j : Fin k, leftVec k x j) - (∑ j : Fin k, rightVec k x j)) - v) := by
    rw [bridgePrefixDev_def, bridgePrefixDev_def, prefixSum_even_ge hr1 hr2,
      prefixSum_even_ge hr1 hr2, hsumL, hp_zR, sum_even_eq_left_add_right, hsub_cast]
    push_cast
    field_simp [hk_pos.ne']
    ring
  have hr1_r : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hr2_r : (r : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hr2
  have hc_nonneg : 0 ≤ (2 * (k : ℝ) - (r : ℝ)) / (2 * k : ℝ) :=
    div_nonneg (by linarith) (by positivity)
  have hc_le : (2 * (k : ℝ) - (r : ℝ)) / (2 * k : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  rw [hident]
  calc |bridgePrefixDev k (r - k) (rightVec k x) zR +
        ((2 * (k : ℝ) - (r : ℝ)) / (2 * k : ℝ)) *
          (((∑ j, leftVec k x j) - (∑ j, rightVec k x j)) - v)|
      ≤ |bridgePrefixDev k (r - k) (rightVec k x) zR| +
        |((2 * (k : ℝ) - (r : ℝ)) / (2 * k : ℝ)) *
          (((∑ j, leftVec k x j) - (∑ j, rightVec k x j)) - v)| := abs_add_le _ _
    _ = |bridgePrefixDev k (r - k) (rightVec k x) zR| +
        ((2 * (k : ℝ) - (r : ℝ)) / (2 * k : ℝ)) *
          |((∑ j, leftVec k x j) - (∑ j, rightVec k x j)) - v| := by
        rw [abs_mul, abs_of_nonneg hc_nonneg]
    _ ≤ |bridgePrefixDev k (r - k) (rightVec k x) zR| +
        1 * |((∑ j, leftVec k x j) - (∑ j, rightVec k x j)) - v| := by gcongr
    _ = _ := by ring

end PrefixDev

/-! ### Section 2: Dyadic-Odd Path Block Partition `treeBlocks` and Parseval Bound -/

section TreeBlocks

/-- Sum of `x_i` over coordinates `i ∈ [p.1, p.2)`. -/
def blkSum (n : ℕ) (x : Fin n → ℝ) (p : ℕ × ℕ) : ℝ :=
  ∑ i : Fin n with p.1 ≤ i.1 ∧ i.1 < p.2, x i

/-- Sum of `x_i^2 - 1` over coordinates `i ∈ [p.1, p.2)`. -/
def blkQSum (n : ℕ) (x : Fin n → ℝ) (p : ℕ × ℕ) : ℝ :=
  ∑ i : Fin n with p.1 ≤ i.1 ∧ i.1 < p.2, (x i ^ 2 - 1)

/-- Total length of a list of intervals `[p.1, p.2)`. -/
def listSize : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: rest => (p.2 - p.1) + listSize rest

/-- Sum of `blkSum` across a list of intervals. -/
def tailSum (n : ℕ) (x : Fin n → ℝ) : List (ℕ × ℕ) → ℝ
  | [] => 0
  | p :: rest => blkSum n x p + tailSum n x rest

/-- Sum of `blkQSum` across a list of intervals. -/
def tailQSum (n : ℕ) (x : Fin n → ℝ) : List (ℕ × ℕ) → ℝ
  | [] => 0
  | p :: rest => blkQSum n x p + tailQSum n x rest

/-- Non-compounding quadratic tree potential along a list of disjoint intervals `L`. -/
noncomputable def treeQuadPot (n : ℕ) (x : Fin n → ℝ) : List (ℕ × ℕ) → ℝ
  | [] => 0
  | p :: rest =>
      blkSum n x p ^ 2 / ((p.2 - p.1 : ℕ) : ℝ) +
      blkQSum n x p ^ 2 / ((p.2 - p.1 : ℕ) : ℝ) +
      (if listSize rest = 0 then 0 else
        tailSum n x rest ^ 2 / ((listSize rest : ℕ) : ℝ) +
        tailQSum n x rest ^ 2 / ((listSize rest : ℕ) : ℝ)) +
      treeQuadPot n x rest

lemma treeQuadPot_nonneg (n : ℕ) (x : Fin n → ℝ) :
    ∀ L : List (ℕ × ℕ), 0 ≤ treeQuadPot n x L
  | [] => le_refl 0
  | p :: rest => by
      simp only [treeQuadPot]
      have hih := treeQuadPot_nonneg n x rest
      have htail : 0 ≤ (if listSize rest = 0 then (0 : ℝ) else
          tailSum n x rest ^ 2 / ((listSize rest : ℕ) : ℝ) +
          tailQSum n x rest ^ 2 / ((listSize rest : ℕ) : ℝ)) := by
        split_ifs <;> positivity
      positivity

/-- Disjoint interval partition of `[0, n)` induced by the root-to-leaf path for prefix `r`. -/
def treeBlocks (n r : ℕ) : List (ℕ × ℕ) :=
  if n = 0 then []
  else if n = 1 then [(0, 1)]
  else if n % 2 = 0 then
    let k := n / 2
    if r ≤ k then
      (k, 2 * k) :: treeBlocks k r
    else
      (0, k) :: (treeBlocks k (r - k)).map fun p ↦ (k + p.1, k + p.2)
  else
    let k := n / 2
    (2 * k, 2 * k + 1) :: treeBlocks (2 * k) (min r (2 * k))
termination_by n

@[simp]
lemma treeBlocks_one (r : ℕ) : treeBlocks 1 r = [(0, 1)] := by
  rw [treeBlocks]; simp

lemma treeBlocks_even_le {k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ k) :
    treeBlocks (2 * k) r = (k, 2 * k) :: treeBlocks k r := by
  rw [treeBlocks]
  have h0 : 2 * k ≠ 0 := by omega
  have h1 : 2 * k ≠ 1 := by omega
  have h2 : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  simp only [h0, h1, h2, hdiv, hr, ↓reduceIte]

lemma treeBlocks_even_gt {k r : ℕ} (hk : 1 ≤ k) (hr : k < r) :
    treeBlocks (2 * k) r =
      (0, k) :: (treeBlocks k (r - k)).map fun p ↦ (k + p.1, k + p.2) := by
  rw [treeBlocks]
  have h0 : 2 * k ≠ 0 := by omega
  have h1 : 2 * k ≠ 1 := by omega
  have h2 : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  have hnot : ¬ (r ≤ k) := by omega
  simp only [h0, h1, h2, hdiv, hnot, ↓reduceIte]

lemma treeBlocks_odd {k r : ℕ} (hk : 1 ≤ k) :
    treeBlocks (2 * k + 1) r =
      (2 * k, 2 * k + 1) :: treeBlocks (2 * k) (min r (2 * k)) := by
  rw [treeBlocks]
  have h0 : 2 * k + 1 ≠ 0 := by omega
  have h1 : 2 * k + 1 ≠ 1 := by omega
  have h2 : (2 * k + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp only [h0, h1, h2, hdiv, ↓reduceIte]

private lemma listSize_map_shift (k : ℕ) :
    ∀ L : List (ℕ × ℕ), listSize (L.map fun p ↦ (k + p.1, k + p.2)) = listSize L
  | [] => rfl
  | p :: rest => by
      simp only [List.map_cons, listSize, listSize_map_shift k rest]
      omega

private lemma blkSum_prefix {m n : ℕ} (hmn : m ≤ n) (x : Fin n → ℝ) {p : ℕ × ℕ} (hp : p.2 ≤ m) :
    blkSum n x p = blkSum m (fun j ↦ x ⟨j.1, by omega⟩) p := by
  simp only [blkSum]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.1, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi
  · intro i₁ _ i₂ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.1, by omega⟩, by simp [hj], Fin.ext rfl⟩
  · intro i _; rfl

private lemma blkSum_leftVec {k : ℕ} (x : Fin (2 * k) → ℝ) {p : ℕ × ℕ} (hp : p.2 ≤ k) :
    blkSum (2 * k) x p = blkSum k (leftVec k x) p :=
  blkSum_prefix (by omega) x hp

private lemma blkQSum_leftVec {k : ℕ} (x : Fin (2 * k) → ℝ) {p : ℕ × ℕ} (hp : p.2 ≤ k) :
    blkQSum (2 * k) x p = blkQSum k (leftVec k x) p :=
  blkSum_prefix (by omega) (fun i ↦ x i ^ 2 - 1) hp

private lemma blkSum_rightVec {k : ℕ} (x : Fin (2 * k) → ℝ) (p : ℕ × ℕ) :
    blkSum (2 * k) x (k + p.1, k + p.2) = blkSum k (rightVec k x) p := by
  simp only [blkSum]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.1 - k, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have hv : i₁.1 - k = i₂.1 - k := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨k + j.1, by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [rightVec_apply]
    congr 1; exact Fin.ext (by dsimp; omega)

private lemma blkQSum_rightVec {k : ℕ} (x : Fin (2 * k) → ℝ) (p : ℕ × ℕ) :
    blkQSum (2 * k) x (k + p.1, k + p.2) = blkQSum k (rightVec k x) p :=
  blkSum_rightVec (fun i ↦ x i ^ 2 - 1) p

private lemma blkSum_initVec {k : ℕ} (x : Fin (2 * k + 1) → ℝ) {p : ℕ × ℕ} (hp : p.2 ≤ 2 * k) :
    blkSum (2 * k + 1) x p = blkSum (2 * k) (initVec k x) p :=
  blkSum_prefix (by omega) x hp

private lemma blkQSum_initVec {k : ℕ} (x : Fin (2 * k + 1) → ℝ) {p : ℕ × ℕ} (hp : p.2 ≤ 2 * k) :
    blkQSum (2 * k + 1) x p = blkQSum (2 * k) (initVec k x) p :=
  blkSum_prefix (by omega) (fun i ↦ x i ^ 2 - 1) hp

private lemma tailSum_leftVec {k : ℕ} (x : Fin (2 * k) → ℝ) :
    ∀ L : List (ℕ × ℕ), (∀ p ∈ L, p.2 ≤ k) →
      tailSum (2 * k) x L = tailSum k (leftVec k x) L
  | [], _ => rfl
  | p :: rest, h => by
      simp only [tailSum, blkSum_leftVec x (h p (List.mem_cons_self ..)),
        tailSum_leftVec x rest fun q hq ↦ h q (List.mem_cons_of_mem _ hq)]

private lemma tailQSum_leftVec {k : ℕ} (x : Fin (2 * k) → ℝ) :
    ∀ L : List (ℕ × ℕ), (∀ p ∈ L, p.2 ≤ k) →
      tailQSum (2 * k) x L = tailQSum k (leftVec k x) L
  | [], _ => rfl
  | p :: rest, h => by
      simp only [tailQSum, blkQSum_leftVec x (h p (List.mem_cons_self ..)),
        tailQSum_leftVec x rest fun q hq ↦ h q (List.mem_cons_of_mem _ hq)]

private lemma treeQuadPot_leftVec {k : ℕ} (x : Fin (2 * k) → ℝ) :
    ∀ L : List (ℕ × ℕ), (∀ p ∈ L, p.2 ≤ k) →
      treeQuadPot (2 * k) x L = treeQuadPot k (leftVec k x) L
  | [], _ => rfl
  | p :: rest, h => by
      have hp : p.2 ≤ k := h p (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, q.2 ≤ k := fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
      simp only [treeQuadPot, blkSum_leftVec x hp, blkQSum_leftVec x hp,
        tailSum_leftVec x rest hrest, tailQSum_leftVec x rest hrest,
        treeQuadPot_leftVec x rest hrest]

private lemma tailSum_rightVec {k : ℕ} (x : Fin (2 * k) → ℝ) :
    ∀ L : List (ℕ × ℕ),
      tailSum (2 * k) x (L.map fun p ↦ (k + p.1, k + p.2)) = tailSum k (rightVec k x) L
  | [] => rfl
  | p :: rest => by
      simp only [List.map_cons, tailSum, blkSum_rightVec, tailSum_rightVec]

private lemma tailQSum_rightVec {k : ℕ} (x : Fin (2 * k) → ℝ) :
    ∀ L : List (ℕ × ℕ),
      tailQSum (2 * k) x (L.map fun p ↦ (k + p.1, k + p.2)) = tailQSum k (rightVec k x) L
  | [] => rfl
  | p :: rest => by
      simp only [List.map_cons, tailQSum, blkQSum_rightVec, tailQSum_rightVec]

private lemma treeQuadPot_rightVec {k : ℕ} (x : Fin (2 * k) → ℝ) :
    ∀ L : List (ℕ × ℕ),
      treeQuadPot (2 * k) x (L.map fun p ↦ (k + p.1, k + p.2)) =
        treeQuadPot k (rightVec k x) L
  | [] => rfl
  | p :: rest => by
      simp only [List.map_cons, treeQuadPot, blkSum_rightVec, blkQSum_rightVec,
        listSize_map_shift, tailSum_rightVec, tailQSum_rightVec, treeQuadPot_rightVec]
      have hsub : k + p.2 - (k + p.1) = p.2 - p.1 := by omega
      rw [hsub]

private lemma tailSum_initVec {k : ℕ} (x : Fin (2 * k + 1) → ℝ) :
    ∀ L : List (ℕ × ℕ), (∀ p ∈ L, p.2 ≤ 2 * k) →
      tailSum (2 * k + 1) x L = tailSum (2 * k) (initVec k x) L
  | [], _ => rfl
  | p :: rest, h => by
      simp only [tailSum, blkSum_initVec x (h p (List.mem_cons_self ..)),
        tailSum_initVec x rest fun q hq ↦ h q (List.mem_cons_of_mem _ hq)]

private lemma tailQSum_initVec {k : ℕ} (x : Fin (2 * k + 1) → ℝ) :
    ∀ L : List (ℕ × ℕ), (∀ p ∈ L, p.2 ≤ 2 * k) →
      tailQSum (2 * k + 1) x L = tailQSum (2 * k) (initVec k x) L
  | [], _ => rfl
  | p :: rest, h => by
      simp only [tailQSum, blkQSum_initVec x (h p (List.mem_cons_self ..)),
        tailQSum_initVec x rest fun q hq ↦ h q (List.mem_cons_of_mem _ hq)]

private lemma treeQuadPot_initVec {k : ℕ} (x : Fin (2 * k + 1) → ℝ) :
    ∀ L : List (ℕ × ℕ), (∀ p ∈ L, p.2 ≤ 2 * k) →
      treeQuadPot (2 * k + 1) x L = treeQuadPot (2 * k) (initVec k x) L
  | [], _ => rfl
  | p :: rest, h => by
      have hp : p.2 ≤ 2 * k := h p (List.mem_cons_self ..)
      have hrest : ∀ q ∈ rest, q.2 ≤ 2 * k := fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
      simp only [treeQuadPot, blkSum_initVec x hp, blkQSum_initVec x hp,
        tailSum_initVec x rest hrest, tailQSum_initVec x rest hrest,
        treeQuadPot_initVec x rest hrest]

/-- Structural invariants of `treeBlocks n r` for `1 ≤ n`. -/
lemma treeBlocks_valid :
    ∀ {n : ℕ}, 1 ≤ n → ∀ r : ℕ,
      (∀ p ∈ treeBlocks n r, p.1 < p.2 ∧ p.2 ≤ n) ∧
      listSize (treeBlocks n r) = n ∧
      treeBlocks n r ≠ [] ∧
      (treeBlocks n r).Pairwise (fun p q ↦ Disjoint (Finset.Ico p.1 p.2) (Finset.Ico q.1 q.2)) ∧
      (∀ s, s + 2 < (treeBlocks n r).length →
        2 * listSize ((treeBlocks n r).drop (s + 2)) ≤ listSize ((treeBlocks n r).drop s)) ∧
      (treeBlocks n r).length ≤ 2 * Nat.log 2 n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn r
    by_cases hn1 : n = 1
    · subst hn1
      simp [treeBlocks_one, listSize]
    · by_cases hpar : n % 2 = 0
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
        have hk : 1 ≤ k := by omega
        have hlog : Nat.log 2 (2 * k) = Nat.log 2 k + 1 := by
          have h := Nat.log_mul_base (b := 2) (by omega) (n := k) (by omega)
          simpa [mul_comm] using h
        by_cases hr : r ≤ k
        · rw [treeBlocks_even_le hk hr]
          obtain ⟨hval, hsz, hne, hpw, hhalve, hlen⟩ := ih k (by omega) hk r
          refine ⟨?_, ?_, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hmem
            · omega
            · have := hval p hmem; omega
          · simp only [listSize, hsz]; omega
          · rw [List.pairwise_cons]
            refine ⟨fun q hq ↦ ?_, hpw⟩
            have := hval q hq
            rw [Finset.disjoint_left]
            intro a ha1 ha2
            simp only [Finset.mem_Ico] at ha1 ha2; omega
          · intro s hs
            cases s with
            | zero =>
              simp only [List.drop_zero, List.drop_succ_cons, listSize, hsz]
              have hle : ∀ L : List (ℕ × ℕ), listSize (L.drop 1) ≤ listSize L := by
                intro L; cases L <;> simp [listSize]
              have := hle (treeBlocks k r)
              omega
            | succ s' =>
              simp only [List.drop_succ_cons]
              exact hhalve s' (by simp only [List.length_cons] at hs; omega)
          · simp only [List.length_cons, hlog]; omega
        · have hr' : k < r := by omega
          rw [treeBlocks_even_gt hk hr']
          obtain ⟨hval, hsz, hne, hpw, hhalve, hlen⟩ := ih k (by omega) hk (r - k)
          refine ⟨?_, ?_, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hmem
            · omega
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem
              have := hval q hq; dsimp only; omega
          · simp only [listSize, listSize_map_shift, hsz]; omega
          · rw [List.pairwise_cons]
            refine ⟨fun q hq ↦ ?_, ?_⟩
            · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
              rw [Finset.disjoint_left]
              intro a ha1 ha2
              simp only [Finset.mem_Ico] at ha1 ha2; omega
            · rw [List.pairwise_map]
              refine hpw.imp fun {p q} hpq ↦ ?_
              rw [Finset.disjoint_left] at hpq ⊢
              intro a ha1 ha2
              simp only [Finset.mem_Ico] at ha1 ha2
              exact hpq (a := a - k) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
                (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          · intro s hs
            cases s with
            | zero =>
              simp only [List.drop_zero, List.drop_succ_cons, listSize, listSize_map_shift, hsz]
              have hle : ∀ L : List (ℕ × ℕ), listSize (L.drop 1) ≤ listSize L := by
                intro L; cases L <;> simp [listSize]
              rw [← List.map_drop, listSize_map_shift]
              have := hle (treeBlocks k (r - k))
              omega
            | succ s' =>
              simp only [List.drop_succ_cons, ← List.map_drop, listSize_map_shift]
              exact hhalve s' (by simp only [List.length_cons, List.length_map] at hs; omega)
          · simp only [List.length_cons, List.length_map, hlog]; omega
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
        have hk : 1 ≤ k := by omega
        rw [treeBlocks_odd hk]
        obtain ⟨hval, hsz, hne, hpw, hhalve, hlen⟩ :=
          ih (2 * k) (by omega) (by omega) (min r (2 * k))
        have hlog_ge : Nat.log 2 (2 * k) ≤ Nat.log 2 (2 * k + 1) :=
          Nat.log_mono_right (by omega)
        have hlog_k : Nat.log 2 (2 * k) = Nat.log 2 k + 1 := by
          have h := Nat.log_mul_base (b := 2) (by omega) (n := k) (by omega)
          simpa [mul_comm] using h
        refine ⟨?_, ?_, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hmem
          · omega
          · have := hval p hmem; omega
        · simp only [listSize, hsz]; omega
        · rw [List.pairwise_cons]
          refine ⟨fun q hq ↦ ?_, hpw⟩
          have := hval q hq
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          simp only [Finset.mem_Ico] at ha1 ha2; omega
        · intro s hs
          cases s with
          | zero =>
            simp only [List.drop_zero, List.drop_succ_cons, listSize, hsz]
            by_cases hm : min r (2 * k) ≤ k
            · rw [treeBlocks_even_le hk hm]
              simp only [List.drop_succ_cons, List.drop_zero]
              have hsz_k := (ih k (by omega) hk (min r (2 * k))).2.1
              omega
            · rw [treeBlocks_even_gt hk (by omega)]
              simp only [List.drop_succ_cons, List.drop_zero, listSize_map_shift]
              have hsz_k := (ih k (by omega) hk (min r (2 * k) - k)).2.1
              omega
          | succ s' =>
            simp only [List.drop_succ_cons]
            exact hhalve s' (by simp only [List.length_cons] at hs; omega)
        · simp only [List.length_cons]
          by_cases hm : min r (2 * k) ≤ k
          · rw [treeBlocks_even_le hk hm, List.length_cons]
            have hlen_k := (ih k (by omega) hk (min r (2 * k))).2.2.2.2.2
            omega
          · rw [treeBlocks_even_gt hk (by omega), List.length_cons, List.length_map]
            have hlen_k := (ih k (by omega) hk (min r (2 * k) - k)).2.2.2.2.2
            omega

/-- The total `tailSum` across `treeBlocks n r` equals the full sum `∑ i, x i`. -/
lemma tailSum_treeBlocks :
    ∀ {n : ℕ}, 1 ≤ n → ∀ (r : ℕ) (x : Fin n → ℝ),
      tailSum n x (treeBlocks n r) = ∑ i : Fin n, x i := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn r x
    by_cases hn1 : n = 1
    · subst hn1
      simp [treeBlocks_one, tailSum, blkSum]
    · by_cases hpar : n % 2 = 0
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
        have hk : 1 ≤ k := by omega
        by_cases hr : r ≤ k
        · rw [treeBlocks_even_le hk hr, tailSum]
          have hval := (treeBlocks_valid hk r).1
          rw [tailSum_leftVec x _ (fun p hp ↦ (hval p hp).2), ih k (by omega) hk r (leftVec k x)]
          have hR : blkSum (2 * k) x (k, 2 * k) = ∑ j : Fin k, rightVec k x j := by
            have := blkSum_rightVec x (0, k)
            simp only [add_zero, show k + k = 2 * k by omega] at this
            rw [this, blkSum]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext j; simp
          rw [hR, sum_even_eq_left_add_right, add_comm]
        · rw [treeBlocks_even_gt hk (by omega), tailSum, tailSum_rightVec,
            ih k (by omega) hk (r - k) (rightVec k x)]
          have hL : blkSum (2 * k) x (0, k) = ∑ j : Fin k, leftVec k x j := by
            rw [blkSum_leftVec x (le_refl k), blkSum]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext j; simp
          rw [hL, sum_even_eq_left_add_right]
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
        have hk : 1 ≤ k := by omega
        rw [treeBlocks_odd hk, tailSum]
        have hval := (treeBlocks_valid (by omega : 1 ≤ 2 * k) (min r (2 * k))).1
        rw [tailSum_initVec x _ (fun p hp ↦ (hval p hp).2),
          ih (2 * k) (by omega) (by omega) (min r (2 * k)) (initVec k x)]
        have hlast : blkSum (2 * k + 1) x (2 * k, 2 * k + 1) = x (Fin.last (2 * k)) := by
          rw [blkSum]
          have hfilt : (Finset.univ.filter fun i : Fin (2 * k + 1) ↦
              2 * k ≤ i.1 ∧ i.1 < 2 * k + 1) = {Fin.last (2 * k)} := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff, Fin.val_last]
            omega
          rw [hfilt, Finset.sum_singleton]
        rw [hlast, sum_odd_eq_init_add_last, add_comm]

/-- The total `tailQSum` across `treeBlocks n r` equals `∑ i, (x i ^ 2 - 1)`. -/
lemma tailQSum_treeBlocks {n : ℕ} (hn : 1 ≤ n) (r : ℕ) (x : Fin n → ℝ) :
    tailQSum n x (treeBlocks n r) = ∑ i : Fin n, (x i ^ 2 - 1) := by
  have h := tailSum_treeBlocks hn r (fun i ↦ x i ^ 2 - 1)
  have heq : ∀ L : List (ℕ × ℕ), tailQSum n x L = tailSum n (fun i ↦ x i ^ 2 - 1) L := by
    intro L
    induction L with
    | nil => rfl
    | cons p rest ihL => simp only [tailQSum, tailSum, ihL]; rfl
  rw [heq, h]

private lemma treeQuadPot_eq_sum_idx (n : ℕ) (x : Fin n → ℝ) :
    ∀ L : List (ℕ × ℕ),
      treeQuadPot n x L =
        (∑ s ∈ Finset.range L.length,
          (blkSum n x (L.getD s (0, 0)) ^ 2 / (((L.getD s (0, 0)).2 - (L.getD s (0, 0)).1 : ℕ) : ℝ)
            + blkQSum n x (L.getD s (0, 0)) ^ 2 /
                (((L.getD s (0, 0)).2 - (L.getD s (0, 0)).1 : ℕ) : ℝ))) +
        (∑ s ∈ Finset.range (L.length - 1),
          (if listSize (L.drop (s + 1)) = 0 then (0 : ℝ) else
            tailSum n x (L.drop (s + 1)) ^ 2 / ((listSize (L.drop (s + 1)) : ℕ) : ℝ) +
            tailQSum n x (L.drop (s + 1)) ^ 2 / ((listSize (L.drop (s + 1)) : ℕ) : ℝ)))
  | [] => by simp [treeQuadPot]
  | [p] => by simp [treeQuadPot, listSize]
  | p :: q :: rest => by
      have hih := treeQuadPot_eq_sum_idx n x (q :: rest)
      conv_lhs => rw [treeQuadPot, hih]
      simp only [List.length_cons, Nat.add_sub_cancel]
      conv_rhs =>
        arg 1
        rw [Finset.sum_range_succ']
      conv_rhs =>
        arg 2
        rw [Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
      ring

private lemma tailSum_drop_eq_sum (n : ℕ) (x : Fin n → ℝ) :
    ∀ (L : List (ℕ × ℕ)) (r : ℕ), r < L.length →
      tailSum n x (L.drop r) = ∑ s ∈ Finset.Icc r (L.length - 1), blkSum n x (L.getD s (0, 0)) := by
  intro L
  induction L with
  | nil => intro r hr; simp at hr
  | cons p rest ih =>
    intro r hr
    cases r with
    | zero =>
      cases rest with
      | nil => simp [tailSum]
      | cons q rest' =>
        conv_lhs => rw [List.drop_zero, tailSum]
        simp only [List.length_cons, Nat.add_sub_cancel]
        have hIcc : Finset.Icc 0 (rest'.length + 1) =
            insert 0 (Finset.Icc 1 (rest'.length + 1)) := by
          ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), List.getD_cons_zero]
        congr 1
        have hih0 := ih 0 (by simp)
        simp only [List.drop_zero, List.length_cons, Nat.add_sub_cancel] at hih0
        rw [hih0]
        refine Finset.sum_bij (fun s _ ↦ s + 1) ?_ ?_ ?_ ?_
        · intro s hs; simp only [Finset.mem_Icc] at hs ⊢; omega
        · intro s₁ _ s₂ _ h; omega
        · intro t ht; simp only [Finset.mem_Icc] at ht
          exact ⟨t - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro s _; simp
    | succ r' =>
      simp only [List.drop_succ_cons, List.length_cons, Nat.add_sub_cancel]
      have hr' : r' < rest.length := by simpa using hr
      rw [ih r' hr']
      have hlen_pos : 1 ≤ rest.length := by omega
      refine Finset.sum_bij (fun s _ ↦ s + 1) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_Icc] at hs ⊢; omega
      · intro s₁ _ s₂ _ h; omega
      · intro t ht; simp only [Finset.mem_Icc] at ht
        exact ⟨t - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s _; simp

private lemma listSize_drop_pos {L : List (ℕ × ℕ)} (hval : ∀ p ∈ L, p.1 < p.2)
    {r : ℕ} (hr : r < L.length) : 0 < listSize (L.drop r) := by
  have hne : L.drop r ≠ [] := by simp [List.drop_eq_nil_iff]; omega
  obtain ⟨p, rest, hcons⟩ := List.exists_cons_of_ne_nil hne
  have hp : p ∈ L := List.mem_of_mem_drop (hcons ▸ List.mem_cons_self ..)
  have hlt : p.1 < p.2 := hval p hp
  rw [hcons, listSize]
  omega

private lemma listSize_drop_anti :
    ∀ (L : List (ℕ × ℕ)) {r₁ r₂ : ℕ}, r₁ ≤ r₂ → listSize (L.drop r₂) ≤ listSize (L.drop r₁) := by
  intro L
  induction L with
  | nil => intro _ _ _; simp [listSize]
  | cons p rest ih =>
    intro r₁ r₂ hle
    cases r₁ with
    | zero =>
      cases r₂ with
      | zero => exact le_refl _
      | succ r₂' =>
        simp only [List.drop_zero, List.drop_succ_cons, listSize]
        have h1 := ih (r₁ := 0) (r₂ := r₂') (Nat.zero_le _)
        simp only [List.drop_zero] at h1
        omega
    | succ r₁' =>
      cases r₂ with
      | zero => omega
      | succ r₂' =>
        simp only [List.drop_succ_cons]
        exact ih (by omega)

/-- Parseval collapse of `treeQuadPot` via `geom_parseval_sq_sum_le`. -/
lemma treeQuadPot_le_parseval {n : ℕ} (x : Fin n → ℝ) {L : List (ℕ × ℕ)}
    (hne : L ≠ []) (hval : ∀ p ∈ L, p.1 < p.2)
    (hhalve : ∀ s, s + 2 < L.length →
      2 * listSize (L.drop (s + 2)) ≤ listSize (L.drop s)) :
    treeQuadPot n x L ≤
      65 * (L.map fun p ↦
        blkSum n x p ^ 2 / ((p.2 - p.1 : ℕ) : ℝ) +
        blkQSum n x p ^ 2 / ((p.2 - p.1 : ℕ) : ℝ)).sum := by
  have hlen_pos : 1 ≤ L.length := List.length_pos_of_ne_nil hne
  set M : ℕ := L.length - 1
  have hM : M + 1 = L.length := by omega
  let w : ℕ → ℝ := fun s ↦ (((L.getD s (0, 0)).2 - (L.getD s (0, 0)).1 : ℕ) : ℝ)
  let W : ℕ → ℝ := fun s ↦ (listSize (L.drop s) : ℝ)
  let a : ℕ → ℝ := fun s ↦ blkSum n x (L.getD s (0, 0))
  let b : ℕ → ℝ := fun s ↦ blkQSum n x (L.getD s (0, 0))
  have hgetD (s : ℕ) (hs' : s < L.length) : L.getD s (0, 0) = L[s]'hs' := by
    rw [List.getD, List.getElem?_eq_getElem hs', Option.getD_some]
  have hw_pos : ∀ s ≤ M, 0 < w s := by
    intro s hs
    have hs' : s < L.length := by omega
    have hmem : L.getD s (0, 0) ∈ L := by
      rw [hgetD s hs']; exact List.getElem_mem hs'
    have hlt := hval _ hmem
    exact Nat.cast_pos.mpr (by omega)
  have hw_le : ∀ s ≤ M, w s ≤ W s := by
    intro s hs
    have hs' : s < L.length := by omega
    have hdrop : L.drop s = L[s]'hs' :: L.drop (s + 1) := List.drop_eq_getElem_cons hs'
    change (((L.getD s (0, 0)).2 - (L.getD s (0, 0)).1 : ℕ) : ℝ) ≤ (listSize (L.drop s) : ℝ)
    rw [hgetD s hs', hdrop, listSize]
    exact_mod_cast Nat.le_add_right _ _
  have hW_anti : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ ≤ M → W r₂ ≤ W r₁ := fun r₁ r₂ h12 _ ↦ by
    change (listSize (L.drop r₂) : ℝ) ≤ (listSize (L.drop r₁) : ℝ)
    exact_mod_cast listSize_drop_anti L h12
  have hW_halve : ∀ r, r + 2 ≤ M → 2 * W (r + 2) ≤ W r := fun r hr ↦ by
    change 2 * (listSize (L.drop (r + 2)) : ℝ) ≤ (listSize (L.drop r) : ℝ)
    exact_mod_cast hhalve r (by omega)
  have hpa := geom_parseval_sq_sum_le M a w W hw_pos hw_le hW_anti hW_halve
  have hpb := geom_parseval_sq_sum_le M b w W hw_pos hw_le hW_anti hW_halve
  have htailQ (r : ℕ) (hr : r < L.length) :
      tailQSum n x (L.drop r) = ∑ s ∈ Finset.Icc r M, b s := by
    have h1 := tailSum_drop_eq_sum n (fun i ↦ x i ^ 2 - 1) L r hr
    have heq : ∀ L' : List (ℕ × ℕ), tailQSum n x L' = tailSum n (fun i ↦ x i ^ 2 - 1) L' := by
      intro L'
      induction L' with
      | nil => rfl
      | cons p t iht => simp only [tailQSum, tailSum, iht]; rfl
    rw [heq]; exact h1
  have htail_le :
      ∑ s ∈ Finset.range M,
        (if listSize (L.drop (s + 1)) = 0 then (0 : ℝ) else
          tailSum n x (L.drop (s + 1)) ^ 2 / ((listSize (L.drop (s + 1)) : ℕ) : ℝ) +
          tailQSum n x (L.drop (s + 1)) ^ 2 / ((listSize (L.drop (s + 1)) : ℕ) : ℝ)) ≤
      (∑ r ∈ Finset.range (M + 1), (∑ s ∈ Finset.Icc r M, a s) ^ 2 / W r) +
      (∑ r ∈ Finset.range (M + 1), (∑ s ∈ Finset.Icc r M, b s) ^ 2 / W r) := by
    rw [← Finset.sum_add_distrib]
    have hshift :
        ∑ s ∈ Finset.range M,
          (if listSize (L.drop (s + 1)) = 0 then (0 : ℝ) else
            tailSum n x (L.drop (s + 1)) ^ 2 / ((listSize (L.drop (s + 1)) : ℕ) : ℝ) +
            tailQSum n x (L.drop (s + 1)) ^ 2 / ((listSize (L.drop (s + 1)) : ℕ) : ℝ)) =
        ∑ s ∈ Finset.range M,
          ((∑ j ∈ Finset.Icc (s + 1) M, a j) ^ 2 / W (s + 1) +
           (∑ j ∈ Finset.Icc (s + 1) M, b j) ^ 2 / W (s + 1)) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs' : s + 1 < L.length := by have := Finset.mem_range.mp hs; omega
      have hpos : listSize (L.drop (s + 1)) ≠ 0 := (listSize_drop_pos hval hs').ne'
      simp only [hpos, ↓reduceIte, tailSum_drop_eq_sum n x L (s + 1) hs', htailQ (s + 1) hs']
      rfl
    rw [hshift, Finset.sum_range_succ']
    have h0 : 0 ≤ (∑ j ∈ Finset.Icc 0 M, a j) ^ 2 / W 0 +
        (∑ j ∈ Finset.Icc 0 M, b j) ^ 2 / W 0 := by
      have : 0 < W 0 := lt_of_lt_of_le (hw_pos 0 (Nat.zero_le _)) (hw_le 0 (Nat.zero_le _))
      positivity
    linarith
  have hhead_eq :
      ∑ s ∈ Finset.range L.length, (a s ^ 2 / w s + b s ^ 2 / w s) =
        (L.map fun p ↦
          blkSum n x p ^ 2 / ((p.2 - p.1 : ℕ) : ℝ) +
          blkQSum n x p ^ 2 / ((p.2 - p.1 : ℕ) : ℝ)).sum := by
    have hsum_list : ∀ (f : ℕ × ℕ → ℝ) (L' : List (ℕ × ℕ)),
        ∑ s ∈ Finset.range L'.length, f (L'.getD s (0, 0)) = (L'.map f).sum := by
      intro f L'
      induction L' with
      | nil => simp
      | cons p t iht =>
        simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
          List.getD_cons_succ, List.map_cons, List.sum_cons, iht, add_comm]
    exact hsum_list (fun p ↦ blkSum n x p ^ 2 / ((p.2 - p.1 : ℕ) : ℝ) +
      blkQSum n x p ^ 2 / ((p.2 - p.1 : ℕ) : ℝ)) L
  rw [treeQuadPot_eq_sum_idx]
  have hcomb : ∑ s ∈ Finset.range (M + 1), a s ^ 2 / w s +
      ∑ s ∈ Finset.range (M + 1), b s ^ 2 / w s =
      ∑ s ∈ Finset.range L.length, (a s ^ 2 / w s + b s ^ 2 / w s) := by
    rw [← Finset.sum_add_distrib, hM]
  linarith

/-- One-step even-left decomposition of `treeQuadPot`. -/
lemma treeQuadPot_even_le_eq {k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ k) (x : Fin (2 * k) → ℝ) :
    treeQuadPot (2 * k) x (treeBlocks (2 * k) r) =
      ((∑ j : Fin k, leftVec k x j) ^ 2 / (k : ℝ) +
       (∑ j : Fin k, rightVec k x j) ^ 2 / (k : ℝ) +
       (∑ j : Fin k, (leftVec k x j ^ 2 - 1)) ^ 2 / (k : ℝ) +
       (∑ j : Fin k, (rightVec k x j ^ 2 - 1)) ^ 2 / (k : ℝ)) +
      treeQuadPot k (leftVec k x) (treeBlocks k r) := by
  rw [treeBlocks_even_le hk hr, treeQuadPot]
  obtain ⟨hval, hsz, _, _, _, _⟩ := treeBlocks_valid hk r
  have hsz_ne : listSize (treeBlocks k r) ≠ 0 := by omega
  have hR_sum : blkSum (2 * k) x (k, 2 * k) = ∑ j : Fin k, rightVec k x j := by
    have h1 := blkSum_rightVec x (0, k)
    simp only [add_zero, show k + k = 2 * k by omega] at h1
    rw [h1, blkSum]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp
  have hR_qsum : blkQSum (2 * k) x (k, 2 * k) = ∑ j : Fin k, (rightVec k x j ^ 2 - 1) := by
    have h1 := blkQSum_rightVec x (0, k)
    simp only [add_zero, show k + k = 2 * k by omega] at h1
    rw [h1, blkQSum]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp
  simp only [hsz_ne, ite_false]
  rw [hR_sum, hR_qsum, hsz,
    tailSum_leftVec x _ (fun p hp ↦ (hval p hp).2),
    tailQSum_leftVec x _ (fun p hp ↦ (hval p hp).2),
    tailSum_treeBlocks hk r (leftVec k x),
    tailQSum_treeBlocks hk r (leftVec k x),
    treeQuadPot_leftVec x _ (fun p hp ↦ (hval p hp).2)]
  have hsub : 2 * k - k = k := by omega
  rw [hsub]; ring

/-- One-step even-right decomposition of `treeQuadPot`. -/
lemma treeQuadPot_even_gt_eq {k r : ℕ} (hk : 1 ≤ k) (hr : k < r) (x : Fin (2 * k) → ℝ) :
    treeQuadPot (2 * k) x (treeBlocks (2 * k) r) =
      ((∑ j : Fin k, leftVec k x j) ^ 2 / (k : ℝ) +
       (∑ j : Fin k, rightVec k x j) ^ 2 / (k : ℝ) +
       (∑ j : Fin k, (leftVec k x j ^ 2 - 1)) ^ 2 / (k : ℝ) +
       (∑ j : Fin k, (rightVec k x j ^ 2 - 1)) ^ 2 / (k : ℝ)) +
      treeQuadPot k (rightVec k x) (treeBlocks k (r - k)) := by
  rw [treeBlocks_even_gt hk hr, treeQuadPot]
  obtain ⟨_, hsz, _, _, _, _⟩ := treeBlocks_valid hk (r - k)
  have hsz_map : listSize ((treeBlocks k (r - k)).map fun p ↦ (k + p.1, k + p.2)) = k := by
    rw [listSize_map_shift, hsz]
  have hsz_ne : listSize ((treeBlocks k (r - k)).map fun p ↦ (k + p.1, k + p.2)) ≠ 0 := by omega
  have hL_sum : blkSum (2 * k) x (0, k) = ∑ j : Fin k, leftVec k x j := by
    rw [blkSum_leftVec x (le_refl k), blkSum]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp
  have hL_qsum : blkQSum (2 * k) x (0, k) = ∑ j : Fin k, (leftVec k x j ^ 2 - 1) := by
    rw [blkQSum_leftVec x (le_refl k), blkQSum]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j; simp
  simp only [hsz_ne, ite_false]
  rw [hL_sum, hL_qsum, hsz_map, tailSum_rightVec, tailQSum_rightVec,
    tailSum_treeBlocks hk (r - k) (rightVec k x),
    tailQSum_treeBlocks hk (r - k) (rightVec k x), treeQuadPot_rightVec]
  simp only [Nat.sub_zero]; ring

/-- One-step odd lower bound on `treeQuadPot`. -/
lemma treeQuadPot_odd_ge {k r : ℕ} (hk : 1 ≤ k) (hr : r ≤ 2 * k) (x : Fin (2 * k + 1) → ℝ) :
    (∑ i : Fin (2 * k), initVec k x i) ^ 2 / (2 * k : ℝ) +
        treeQuadPot (2 * k) (initVec k x) (treeBlocks (2 * k) r) ≤
      treeQuadPot (2 * k + 1) x (treeBlocks (2 * k + 1) r) := by
  rw [treeBlocks_odd hk, Nat.min_eq_left hr, treeQuadPot]
  obtain ⟨hval, hsz, _, _, _, _⟩ := treeBlocks_valid (by omega : 1 ≤ 2 * k) r
  have hsz_ne : listSize (treeBlocks (2 * k) r) ≠ 0 := by omega
  simp only [hsz_ne, ite_false]
  rw [hsz,
    tailSum_initVec x _ (fun p hp ↦ (hval p hp).2),
    tailQSum_initVec x _ (fun p hp ↦ (hval p hp).2),
    tailSum_treeBlocks (by omega : 1 ≤ 2 * k) r (initVec k x),
    treeQuadPot_initVec x _ (fun p hp ↦ (hval p hp).2)]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  have hnn1 : 0 ≤ blkSum (2 * k + 1) x (2 * k, 2 * k + 1) ^ 2 /
      (((2 * k + 1) - 2 * k : ℕ) : ℝ) := by positivity
  have hnn2 : 0 ≤ blkQSum (2 * k + 1) x (2 * k, 2 * k + 1) ^ 2 /
      (((2 * k + 1) - 2 * k : ℕ) : ℝ) := by positivity
  have hnn3 : 0 ≤ tailQSum (2 * k) (initVec k x) (treeBlocks (2 * k) r) ^ 2 /
      (2 * (k : ℝ)) := by positivity
  linarith

/-- Re-indexing `blkSum n x p` to a sum over `Fin (p.2 - p.1)`. -/
lemma blkSum_eq_fin_sum {n : ℕ} (x : Fin n → ℝ) {p : ℕ × ℕ} (hp : p.2 ≤ n) :
    blkSum n x p = ∑ j : Fin (p.2 - p.1), x ⟨p.1 + j.1, by omega⟩ := by
  rw [blkSum]
  refine Finset.sum_bij (fun i hi ↦ ⟨i.1 - p.1, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; omega⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have hv : i₁.1 - p.1 = i₂.1 - p.1 := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro j _
    exact ⟨⟨p.1 + j.1, by omega⟩, by simp; omega, Fin.ext (by dsimp; omega)⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    congr 1; exact Fin.ext (by dsimp; omega)

/-- Re-indexing `blkQSum n x p` to a sum over `Fin (p.2 - p.1)`. -/
lemma blkQSum_eq_fin_sum {n : ℕ} (x : Fin n → ℝ) {p : ℕ × ℕ} (hp : p.2 ≤ n) :
    blkQSum n x p = ∑ j : Fin (p.2 - p.1), (x ⟨p.1 + j.1, by omega⟩ ^ 2 - 1) :=
  blkSum_eq_fin_sum (fun i ↦ x i ^ 2 - 1) hp

end TreeBlocks

end ProbabilityTheory
