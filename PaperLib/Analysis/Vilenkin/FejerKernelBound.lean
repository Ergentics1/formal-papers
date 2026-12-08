module

public import PaperLib.Analysis.Vilenkin.Fourier

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fejér Kernels on Bounded Vilenkin Groups

Analytical theory of Vilenkin–Fejér kernels $K_n$ on compact Vilenkin groups
$G_m = \prod_{k \in \mathbb{N}} \mathbb{Z}_{m_k}$: upper mixed-radix tails $n^{(A)}$, Gát's exact
evaluation of $K_{M_A}$ on $I_A$ and on each shell $I_t \setminus I_{t+1}$, the master mixed-radix
block decomposition of $n K_n$, uniform $L^1(G_m)$ boundedness of $(K_n)_{n \in \mathbb{N}}$ on
bounded Vilenkin groups, $L^\infty$ boundedness of Fejér means, and sharp off-support translated
tail integral bounds on two-jump and single-jump shells.

## Main declarations

* `VilenkinHarmonic.vilenkinUpperTail`: upper mixed-radix tail $n^{(A)} = n - n \bmod M_A$,
  recurrence $n^{(A)} = n^{(A+1)} + n_A M_A$, divisibility $M_A \mid n^{(A)}$, and `Finset.Ico`
  expansion.
* `VilenkinHarmonic.vilenkinFejerKernel_vilenkinModulus_of_mem_vilenkinZeroInterval`,
  `VilenkinHarmonic.vilenkinFejerKernel_vilenkinModulus_of_mem_sdiff_of_mem`,
  `VilenkinHarmonic.vilenkinFejerKernel_vilenkinModulus_of_mem_sdiff_of_notMem`,
  `VilenkinHarmonic.vilenkinFejerKernel_vilenkinModulus_of_mem_sdiff`,
  `VilenkinHarmonic.walshPaley_vilenkinFejerKernel_two_pow_of_mem_vilenkinZeroInterval`,
  `VilenkinHarmonic.walshPaley_vilenkinFejerKernel_two_pow_of_mem_sdiff`: Gát's exact evaluation of
  $K_{M_A}$ and its Walsh–Paley specialization $K_{2^A}$.
* `VilenkinHarmonic.vilenkinFejerKernel_mul_natCast_eq_sum`,
  `VilenkinHarmonic.norm_one_sub_vilenkinRademacher`,
  `VilenkinHarmonic.four_div_le_norm_one_sub_vilenkinRademacher`,
  `VilenkinHarmonic.integrable_vilenkinFejerKernel`,
  `VilenkinHarmonic.integral_norm_vilenkinFejerKernel_vilenkinModulus_le`,
  `VilenkinHarmonic.integral_norm_vilenkinFejerKernel_le`,
  `VilenkinHarmonic.norm_vilenkinFejerMean_le_of_norm_le`: master block decomposition of $n K_n$,
  root-of-unity lower bound, uniform $L^1$ bound $\|K_n\|_{L^1} \le \frac{9}{4} B^2 + \frac{3}{2}$,
  and $L^\infty$ boundedness of $\sigma_n$.
* `VilenkinHarmonic.setIntegral_norm_vilenkinFejerKernel_sub_le_of_mem_twoJump`,
  `VilenkinHarmonic.setIntegral_norm_vilenkinFejerKernel_sub_le_of_mem_twoJump_level`,
  `VilenkinHarmonic.setIntegral_norm_vilenkinFejerKernel_sub_le_of_mem_singleJump`: off-support
  translated Fejér kernel tail integral bounds over $I_N$.
-/

@[expose] public section

namespace VilenkinHarmonic

open MeasureTheory Measure Set Finset Filter
open scoped BigOperators ENNReal Topology

/-! ### 1. Upper Mixed-Radix Tail `vilenkinUpperTail` -/

/-- The upper mixed-radix tail `n^{(A)} = n - n % vilenkinModulus m A` of `n : ℕ` above level `A`
with respect to the base sequence `m : ℕ → ℕ`. -/
def vilenkinUpperTail (m : ℕ → ℕ) (n A : ℕ) : ℕ := n - n % vilenkinModulus m A

theorem vilenkinUpperTail_def (m : ℕ → ℕ) (n A : ℕ) :
    vilenkinUpperTail m n A = n - n % vilenkinModulus m A := rfl

@[simp, grind =] theorem vilenkinUpperTail_zero_left (m : ℕ → ℕ) (A : ℕ) :
    vilenkinUpperTail m 0 A = 0 := by simp [vilenkinUpperTail_def]

@[simp, grind =] theorem vilenkinUpperTail_zero_right (m : ℕ → ℕ) (n : ℕ) :
    vilenkinUpperTail m n 0 = n := by
  rw [vilenkinUpperTail_def, vilenkinModulus_zero, Nat.mod_one, Nat.sub_zero]

/-- Quotient-product formula `n^{(A)} = n / M_A * M_A`. -/
theorem vilenkinUpperTail_eq_div_mul (m : ℕ → ℕ) (n A : ℕ) :
    vilenkinUpperTail m n A = n / vilenkinModulus m A * vilenkinModulus m A := by
  rw [vilenkinUpperTail_def]
  have h := Nat.div_add_mod n (vilenkinModulus m A)
  rw [mul_comm]; omega

/-- Every upper mixed-radix tail at level `A` is divisible by `vilenkinModulus m A`. -/
theorem vilenkinModulus_dvd_vilenkinUpperTail (m : ℕ → ℕ) (n A : ℕ) :
    vilenkinModulus m A ∣ vilenkinUpperTail m n A := by
  rw [vilenkinUpperTail_eq_div_mul]; exact dvd_mul_left _ _

/-- If `n < vilenkinModulus m A`, then `vilenkinUpperTail m n A = 0`. -/
theorem vilenkinUpperTail_eq_zero_of_lt {m : ℕ → ℕ} {n A : ℕ} (hn : n < vilenkinModulus m A) :
    vilenkinUpperTail m n A = 0 := by
  rw [vilenkinUpperTail_def, Nat.mod_eq_of_lt hn, Nat.sub_self]

/-- Single-step mixed-radix tail recurrence `n^{(A)} = n^{(A + 1)} + n_A * M_A`. -/
theorem vilenkinUpperTail_eq_succ_add (m : ℕ → ℕ) (n A : ℕ) :
    vilenkinUpperTail m n A =
      vilenkinUpperTail m n (A + 1) + vilenkinDigit m n A * vilenkinModulus m A := by
  rw [vilenkinUpperTail_eq_div_mul, vilenkinUpperTail_eq_div_mul, vilenkinDigit_def,
    vilenkinModulus_succ, mul_comm (m A) (vilenkinModulus m A), ← Nat.div_div_eq_div_mul]
  have h := Nat.div_add_mod (n / vilenkinModulus m A) (m A)
  calc n / vilenkinModulus m A * vilenkinModulus m A
      = (m A * (n / vilenkinModulus m A / m A) + n / vilenkinModulus m A % m A) *
          vilenkinModulus m A := by rw [h]
    _ = n / vilenkinModulus m A / m A * (vilenkinModulus m A * m A) +
          n / vilenkinModulus m A % m A * vilenkinModulus m A := by ring

/-- Upper bound `vilenkinUpperTail m n A ≤ n`. -/
theorem vilenkinUpperTail_le (m : ℕ → ℕ) (n A : ℕ) : vilenkinUpperTail m n A ≤ n :=
  Nat.sub_le _ _

/-- Mixed-radix tail expansion `n^{(A)} = ∑ k ∈ Finset.Ico A r, n_k * M_k` whenever `n < M_r`. -/
theorem vilenkinUpperTail_eq_sum_Ico {m : ℕ → ℕ} [∀ k, NeZero (m k)] {n r : ℕ}
    (hn : n < vilenkinModulus m r) (A : ℕ) :
    vilenkinUpperTail m n A =
      ∑ k ∈ Finset.Ico A r, vilenkinDigit m n k * vilenkinModulus m k := by
  rcases le_or_gt A r with hAr | hrA
  · have hfull := sum_vilenkinDigit_mul_vilenkinModulus hn
    have hlow := sum_vilenkinDigit_mul_vilenkinModulus_eq_mod m n A
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun k ↦ vilenkinDigit m n k * vilenkinModulus m k) hAr
    rw [vilenkinUpperTail_def]; omega
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact vilenkinUpperTail_eq_zero_of_lt (hn.trans_le (vilenkinModulus_mono m hrA.le))

/-! ### 2. Gát's Exact Evaluation of `vilenkinFejerKernel m (vilenkinModulus m A)` -/

private lemma sum_range_succ_natCast_complex (M : ℕ) :
    (∑ k ∈ Finset.range M, ((k + 1 : ℕ) : ℂ)) = (M : ℂ) * ((M : ℂ) + 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

/-- On `vilenkinZeroInterval m A`, Gát's formula gives `K_{M_A}(x) = (M_A + 1) / 2`. -/
theorem vilenkinFejerKernel_vilenkinModulus_of_mem_vilenkinZeroInterval
    {m : ℕ → ℕ} [∀ k, NeZero (m k)] {A : ℕ} {x : VilenkinGroup m}
    (hx : x ∈ vilenkinZeroInterval m A) :
    vilenkinFejerKernel m (vilenkinModulus m A) x = ((vilenkinModulus m A : ℂ) + 1) / 2 := by
  rw [vilenkinFejerKernel_def]
  have hcongr : ∑ k ∈ Finset.range (vilenkinModulus m A), vilenkinDirichletKernel m (k + 1) x =
      ∑ k ∈ Finset.range (vilenkinModulus m A), ((k + 1 : ℕ) : ℂ) :=
    Finset.sum_congr rfl fun k hk ↦
      vilenkinDirichletKernel_eq_natCast_of_mem (Nat.succ_le_of_lt (Finset.mem_range.mp hk)) hx
  have hMA : (vilenkinModulus m A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (vilenkinModulus_pos m A).ne'
  rw [hcongr, sum_range_succ_natCast_complex]; field_simp [hMA]

private lemma sum_range_sum_range_succ_eq (M : ℕ) (f : ℕ → ℂ) :
    ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range (k + 1), f j =
      ∑ j ∈ Finset.range M, ((M : ℂ) - (j : ℂ)) * f j := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ f,
      Finset.sum_range_succ (fun j ↦ (((M + 1 : ℕ) : ℂ) - (j : ℂ)) * f j),
      ← add_assoc, ← Finset.sum_add_distrib, Nat.cast_succ]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · ring

private lemma one_sub_mul_sum_range_mul_pow (M : ℕ) (ω : ℂ) :
    (1 - ω) * ∑ d ∈ Finset.range M, (d : ℂ) * ω ^ d =
      (∑ d ∈ Finset.range M, ω ^ d) - 1 - ((M : ℂ) - 1) * ω ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ, pow_succ, Nat.cast_succ]; ring

private lemma sum_range_mul_vilenkinRademacher_pow {m : ℕ → ℕ} {t : ℕ} [NeZero (m t)]
    {x : VilenkinGroup m} (hxt : x t ≠ 0) :
    ∑ d ∈ Finset.range (m t), (d : ℂ) * vilenkinRademacher m t x ^ d =
      -(m t : ℂ) / (1 - vilenkinRademacher m t x) := by
  have hsub : 1 - vilenkinRademacher m t x ≠ 0 :=
    sub_ne_zero.mpr (by rw [ne_eq, eq_comm, vilenkinRademacher_eq_one_iff]; exact hxt)
  have hid := one_sub_mul_sum_range_mul_pow (m t) (vilenkinRademacher m t x)
  rw [sum_range_vilenkinRademacher_pow, ite_eq_right hxt, vilenkinRademacher_pow_self] at hid
  rw [eq_div_iff hsub, mul_comm]
  linear_combination hid

private lemma coord_ne_zero_of_mem_sdiff {m : ℕ → ℕ} {t : ℕ} {x : VilenkinGroup m}
    (hx : x ∈ vilenkinZeroInterval m t \ vilenkinZeroInterval m (t + 1)) : x t ≠ 0 := by
  intro hxt; apply hx.2; rw [mem_vilenkinZeroInterval]; intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjt | rfl
  · exact mem_vilenkinZeroInterval.mp hx.1 j hjt
  · exact hxt

private lemma sum_mul_vilenkinChar_eq_of_mem_sdiff {m : ℕ → ℕ} [∀ k, NeZero (m k)]
    {A t : ℕ} {x : VilenkinGroup m} (ht : t < A)
    (hx : x ∈ vilenkinZeroInterval m t \ vilenkinZeroInterval m (t + 1)) :
    ∑ j ∈ Finset.range (vilenkinModulus m A), (j : ℂ) * vilenkinChar m j x =
      (vilenkinModulus m t : ℂ) *
        ∏ s ∈ Finset.range A, ∑ d ∈ Finset.range (m s),
          (if s = t then (d : ℂ) * vilenkinRademacher m s x ^ d
            else vilenkinRademacher m s x ^ d) := by
  have hxt : x t ≠ 0 := coord_ne_zero_of_mem_sdiff hx
  have hexpand : ∀ j ∈ Finset.range (vilenkinModulus m A), (j : ℂ) * vilenkinChar m j x =
      ∑ u ∈ Finset.range A, (vilenkinModulus m u : ℂ) *
        ∏ s ∈ Finset.range A, (if s = u then
          (vilenkinDigit m j s : ℂ) * vilenkinRademacher m s x ^ vilenkinDigit m j s
        else vilenkinRademacher m s x ^ vilenkinDigit m j s) := fun j hj ↦ by
    have hj_lt : j < vilenkinModulus m A := Finset.mem_range.mp hj
    have hj_eq : (j : ℂ) = ∑ u ∈ Finset.range A,
        (vilenkinDigit m j u : ℂ) * (vilenkinModulus m u : ℂ) := by
      exact_mod_cast (sum_vilenkinDigit_mul_vilenkinModulus hj_lt).symm
    rw [hj_eq, vilenkinChar_eq_prod_range hj_lt x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hfactor : ∀ s ∈ Finset.range A,
        (if s = u then (vilenkinDigit m j s : ℂ) * vilenkinRademacher m s x ^ vilenkinDigit m j s
          else vilenkinRademacher m s x ^ vilenkinDigit m j s) =
        (if s = u then (vilenkinDigit m j s : ℂ) else 1) *
          vilenkinRademacher m s x ^ vilenkinDigit m j s := fun s _ ↦ by split_ifs <;> ring
    rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      ite_eq_left hu]
    ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  have hfact : ∀ u ∈ Finset.range A,
      ∑ j ∈ Finset.range (vilenkinModulus m A), (vilenkinModulus m u : ℂ) *
        ∏ s ∈ Finset.range A, (if s = u then
          (vilenkinDigit m j s : ℂ) * vilenkinRademacher m s x ^ vilenkinDigit m j s
        else vilenkinRademacher m s x ^ vilenkinDigit m j s) =
      (vilenkinModulus m u : ℂ) * ∏ s ∈ Finset.range A, ∑ d ∈ Finset.range (m s),
        (if s = u then (d : ℂ) * vilenkinRademacher m s x ^ d
          else vilenkinRademacher m s x ^ d) := fun u _ ↦ by
    rw [← Finset.mul_sum, sum_range_vilenkinModulus_prod m A
      (fun s d ↦ if s = u then (d : ℂ) * vilenkinRademacher m s x ^ d
        else vilenkinRademacher m s x ^ d)]
  rw [Finset.sum_congr rfl hfact]
  refine Finset.sum_eq_single t (fun u _ hut ↦ ?_)
    (fun hnot ↦ absurd (Finset.mem_range.mpr ht) hnot)
  have hzero : ∏ s ∈ Finset.range A, ∑ d ∈ Finset.range (m s),
      (if s = u then (d : ℂ) * vilenkinRademacher m s x ^ d
        else vilenkinRademacher m s x ^ d) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_range.mpr ht) ?_
    simp only [hut.symm, ↓reduceIte]
    rw [sum_range_vilenkinRademacher_pow, ite_eq_right hxt]
  rw [hzero, mul_zero]

private lemma fejerKernel_vilenkinModulus_mul_eq_neg_sum {m : ℕ → ℕ} [∀ k, NeZero (m k)]
    {A t : ℕ} {x : VilenkinGroup m} (ht : t < A)
    (hx : x ∈ vilenkinZeroInterval m t \ vilenkinZeroInterval m (t + 1)) :
    (vilenkinModulus m A : ℂ) * vilenkinFejerKernel m (vilenkinModulus m A) x =
      -∑ j ∈ Finset.range (vilenkinModulus m A), (j : ℂ) * vilenkinChar m j x := by
  have hMA : (vilenkinModulus m A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (vilenkinModulus_pos m A).ne'
  have hxA : x ∉ vilenkinZeroInterval m A := fun hmem ↦
    hx.2 (vilenkinZeroInterval_subset_of_le (Nat.succ_le_of_lt ht) hmem)
  have hDA : vilenkinDirichletKernel m (vilenkinModulus m A) x = 0 :=
    vilenkinDirichletKernel_mul_eq_zero_of_notMem dvd_rfl hxA
  rw [vilenkinFejerKernel_def, ← mul_assoc, mul_inv_cancel₀ hMA, one_mul]
  simp_rw [vilenkinDirichletKernel_def]
  rw [sum_range_sum_range_succ_eq]
  have hlin : ∑ j ∈ Finset.range (vilenkinModulus m A),
        (((vilenkinModulus m A : ℂ) - (j : ℂ)) * vilenkinChar m j x) =
      (vilenkinModulus m A : ℂ) * vilenkinDirichletKernel m (vilenkinModulus m A) x -
        ∑ j ∈ Finset.range (vilenkinModulus m A), (j : ℂ) * vilenkinChar m j x := by
    rw [vilenkinDirichletKernel_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin, hDA, mul_zero, zero_sub]

/-- On the single-jump subinterval `I_A(x_t • e_t)` inside `I_t \ I_{t + 1}` (`t < A`),
Gát's formula gives `K_{M_A}(x) = M_t / (1 - r_t(x))`. -/
theorem vilenkinFejerKernel_vilenkinModulus_of_mem_sdiff_of_mem
    {m : ℕ → ℕ} [∀ k, NeZero (m k)] {A t : ℕ} {x : VilenkinGroup m} (ht : t < A)
    (hx : x ∈ vilenkinZeroInterval m t \ vilenkinZeroInterval m (t + 1))
    (hxA : x ∈ vilenkinInterval m A (((x t).val : ℕ) • vilenkinBasisElem m t)) :
    vilenkinFejerKernel m (vilenkinModulus m A) x =
      (vilenkinModulus m t : ℂ) / (1 - vilenkinRademacher m t x) := by
  have hMA : (vilenkinModulus m A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (vilenkinModulus_pos m A).ne'
  have hxt : x t ≠ 0 := coord_ne_zero_of_mem_sdiff hx
  apply mul_left_cancel₀ hMA
  rw [fejerKernel_vilenkinModulus_mul_eq_neg_sum ht hx, sum_mul_vilenkinChar_eq_of_mem_sdiff ht hx]
  let g : ℕ → ℂ := fun s ↦ ∑ d ∈ Finset.range (m s),
    (if s = t then (d : ℂ) * vilenkinRademacher m s x ^ d else vilenkinRademacher m s x ^ d)
  change -((vilenkinModulus m t : ℂ) * ∏ s ∈ Finset.range A, g s) = _
  have ht_mem : t ∈ Finset.range A := Finset.mem_range.mpr ht
  rw [← Finset.mul_prod_erase (Finset.range A) g ht_mem]
  have hgt : g t = -(m t : ℂ) / (1 - vilenkinRademacher m t x) := by
    dsimp only [g]; simp only [↓reduceIte]; exact sum_range_mul_vilenkinRademacher_pow hxt
  have herase : ∏ s ∈ (Finset.range A).erase t, g s =
      ∏ s ∈ (Finset.range A).erase t, (m s : ℂ) := Finset.prod_congr rfl fun s hs ↦ by
    have hst : s ≠ t := (Finset.mem_erase.mp hs).1
    have hsA : s < A := Finset.mem_range.mp (Finset.mem_erase.mp hs).2
    have hxs : x s = 0 := by
      rw [mem_vilenkinInterval.mp hxA s hsA, nsmul_vilenkinBasisElem_of_ne m _ hst]
    dsimp only [g]; simp only [hst, ↓reduceIte]
    rw [sum_range_vilenkinRademacher_pow, ite_eq_left hxs]
  have hprod_m : (m t : ℂ) * ∏ s ∈ (Finset.range A).erase t, (m s : ℂ) =
      (vilenkinModulus m A : ℂ) := by
    rw [Finset.mul_prod_erase (Finset.range A) (fun s ↦ (m s : ℂ)) ht_mem,
      ← Nat.cast_prod, ← vilenkinModulus_eq_prod]
  have hsub : 1 - vilenkinRademacher m t x ≠ 0 :=
    sub_ne_zero.mpr (by rw [ne_eq, eq_comm, vilenkinRademacher_eq_one_iff]; exact hxt)
  rw [hgt, herase]
  calc -((vilenkinModulus m t : ℂ) *
          (-(m t : ℂ) / (1 - vilenkinRademacher m t x) *
            ∏ s ∈ (Finset.range A).erase t, (m s : ℂ)))
      = ((m t : ℂ) * ∏ s ∈ (Finset.range A).erase t, (m s : ℂ)) *
          ((vilenkinModulus m t : ℂ) / (1 - vilenkinRademacher m t x)) := by field_simp [hsub]
    _ = (vilenkinModulus m A : ℂ) *
          ((vilenkinModulus m t : ℂ) / (1 - vilenkinRademacher m t x)) := by rw [hprod_m]

/-- Outside `I_A(x_t • e_t)` inside `I_t \ I_{t + 1}` (`t < A`), Gát's formula gives
`K_{M_A}(x) = 0`. -/
theorem vilenkinFejerKernel_vilenkinModulus_of_mem_sdiff_of_notMem
    {m : ℕ → ℕ} [∀ k, NeZero (m k)] {A t : ℕ} {x : VilenkinGroup m} (ht : t < A)
    (hx : x ∈ vilenkinZeroInterval m t \ vilenkinZeroInterval m (t + 1))
    (hxA : x ∉ vilenkinInterval m A (((x t).val : ℕ) • vilenkinBasisElem m t)) :
    vilenkinFejerKernel m (vilenkinModulus m A) x = 0 := by
  have hMA : (vilenkinModulus m A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (vilenkinModulus_pos m A).ne'
  apply mul_left_cancel₀ hMA
  rw [fejerKernel_vilenkinModulus_mul_eq_neg_sum ht hx,
    sum_mul_vilenkinChar_eq_of_mem_sdiff ht hx, mul_zero]
  rw [mem_vilenkinInterval] at hxA; push Not at hxA
  obtain ⟨s, hsA, hxs_ne⟩ := hxA
  have hst : s ≠ t := fun h ↦ by
    subst h; exact hxs_ne (by rw [nsmul_vilenkinBasisElem_self, ZMod.natCast_zmod_val])
  have hxs0 : x s ≠ 0 := by rwa [nsmul_vilenkinBasisElem_of_ne m _ hst] at hxs_ne
  have hprod0 : ∏ u ∈ Finset.range A, ∑ d ∈ Finset.range (m u),
      (if u = t then (d : ℂ) * vilenkinRademacher m u x ^ d
        else vilenkinRademacher m u x ^ d) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hsA) ?_
    simp only [hst, ↓reduceIte]; rw [sum_range_vilenkinRademacher_pow, ite_eq_right hxs0]
  rw [hprod0, mul_zero, neg_zero]

/-- Combined shell form of Gát's evaluation of `K_{M_A}` on `I_t \ I_{t + 1}` (`t < A`). -/
theorem vilenkinFejerKernel_vilenkinModulus_of_mem_sdiff
    {m : ℕ → ℕ} [∀ k, NeZero (m k)] {A t : ℕ} {x : VilenkinGroup m} (ht : t < A)
    (hx : x ∈ vilenkinZeroInterval m t \ vilenkinZeroInterval m (t + 1)) :
    vilenkinFejerKernel m (vilenkinModulus m A) x =
      @ite ℂ (x ∈ vilenkinInterval m A (((x t).val : ℕ) • vilenkinBasisElem m t))
        (Classical.propDecidable _)
        ((vilenkinModulus m t : ℂ) / (1 - vilenkinRademacher m t x)) 0 := by
  classical
  split_ifs with hxA
  · exact vilenkinFejerKernel_vilenkinModulus_of_mem_sdiff_of_mem ht hx hxA
  · exact vilenkinFejerKernel_vilenkinModulus_of_mem_sdiff_of_notMem ht hx hxA

/-- Walsh–Paley specialization of Gát's formula on `I_A`: `K_{2^A}(x) = (2^A + 1) / 2`. -/
theorem walshPaley_vilenkinFejerKernel_two_pow_of_mem_vilenkinZeroInterval
    {A : ℕ} {x : VilenkinGroup (fun _ : ℕ ↦ 2)}
    (hx : x ∈ vilenkinZeroInterval (fun _ : ℕ ↦ 2) A) :
    vilenkinFejerKernel (fun _ : ℕ ↦ 2) (2 ^ A) x = ((2 : ℂ) ^ A + 1) / 2 := by
  rw [← walshPaley_vilenkinModulus A,
    vilenkinFejerKernel_vilenkinModulus_of_mem_vilenkinZeroInterval hx,
    walshPaley_vilenkinModulus, Nat.cast_pow, Nat.cast_ofNat]

/-- Walsh–Paley specialization of Gát's formula on `I_t \ I_{t + 1}` (`t < A`):
`K_{2^A}(x) = 2^{t - 1}` on `I_A(e_t)` and `0` otherwise. -/
theorem walshPaley_vilenkinFejerKernel_two_pow_of_mem_sdiff
    {A t : ℕ} {x : VilenkinGroup (fun _ : ℕ ↦ 2)} (ht : t < A)
    (hx : x ∈ vilenkinZeroInterval (fun _ : ℕ ↦ 2) t \
      vilenkinZeroInterval (fun _ : ℕ ↦ 2) (t + 1)) :
    vilenkinFejerKernel (fun _ : ℕ ↦ 2) (2 ^ A) x =
      @ite ℂ (x ∈ vilenkinInterval (fun _ : ℕ ↦ 2) A (vilenkinBasisElem (fun _ : ℕ ↦ 2) t))
        (Classical.propDecidable _) ((2 : ℂ) ^ ((t : ℤ) - 1)) 0 := by
  classical
  have hxt : x t ≠ 0 := coord_ne_zero_of_mem_sdiff hx
  have hval : (x t).val = 1 := by
    have hlt : (x t).val < 2 := ZMod.val_lt (x t)
    have hpos : 0 < (x t).val := Nat.pos_of_ne_zero fun h0 ↦ hxt ((ZMod.val_eq_zero _).mp h0)
    omega
  rw [← walshPaley_vilenkinModulus A, vilenkinFejerKernel_vilenkinModulus_of_mem_sdiff ht hx,
    hval, one_smul]
  split_ifs with hxA
  · have hrad : vilenkinRademacher (fun _ : ℕ ↦ 2) t x = -1 := by
      rw [vilenkinRademacher_def, hval]
      have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) =
          Real.pi * Complex.I := by push_cast; ring
      rw [hexp, Complex.exp_pi_mul_I]
    rw [walshPaley_vilenkinModulus, Nat.cast_pow, Nat.cast_ofNat, hrad, sub_neg_eq_add,
      show (1 : ℂ) + 1 = 2 by norm_num, zpow_sub₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_natCast,
      zpow_one]
  · rfl

/-! ### 3. Master Block Decomposition and Uniform $L^1$ Bound for Fejér Kernels -/

private lemma sum_range_eq_sum_range_upperTail_add {α : Type*} [AddCommMonoid α]
    (m : ℕ → ℕ) (n : ℕ) (g : ℕ → α) (s : ℕ) :
    ∑ k ∈ Finset.range n, g k =
      ∑ k ∈ Finset.range (vilenkinUpperTail m n s), g k +
        ∑ A ∈ Finset.range s,
          ∑ k ∈ Finset.Ico (vilenkinUpperTail m n (A + 1)) (vilenkinUpperTail m n A), g k := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hle : vilenkinUpperTail m n (s + 1) ≤ vilenkinUpperTail m n s := by
      rw [vilenkinUpperTail_eq_succ_add m n s]; omega
    rw [ih, ← Finset.sum_range_add_sum_Ico g hle, Finset.sum_range_succ]; abel

private lemma sum_range_mul_eq_sum_sum_fejer {α : Type*} [AddCommMonoid α]
    (q M : ℕ) (g : ℕ → α) :
    ∑ t ∈ Finset.range (q * M), g t =
      ∑ d ∈ Finset.range q, ∑ rem ∈ Finset.range M, g (d * M + rem) := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Master mixed-radix block decomposition of `n * K_n(x)` whenever `n < vilenkinModulus m r`. -/
theorem vilenkinFejerKernel_mul_natCast_eq_sum {m : ℕ → ℕ} [∀ k, NeZero (m k)]
    {n r : ℕ} (hn : n < vilenkinModulus m r) (x : VilenkinGroup m) :
    (n : ℂ) * vilenkinFejerKernel m n x =
      ∑ A ∈ Finset.range r, ∑ q ∈ Finset.range (vilenkinDigit m n A),
        ((vilenkinModulus m A : ℂ) *
            vilenkinDirichletKernel m
              (vilenkinUpperTail m n (A + 1) + q * vilenkinModulus m A) x +
          vilenkinChar m (vilenkinUpperTail m n (A + 1) + q * vilenkinModulus m A) x *
            (vilenkinModulus m A : ℂ) * vilenkinFejerKernel m (vilenkinModulus m A) x) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    rw [vilenkinFejerKernel_def, ← mul_assoc, mul_inv_cancel₀ hnc, one_mul,
      sum_range_eq_sum_range_upperTail_add m n (fun k ↦ vilenkinDirichletKernel m (k + 1) x) r,
      vilenkinUpperTail_eq_zero_of_lt hn, Finset.range_zero, Finset.sum_empty, zero_add]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [vilenkinUpperTail_eq_succ_add m n A, Finset.sum_Ico_eq_sum_range,
      Nat.add_sub_cancel_left, sum_range_mul_eq_sum_sum_fejer]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    set Q := vilenkinUpperTail m n (A + 1) + q * vilenkinModulus m A
    have hQ_dvd : vilenkinModulus m A ∣ Q :=
      dvd_add ((vilenkinModulus_dvd_vilenkinModulus m (Nat.le_succ A)).trans
        (vilenkinModulus_dvd_vilenkinUpperTail m n (A + 1))) (dvd_mul_left _ q)
    have hMA : (vilenkinModulus m A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (vilenkinModulus_pos m A).ne'
    have hblock : ∑ rem ∈ Finset.range (vilenkinModulus m A),
          vilenkinDirichletKernel m
            (vilenkinUpperTail m n (A + 1) + (q * vilenkinModulus m A + rem) + 1) x =
        ∑ rem ∈ Finset.range (vilenkinModulus m A),
          (vilenkinDirichletKernel m Q x +
            vilenkinChar m Q x * vilenkinDirichletKernel m (rem + 1) x) :=
      Finset.sum_congr rfl fun rem hrem ↦ by
        rw [show vilenkinUpperTail m n (A + 1) + (q * vilenkinModulus m A + rem) + 1 =
            Q + (rem + 1) by dsimp only [Q]; omega]
        exact vilenkinDirichletKernel_add_of_dvd_of_le hQ_dvd
          (Nat.succ_le_of_lt (Finset.mem_range.mp hrem)) x
    rw [hblock, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum, vilenkinFejerKernel_def, mul_assoc (vilenkinChar m Q x),
      ← mul_assoc (vilenkinModulus m A : ℂ), mul_inv_cancel₀ hMA, one_mul]

/-- Exact chord-length formula `‖1 - r_k(x)‖ = 2 * sin(π * x_k / m_k)`. -/
theorem norm_one_sub_vilenkinRademacher {m : ℕ → ℕ} [∀ k, NeZero (m k)]
    (k : ℕ) (x : VilenkinGroup m) :
    ‖1 - vilenkinRademacher m k x‖ =
      2 * Real.sin (Real.pi * ((x k).val : ℝ) / (m k : ℝ)) := by
  set α : ℝ := Real.pi * ((x k).val : ℝ) / (m k : ℝ)
  have hexp : vilenkinRademacher m k x = Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) := by
    rw [vilenkinRademacher_def]; congr 1; dsimp only [α]; push_cast; ring
  have hsq : ‖1 - vilenkinRademacher m k x‖ ^ 2 = (2 * Real.sin α) ^ 2 := by
    rw [hexp, Complex.exp_ofReal_mul_I, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_zero, add_zero, Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im,
      zero_add, zero_sub]
    nlinarith [Real.cos_sq_add_sin_sq (2 * α), Real.cos_two_mul α, Real.cos_sq_add_sin_sq α]
  have hα0 : 0 ≤ α := by positivity
  have hαpi : α ≤ Real.pi := by
    dsimp only [α]
    have hlt : ((x k).val : ℝ) ≤ (m k : ℝ) := by exact_mod_cast (ZMod.val_lt (x k)).le
    have hmpos : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (NeZero.pos (m k))
    rw [div_le_iff₀ hmpos]
    exact mul_le_mul_of_nonneg_left hlt Real.pi_pos.le
  exact (sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi hα0 hαpi))).mp hsq

private lemma two_div_le_sin_pi_mul_div {c M B : ℕ} (hc : 1 ≤ c) (h2c : 2 * c ≤ M)
    (hM : 2 ≤ M) (hMB : M ≤ B) :
    2 / (B : ℝ) ≤ Real.sin (Real.pi * (c : ℝ) / (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have h1 : 0 ≤ Real.pi * (c : ℝ) / (M : ℝ) := by positivity
  have h2 : Real.pi * (c : ℝ) / (M : ℝ) ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hM_pos two_pos]
    have : 2 * (c : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2c
    nlinarith [Real.pi_pos]
  have hjord := Real.mul_le_sin h1 h2
  have hsimp : 2 / Real.pi * (Real.pi * (c : ℝ) / (M : ℝ)) = 2 * (c : ℝ) / (M : ℝ) := by
    field_simp [Real.pi_pos.ne']
  rw [hsimp] at hjord
  calc 2 / (B : ℝ) ≤ 2 / (M : ℝ) :=
        div_le_div_of_nonneg_left zero_le_two hM_pos (by exact_mod_cast hMB)
    _ ≤ 2 * (c : ℝ) / (M : ℝ) := by
        gcongr; have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
        linarith
    _ ≤ Real.sin (Real.pi * (c : ℝ) / (M : ℝ)) := hjord

/-- Root-of-unity lower bound `4 / B ≤ ‖1 - r_k(x)‖` whenever `m` is bounded by `B` and
`x k ≠ 0`. -/
theorem four_div_le_norm_one_sub_vilenkinRademacher {m : ℕ → ℕ} {B : ℕ}
    (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B) {k : ℕ} {x : VilenkinGroup m} (hx : x k ≠ 0) :
    4 / (B : ℝ) ≤ ‖1 - vilenkinRademacher m k x‖ := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  rw [norm_one_sub_vilenkinRademacher]
  set a : ℕ := (x k).val
  set M : ℕ := m k
  have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦ hx ((ZMod.val_eq_zero _).mp h0)
  have ha_lt : a < M := ZMod.val_lt (x k)
  have h4 : 4 / (B : ℝ) = 2 * (2 / (B : ℝ)) := by ring
  rw [h4]
  rcases le_or_gt (2 * a) M with hhalf | hhalf
  · exact mul_le_mul_of_nonneg_left (two_div_le_sin_pi_mul_div ha_pos hhalf (hm k) (hB k))
      zero_le_two
  · set b : ℕ := M - a
    have hab : (a : ℝ) + (b : ℝ) = (M : ℝ) := by exact_mod_cast Nat.add_sub_of_le ha_lt.le
    have hM_ne : (M : ℝ) ≠ 0 := by have := hm k; positivity
    have hsub_pi : Real.pi * (a : ℝ) / (M : ℝ) = Real.pi - Real.pi * (b : ℝ) / (M : ℝ) := by
      field_simp [hM_ne]; nlinarith [Real.pi_pos]
    rw [hsub_pi, Real.sin_pi_sub]
    exact mul_le_mul_of_nonneg_left
      (two_div_le_sin_pi_mul_div (by omega) (by omega) (hm k) (hB k)) zero_le_two

private lemma norm_vilenkinFejerKernel_le_natCast (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    ‖vilenkinFejerKernel m n x‖ ≤ (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [vilenkinFejerKernel_def, norm_mul, norm_inv, Complex.norm_natCast]
    have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hsum : ‖∑ k ∈ Finset.range n, vilenkinDirichletKernel m (k + 1) x‖ ≤ (n : ℝ) * (n : ℝ) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (n : ℝ)) fun k hk ↦
        (norm_vilenkinDirichletKernel_le m (k + 1) x).trans
          (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans_eq (by simp))
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans_eq
      (inv_mul_cancel_left₀ hpos.ne' _)

/-- Every Vilenkin–Fejér kernel `vilenkinFejerKernel m n` is integrable with respect to
`vilenkinMeasure m`. -/
theorem integrable_vilenkinFejerKernel {m : ℕ → ℕ} [∀ k, NeZero (m k)] (n : ℕ) :
    Integrable (vilenkinFejerKernel m n) (vilenkinMeasure m) :=
  Integrable.of_bound (measurable_vilenkinFejerKernel m n).aestronglyMeasurable (n : ℝ)
    (Eventually.of_forall (norm_vilenkinFejerKernel_le_natCast m n))

private lemma measurable_sub_left_vilenkin {m : ℕ → ℕ} (x : VilenkinGroup m) :
    Measurable (fun t : VilenkinGroup m ↦ x - t) :=
  Measurable.of_eval fun j ↦
    (Measurable.of_discrete (f := fun u : ZMod (m j) ↦ x j - u)).comp (measurable_pi_apply j)

private lemma integrable_vilenkinFejerKernel_sub {m : ℕ → ℕ} [∀ k, NeZero (m k)]
    (n : ℕ) (x : VilenkinGroup m) :
    Integrable (fun t ↦ vilenkinFejerKernel m n (x - t)) (vilenkinMeasure m) :=
  Integrable.of_bound
    ((measurable_vilenkinFejerKernel m n).comp
      (measurable_sub_left_vilenkin x)).aestronglyMeasurable (n : ℝ)
    (Eventually.of_forall fun t ↦ norm_vilenkinFejerKernel_le_natCast m n (x - t))

private lemma integral_eq_setIntegral_zeroInterval_add_sum_sdiff {m : ℕ → ℕ}
    {g : VilenkinGroup m → ℝ} (hg : Integrable g (vilenkinMeasure m)) (N : ℕ) :
    ∫ x, g x ∂(vilenkinMeasure m) =
      (∫ x in vilenkinZeroInterval m N, g x ∂(vilenkinMeasure m)) +
        ∑ t ∈ Finset.range N,
          ∫ x in vilenkinZeroInterval m t \ vilenkinZeroInterval m (t + 1),
            g x ∂(vilenkinMeasure m) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit :=
      (Set.union_sdiff_cancel (vilenkinZeroInterval_subset_of_le (m := m) (Nat.le_succ N))).symm
    have hmeas_diff := (measurableSet_vilenkinZeroInterval m N).diff
      (measurableSet_vilenkinZeroInterval m (N + 1))
    have hunion : ∫ x in vilenkinZeroInterval m N, g x ∂(vilenkinMeasure m) =
        (∫ x in vilenkinZeroInterval m (N + 1), g x ∂(vilenkinMeasure m)) +
          ∫ x in vilenkinZeroInterval m N \ vilenkinZeroInterval m (N + 1),
            g x ∂(vilenkinMeasure m) := by
      conv_lhs => rw [hsplit]
      exact setIntegral_union disjoint_sdiff_self_right hmeas_diff hg.integrableOn hg.integrableOn
    rw [ih, hunion, Finset.sum_range_succ]; ring

private lemma sum_range_half_pow_sub_eq (A : ℕ) :
    ∑ t ∈ Finset.range A, ((1 / 2 : ℝ) ^ (A - t)) = 1 - (1 / 2 : ℝ) ^ A := by
  induction A with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]; rw [ih]; ring

private lemma sum_range_half_pow_sub_le_one (A : ℕ) :
    ∑ t ∈ Finset.range A, ((1 / 2 : ℝ) ^ (A - t)) ≤ 1 := by
  rw [sum_range_half_pow_sub_eq]; have h0 : 0 ≤ (1 / 2 : ℝ) ^ A := by positivity
  linarith

private lemma measureReal_vilenkinInterval {m : ℕ → ℕ} [∀ k, NeZero (m k)]
    (A : ℕ) (z : VilenkinGroup m) :
    (vilenkinMeasure m).real (vilenkinInterval m A z) = (vilenkinModulus m A : ℝ)⁻¹ := by
  rw [Measure.real, vilenkinMeasure_vilenkinInterval, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma measureReal_vilenkinZeroInterval {m : ℕ → ℕ} [∀ k, NeZero (m k)] (A : ℕ) :
    (vilenkinMeasure m).real (vilenkinZeroInterval m A) = (vilenkinModulus m A : ℝ)⁻¹ :=
  measureReal_vilenkinInterval A 0

private lemma setIntegral_zeroInterval_le_inv_mul {m : ℕ → ℕ} [∀ k, NeZero (m k)]
    {f : VilenkinGroup m → ℝ} (hf : Integrable f (vilenkinMeasure m)) (N : ℕ) {C : ℝ}
    (hpt : ∀ x ∈ vilenkinZeroInterval m N, f x ≤ C) :
    ∫ x in vilenkinZeroInterval m N, f x ∂(vilenkinMeasure m) ≤
      (vilenkinModulus m N : ℝ)⁻¹ * C := by
  calc ∫ x in vilenkinZeroInterval m N, f x ∂(vilenkinMeasure m)
      ≤ ∫ _x in vilenkinZeroInterval m N, C ∂(vilenkinMeasure m) :=
        setIntegral_mono_on hf.integrableOn (integrable_const C).integrableOn
          (measurableSet_vilenkinZeroInterval m N) hpt
    _ = (vilenkinModulus m N : ℝ)⁻¹ * C := by
        rw [setIntegral_const, measureReal_vilenkinZeroInterval, smul_eq_mul]

private lemma norm_fejer_modulus_of_mem_zeroInterval {m : ℕ → ℕ} [∀ k, NeZero (m k)]
    {A : ℕ} {x : VilenkinGroup m} (hx : x ∈ vilenkinZeroInterval m A) :
    ‖vilenkinFejerKernel m (vilenkinModulus m A) x‖ = ((vilenkinModulus m A : ℝ) + 1) / 2 := by
  have hMA0 : (0 : ℝ) ≤ (vilenkinModulus m A : ℝ) := Nat.cast_nonneg _
  rw [vilenkinFejerKernel_vilenkinModulus_of_mem_vilenkinZeroInterval hx]
  have hcast : (((vilenkinModulus m A : ℂ) + 1) / 2) =
      ((((vilenkinModulus m A : ℝ) + 1) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

private lemma modulus_mul_inv_le_half_pow {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {t A : ℕ}
    (htA : t ≤ A) :
    (vilenkinModulus m t : ℝ) ≤ (vilenkinModulus m A : ℝ) * ((1 / 2 : ℝ) ^ (A - t)) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (A - t) := by positivity
  have h2pow : (2 : ℝ) ^ (A - t) * (vilenkinModulus m t : ℝ) ≤ (vilenkinModulus m A : ℝ) := by
    exact_mod_cast two_pow_sub_mul_vilenkinModulus_le hm htA
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpow_pos]
  linarith

private lemma norm_fejer_modulus_le_indicator_of_mem_sdiff {m : ℕ → ℕ} {B : ℕ}
    (hm : ∀ j, 2 ≤ m j) (hB : ∀ j, m j ≤ B) {A k xk : ℕ} (hkA : k < A)
    {y : VilenkinGroup m} (hy : y ∈ vilenkinZeroInterval m k \ vilenkinZeroInterval m (k + 1))
    (hyk : (y k).val = xk) :
    ‖vilenkinFejerKernel m (vilenkinModulus m A) y‖ ≤
      (vilenkinInterval m A ((xk : ℕ) • vilenkinBasisElem m k)).indicator
        (fun _ ↦ (B : ℝ) / 4 * (vilenkinModulus m k : ℝ)) y := by
  classical
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  have hB_pos : (0 : ℝ) < (B : ℝ) := by have : 2 ≤ B := (hm 0).trans (hB 0); positivity
  rw [vilenkinFejerKernel_vilenkinModulus_of_mem_sdiff hkA hy, hyk]
  by_cases hyA : y ∈ vilenkinInterval m A ((xk : ℕ) • vilenkinBasisElem m k)
  · rw [ite_eq_left hyA, Set.indicator_of_mem hyA, norm_div, Complex.norm_natCast]
    have hrad := four_div_le_norm_one_sub_vilenkinRademacher hm hB (coord_ne_zero_of_mem_sdiff hy)
    have h4B : (0 : ℝ) < 4 / (B : ℝ) := by positivity
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) h4B hrad).trans_eq
      (by field_simp [hB_pos.ne'])
  · rw [ite_eq_right hyA, Set.indicator_of_notMem hyA, norm_zero]

/-- Uniform $L^1(G_m)$ bound `∫ x, ‖K_{M_A}(x)‖ ∂μ ≤ B^2 / 4 + 1 / 2` at generalized moduli. -/
theorem integral_norm_vilenkinFejerKernel_vilenkinModulus_le {m : ℕ → ℕ} {B : ℕ}
    (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B) (A : ℕ) :
    ∫ x, ‖vilenkinFejerKernel m (vilenkinModulus m A) x‖ ∂(vilenkinMeasure m) ≤
      (B : ℝ) ^ 2 / 4 + 1 / 2 := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  have hint := (integrable_vilenkinFejerKernel (m := m) (vilenkinModulus m A)).norm
  rw [integral_eq_setIntegral_zeroInterval_add_sum_sdiff hint A]
  have hIA : ∫ x in vilenkinZeroInterval m A,
      ‖vilenkinFejerKernel m (vilenkinModulus m A) x‖ ∂(vilenkinMeasure m) ≤
      1 / 2 + 1 / 2 * ((1 / 2 : ℝ) ^ A) := by
    have hMA_pos : (0 : ℝ) < (vilenkinModulus m A : ℝ) :=
      Nat.cast_pos.mpr (vilenkinModulus_pos m A)
    have h2pow : (2 : ℝ) ^ A ≤ (vilenkinModulus m A : ℝ) := by
      exact_mod_cast two_pow_le_vilenkinModulus hm A
    have hinv_le : (vilenkinModulus m A : ℝ)⁻¹ ≤ (1 / 2 : ℝ) ^ A := by
      rw [one_div, inv_pow]
      exact inv_anti₀ (by positivity) h2pow
    refine (setIntegral_zeroInterval_le_inv_mul hint A fun x hx ↦
      (norm_fejer_modulus_of_mem_zeroInterval hx).le).trans ?_
    have hsplit : (vilenkinModulus m A : ℝ)⁻¹ * (((vilenkinModulus m A : ℝ) + 1) / 2) =
        1 / 2 + 1 / 2 * (vilenkinModulus m A : ℝ)⁻¹ := by
      field_simp [hMA_pos.ne']
    rw [hsplit]; linarith
  have hshell : ∀ t ∈ Finset.range A,
      ∫ x in vilenkinZeroInterval m t \ vilenkinZeroInterval m (t + 1),
        ‖vilenkinFejerKernel m (vilenkinModulus m A) x‖ ∂(vilenkinMeasure m) ≤
      (B : ℝ) ^ 2 / 4 * ((1 / 2 : ℝ) ^ (A - t)) := by
    intro t ht_mem
    have ht : t < A := Finset.mem_range.mp ht_mem
    have hB_pos : (0 : ℝ) < (B : ℝ) := by have : 2 ≤ B := (hm 0).trans (hB 0); positivity
    set c : ℝ := (B : ℝ) / 4 * (vilenkinModulus m t : ℝ)
    have hc0 : 0 ≤ c := by positivity
    let maj : VilenkinGroup m → ℝ := fun x ↦ ∑ u ∈ Finset.Ico 1 (m t),
      (vilenkinInterval m A ((u : ℕ) • vilenkinBasisElem m t)).indicator (fun _ ↦ c) x
    have hmaj_int : Integrable maj (vilenkinMeasure m) := integrable_finsetSum _ fun u _ ↦
      (integrable_const c).indicator (measurableSet_vilenkinInterval m A _)
    have hpt : ∀ x ∈ vilenkinZeroInterval m t \ vilenkinZeroInterval m (t + 1),
        ‖vilenkinFejerKernel m (vilenkinModulus m A) x‖ ≤ maj x := fun x hx ↦ by
      have hxt : x t ≠ 0 := coord_ne_zero_of_mem_sdiff hx
      have hu_mem : (x t).val ∈ Finset.Ico 1 (m t) := Finset.mem_Ico.mpr
        ⟨Nat.pos_of_ne_zero fun h0 ↦ hxt ((ZMod.val_eq_zero _).mp h0), ZMod.val_lt (x t)⟩
      exact (norm_fejer_modulus_le_indicator_of_mem_sdiff hm hB ht hx rfl).trans
        (Finset.single_le_sum
          (f := fun u ↦ (vilenkinInterval m A ((u : ℕ) • vilenkinBasisElem m t)).indicator
            (fun _ ↦ c) x)
          (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ hc0) x) hu_mem)
    have hmeas_sdiff := (measurableSet_vilenkinZeroInterval m t).diff
      (measurableSet_vilenkinZeroInterval m (t + 1))
    have step1 := (setIntegral_mono_on hint.integrableOn hmaj_int.integrableOn
      hmeas_sdiff hpt).trans (setIntegral_le_integral hmaj_int (Eventually.of_forall fun x ↦
        Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ hc0) x))
    have step2 : ∫ x, maj x ∂(vilenkinMeasure m) =
        ((m t - 1 : ℕ) : ℝ) * (c * (vilenkinModulus m A : ℝ)⁻¹) := by
      dsimp only [maj]
      rw [integral_finsetSum _ fun _ _ ↦
        (integrable_const c).indicator (measurableSet_vilenkinInterval m A _)]
      have heval : ∀ u ∈ Finset.Ico 1 (m t),
          ∫ x, (vilenkinInterval m A ((u : ℕ) • vilenkinBasisElem m t)).indicator (fun _ ↦ c) x
            ∂(vilenkinMeasure m) = c * (vilenkinModulus m A : ℝ)⁻¹ := fun _ _ ↦ by
        rw [integral_indicator (measurableSet_vilenkinInterval m A _), setIntegral_const,
          measureReal_vilenkinInterval, smul_eq_mul, mul_comm]
      rw [Finset.sum_congr rfl heval, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hmt_le : ((m t - 1 : ℕ) : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast (Nat.sub_le (m t) 1).trans (hB t)
    have hMA_pos : (0 : ℝ) < (vilenkinModulus m A : ℝ) :=
      Nat.cast_pos.mpr (vilenkinModulus_pos m A)
    have hratio : (vilenkinModulus m t : ℝ) * (vilenkinModulus m A : ℝ)⁻¹ ≤
        (1 / 2 : ℝ) ^ (A - t) := by
      rw [← div_eq_mul_inv, div_le_iff₀ hMA_pos, mul_comm]
      exact modulus_mul_inv_le_half_pow hm ht.le
    refine step1.trans ?_
    rw [step2]
    calc ((m t - 1 : ℕ) : ℝ) * (c * (vilenkinModulus m A : ℝ)⁻¹)
        ≤ (B : ℝ) * (c * (vilenkinModulus m A : ℝ)⁻¹) := by gcongr
      _ = (B : ℝ) ^ 2 / 4 * ((vilenkinModulus m t : ℝ) * (vilenkinModulus m A : ℝ)⁻¹) := by
          dsimp only [c]; ring
      _ ≤ (B : ℝ) ^ 2 / 4 * ((1 / 2 : ℝ) ^ (A - t)) := by gcongr
  have hsum_shells : ∑ t ∈ Finset.range A,
      ∫ x in vilenkinZeroInterval m t \ vilenkinZeroInterval m (t + 1),
        ‖vilenkinFejerKernel m (vilenkinModulus m A) x‖ ∂(vilenkinMeasure m) ≤
      (B : ℝ) ^ 2 / 4 * (1 - (1 / 2 : ℝ) ^ A) := by
    calc ∑ t ∈ Finset.range A, _
        ≤ ∑ t ∈ Finset.range A, ((B : ℝ) ^ 2 / 4 * ((1 / 2 : ℝ) ^ (A - t))) :=
          Finset.sum_le_sum hshell
      _ = (B : ℝ) ^ 2 / 4 * ∑ t ∈ Finset.range A, ((1 / 2 : ℝ) ^ (A - t)) := by
          rw [← Finset.mul_sum]
      _ = (B : ℝ) ^ 2 / 4 * (1 - (1 / 2 : ℝ) ^ A) := by rw [sum_range_half_pow_sub_eq]
  have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (hm 0).trans (hB 0)
  have hBsq : (4 : ℝ) ≤ (B : ℝ) ^ 2 := by nlinarith
  have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ A := by positivity
  have hdom : (1 / 2 : ℝ) * (1 / 2) ^ A ≤ (B : ℝ) ^ 2 / 4 * (1 / 2) ^ A := by nlinarith
  linarith

private lemma exists_vilenkinModulus_le_and_lt_succ {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ L : ℕ, vilenkinModulus m L ≤ n ∧ n < vilenkinModulus m (L + 1) := by
  classical
  let S := (Finset.range (n + 1)).filter (fun k ↦ n < vilenkinModulus m k)
  have hS_ne : S.Nonempty := ⟨n, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self n),
      Nat.lt_two_pow_self.trans_le (two_pow_le_vilenkinModulus hm n)⟩⟩
  set N := S.min' hS_ne
  have hN_mem : N ∈ S := Finset.min'_mem S hS_ne
  have hN_lt : n < vilenkinModulus m N := (Finset.mem_filter.mp hN_mem).2
  have hN_le_n : N ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hN_mem).1)
  have hN_pos : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, vilenkinModulus_zero] at hN_lt; omega
  refine ⟨N - 1, ?_, by rwa [Nat.sub_add_cancel hN_pos]⟩
  by_contra hlt; push Not at hlt
  have hmin := Finset.min'_le S (N - 1)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩)
  omega

private lemma sum_Ico_digit_mul_modulus_le {m : ℕ → ℕ} [∀ j, NeZero (m j)] {B : ℕ}
    (hB : ∀ j, m j ≤ B) (n : ℕ) {a b : ℕ} (hab : a ≤ b + 1) :
    ∑ A ∈ Finset.Ico a (b + 1), (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) ≤
      (B : ℝ) * (vilenkinModulus m b : ℝ) := by
  have hnat : ∑ A ∈ Finset.Ico a (b + 1), vilenkinDigit m n A * vilenkinModulus m A ≤
      B * vilenkinModulus m b := by
    have hsub : ∑ A ∈ Finset.Ico a (b + 1), vilenkinDigit m n A * vilenkinModulus m A ≤
        ∑ A ∈ Finset.range (b + 1), vilenkinDigit m n A * vilenkinModulus m A := by
      rw [← Finset.sum_range_add_sum_Ico _ hab]; omega
    refine hsub.trans ?_
    rw [sum_vilenkinDigit_mul_vilenkinModulus_eq_mod]
    exact (Nat.mod_lt n (vilenkinModulus_pos m (b + 1))).le.trans (vilenkinModulus_succ_le hB b)
  exact_mod_cast hnat

private lemma norm_vilenkinDirichletKernel_le_of_notMem {m : ℕ → ℕ} [∀ k, NeZero (m k)]
    {t : ℕ} {x : VilenkinGroup m} (hx : x ∉ vilenkinZeroInterval m (t + 1)) (P : ℕ) :
    ‖vilenkinDirichletKernel m P x‖ ≤ (vilenkinModulus m (t + 1) : ℝ) := by
  set q := P / vilenkinModulus m (t + 1)
  set rem := P % vilenkinModulus m (t + 1)
  have hP : P = q * vilenkinModulus m (t + 1) + rem := by
    dsimp only [q, rem]; rw [mul_comm, Nat.div_add_mod]
  have hrem : rem ≤ vilenkinModulus m (t + 1) :=
    (Nat.mod_lt P (vilenkinModulus_pos m (t + 1))).le
  rw [hP, vilenkinDirichletKernel_add_of_dvd_of_le (dvd_mul_left _ q) hrem x,
    vilenkinDirichletKernel_mul_eq_zero_of_notMem (dvd_mul_left _ q) hx,
    zero_add, norm_mul, norm_vilenkinChar, one_mul]
  exact (norm_vilenkinDirichletKernel_le m rem x).trans (by exact_mod_cast hrem)

private lemma sum_dirichlet_blocks_le_of_mem_sdiff {m : ℕ → ℕ} {B : ℕ}
    (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B) {r t : ℕ} (htr : t < r) (n : ℕ)
    {x : VilenkinGroup m}
    (hx : x ∈ vilenkinZeroInterval m t \ vilenkinZeroInterval m (t + 1)) :
    ∑ A ∈ Finset.range r, ∑ q ∈ Finset.range (vilenkinDigit m n A),
      (vilenkinModulus m A : ℝ) *
        ‖vilenkinDirichletKernel m
          (vilenkinUpperTail m n (A + 1) + q * vilenkinModulus m A) x‖ ≤
      (B : ℝ) ^ 2 * (vilenkinModulus m t : ℝ) ^ 2 := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt htr)]
  have htail0 : ∑ A ∈ Finset.Ico (t + 1) r, ∑ q ∈ Finset.range (vilenkinDigit m n A),
      (vilenkinModulus m A : ℝ) *
        ‖vilenkinDirichletKernel m
          (vilenkinUpperTail m n (A + 1) + q * vilenkinModulus m A) x‖ = 0 :=
    Finset.sum_eq_zero fun A hA ↦ Finset.sum_eq_zero fun q _ ↦ by
      have hxA : x ∉ vilenkinZeroInterval m A := fun hmem ↦
        hx.2 (vilenkinZeroInterval_subset_of_le (Finset.mem_Ico.mp hA).1 hmem)
      have hdvd := dvd_add ((vilenkinModulus_dvd_vilenkinModulus m (Nat.le_succ A)).trans
        (vilenkinModulus_dvd_vilenkinUpperTail m n (A + 1))) (dvd_mul_left _ q)
      rw [vilenkinDirichletKernel_mul_eq_zero_of_notMem hdvd hxA, norm_zero, mul_zero]
  rw [htail0, add_zero]
  have hsucc : (vilenkinModulus m (t + 1) : ℝ) ≤ (B : ℝ) * (vilenkinModulus m t : ℝ) := by
    exact_mod_cast vilenkinModulus_succ_le hB t
  have hsum_low : ∑ A ∈ Finset.range (t + 1),
      (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) ≤
        (B : ℝ) * (vilenkinModulus m t : ℝ) := by
    rw [ ← Nat.Ico_zero_eq_range]
    exact sum_Ico_digit_mul_modulus_le hB n (Nat.zero_le _)
  calc ∑ A ∈ Finset.range (t + 1), ∑ q ∈ Finset.range (vilenkinDigit m n A),
        (vilenkinModulus m A : ℝ) *
          ‖vilenkinDirichletKernel m
            (vilenkinUpperTail m n (A + 1) + q * vilenkinModulus m A) x‖
      ≤ ∑ A ∈ Finset.range (t + 1),
          (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) *
            ((B : ℝ) * (vilenkinModulus m t : ℝ)) :=
        Finset.sum_le_sum fun A _ ↦ by
          refine (Finset.sum_le_sum
            (g := fun _ ↦ (vilenkinModulus m A : ℝ) * ((B : ℝ) * (vilenkinModulus m t : ℝ)))
            fun q _ ↦ ?_).trans_eq ?_
          · exact mul_le_mul_of_nonneg_left
              ((norm_vilenkinDirichletKernel_le_of_notMem hx.2 _).trans hsucc) (Nat.cast_nonneg _)
          · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
    _ = (∑ A ∈ Finset.range (t + 1),
          (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ)) *
            ((B : ℝ) * (vilenkinModulus m t : ℝ)) := by rw [← Finset.sum_mul]
    _ ≤ ((B : ℝ) * (vilenkinModulus m t : ℝ)) * ((B : ℝ) * (vilenkinModulus m t : ℝ)) := by
        gcongr
    _ = (B : ℝ) ^ 2 * (vilenkinModulus m t : ℝ) ^ 2 := by ring

private lemma norm_mul_vilenkinFejerKernel_le_dirichlet_add_fejer
    {m : ℕ → ℕ} [∀ k, NeZero (m k)] {n r : ℕ} (hn : n < vilenkinModulus m r)
    (x : VilenkinGroup m) :
    (n : ℝ) * ‖vilenkinFejerKernel m n x‖ ≤
      (∑ A ∈ Finset.range r, ∑ q ∈ Finset.range (vilenkinDigit m n A),
        (vilenkinModulus m A : ℝ) *
          ‖vilenkinDirichletKernel m
            (vilenkinUpperTail m n (A + 1) + q * vilenkinModulus m A) x‖) +
      ∑ A ∈ Finset.range r,
        (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) *
          ‖vilenkinFejerKernel m (vilenkinModulus m A) x‖ := by
  have hnorm_lhs : (n : ℝ) * ‖vilenkinFejerKernel m n x‖ =
      ‖(n : ℂ) * vilenkinFejerKernel m n x‖ := by rw [norm_mul, Complex.norm_natCast]
  rw [hnorm_lhs, vilenkinFejerKernel_mul_natCast_eq_sum hn x]
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun A _ ↦ (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum
    (g := fun q ↦ (vilenkinModulus m A : ℝ) *
        ‖vilenkinDirichletKernel m (vilenkinUpperTail m n (A + 1) + q * vilenkinModulus m A) x‖ +
      (vilenkinModulus m A : ℝ) * ‖vilenkinFejerKernel m (vilenkinModulus m A) x‖)
    fun q _ ↦ ?_).trans_eq ?_
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_natCast, norm_mul, norm_mul, norm_vilenkinChar,
      Complex.norm_natCast, one_mul]
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

/-- Uniform $L^1(G_m)$ boundedness of Vilenkin–Fejér kernels:
`∫ x, ‖K_n(x)‖ ∂μ ≤ 9 / 4 * B^2 + 3 / 2` for every `n : ℕ` whenever `m` is bounded by `B`. -/
theorem integral_norm_vilenkinFejerKernel_le {m : ℕ → ℕ} {B : ℕ}
    (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B) (n : ℕ) :
    ∫ x, ‖vilenkinFejerKernel m n x‖ ∂(vilenkinMeasure m) ≤
      9 / 4 * (B : ℝ) ^ 2 + 3 / 2 := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [vilenkinFejerKernel_zero, norm_zero, integral_zero]; positivity
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    obtain ⟨L, hML_le, hn_lt⟩ := exists_vilenkinModulus_le_and_lt_succ hm hn1
    let F₁ : VilenkinGroup m → ℝ := fun x ↦
      ∑ A ∈ Finset.range (L + 1), ∑ q ∈ Finset.range (vilenkinDigit m n A),
        (vilenkinModulus m A : ℝ) *
          ‖vilenkinDirichletKernel m
            (vilenkinUpperTail m n (A + 1) + q * vilenkinModulus m A) x‖
    let F₂ : VilenkinGroup m → ℝ := fun x ↦
      ∑ A ∈ Finset.range (L + 1),
        (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) *
          ‖vilenkinFejerKernel m (vilenkinModulus m A) x‖
    have hF₁_int : Integrable F₁ (vilenkinMeasure m) :=
      integrable_finsetSum _ fun A _ ↦ integrable_finsetSum _ fun q _ ↦
        (Integrable.of_bound (measurable_vilenkinDirichletKernel m _).norm.aestronglyMeasurable
          ((vilenkinUpperTail m n (A + 1) + q * vilenkinModulus m A : ℕ) : ℝ)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact norm_vilenkinDirichletKernel_le m _ x)).const_mul _
    have hF₂_int : Integrable F₂ (vilenkinMeasure m) := integrable_finsetSum _ fun A _ ↦
      (integrable_vilenkinFejerKernel (vilenkinModulus m A)).norm.const_mul _
    have hint_le : (n : ℝ) * ∫ x, ‖vilenkinFejerKernel m n x‖ ∂(vilenkinMeasure m) ≤
        (∫ x, F₁ x ∂(vilenkinMeasure m)) + ∫ x, F₂ x ∂(vilenkinMeasure m) := by
      rw [← integral_const_mul, ← integral_add hF₁_int hF₂_int]
      exact integral_mono ((integrable_vilenkinFejerKernel n).norm.const_mul (n : ℝ))
        (hF₁_int.add hF₂_int) (norm_mul_vilenkinFejerKernel_le_dirichlet_add_fejer hn_lt)
    have hsum_digits : ∑ A ∈ Finset.range (L + 1),
        (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) = (n : ℝ) := by
      exact_mod_cast sum_vilenkinDigit_mul_vilenkinModulus hn_lt
    have hF₂_bound : ∫ x, F₂ x ∂(vilenkinMeasure m) ≤
        ((B : ℝ) ^ 2 / 4 + 1 / 2) * (n : ℝ) := by
      dsimp only [F₂]
      rw [integral_finsetSum _ fun A _ ↦
        (integrable_vilenkinFejerKernel (vilenkinModulus m A)).norm.const_mul _]
      refine (Finset.sum_le_sum
        (g := fun A ↦ (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) *
          ((B : ℝ) ^ 2 / 4 + 1 / 2))
        fun A _ ↦ ?_).trans_eq ?_
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (integral_norm_vilenkinFejerKernel_vilenkinModulus_le hm hB A) (by positivity)
      · rw [← Finset.sum_mul, hsum_digits, mul_comm]
    have hF₁_top : ∫ x in vilenkinZeroInterval m (L + 1), F₁ x ∂(vilenkinMeasure m) ≤
        (n : ℝ) := by
      have hpt : ∀ x ∈ vilenkinZeroInterval m (L + 1), F₁ x ≤ (n : ℝ) * (n : ℝ) := fun x _ ↦ by
        dsimp only [F₁]
        refine (Finset.sum_le_sum
          (g := fun A ↦ (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) * (n : ℝ))
          fun A _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hsum_digits])
        refine (Finset.sum_le_sum
          (g := fun _ ↦ (vilenkinModulus m A : ℝ) * (n : ℝ))
          fun q hq ↦ ?_).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc])
        have hidx_le : vilenkinUpperTail m n (A + 1) + q * vilenkinModulus m A ≤ n := by
          have hq_le := (Finset.mem_range.mp hq).le
          calc vilenkinUpperTail m n (A + 1) + q * vilenkinModulus m A
              ≤ vilenkinUpperTail m n (A + 1) + vilenkinDigit m n A * vilenkinModulus m A :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ hq_le) _
            _ = vilenkinUpperTail m n A := (vilenkinUpperTail_eq_succ_add m n A).symm
            _ ≤ n := vilenkinUpperTail_le m n A
        exact mul_le_mul_of_nonneg_left
          ((norm_vilenkinDirichletKernel_le m _ x).trans (by exact_mod_cast hidx_le))
          (Nat.cast_nonneg _)
      have hML1_pos : (0 : ℝ) < (vilenkinModulus m (L + 1) : ℝ) :=
        Nat.cast_pos.mpr (vilenkinModulus_pos m (L + 1))
      have hn_le_ML1 : (n : ℝ) ≤ (vilenkinModulus m (L + 1) : ℝ) := by exact_mod_cast hn_lt.le
      refine (setIntegral_zeroInterval_le_inv_mul hF₁_int (L + 1) hpt).trans ?_
      rw [← div_eq_inv_mul, div_le_iff₀ hML1_pos]; nlinarith
    have hF₁_shells : ∑ t ∈ Finset.range (L + 1),
        ∫ x in vilenkinZeroInterval m t \ vilenkinZeroInterval m (t + 1),
          F₁ x ∂(vilenkinMeasure m) ≤ 2 * (B : ℝ) ^ 2 * (n : ℝ) := by
      have hshell_t : ∀ t ∈ Finset.range (L + 1),
          ∫ x in vilenkinZeroInterval m t \ vilenkinZeroInterval m (t + 1),
            F₁ x ∂(vilenkinMeasure m) ≤
          (B : ℝ) ^ 2 * (vilenkinModulus m L : ℝ) * ((1 / 2 : ℝ) ^ (L - t)) := fun t ht_mem ↦ by
        have ht_lt : t < L + 1 := Finset.mem_range.mp ht_mem
        have hmeas_sdiff := (measurableSet_vilenkinZeroInterval m t).diff
          (measurableSet_vilenkinZeroInterval m (t + 1))
        have hmeas_le : (vilenkinMeasure m).real
            (vilenkinZeroInterval m t \ vilenkinZeroInterval m (t + 1)) ≤
            (vilenkinModulus m t : ℝ)⁻¹ := by
          rw [← measureReal_vilenkinZeroInterval]
          exact MeasureTheory.measureReal_mono Set.sdiff_subset (measure_ne_top _ _)
        have hMt_pos : (0 : ℝ) < (vilenkinModulus m t : ℝ) :=
          Nat.cast_pos.mpr (vilenkinModulus_pos m t)
        have hMt_le := modulus_mul_inv_le_half_pow hm (Nat.lt_succ_iff.mp ht_lt)
        calc ∫ x in vilenkinZeroInterval m t \ vilenkinZeroInterval m (t + 1),
              F₁ x ∂(vilenkinMeasure m)
            ≤ ∫ _x in vilenkinZeroInterval m t \ vilenkinZeroInterval m (t + 1),
                ((B : ℝ) ^ 2 * (vilenkinModulus m t : ℝ) ^ 2) ∂(vilenkinMeasure m) :=
              setIntegral_mono_on hF₁_int.integrableOn (integrable_const _).integrableOn
                hmeas_sdiff (fun x hx ↦ sum_dirichlet_blocks_le_of_mem_sdiff hm hB ht_lt n hx)
          _ = (vilenkinMeasure m).real
                (vilenkinZeroInterval m t \ vilenkinZeroInterval m (t + 1)) *
                ((B : ℝ) ^ 2 * (vilenkinModulus m t : ℝ) ^ 2) := by
              rw [setIntegral_const, smul_eq_mul]
          _ ≤ (vilenkinModulus m t : ℝ)⁻¹ * ((B : ℝ) ^ 2 * (vilenkinModulus m t : ℝ) ^ 2) := by
              gcongr
          _ = (B : ℝ) ^ 2 * (vilenkinModulus m t : ℝ) := by field_simp [hMt_pos.ne']
          _ ≤ (B : ℝ) ^ 2 * ((vilenkinModulus m L : ℝ) * ((1 / 2 : ℝ) ^ (L - t))) := by gcongr
          _ = (B : ℝ) ^ 2 * (vilenkinModulus m L : ℝ) * ((1 / 2 : ℝ) ^ (L - t)) := by ring
      have hML_le_r : (vilenkinModulus m L : ℝ) ≤ (n : ℝ) := by exact_mod_cast hML_le
      have hhalf2 : ∑ t ∈ Finset.range (L + 1), ((1 / 2 : ℝ) ^ (L - t)) ≤ 2 := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero]
        linarith [sum_range_half_pow_sub_le_one L]
      calc ∑ t ∈ Finset.range (L + 1), _
          ≤ ∑ t ∈ Finset.range (L + 1),
              ((B : ℝ) ^ 2 * (vilenkinModulus m L : ℝ) * ((1 / 2 : ℝ) ^ (L - t))) :=
            Finset.sum_le_sum hshell_t
        _ = (B : ℝ) ^ 2 * (vilenkinModulus m L : ℝ) *
              ∑ t ∈ Finset.range (L + 1), ((1 / 2 : ℝ) ^ (L - t)) := by rw [← Finset.mul_sum]
        _ ≤ (B : ℝ) ^ 2 * (n : ℝ) * 2 := by gcongr
        _ = 2 * (B : ℝ) ^ 2 * (n : ℝ) := by ring
    have hF₁_bound : ∫ x, F₁ x ∂(vilenkinMeasure m) ≤ (2 * (B : ℝ) ^ 2 + 1) * (n : ℝ) := by
      rw [integral_eq_setIntegral_zeroInterval_add_sum_sdiff hF₁_int (L + 1)]; linarith
    have htotal : (n : ℝ) * ∫ x, ‖vilenkinFejerKernel m n x‖ ∂(vilenkinMeasure m) ≤
        (9 / 4 * (B : ℝ) ^ 2 + 3 / 2) * (n : ℝ) := by linarith
    exact le_of_mul_le_mul_right (by simpa [mul_comm] using htotal) hn_pos

/-- Uniform $L^\infty$ boundedness of Vilenkin–Fejér means: if `f` is integrable and satisfies
`‖f t‖ ≤ C` everywhere, then `‖σ_n f(x)‖ ≤ (9 / 4 * B^2 + 3 / 2) * C`. -/
theorem norm_vilenkinFejerMean_le_of_norm_le {m : ℕ → ℕ} {B : ℕ}
    (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B) (n : ℕ)
    {f : VilenkinGroup m → ℂ} (hf : Integrable f (vilenkinMeasure m))
    {C : ℝ} (hC : ∀ t, ‖f t‖ ≤ C) (x : VilenkinGroup m) :
    ‖vilenkinFejerMean m n f x‖ ≤ (9 / 4 * (B : ℝ) ^ 2 + 3 / 2) * C := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0)
  rw [vilenkinFejerMean_eq_integral_fejerKernel n hf x]
  have hsub := measurable_sub_left_vilenkin x
  have hint_prod : Integrable
      (fun t ↦ f t * vilenkinFejerKernel m n (x - t)) (vilenkinMeasure m) := by
    have hmaj : Integrable (fun t ↦ (n : ℝ) * ‖f t‖) (vilenkinMeasure m) :=
      hf.norm.const_mul (n : ℝ)
    refine hmaj.mono' (hf.aestronglyMeasurable.mul
        ((measurable_vilenkinFejerKernel m n).comp hsub).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, mul_comm (n : ℝ)]
    exact mul_le_mul_of_nonneg_left (norm_vilenkinFejerKernel_le_natCast m n (x - t))
      (norm_nonneg _)
  have hint_maj : Integrable (fun t ↦ C * ‖vilenkinFejerKernel m n (x - t)‖)
      (vilenkinMeasure m) := (integrable_vilenkinFejerKernel_sub n x).norm.const_mul C
  have hshift : ∫ t, ‖vilenkinFejerKernel m n (x - t)‖ ∂(vilenkinMeasure m) =
      ∫ y, ‖vilenkinFejerKernel m n y‖ ∂(vilenkinMeasure m) := by
    have hmap := integral_map (μ := vilenkinMeasure m) hsub.aemeasurable
      (measurable_vilenkinFejerKernel m n).norm.aestronglyMeasurable
    rwa [(measurePreserving_sub_left_vilenkinMeasure m x).map_eq, eq_comm] at hmap
  calc ‖∫ t, f t * vilenkinFejerKernel m n (x - t) ∂(vilenkinMeasure m)‖
      ≤ ∫ t, ‖f t * vilenkinFejerKernel m n (x - t)‖ ∂(vilenkinMeasure m) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, C * ‖vilenkinFejerKernel m n (x - t)‖ ∂(vilenkinMeasure m) :=
        integral_mono hint_prod.norm hint_maj fun t ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)
    _ = C * ∫ y, ‖vilenkinFejerKernel m n y‖ ∂(vilenkinMeasure m) := by
        rw [integral_const_mul, hshift]
    _ ≤ (9 / 4 * (B : ℝ) ^ 2 + 3 / 2) * C := by
        rw [mul_comm (9 / 4 * (B : ℝ) ^ 2 + 3 / 2)]
        exact mul_le_mul_of_nonneg_left (integral_norm_vilenkinFejerKernel_le hm hB n) hC0

/-! ### 4. Off-Support Translated Fejér Kernel Tail Integrals -/

private lemma fejer_low_blocks_le_of_mem_zeroInterval {m : ℕ → ℕ} {B : ℕ}
    (hm : ∀ j, 2 ≤ m j) (hB : ∀ j, m j ≤ B) (n k : ℕ) {y : VilenkinGroup m}
    (hy : y ∈ vilenkinZeroInterval m k) :
    ∑ A ∈ Finset.range (k + 1),
      (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) *
        ‖vilenkinFejerKernel m (vilenkinModulus m A) y‖ ≤
      (B : ℝ) * (vilenkinModulus m k : ℝ) ^ 2 := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  have hterm : ∀ A ∈ Finset.range (k + 1),
      ‖vilenkinFejerKernel m (vilenkinModulus m A) y‖ ≤ (vilenkinModulus m k : ℝ) := by
    intro A hA
    have hAk : A ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hA)
    rw [norm_fejer_modulus_of_mem_zeroInterval (vilenkinZeroInterval_subset_of_le hAk hy)]
    have hMA1 : (1 : ℝ) ≤ (vilenkinModulus m A : ℝ) := by exact_mod_cast vilenkinModulus_pos m A
    have hMA_le_Mk : (vilenkinModulus m A : ℝ) ≤ (vilenkinModulus m k : ℝ) := by
      exact_mod_cast vilenkinModulus_mono m hAk
    linarith
  have hmod_le : ∑ A ∈ Finset.range (k + 1),
      (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) ≤
        (B : ℝ) * (vilenkinModulus m k : ℝ) := by
    rw [← Nat.Ico_zero_eq_range]; exact sum_Ico_digit_mul_modulus_le hB n (Nat.zero_le _)
  calc ∑ A ∈ Finset.range (k + 1), _
      ≤ ∑ A ∈ Finset.range (k + 1),
          (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) * (vilenkinModulus m k : ℝ) :=
        Finset.sum_le_sum fun A hA ↦ by gcongr; exact hterm A hA
    _ = (∑ A ∈ Finset.range (k + 1),
          (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ)) * (vilenkinModulus m k : ℝ) := by
        rw [← Finset.sum_mul]
    _ ≤ ((B : ℝ) * (vilenkinModulus m k : ℝ)) * (vilenkinModulus m k : ℝ) := by gcongr
    _ = (B : ℝ) * (vilenkinModulus m k : ℝ) ^ 2 := by ring

private lemma sum_Ico_fejer_blocks_le_of_mem_sdiff {m : ℕ → ℕ} {B : ℕ}
    (hm : ∀ j, 2 ≤ m j) (hB : ∀ j, m j ≤ B) (n : ℕ) {k b xk : ℕ} (hkb : k ≤ b)
    {y : VilenkinGroup m} (hy : y ∈ vilenkinZeroInterval m k \ vilenkinZeroInterval m (k + 1))
    (hyk : (y k).val = xk) :
    ∑ A ∈ Finset.Ico (k + 1) (b + 1),
      (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) *
        ‖vilenkinFejerKernel m (vilenkinModulus m A) y‖ ≤
      (B : ℝ) ^ 2 / 4 * (vilenkinModulus m b : ℝ) * (vilenkinModulus m k : ℝ) := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  have hterm : ∀ A ∈ Finset.Ico (k + 1) (b + 1),
      ‖vilenkinFejerKernel m (vilenkinModulus m A) y‖ ≤
        (B : ℝ) / 4 * (vilenkinModulus m k : ℝ) := fun A hA ↦ by
    have hkA : k < A := Nat.lt_of_succ_le (Finset.mem_Ico.mp hA).1
    refine (norm_fejer_modulus_le_indicator_of_mem_sdiff hm hB hkA hy hyk).trans ?_
    by_cases hyA : y ∈ vilenkinInterval m A ((xk : ℕ) • vilenkinBasisElem m k)
    · rw [Set.indicator_of_mem hyA]
    · rw [Set.indicator_of_notMem hyA]; positivity
  have hsum := sum_Ico_digit_mul_modulus_le hB n (Nat.succ_le_succ hkb)
  calc ∑ A ∈ Finset.Ico (k + 1) (b + 1), _
      ≤ ∑ A ∈ Finset.Ico (k + 1) (b + 1),
          (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) *
            ((B : ℝ) / 4 * (vilenkinModulus m k : ℝ)) :=
        Finset.sum_le_sum fun A hA ↦ by gcongr; exact hterm A hA
    _ = (∑ A ∈ Finset.Ico (k + 1) (b + 1),
          (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ)) *
            ((B : ℝ) / 4 * (vilenkinModulus m k : ℝ)) := by rw [← Finset.sum_mul]
    _ ≤ ((B : ℝ) * (vilenkinModulus m b : ℝ)) * ((B : ℝ) / 4 * (vilenkinModulus m k : ℝ)) := by
        gcongr
    _ = (B : ℝ) ^ 2 / 4 * (vilenkinModulus m b : ℝ) * (vilenkinModulus m k : ℝ) := by ring

private lemma two_mul_le_two_pow_of_pos {j : ℕ} (hj : 1 ≤ j) : 2 * j ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h2 : 2 ≤ 2 ^ j := (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hj
    rw [pow_succ']; omega

/-- Off-support translated Fejér kernel tail integral bound on a two-jump shell
`I_{l + 1}(xk • e_k + xl • e_l)` (`k < l < N`, `M_N ≤ n`). -/
theorem setIntegral_norm_vilenkinFejerKernel_sub_le_of_mem_twoJump
    {m : ℕ → ℕ} {B N n k l xk xl : ℕ} {x : VilenkinGroup m}
    (hm : ∀ j, 2 ≤ m j) (hB : ∀ j, m j ≤ B)
    (hkl : k < l) (hlN : l < N)
    (hxk_pos : 1 ≤ xk) (hxk_lt : xk < m k)
    (hxl_pos : 1 ≤ xl) (hxl_lt : xl < m l)
    (hx : x ∈ vilenkinInterval m (l + 1)
      ((xk : ℕ) • vilenkinBasisElem m k + (xl : ℕ) • vilenkinBasisElem m l))
    (hn : vilenkinModulus m N ≤ n) :
    ∫ t in vilenkinZeroInterval m N,
        ‖vilenkinFejerKernel m n (x - t)‖ ∂(vilenkinMeasure m) ≤
      (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m l : ℝ) *
        (vilenkinModulus m k : ℝ) / ((n : ℝ) * (vilenkinModulus m N : ℝ)) := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  have hn1 : 1 ≤ n := (vilenkinModulus_pos m N).trans_le hn
  obtain ⟨A₀, _, hn_lt⟩ := exists_vilenkinModulus_le_and_lt_succ hm hn1
  have hNA₀ : N ≤ A₀ := Nat.lt_succ_iff.mp
    ((vilenkinModulus_strictMono hm).lt_iff_lt.mp (hn.trans_lt hn_lt))
  have hlA₀ : l + 1 ≤ A₀ + 1 := by omega
  have hkA₀ : k + 1 ≤ A₀ + 1 := by omega
  have hpt : ∀ t ∈ vilenkinZeroInterval m N,
      (n : ℝ) * ‖vilenkinFejerKernel m n (x - t)‖ ≤
        (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m l : ℝ) *
          (vilenkinModulus m k : ℝ) := fun t ht ↦ by
    set y := x - t
    have hy_eq : ∀ j < l + 1, y j = x j := fun j hj ↦ by
      dsimp only [y]
      rw [Pi.sub_apply, mem_vilenkinZeroInterval.mp ht j (Nat.lt_of_lt_of_le hj hlN), sub_zero]
    have hyk_val : (y k).val = xk := by
      rw [hy_eq k (hkl.trans (Nat.lt_succ_self l)),
        mem_vilenkinInterval.mp hx k (hkl.trans (Nat.lt_succ_self l)), Pi.add_apply,
        nsmul_vilenkinBasisElem_self, nsmul_vilenkinBasisElem_of_ne m xl hkl.ne, add_zero,
        ZMod.val_natCast_of_lt hxk_lt]
    have hyl_ne : y l ≠ 0 := by
      intro h0
      have hv : (y l).val = xl := by
        rw [hy_eq l (Nat.lt_succ_self l), mem_vilenkinInterval.mp hx l (Nat.lt_succ_self l),
          Pi.add_apply, nsmul_vilenkinBasisElem_of_ne m xk hkl.ne',
          nsmul_vilenkinBasisElem_self, zero_add, ZMod.val_natCast_of_lt hxl_lt]
      rw [h0, ZMod.val_zero] at hv; omega
    have hy_Ik : y ∈ vilenkinZeroInterval m k := mem_vilenkinZeroInterval.mpr fun j hjk ↦ by
      rw [hy_eq j ((hjk.trans hkl).trans (Nat.lt_succ_self l)),
        mem_vilenkinInterval.mp hx j ((hjk.trans hkl).trans (Nat.lt_succ_self l)),
        Pi.add_apply, nsmul_vilenkinBasisElem_of_ne m xk hjk.ne,
        nsmul_vilenkinBasisElem_of_ne m xl (hjk.trans hkl).ne, add_zero]
    have hy_sdiff : y ∈ vilenkinZeroInterval m k \ vilenkinZeroInterval m (k + 1) :=
      ⟨hy_Ik, fun hmem ↦ by
        have hv := congrArg ZMod.val (mem_vilenkinZeroInterval.mp hmem k (Nat.lt_succ_self k))
        rw [hyk_val, ZMod.val_zero] at hv; omega⟩
    have hMk_le_Ml : (vilenkinModulus m k : ℝ) ≤ (vilenkinModulus m l : ℝ) := by
      exact_mod_cast vilenkinModulus_mono m hkl.le
    have hD' : ∑ A ∈ Finset.range (A₀ + 1), ∑ q ∈ Finset.range (vilenkinDigit m n A),
        (vilenkinModulus m A : ℝ) *
          ‖vilenkinDirichletKernel m
            (vilenkinUpperTail m n (A + 1) + q * vilenkinModulus m A) y‖ ≤
        (B : ℝ) ^ 2 * (vilenkinModulus m l : ℝ) * (vilenkinModulus m k : ℝ) := by
      refine (sum_dirichlet_blocks_le_of_mem_sdiff hm hB hkA₀ n hy_sdiff).trans ?_
      calc (B : ℝ) ^ 2 * (vilenkinModulus m k : ℝ) ^ 2
          = (B : ℝ) ^ 2 * (vilenkinModulus m k : ℝ) * (vilenkinModulus m k : ℝ) := by ring
        _ ≤ (B : ℝ) ^ 2 * (vilenkinModulus m l : ℝ) * (vilenkinModulus m k : ℝ) := by gcongr
    have hK_low : ∑ A ∈ Finset.range (k + 1),
        (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) *
          ‖vilenkinFejerKernel m (vilenkinModulus m A) y‖ ≤
        (B : ℝ) * (vilenkinModulus m l : ℝ) * (vilenkinModulus m k : ℝ) := by
      refine (fejer_low_blocks_le_of_mem_zeroInterval hm hB n k hy_Ik).trans ?_
      calc (B : ℝ) * (vilenkinModulus m k : ℝ) ^ 2
          = (B : ℝ) * (vilenkinModulus m k : ℝ) * (vilenkinModulus m k : ℝ) := by ring
        _ ≤ (B : ℝ) * (vilenkinModulus m l : ℝ) * (vilenkinModulus m k : ℝ) := by gcongr
    have hK_high : ∑ A ∈ Finset.Ico (k + 1) (A₀ + 1),
        (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) *
          ‖vilenkinFejerKernel m (vilenkinModulus m A) y‖ ≤
        (B : ℝ) ^ 2 / 4 * (vilenkinModulus m l : ℝ) * (vilenkinModulus m k : ℝ) := by
      rw [← Finset.sum_Ico_consecutive _ (Nat.succ_le_succ hkl.le) hlA₀]
      have hvanish : ∑ A ∈ Finset.Ico (l + 1) (A₀ + 1),
          (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) *
            ‖vilenkinFejerKernel m (vilenkinModulus m A) y‖ = 0 :=
        Finset.sum_eq_zero fun A hA ↦ by
          have hlA : l < A := Nat.lt_of_succ_le (Finset.mem_Ico.mp hA).1
          have hnotMem : y ∉ vilenkinInterval m A ((y k).val • vilenkinBasisElem m k) :=
            fun hmem ↦ hyl_ne (by
              have h0 := mem_vilenkinInterval.mp hmem l hlA
              rwa [nsmul_vilenkinBasisElem_of_ne m _ hkl.ne'] at h0)
          rw [vilenkinFejerKernel_vilenkinModulus_of_mem_sdiff_of_notMem (hkl.trans hlA)
            hy_sdiff hnotMem, norm_zero, mul_zero]
      rw [hvanish, add_zero]
      exact sum_Ico_fejer_blocks_le_of_mem_sdiff hm hB n hkl.le hy_sdiff hyk_val
    have hmaster := norm_mul_vilenkinFejerKernel_le_dirichlet_add_fejer hn_lt y
    rw [← Finset.sum_range_add_sum_Ico
      (fun A ↦ (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) *
        ‖vilenkinFejerKernel m (vilenkinModulus m A) y‖) hkA₀] at hmaster
    have hnonneg : 0 ≤ (B : ℝ) ^ 2 * (vilenkinModulus m l : ℝ) * (vilenkinModulus m k : ℝ) := by
      positivity
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hMN_pos : (0 : ℝ) < (vilenkinModulus m N : ℝ) :=
    Nat.cast_pos.mpr (vilenkinModulus_pos m N)
  have hint_int : (n : ℝ) * ∫ t in vilenkinZeroInterval m N,
        ‖vilenkinFejerKernel m n (x - t)‖ ∂(vilenkinMeasure m) ≤
      (vilenkinModulus m N : ℝ)⁻¹ *
        ((11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m l : ℝ) *
          (vilenkinModulus m k : ℝ)) := by
    rw [← integral_const_mul]
    exact setIntegral_zeroInterval_le_inv_mul
      ((integrable_vilenkinFejerKernel_sub n x).norm.const_mul (n : ℝ)) N hpt
  rw [le_div_iff₀ (mul_pos hn_pos hMN_pos)]
  calc (∫ t in vilenkinZeroInterval m N,
          ‖vilenkinFejerKernel m n (x - t)‖ ∂(vilenkinMeasure m)) *
        ((n : ℝ) * (vilenkinModulus m N : ℝ))
      = (vilenkinModulus m N : ℝ) *
          ((n : ℝ) * ∫ t in vilenkinZeroInterval m N,
            ‖vilenkinFejerKernel m n (x - t)‖ ∂(vilenkinMeasure m)) := by ring
    _ ≤ (vilenkinModulus m N : ℝ) * ((vilenkinModulus m N : ℝ)⁻¹ *
          ((11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m l : ℝ) *
            (vilenkinModulus m k : ℝ))) := mul_le_mul_of_nonneg_left hint_int hMN_pos.le
    _ = (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m l : ℝ) *
          (vilenkinModulus m k : ℝ) := mul_inv_cancel_left₀ hMN_pos.ne' _

/-- Specialization of the two-jump tail integral bound to points in the finer level-`N` interval
`I_N(xk • e_k + xl • e_l)` (`k < l < N`, `M_N ≤ n`). -/
theorem setIntegral_norm_vilenkinFejerKernel_sub_le_of_mem_twoJump_level
    {m : ℕ → ℕ} {B N n k l xk xl : ℕ} {x : VilenkinGroup m}
    (hm : ∀ j, 2 ≤ m j) (hB : ∀ j, m j ≤ B)
    (hkl : k < l) (hlN : l < N)
    (hxk_pos : 1 ≤ xk) (hxk_lt : xk < m k)
    (hxl_pos : 1 ≤ xl) (hxl_lt : xl < m l)
    (hx : x ∈ vilenkinInterval m N
      ((xk : ℕ) • vilenkinBasisElem m k + (xl : ℕ) • vilenkinBasisElem m l))
    (hn : vilenkinModulus m N ≤ n) :
    ∫ t in vilenkinZeroInterval m N,
        ‖vilenkinFejerKernel m n (x - t)‖ ∂(vilenkinMeasure m) ≤
      (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m l : ℝ) *
        (vilenkinModulus m k : ℝ) / ((n : ℝ) * (vilenkinModulus m N : ℝ)) :=
  setIntegral_norm_vilenkinFejerKernel_sub_le_of_mem_twoJump hm hB hkl hlN
    hxk_pos hxk_lt hxl_pos hxl_lt
    (vilenkinInterval_subset_of_le (Nat.succ_le_of_lt hlN) _ hx) hn

/-- Off-support translated Fejér kernel tail integral bound on a single-jump shell
`I_N(xk • e_k)` (`k < N`, `M_N ≤ n`). -/
theorem setIntegral_norm_vilenkinFejerKernel_sub_le_of_mem_singleJump
    {m : ℕ → ℕ} {B N n k xk : ℕ} {x : VilenkinGroup m}
    (hm : ∀ j, 2 ≤ m j) (hB : ∀ j, m j ≤ B)
    (hkN : k < N)
    (hxk_pos : 1 ≤ xk) (hxk_lt : xk < m k)
    (hx : x ∈ vilenkinInterval m N ((xk : ℕ) • vilenkinBasisElem m k))
    (hn : vilenkinModulus m N ≤ n) :
    ∫ t in vilenkinZeroInterval m N,
        ‖vilenkinFejerKernel m n (x - t)‖ ∂(vilenkinMeasure m) ≤
      (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m k : ℝ) /
        (vilenkinModulus m N : ℝ) := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  have hn1 : 1 ≤ n := (vilenkinModulus_pos m N).trans_le hn
  obtain ⟨A₀, hMA₀_le, hn_lt⟩ := exists_vilenkinModulus_le_and_lt_succ hm hn1
  have hNA₀ : N ≤ A₀ := Nat.lt_succ_iff.mp
    ((vilenkinModulus_strictMono hm).lt_iff_lt.mp (hn.trans_lt hn_lt))
  have hkA₀ : k + 1 ≤ A₀ + 1 := by omega
  have hNA₀1 : N + 1 ≤ A₀ + 1 := by omega
  have hkN1 : k + 1 ≤ N + 1 := Nat.succ_le_succ hkN.le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hMN_pos : (0 : ℝ) < (vilenkinModulus m N : ℝ) :=
    Nat.cast_pos.mpr (vilenkinModulus_pos m N)
  have hMk_le_n : (vilenkinModulus m k : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (vilenkinModulus_mono m hkN.le).trans hn
  have hMN_le_n : (vilenkinModulus m N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hy_shell : ∀ t ∈ vilenkinZeroInterval m N,
      (x - t) ∈ vilenkinZeroInterval m k \ vilenkinZeroInterval m (k + 1) ∧
        ((x - t) k).val = xk := fun t ht ↦ by
    have hy_eq : ∀ j < N, (x - t) j = x j := fun j hj ↦ by
      rw [Pi.sub_apply, mem_vilenkinZeroInterval.mp ht j hj, sub_zero]
    have hyk_val : ((x - t) k).val = xk := by
      rw [hy_eq k hkN, mem_vilenkinInterval.mp hx k hkN, nsmul_vilenkinBasisElem_self,
        ZMod.val_natCast_of_lt hxk_lt]
    have hy_Ik : (x - t) ∈ vilenkinZeroInterval m k := mem_vilenkinZeroInterval.mpr fun j hjk ↦ by
      rw [hy_eq j (hjk.trans hkN), mem_vilenkinInterval.mp hx j (hjk.trans hkN),
        nsmul_vilenkinBasisElem_of_ne m xk hjk.ne]
    exact ⟨⟨hy_Ik, fun hmem ↦ by
      have hv := congrArg ZMod.val (mem_vilenkinZeroInterval.mp hmem k (Nat.lt_succ_self k))
      rw [hyk_val, ZMod.val_zero] at hv; omega⟩, hyk_val⟩
  set C₀ : ℝ := (5 / 4 * (B : ℝ) ^ 2 + (B : ℝ)) * (n : ℝ) * (vilenkinModulus m k : ℝ)
  let G_tail : VilenkinGroup m → ℝ := fun t ↦
    ∑ A ∈ Finset.Ico (N + 1) (A₀ + 1),
      (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) *
        ‖vilenkinFejerKernel m (vilenkinModulus m A) (x - t)‖
  have hpt : ∀ t ∈ vilenkinZeroInterval m N,
      (n : ℝ) * ‖vilenkinFejerKernel m n (x - t)‖ ≤ C₀ + G_tail t := fun t ht ↦ by
    obtain ⟨hy_sdiff, hyk_val⟩ := hy_shell t ht
    have hD' : ∑ A ∈ Finset.range (A₀ + 1), ∑ q ∈ Finset.range (vilenkinDigit m n A),
        (vilenkinModulus m A : ℝ) *
          ‖vilenkinDirichletKernel m
            (vilenkinUpperTail m n (A + 1) + q * vilenkinModulus m A) (x - t)‖ ≤
        (B : ℝ) ^ 2 * (n : ℝ) * (vilenkinModulus m k : ℝ) := by
      refine (sum_dirichlet_blocks_le_of_mem_sdiff hm hB hkA₀ n hy_sdiff).trans ?_
      calc (B : ℝ) ^ 2 * (vilenkinModulus m k : ℝ) ^ 2
          = (B : ℝ) ^ 2 * (vilenkinModulus m k : ℝ) * (vilenkinModulus m k : ℝ) := by ring
        _ ≤ (B : ℝ) ^ 2 * (n : ℝ) * (vilenkinModulus m k : ℝ) := by gcongr
    have hK_low : ∑ A ∈ Finset.range (k + 1),
        (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) *
          ‖vilenkinFejerKernel m (vilenkinModulus m A) (x - t)‖ ≤
        (B : ℝ) * (n : ℝ) * (vilenkinModulus m k : ℝ) := by
      refine (fejer_low_blocks_le_of_mem_zeroInterval hm hB n k hy_sdiff.1).trans ?_
      calc (B : ℝ) * (vilenkinModulus m k : ℝ) ^ 2
          = (B : ℝ) * (vilenkinModulus m k : ℝ) * (vilenkinModulus m k : ℝ) := by ring
        _ ≤ (B : ℝ) * (n : ℝ) * (vilenkinModulus m k : ℝ) := by gcongr
    have hK_mid : ∑ A ∈ Finset.Ico (k + 1) (N + 1),
        (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) *
          ‖vilenkinFejerKernel m (vilenkinModulus m A) (x - t)‖ ≤
        (B : ℝ) ^ 2 / 4 * (n : ℝ) * (vilenkinModulus m k : ℝ) :=
      (sum_Ico_fejer_blocks_le_of_mem_sdiff hm hB n hkN.le hy_sdiff hyk_val).trans
        (by gcongr)
    have hmaster := norm_mul_vilenkinFejerKernel_le_dirichlet_add_fejer hn_lt (x - t)
    rw [← Finset.sum_range_add_sum_Ico
        (fun A ↦ (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) *
          ‖vilenkinFejerKernel m (vilenkinModulus m A) (x - t)‖) hkA₀,
      ← Finset.sum_Ico_consecutive _ hkN1 hNA₀1] at hmaster
    dsimp only [C₀, G_tail]; linarith
  have hG_tail_int : Integrable G_tail (vilenkinMeasure m) := integrable_finsetSum _ fun A _ ↦
    (integrable_vilenkinFejerKernel_sub (vilenkinModulus m A) x).norm.const_mul _
  have htail_bound : ∫ t in vilenkinZeroInterval m N, G_tail t ∂(vilenkinMeasure m) ≤
      (B : ℝ) ^ 2 / 8 * (n : ℝ) * (vilenkinModulus m k : ℝ) *
        (vilenkinModulus m N : ℝ)⁻¹ := by
    dsimp only [G_tail]
    rw [integral_finsetSum _ fun A _ ↦
      ((integrable_vilenkinFejerKernel_sub (vilenkinModulus m A) x).norm.const_mul _).integrableOn]
    have hterm_A : ∀ A ∈ Finset.Ico (N + 1) (A₀ + 1),
        ∫ t in vilenkinZeroInterval m N,
          (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) *
            ‖vilenkinFejerKernel m (vilenkinModulus m A) (x - t)‖ ∂(vilenkinMeasure m) ≤
        (B : ℝ) ^ 2 / 4 * (vilenkinModulus m k : ℝ) := fun A hA ↦ by
      have hkA : k < A := hkN.trans (Nat.lt_of_succ_le (Finset.mem_Ico.mp hA).1)
      set c : ℝ := (B : ℝ) / 4 * (vilenkinModulus m k : ℝ)
      have hc0 : 0 ≤ c := by positivity
      let indA := (vilenkinInterval m A (x - (xk : ℕ) • vilenkinBasisElem m k)).indicator
        (fun _ ↦ c)
      have hindA_int : Integrable indA (vilenkinMeasure m) :=
        (integrable_const c).indicator (measurableSet_vilenkinInterval m A _)
      have hpt_A : ∀ t ∈ vilenkinZeroInterval m N,
          ‖vilenkinFejerKernel m (vilenkinModulus m A) (x - t)‖ ≤ indA t := fun t ht ↦ by
        obtain ⟨hy_sdiff, hyk_val⟩ := hy_shell t ht
        have hmem_iff : (x - t) ∈ vilenkinInterval m A ((xk : ℕ) • vilenkinBasisElem m k) ↔
            t ∈ vilenkinInterval m A (x - (xk : ℕ) • vilenkinBasisElem m k) := by
          simpa using Set.ext_iff.mp
            (preimage_sub_left_vilenkinInterval m A x ((xk : ℕ) • vilenkinBasisElem m k)) t
        refine (norm_fejer_modulus_le_indicator_of_mem_sdiff hm hB hkA hy_sdiff hyk_val).trans_eq ?_
        dsimp only [indA, c]
        by_cases htA : t ∈ vilenkinInterval m A (x - (xk : ℕ) • vilenkinBasisElem m k)
        · rw [Set.indicator_of_mem (hmem_iff.mpr htA), Set.indicator_of_mem htA]
        · rw [Set.indicator_of_notMem (mt hmem_iff.mp htA), Set.indicator_of_notMem htA]
      have hset_le : ∫ t in vilenkinZeroInterval m N,
            ‖vilenkinFejerKernel m (vilenkinModulus m A) (x - t)‖ ∂(vilenkinMeasure m) ≤
          c * (vilenkinModulus m A : ℝ)⁻¹ := by
        refine (setIntegral_mono_on
          (integrable_vilenkinFejerKernel_sub (vilenkinModulus m A) x).norm.integrableOn
          hindA_int.integrableOn (measurableSet_vilenkinZeroInterval m N) hpt_A).trans ?_
        refine (setIntegral_le_integral hindA_int
          (Eventually.of_forall fun t ↦ Set.indicator_nonneg (fun _ _ ↦ hc0) t)).trans_eq ?_
        dsimp only [indA]
        rw [integral_indicator (measurableSet_vilenkinInterval m A _), setIntegral_const,
          measureReal_vilenkinInterval, smul_eq_mul, mul_comm]
      have hMA_pos : (0 : ℝ) < (vilenkinModulus m A : ℝ) :=
        Nat.cast_pos.mpr (vilenkinModulus_pos m A)
      have hdig_le : (vilenkinDigit m n A : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast (vilenkinDigit_lt m n A).le.trans (hB A)
      rw [integral_const_mul]
      calc (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) * _
          ≤ (vilenkinDigit m n A : ℝ) * (vilenkinModulus m A : ℝ) *
              (c * (vilenkinModulus m A : ℝ)⁻¹) := by gcongr
        _ = (vilenkinDigit m n A : ℝ) * c := by field_simp [hMA_pos.ne']
        _ ≤ (B : ℝ) * c := by gcongr
        _ = (B : ℝ) ^ 2 / 4 * (vilenkinModulus m k : ℝ) := by dsimp only [c]; ring
    have hcount_le : ((A₀ - N : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) * (n : ℝ) * (vilenkinModulus m N : ℝ)⁻¹ := by
      rcases eq_or_lt_of_le hNA₀ with rfl | hN_lt_A₀
      · simp only [Nat.sub_self, Nat.cast_zero]; positivity
      · have h2j : 2 * (A₀ - N) * vilenkinModulus m N ≤ n :=
          ((Nat.mul_le_mul_right _ (two_mul_le_two_pow_of_pos (by omega))).trans
            (two_pow_sub_mul_vilenkinModulus_le hm hNA₀)).trans hMA₀_le
        have h2j_r : 2 * ((A₀ - N : ℕ) : ℝ) * (vilenkinModulus m N : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast h2j
        rw [← div_eq_mul_inv, le_div_iff₀ hMN_pos]; linarith
    calc ∑ A ∈ Finset.Ico (N + 1) (A₀ + 1), _
        ≤ ∑ _A ∈ Finset.Ico (N + 1) (A₀ + 1),
            ((B : ℝ) ^ 2 / 4 * (vilenkinModulus m k : ℝ)) := Finset.sum_le_sum hterm_A
      _ = ((A₀ - N : ℕ) : ℝ) * ((B : ℝ) ^ 2 / 4 * (vilenkinModulus m k : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ico,
            show (A₀ + 1) - (N + 1) = A₀ - N by omega, nsmul_eq_mul]
      _ ≤ ((1 / 2 : ℝ) * (n : ℝ) * (vilenkinModulus m N : ℝ)⁻¹) *
            ((B : ℝ) ^ 2 / 4 * (vilenkinModulus m k : ℝ)) := by gcongr
      _ = (B : ℝ) ^ 2 / 8 * (n : ℝ) * (vilenkinModulus m k : ℝ) *
            (vilenkinModulus m N : ℝ)⁻¹ := by ring
  have hint_total : (n : ℝ) * ∫ t in vilenkinZeroInterval m N,
        ‖vilenkinFejerKernel m n (x - t)‖ ∂(vilenkinMeasure m) ≤
      (n : ℝ) * ((11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m k : ℝ) /
        (vilenkinModulus m N : ℝ)) := by
    rw [← integral_const_mul]
    have hmono : ∫ t in vilenkinZeroInterval m N,
          (n : ℝ) * ‖vilenkinFejerKernel m n (x - t)‖ ∂(vilenkinMeasure m) ≤
        ∫ t in vilenkinZeroInterval m N, (C₀ + G_tail t) ∂(vilenkinMeasure m) :=
      setIntegral_mono_on
        ((integrable_vilenkinFejerKernel_sub n x).norm.const_mul (n : ℝ)).integrableOn
        ((integrable_const C₀).integrableOn.add hG_tail_int.integrableOn)
        (measurableSet_vilenkinZeroInterval m N) hpt
    rw [integral_add (integrable_const C₀).integrableOn hG_tail_int.integrableOn,
      setIntegral_const, measureReal_vilenkinZeroInterval, smul_eq_mul] at hmono
    have hcomb : (vilenkinModulus m N : ℝ)⁻¹ * C₀ +
          ∫ t in vilenkinZeroInterval m N, G_tail t ∂(vilenkinMeasure m) ≤
        (vilenkinModulus m N : ℝ)⁻¹ * C₀ +
          (B : ℝ) ^ 2 / 8 * (n : ℝ) * (vilenkinModulus m k : ℝ) *
            (vilenkinModulus m N : ℝ)⁻¹ := by linarith
    refine (hmono.trans hcomb).trans_eq ?_
    dsimp only [C₀]; rw [div_eq_mul_inv]; ring
  exact le_of_mul_le_mul_left hint_total hn_pos

/-! ### 5. Concrete Benchmark Checks (Walsh–Paley and Ternary Vilenkin Systems) -/

/-- Walsh–Paley (`m = fun _ ↦ 2`) concrete evaluation check on all three branches of Gát's lemma
at `A = 2` (`K_4(0) = 5 / 2`, `K_4(e_0) = 1 / 2`, `K_4(e_0 + e_1) = 0`) together with the uniform
$L^1$ bound `∫ x, ‖K_n(x)‖ ∂μ ≤ 21 / 2`. -/
theorem walshPaley_fejerKernel_gat_and_l1_check (n : ℕ) :
    vilenkinFejerKernel (fun _ : ℕ ↦ 2) 4 0 = 5 / 2 ∧
      vilenkinFejerKernel (fun _ : ℕ ↦ 2) 4 (vilenkinBasisElem (fun _ : ℕ ↦ 2) 0) = 1 / 2 ∧
      vilenkinFejerKernel (fun _ : ℕ ↦ 2) 4
        (vilenkinBasisElem (fun _ : ℕ ↦ 2) 0 + vilenkinBasisElem (fun _ : ℕ ↦ 2) 1) = 0 ∧
      ∫ x, ‖vilenkinFejerKernel (fun _ : ℕ ↦ 2) n x‖ ∂(vilenkinMeasure (fun _ : ℕ ↦ 2)) ≤
        21 / 2 := by
  classical
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  have he0_sdiff : vilenkinBasisElem (fun _ : ℕ ↦ 2) 0 ∈
      vilenkinZeroInterval (fun _ : ℕ ↦ 2) 0 \ vilenkinZeroInterval (fun _ : ℕ ↦ 2) 1 :=
    ⟨by simp, fun hmem ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by
      have h0 := mem_vilenkinZeroInterval.mp hmem 0 (by omega)
      rwa [vilenkinBasisElem_self] at h0)⟩
  have he01_sdiff : vilenkinBasisElem (fun _ : ℕ ↦ 2) 0 + vilenkinBasisElem (fun _ : ℕ ↦ 2) 1 ∈
      vilenkinZeroInterval (fun _ : ℕ ↦ 2) 0 \ vilenkinZeroInterval (fun _ : ℕ ↦ 2) 1 :=
    ⟨by simp, fun hmem ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by
      have h0 := mem_vilenkinZeroInterval.mp hmem 0 (by omega)
      rwa [Pi.add_apply, vilenkinBasisElem_self,
        vilenkinBasisElem_of_ne _ (by omega), add_zero] at h0)⟩
  have he01_notMem2 : vilenkinBasisElem (fun _ : ℕ ↦ 2) 0 + vilenkinBasisElem (fun _ : ℕ ↦ 2) 1 ∉
      vilenkinInterval (fun _ : ℕ ↦ 2) 2 (vilenkinBasisElem (fun _ : ℕ ↦ 2) 0) := fun hmem ↦
    (one_ne_zero : (1 : ZMod 2) ≠ 0) (by
      have h1 := mem_vilenkinInterval.mp hmem 1 (by omega)
      rwa [Pi.add_apply, vilenkinBasisElem_of_ne _ (by omega),
        vilenkinBasisElem_self, zero_add] at h1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hK := walshPaley_vilenkinFejerKernel_two_pow_of_mem_vilenkinZeroInterval (A := 2)
      (zero_mem_vilenkinZeroInterval _ 2)
    norm_num at hK
    exact hK
  · rw [h4, walshPaley_vilenkinFejerKernel_two_pow_of_mem_sdiff (by omega) he0_sdiff,
      ite_eq_left (self_mem_vilenkinInterval _ 2 _)]; norm_num
  · rw [h4, walshPaley_vilenkinFejerKernel_two_pow_of_mem_sdiff (by omega) he01_sdiff,
      ite_eq_right he01_notMem2]
  · exact (integral_norm_vilenkinFejerKernel_le (B := 2) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) n).trans
      (by norm_num)

/-- Ternary Vilenkin (`m = fun _ ↦ 3`) non-vacuity check on the root-of-unity lower bound,
the two-jump shell tail integral (`N = 3, k = 0, l = 1`), and the single-jump shell tail integral
(`N = 2, k = 0`). -/
theorem ternary_fejerKernel_tail_bounds_check :
    4 / 3 ≤ ‖1 - vilenkinRademacher (fun _ : ℕ ↦ 3) 0 (vilenkinBasisElem (fun _ : ℕ ↦ 3) 0)‖ ∧
      ∫ t in vilenkinZeroInterval (fun _ : ℕ ↦ 3) 3,
          ‖vilenkinFejerKernel (fun _ : ℕ ↦ 3) 27
            ((vilenkinBasisElem (fun _ : ℕ ↦ 3) 0 +
              (2 : ℕ) • vilenkinBasisElem (fun _ : ℕ ↦ 3) 1) - t)‖
          ∂(vilenkinMeasure (fun _ : ℕ ↦ 3)) ≤ 41 / 648 ∧
      ∫ t in vilenkinZeroInterval (fun _ : ℕ ↦ 3) 2,
          ‖vilenkinFejerKernel (fun _ : ℕ ↦ 3) 9
            ((2 : ℕ) • vilenkinBasisElem (fun _ : ℕ ↦ 3) 0 - t)‖
          ∂(vilenkinMeasure (fun _ : ℕ ↦ 3)) ≤ 41 / 24 := by
  have hm3 : ∀ j : ℕ, 2 ≤ (fun _ : ℕ ↦ 3) j := fun _ ↦ by norm_num
  have hB3 : ∀ j : ℕ, (fun _ : ℕ ↦ 3) j ≤ 3 := fun _ ↦ le_rfl
  refine ⟨?_, ?_, ?_⟩
  · have hne : vilenkinBasisElem (fun _ : ℕ ↦ 3) 0 0 ≠ 0 := by rw [vilenkinBasisElem_self]; decide
    simpa using four_div_le_norm_one_sub_vilenkinRademacher hm3 hB3 hne
  · have hx_two : vilenkinBasisElem (fun _ : ℕ ↦ 3) 0 +
        (2 : ℕ) • vilenkinBasisElem (fun _ : ℕ ↦ 3) 1 ∈
        vilenkinInterval (fun _ : ℕ ↦ 3) 2
          ((1 : ℕ) • vilenkinBasisElem (fun _ : ℕ ↦ 3) 0 +
            (2 : ℕ) • vilenkinBasisElem (fun _ : ℕ ↦ 3) 1) := by
      rw [one_smul]; exact self_mem_vilenkinInterval _ 2 _
    have hn27 : vilenkinModulus (fun _ : ℕ ↦ 3) 3 ≤ 27 := by
      rw [ternary_vilenkinModulus]; norm_num
    refine (setIntegral_norm_vilenkinFejerKernel_sub_le_of_mem_twoJump hm3 hB3
      (k := 0) (l := 1) (N := 3) (n := 27) (xk := 1) (xl := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hx_two hn27).trans_eq
      ?_
    rw [ternary_vilenkinModulus, ternary_vilenkinModulus, ternary_vilenkinModulus]; norm_num
  · have hn9 : vilenkinModulus (fun _ : ℕ ↦ 3) 2 ≤ 9 := by rw [ternary_vilenkinModulus]; norm_num
    refine (setIntegral_norm_vilenkinFejerKernel_sub_le_of_mem_singleJump hm3 hB3
      (k := 0) (N := 2) (n := 9) (xk := 2)
      (by decide) (by decide) (by decide) (self_mem_vilenkinInterval _ 2 _) hn9).trans_eq ?_
    rw [ternary_vilenkinModulus, ternary_vilenkinModulus]; norm_num

end VilenkinHarmonic
