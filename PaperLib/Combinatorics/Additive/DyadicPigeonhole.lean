module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Weighted Dyadic Pigeonhole Principle on Finite Sets

This module develops the weighted dyadic pigeonhole principle for real-valued functions on an
arbitrary finite set $\Omega$ without assuming decidable equality on the ambient type $\alpha$ or
nonnegativity of the objective function $f : \alpha \to \mathbb{R}$.

1. **Dyadic weight shells (`Finset.dyadicShell`)**: Given $\Omega \subseteq \alpha$,
   $f : \alpha \to \mathbb{R}$, and $\tau \in \mathbb{R}$, `Finset.dyadicShell Ω f τ` is
   $\{x \in \Omega : \tau \le f(x) < 2\tau\}$. We give its membership, subset, monotonicity,
   emptiness, pairwise disjointness across geometric scales $\tau_0 \cdot 2^j$, and weighted
   sum/cardinality bounds.
2. **Scale and weight positivity**: For $0 \le w$, $f \le M$ on $\Omega$, and
   $0 < K \le \sum_{x \in \Omega} f(x) w(x)$, the total weight $W = \sum_{x \in \Omega} w(x)$
   satisfies $0 < W$ and $0 < K / W \le M$; under $f(x) w(x) > 0 \implies 1 \le f(x)$, we also
   obtain $1 \le M$.
3. **General positive-scale & unit-gap weighted dyadic pigeonhole**: For any cutoff $\tau_0 > 0$,
   the upper slice $\{x \in \Omega : \tau_0 \le f(x)\}$ partitions into
   $\lfloor \log_2(M / \tau_0) \rfloor + 1$ pairwise disjoint dyadic shells at scales
   $\tau_0 \cdot 2^j$. Choosing $\tau_0 = K / (2W)$ gives the general bound with denominator
   $2 + 2\log_2(2MW / K)$ (no $1 \le f$ or $0 \le f$ needed); under the unit-gap condition
   $f(x) w(x) > 0 \implies 1 \le f(x)$, choosing $\tau_0 = \max(1, K / (2W))$ yields the sharp
   denominator $2 + 2\log_2 M$ and $\max(1, K / (2W)) \le \tau \le M$.
4. **Natural-logarithm bounds & degree specialization**: For $2 \le M$, explicit conversions
   give $2 + 2\log_2 M \le (4 / \log 2)\log M \le 6\log M$, together with an $\mathbb{N}$-valued
   degree-function specialization.
5. **Sharpness counterexamples & non-vacuity witnesses**: Over every nonempty $\alpha$, dropping
   $w \le f$ breaks $2\tau \sum_{x \in D} w(x) \le 4\tau^2 |D|$, dropping $1 \le f$ breaks
   $K / (2 + 2\log_2 M) \le \sum_{x \in D} f(x) w(x)$, and weakening $0 < K$ to $0 \le K$ breaks
   the existence of a nonempty dyadic subset $D \subseteq \Omega$. Positive witnesses are
   constructed on `Finset ℤ`.

## Main declarations

* `Finset.dyadicShell`, `Finset.dyadicShell_def`, `Finset.mem_dyadicShell_iff`,
  `Finset.dyadicShell_subset`, `Finset.dyadicShell_mono`, `Finset.dyadicShell_empty`,
  `Finset.dyadicShell_eq_empty_of_nonpos`, `Finset.pos_of_dyadicShell_nonempty`,
  `Finset.dyadicShell_eq_empty_of_lt`, `Finset.dyadicShell_eq_empty_of_two_mul_le`,
  `Finset.disjoint_dyadicShell_of_two_mul_le`, `Finset.disjoint_dyadicShell_two_pow`,
  `Finset.pairwiseDisjoint_dyadicShell_two_pow`, `Finset.tau_mul_sum_le_sum_mul_dyadicShell`,
  `Finset.sum_mul_le_two_mul_tau_sum_dyadicShell`, `Finset.two_mul_tau_sum_dyadicShell_le`,
  `Finset.sum_le_two_mul_tau_card_dyadicShell_of_le`,
  `Finset.two_mul_tau_sum_le_four_mul_sq_card_dyadicShell_of_le`.
* `Finset.sum_pos_of_sum_mul_ge`, `Finset.sum_mul_le_mul_sum_of_le`,
  `Finset.div_sum_le_of_sum_mul_ge`, `Finset.pos_of_le_of_sum_mul_ge`,
  `Finset.one_le_of_le_of_sum_mul_ge`.
* `Finset.sum_dyadicShell_range_eq_sum_filter`,
  `Finset.exists_dyadicShell_two_pow_sum_mul_ge_of_cutoff`,
  `Finset.exists_dyadicShell_sum_mul_ge`, `Finset.exists_dyadicShell_sum_mul_ge_le_min`,
  `Finset.exists_dyadicShell_sum_mul_ge_of_one_le`,
  `Finset.exists_dyadicShell_sum_mul_ge_le_min_of_one_le`.
* `Finset.two_add_two_mul_logb_le_div_log_mul_log`, `Finset.two_add_two_mul_logb_le_six_mul_log`,
  `Finset.div_two_add_two_mul_logb_ge_log`, `Finset.div_six_mul_log_le_div_two_add_two_mul_logb`,
  `Finset.exists_dyadicShell_sum_mul_ge_log_of_one_le`, `Finset.exists_dyadicShell_natCast_sum_ge`.
* `Finset.not_forall_dyadicPigeonhole_without_weight_le`,
  `Finset.not_forall_dyadicPigeonhole_without_one_le`,
  `Finset.not_forall_dyadicPigeonhole_without_pos`, `Finset.dyadicShell_int_witness_shells`,
  `Finset.exists_dyadicShell_int_witness_unit_gap`,
  `Finset.exists_dyadicShell_int_witness_unit_gap_low_threshold`,
  `Finset.exists_dyadicShell_int_witness_signed_f`.
-/

@[expose] public section

open scoped BigOperators

namespace Finset

/-! ### 1. Dyadic Weight Shells -/

section DyadicShell

variable {α : Type*}

/-- The *dyadic shell* of a finite set $\Omega$ under $f : \alpha \to \mathbb{R}$ at scale
$\tau \in \mathbb{R}$: $\{x \in \Omega : \tau \le f(x) < 2\tau\}$. -/
noncomputable def dyadicShell (Ω : Finset α) (f : α → ℝ) (τ : ℝ) : Finset α := by
  classical
  exact Ω.filter fun x ↦ τ ≤ f x ∧ f x < 2 * τ

/-- Definitional unfolding of `Finset.dyadicShell`. -/
lemma dyadicShell_def (Ω : Finset α) (f : α → ℝ) (τ : ℝ) :
    dyadicShell Ω f τ = Ω.filter fun x ↦ τ ≤ f x ∧ f x < 2 * τ := by
  classical
  ext x; simp [dyadicShell]

/-- Membership characterization of `Finset.dyadicShell`. -/
@[simp, grind =]
lemma mem_dyadicShell_iff {Ω : Finset α} {f : α → ℝ} {τ : ℝ} {x : α} :
    x ∈ dyadicShell Ω f τ ↔ x ∈ Ω ∧ τ ≤ f x ∧ f x < 2 * τ := by
  classical
  simp [dyadicShell]

/-- Every dyadic shell of $\Omega$ is a subset of $\Omega$. -/
lemma dyadicShell_subset {Ω : Finset α} {f : α → ℝ} {τ : ℝ} :
    dyadicShell Ω f τ ⊆ Ω := fun _ hx ↦ (mem_dyadicShell_iff.mp hx).1

/-- Monotonicity of `Finset.dyadicShell` with respect to set inclusion. -/
lemma dyadicShell_mono {Ω₁ Ω₂ : Finset α} {f : α → ℝ} {τ : ℝ} (h : Ω₁ ⊆ Ω₂) :
    dyadicShell Ω₁ f τ ⊆ dyadicShell Ω₂ f τ := fun _ hx ↦ by
  rcases mem_dyadicShell_iff.mp hx with ⟨hx₁, hlo, hhi⟩
  exact mem_dyadicShell_iff.mpr ⟨h hx₁, hlo, hhi⟩

/-- The dyadic shell of the empty set is empty. -/
@[simp, grind =]
lemma dyadicShell_empty (f : α → ℝ) (τ : ℝ) : dyadicShell (∅ : Finset α) f τ = ∅ := by
  ext x; simp

/-- Any dyadic shell at a nonpositive scale $\tau \le 0$ is empty. -/
lemma dyadicShell_eq_empty_of_nonpos {Ω : Finset α} {f : α → ℝ} {τ : ℝ} (hτ : τ ≤ 0) :
    dyadicShell Ω f τ = ∅ := by
  ext x
  simp only [mem_dyadicShell_iff, notMem_empty, iff_false]
  rintro ⟨_, hlo, hhi⟩
  linarith

/-- If a dyadic shell at scale $\tau$ is nonempty, then $\tau > 0$. -/
lemma pos_of_dyadicShell_nonempty {Ω : Finset α} {f : α → ℝ} {τ : ℝ}
    (hne : (dyadicShell Ω f τ).Nonempty) : 0 < τ := by
  obtain ⟨x, hx⟩ := hne
  rcases mem_dyadicShell_iff.mp hx with ⟨_, hlo, hhi⟩
  linarith

/-- If $f(x) < \tau$ for all $x \in \Omega$, then `dyadicShell Ω f τ = ∅`. -/
lemma dyadicShell_eq_empty_of_lt {Ω : Finset α} {f : α → ℝ} {τ : ℝ}
    (h : ∀ x ∈ Ω, f x < τ) : dyadicShell Ω f τ = ∅ := by
  ext x
  simp only [mem_dyadicShell_iff, notMem_empty, iff_false]
  rintro ⟨hxΩ, hlo, _⟩
  exact (h x hxΩ).not_ge hlo

/-- If $2\tau \le f(x)$ for all $x \in \Omega$, then `dyadicShell Ω f τ = ∅`. -/
lemma dyadicShell_eq_empty_of_two_mul_le {Ω : Finset α} {f : α → ℝ} {τ : ℝ}
    (h : ∀ x ∈ Ω, 2 * τ ≤ f x) : dyadicShell Ω f τ = ∅ := by
  ext x
  simp only [mem_dyadicShell_iff, notMem_empty, iff_false]
  rintro ⟨hxΩ, _, hhi⟩
  exact hhi.not_ge (h x hxΩ)

/-- Two dyadic shells at scales $\tau_1, \tau_2$ with $2\tau_1 \le \tau_2$ are disjoint. -/
lemma disjoint_dyadicShell_of_two_mul_le {Ω : Finset α} {f : α → ℝ} {τ₁ τ₂ : ℝ}
    (h : 2 * τ₁ ≤ τ₂) : Disjoint (dyadicShell Ω f τ₁) (dyadicShell Ω f τ₂) := by
  rw [disjoint_left]
  intro x hx₁ hx₂
  linarith [(mem_dyadicShell_iff.mp hx₁).2.2, (mem_dyadicShell_iff.mp hx₂).2.1]

/-- Distinct geometric dyadic shells at scales $\tau_0 \cdot 2^j$ and $\tau_0 \cdot 2^k$
($j \ne k$) are disjoint for every $\tau_0 \in \mathbb{R}$. -/
lemma disjoint_dyadicShell_two_pow (Ω : Finset α) (f : α → ℝ) (τ₀ : ℝ) {j k : ℕ}
    (hjk : j ≠ k) :
    Disjoint (dyadicShell Ω f (τ₀ * 2 ^ j)) (dyadicShell Ω f (τ₀ * 2 ^ k)) := by
  by_cases hτ₀ : τ₀ ≤ 0
  · rw [dyadicShell_eq_empty_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hτ₀ (by positivity))]
    exact disjoint_empty_left _
  · have hpos : 0 < τ₀ := not_le.mp hτ₀
    have hstep : ∀ {a b : ℕ}, a < b → 2 * (τ₀ * (2 : ℝ) ^ a) ≤ τ₀ * (2 : ℝ) ^ b :=
      fun {a b} hlt ↦ by
        calc 2 * (τ₀ * (2 : ℝ) ^ a) = τ₀ * (2 : ℝ) ^ (a + 1) := by rw [pow_succ]; ring
          _ ≤ τ₀ * (2 : ℝ) ^ b :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hlt) hpos.le
    rcases lt_or_gt_of_ne hjk with hlt | hlt
    · exact disjoint_dyadicShell_of_two_mul_le (hstep hlt)
    · exact (disjoint_dyadicShell_of_two_mul_le (hstep hlt)).symm

/-- Pairwise disjointness of the geometric family `j ↦ dyadicShell Ω f (τ₀ * 2 ^ j)`. -/
lemma pairwiseDisjoint_dyadicShell_two_pow (Ω : Finset α) (f : α → ℝ) (τ₀ : ℝ) (s : Set ℕ) :
    s.PairwiseDisjoint fun j ↦ dyadicShell Ω f (τ₀ * 2 ^ j) :=
  fun _ _ _ _ hjk ↦ disjoint_dyadicShell_two_pow Ω f τ₀ hjk

/-- Lower weighted sum bound on a dyadic shell when $0 \le w$ on $\Omega$. -/
lemma tau_mul_sum_le_sum_mul_dyadicShell {Ω : Finset α} {w f : α → ℝ} {τ : ℝ}
    (hw : ∀ x ∈ Ω, 0 ≤ w x) :
    τ * ∑ x ∈ dyadicShell Ω f τ, w x ≤ ∑ x ∈ dyadicShell Ω f τ, f x * w x := by
  rw [mul_sum]
  exact sum_le_sum fun x hx ↦
    mul_le_mul_of_nonneg_right (mem_dyadicShell_iff.mp hx).2.1 (hw x (dyadicShell_subset hx))

/-- Upper weighted sum bound on a dyadic shell when $0 \le w$ on $\Omega$. -/
lemma sum_mul_le_two_mul_tau_sum_dyadicShell {Ω : Finset α} {w f : α → ℝ} {τ : ℝ}
    (hw : ∀ x ∈ Ω, 0 ≤ w x) :
    ∑ x ∈ dyadicShell Ω f τ, f x * w x ≤ 2 * τ * ∑ x ∈ dyadicShell Ω f τ, w x := by
  rw [mul_sum]
  exact sum_le_sum fun x hx ↦
    mul_le_mul_of_nonneg_right (mem_dyadicShell_iff.mp hx).2.2.le (hw x (dyadicShell_subset hx))

/-- Comparison between shell weight sum and total weight sum for $\tau \ge 0$. -/
lemma two_mul_tau_sum_dyadicShell_le {Ω : Finset α} {w f : α → ℝ} {τ : ℝ}
    (hw : ∀ x ∈ Ω, 0 ≤ w x) (hτ : 0 ≤ τ) :
    2 * τ * ∑ x ∈ dyadicShell Ω f τ, w x ≤ 2 * τ * ∑ x ∈ Ω, w x :=
  mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg dyadicShell_subset fun x hx _ ↦ hw x hx)
    (mul_nonneg zero_le_two hτ)

/-- Weight-sum cardinality bound on a dyadic shell: $\sum_{x \in D} w(x) \le 2\tau |D|$ when
$w(x) \le f(x)$ on $\{x \in \Omega : \tau \le f(x)\}$. -/
lemma sum_le_two_mul_tau_card_dyadicShell_of_le {Ω : Finset α} {w f : α → ℝ} {τ : ℝ}
    (hwf : ∀ x ∈ Ω, τ ≤ f x → w x ≤ f x) :
    ∑ x ∈ dyadicShell Ω f τ, w x ≤ 2 * τ * (#(dyadicShell Ω f τ) : ℝ) := by
  calc ∑ x ∈ dyadicShell Ω f τ, w x
      ≤ ∑ _x ∈ dyadicShell Ω f τ, (2 * τ) := sum_le_sum fun x hx ↦ by
        rcases mem_dyadicShell_iff.mp hx with ⟨hxΩ, hlo, hhi⟩
        exact (hwf x hxΩ hlo).trans hhi.le
    _ = 2 * τ * (#(dyadicShell Ω f τ) : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Quadratic cardinality bound on a dyadic shell: $2\tau \sum_{x \in D} w(x) \le 4\tau^2 |D|$
when $w(x) \le f(x)$ on $\{x \in \Omega : \tau \le f(x)\}$ (unconditional in $\tau$). -/
lemma two_mul_tau_sum_le_four_mul_sq_card_dyadicShell_of_le {Ω : Finset α} {w f : α → ℝ} {τ : ℝ}
    (hwf : ∀ x ∈ Ω, τ ≤ f x → w x ≤ f x) :
    2 * τ * ∑ x ∈ dyadicShell Ω f τ, w x ≤ 4 * τ ^ 2 * (#(dyadicShell Ω f τ) : ℝ) := by
  by_cases hτ : 0 ≤ τ
  · calc 2 * τ * ∑ x ∈ dyadicShell Ω f τ, w x
        ≤ 2 * τ * (2 * τ * (#(dyadicShell Ω f τ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_le_two_mul_tau_card_dyadicShell_of_le hwf)
            (mul_nonneg zero_le_two hτ)
      _ = 4 * τ ^ 2 * (#(dyadicShell Ω f τ) : ℝ) := by ring
  · rw [dyadicShell_eq_empty_of_nonpos (not_le.mp hτ).le]; simp

end DyadicShell

/-! ### 2. Weight and Scale Positivity Consequences -/

section WeightAndScaleBounds

variable {α : Type*}

/-- If $0 \le w$ on $\Omega$ and $0 < K \le \sum_{x \in \Omega} f(x) w(x)$, then
$0 < \sum_{x \in \Omega} w(x)$. -/
lemma sum_pos_of_sum_mul_ge {Ω : Finset α} {w f : α → ℝ} {K : ℝ}
    (hw : ∀ x ∈ Ω, 0 ≤ w x) (hK : 0 < K) (hsum : K ≤ ∑ x ∈ Ω, f x * w x) :
    0 < ∑ x ∈ Ω, w x := by
  refine lt_of_le_of_ne (sum_nonneg hw) fun hzero ↦ ?_
  have hw0 := (sum_eq_zero_iff_of_nonneg hw).mp hzero.symm
  have hfz : ∑ x ∈ Ω, f x * w x = 0 := sum_eq_zero fun x hx ↦ by rw [hw0 x hx, mul_zero]
  linarith

/-- If $0 \le w$ and $f \le M$ on $\Omega$, then
$\sum_{x \in \Omega} f(x) w(x) \le M \sum_{x \in \Omega} w(x)$. -/
lemma sum_mul_le_mul_sum_of_le {Ω : Finset α} {w f : α → ℝ} {M : ℝ}
    (hw : ∀ x ∈ Ω, 0 ≤ w x) (hfM : ∀ x ∈ Ω, f x ≤ M) :
    ∑ x ∈ Ω, f x * w x ≤ M * ∑ x ∈ Ω, w x := by
  rw [mul_sum]
  exact sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right (hfM x hx) (hw x hx)

/-- If $0 \le w$ and $f \le M$ on $\Omega$ with $0 < K \le \sum_{x \in \Omega} f(x) w(x)$, then
$K / \sum_{x \in \Omega} w(x) \le M$. -/
lemma div_sum_le_of_sum_mul_ge {Ω : Finset α} {w f : α → ℝ} {M K : ℝ}
    (hw : ∀ x ∈ Ω, 0 ≤ w x) (hfM : ∀ x ∈ Ω, f x ≤ M)
    (hK : 0 < K) (hsum : K ≤ ∑ x ∈ Ω, f x * w x) :
    K / ∑ x ∈ Ω, w x ≤ M :=
  (div_le_iff₀ (sum_pos_of_sum_mul_ge hw hK hsum)).mpr
    (hsum.trans (sum_mul_le_mul_sum_of_le hw hfM))

/-- If $0 \le w$ and $f \le M$ on $\Omega$ with $0 < K \le \sum_{x \in \Omega} f(x) w(x)$, then
$0 < M$. -/
lemma pos_of_le_of_sum_mul_ge {Ω : Finset α} {w f : α → ℝ} {M K : ℝ}
    (hw : ∀ x ∈ Ω, 0 ≤ w x) (hfM : ∀ x ∈ Ω, f x ≤ M)
    (hK : 0 < K) (hsum : K ≤ ∑ x ∈ Ω, f x * w x) : 0 < M :=
  lt_of_lt_of_le (div_pos hK (sum_pos_of_sum_mul_ge hw hK hsum))
    (div_sum_le_of_sum_mul_ge hw hfM hK hsum)

/-- Under the unit-gap condition $f(x) w(x) > 0 \implies 1 \le f(x)$ on $\Omega$, if $f \le M$ on
$\Omega$ and $0 < K \le \sum_{x \in \Omega} f(x) w(x)$, then $1 \le M$. -/
lemma one_le_of_le_of_sum_mul_ge {Ω : Finset α} {w f : α → ℝ} {M K : ℝ}
    (hfM : ∀ x ∈ Ω, f x ≤ M) (hf1 : ∀ x ∈ Ω, 0 < f x * w x → 1 ≤ f x)
    (hK : 0 < K) (hsum : K ≤ ∑ x ∈ Ω, f x * w x) : 1 ≤ M := by
  obtain ⟨x, hxΩ, hfxw⟩ : ∃ x ∈ Ω, 0 < f x * w x := by
    by_contra! hle
    linarith [sum_nonpos hle]
  exact (hf1 x hxΩ hfxw).trans (hfM x hxΩ)

end WeightAndScaleBounds

/-! ### 3. Dyadic Shell Decomposition and Weighted Dyadic Pigeonhole -/

section DyadicPigeonhole

variable {α : Type*}

private lemma two_pow_floor_logb_bounds {τ₀ y : ℝ} (hτ₀ : 0 < τ₀) (hy : τ₀ ≤ y) :
    let j := Nat.floor (Real.logb 2 (y / τ₀))
    τ₀ * (2 : ℝ) ^ j ≤ y ∧ y < 2 * (τ₀ * (2 : ℝ) ^ j) := by
  intro j
  have hdiv_ge : 1 ≤ y / τ₀ := (one_le_div hτ₀).mpr hy
  have hdiv_pos : 0 < y / τ₀ := lt_of_lt_of_le zero_lt_one hdiv_ge
  have hj_le : (j : ℝ) ≤ Real.logb 2 (y / τ₀) := Nat.floor_le (Real.logb_nonneg one_lt_two hdiv_ge)
  have hj_lt : Real.logb 2 (y / τ₀) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2_ne : (2 : ℝ) ≠ 1 := by norm_num
  have hlo : (2 : ℝ) ^ j ≤ y / τ₀ := by
    calc (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) := (Real.rpow_natCast 2 j).symm
      _ ≤ (2 : ℝ) ^ Real.logb 2 (y / τ₀) := Real.rpow_le_rpow_of_exponent_le one_le_two hj_le
      _ = y / τ₀ := Real.rpow_logb zero_lt_two h2_ne hdiv_pos
  have hhi : y / τ₀ < (2 : ℝ) ^ (j + 1) := by
    calc y / τ₀ = (2 : ℝ) ^ Real.logb 2 (y / τ₀) := (Real.rpow_logb zero_lt_two h2_ne hdiv_pos).symm
      _ < (2 : ℝ) ^ ((j : ℝ) + 1) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hj_lt
      _ = (2 : ℝ) ^ (j + 1) := by rw [← Real.rpow_natCast]; norm_cast
  exact ⟨(mul_le_mul_of_nonneg_left hlo hτ₀.le).trans_eq (mul_div_cancel₀ y hτ₀.ne'),
    by calc y = τ₀ * (y / τ₀) := (mul_div_cancel₀ y hτ₀.ne').symm
      _ < τ₀ * (2 : ℝ) ^ (j + 1) := mul_lt_mul_of_pos_left hhi hτ₀
      _ = 2 * (τ₀ * (2 : ℝ) ^ j) := by rw [pow_succ]; ring⟩

/-- **Finite dyadic shell sum decomposition**: for any $\tau_0 > 0$ and $f \le M$ on $\Omega$, the
upper slice $\{x \in \Omega : \tau_0 \le f(x)\}$ is partitioned by the
$\lfloor \log_2(M / \tau_0) \rfloor + 1$ pairwise disjoint dyadic shells
$\mathrm{dyadicShell}(\Omega, f, \tau_0 \cdot 2^j)$. -/
theorem sum_dyadicShell_range_eq_sum_filter {Ω : Finset α} {f g : α → ℝ} {τ₀ M : ℝ}
    (hτ₀ : 0 < τ₀) (hfM : ∀ x ∈ Ω, f x ≤ M) :
    ∑ j ∈ range (Nat.floor (Real.logb 2 (M / τ₀)) + 1),
        ∑ x ∈ dyadicShell Ω f (τ₀ * 2 ^ j), g x =
      ∑ x ∈ Ω.filter fun x ↦ τ₀ ≤ f x, g x := by
  classical
  set k : ℕ := Nat.floor (Real.logb 2 (M / τ₀))
  have hcover : (range (k + 1)).biUnion (fun j ↦ dyadicShell Ω f (τ₀ * 2 ^ j)) =
      Ω.filter fun x ↦ τ₀ ≤ f x := by
    ext x
    simp only [mem_biUnion, mem_range, mem_dyadicShell_iff, mem_filter]
    constructor
    · rintro ⟨j, _, hxΩ, hlo, _⟩
      exact ⟨hxΩ, (le_mul_of_one_le_right hτ₀.le (one_le_pow₀ one_le_two)).trans hlo⟩
    · rintro ⟨hxΩ, hfx⟩
      have hlog_le : Real.logb 2 (f x / τ₀) ≤ Real.logb 2 (M / τ₀) :=
        Real.logb_le_logb_of_le one_lt_two (div_pos (lt_of_lt_of_le hτ₀ hfx) hτ₀)
          (div_le_div_of_nonneg_right (hfM x hxΩ) hτ₀.le)
      have hb := two_pow_floor_logb_bounds hτ₀ hfx
      exact ⟨_, Nat.lt_succ_of_le (Nat.floor_mono hlog_le), hxΩ, hb.1, hb.2⟩
  rw [← hcover, sum_biUnion]
  exact fun _ _ _ _ hjl ↦ disjoint_dyadicShell_two_pow Ω f τ₀ hjl

/-- **Abstract cutoff dyadic pigeonhole theorem**: if $0 < \tau_0 \le M$, $f \le M$ on $\Omega$,
$0 < K$, and the upper slice $\{x \in \Omega : \tau_0 \le f(x)\}$ carries weighted mass at least
$K / 2$, then some dyadic shell at scale $\tau = \tau_0 \cdot 2^j \in [\tau_0, M]$ is nonempty
and carries weighted mass at least $K / (2 + 2\log_2(M / \tau_0))$. -/
theorem exists_dyadicShell_two_pow_sum_mul_ge_of_cutoff {Ω : Finset α} {w f : α → ℝ}
    {τ₀ M K : ℝ} (hτ₀ : 0 < τ₀) (hτ₀M : τ₀ ≤ M) (hfM : ∀ x ∈ Ω, f x ≤ M)
    (hK : 0 < K) (hhigh : K / 2 ≤ ∑ x ∈ Ω.filter fun x ↦ τ₀ ≤ f x, f x * w x) :
    ∃ j < Nat.floor (Real.logb 2 (M / τ₀)) + 1,
      (dyadicShell Ω f (τ₀ * 2 ^ j)).Nonempty ∧
      τ₀ ≤ τ₀ * 2 ^ j ∧ τ₀ * 2 ^ j ≤ M ∧
      K / (2 + 2 * Real.logb 2 (M / τ₀)) ≤
        ∑ x ∈ dyadicShell Ω f (τ₀ * 2 ^ j), f x * w x := by
  set k : ℕ := Nat.floor (Real.logb 2 (M / τ₀))
  set m : ℕ := k + 1
  have hk_le : (k : ℝ) ≤ Real.logb 2 (M / τ₀) :=
    Nat.floor_le (Real.logb_nonneg one_lt_two ((one_le_div hτ₀).mpr hτ₀M))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hsum_eq := sum_dyadicShell_range_eq_sum_filter (g := fun x ↦ f x * w x) hτ₀ hfM
  have hex : ∃ j ∈ range m,
      K / (2 * (m : ℝ)) ≤ ∑ x ∈ dyadicShell Ω f (τ₀ * 2 ^ j), f x * w x := by
    by_contra! hlt
    have hlt_sum := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (Nat.succ_ne_zero k)) hlt
    have hrhs : ∑ _j ∈ range m, (K / (2 * (m : ℝ))) = K / 2 := by
      rw [sum_const, card_range, nsmul_eq_mul]; field_simp [hm_pos.ne']
    linarith
  obtain ⟨j, hj_mem, hj_sum⟩ := hex
  have hj_lt : j < m := mem_range.mp hj_mem
  have h2m_le : 2 * (m : ℝ) ≤ 2 + 2 * Real.logb 2 (M / τ₀) := by
    have hm_cast : (m : ℝ) = (k : ℝ) + 1 := by exact_mod_cast rfl
    linarith
  have hne : (dyadicShell Ω f (τ₀ * 2 ^ j)).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, sum_empty] at hj_sum
    have : 0 < K / (2 * (m : ℝ)) := by positivity
    linarith
  have hτ_hi : τ₀ * (2 : ℝ) ^ j ≤ M :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (Nat.lt_succ_iff.mp hj_lt))
      hτ₀.le).trans (two_pow_floor_logb_bounds hτ₀ hτ₀M).1
  exact ⟨j, hj_lt, hne, le_mul_of_one_le_right hτ₀.le (one_le_pow₀ one_le_two), hτ_hi,
    (div_le_div_of_nonneg_left hK.le (by positivity) h2m_le).trans hj_sum⟩

private lemma filter_low_sum_le_half_of_cutoff {Ω : Finset α} {w f : α → ℝ} {τ₀ K : ℝ}
    (hw : ∀ x ∈ Ω, 0 ≤ w x) (hτ₀ : 0 < τ₀) (hτ₀_mul : τ₀ * ∑ x ∈ Ω, w x = K / 2)
    (hsum : K ≤ ∑ x ∈ Ω, f x * w x) :
    K / 2 ≤ ∑ x ∈ Ω.filter fun x ↦ τ₀ ≤ f x, f x * w x := by
  have hpart := sum_filter_add_sum_filter_not Ω (fun x ↦ τ₀ ≤ f x) (fun x ↦ f x * w x)
  have hlow : ∑ x ∈ Ω.filter (fun x ↦ ¬ τ₀ ≤ f x), f x * w x ≤ K / 2 := by
    calc ∑ x ∈ Ω.filter (fun x ↦ ¬ τ₀ ≤ f x), f x * w x
        ≤ ∑ x ∈ Ω.filter (fun x ↦ ¬ τ₀ ≤ f x), τ₀ * w x := sum_le_sum fun x hx ↦ by
          rw [mem_filter] at hx
          exact mul_le_mul_of_nonneg_right (not_le.mp hx.2).le (hw x hx.1)
      _ = τ₀ * ∑ x ∈ Ω.filter (fun x ↦ ¬ τ₀ ≤ f x), w x := (mul_sum ..).symm
      _ ≤ τ₀ * ∑ x ∈ Ω, w x := mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ ↦ hw x hx) hτ₀.le
      _ = K / 2 := hτ₀_mul
  linarith

/-- **General positive-scale weighted dyadic pigeonhole principle**: for $0 \le w$, $f \le M$ on
$\Omega$ (without requiring $1 \le f$ or $0 \le f$), and $0 < K \le \sum_{x \in \Omega} f(x) w(x)$,
writing $W = \sum_{x \in \Omega} w(x) > 0$, there exists $\tau \in [K / (2W), M]$ with nonempty
dyadic shell $D = \mathrm{dyadicShell}(\Omega, f, \tau)$ such that
$K / (2 + 2\log_2(2MW / K)) \le \sum_{x \in D} f(x) w(x) \le 2\tau \sum_{x \in D} w(x) \le
2\tau W$. -/
theorem exists_dyadicShell_sum_mul_ge {Ω : Finset α} {w f : α → ℝ} {M K : ℝ}
    (hw : ∀ x ∈ Ω, 0 ≤ w x) (hfM : ∀ x ∈ Ω, f x ≤ M) (hK : 0 < K)
    (hsum : K ≤ ∑ x ∈ Ω, f x * w x) :
    ∃ τ : ℝ,
      (dyadicShell Ω f τ).Nonempty ∧
      0 < τ ∧
      K / (2 * ∑ x ∈ Ω, w x) ≤ τ ∧ τ ≤ M ∧
      (∀ x ∈ dyadicShell Ω f τ, τ ≤ f x ∧ f x < 2 * τ) ∧
      K / (2 + 2 * Real.logb 2 (2 * M * (∑ x ∈ Ω, w x) / K)) ≤
        ∑ x ∈ dyadicShell Ω f τ, f x * w x ∧
      ∑ x ∈ dyadicShell Ω f τ, f x * w x ≤ 2 * τ * ∑ x ∈ dyadicShell Ω f τ, w x ∧
      2 * τ * ∑ x ∈ dyadicShell Ω f τ, w x ≤ 2 * τ * ∑ x ∈ Ω, w x := by
  set W : ℝ := ∑ x ∈ Ω, w x
  have hW_pos : 0 < W := sum_pos_of_sum_mul_ge hw hK hsum
  set τ₀ : ℝ := K / (2 * W)
  have hτ₀_pos : 0 < τ₀ := div_pos hK (mul_pos zero_lt_two hW_pos)
  have hτ₀M : τ₀ ≤ M := by
    have hKW : K / W ≤ M := div_sum_le_of_sum_mul_ge hw hfM hK hsum
    have : τ₀ = (K / W) / 2 := by dsimp [τ₀]; ring
    linarith [div_pos hK hW_pos]
  have hτ₀_mul : τ₀ * W = K / 2 := by dsimp [τ₀]; field_simp [hW_pos.ne']
  obtain ⟨j, _, hne, hτ_lo, hτ_hi, hmass⟩ :=
    exists_dyadicShell_two_pow_sum_mul_ge_of_cutoff hτ₀_pos hτ₀M hfM hK
      (filter_low_sum_le_half_of_cutoff hw hτ₀_pos hτ₀_mul hsum)
  have hratio : M / τ₀ = 2 * M * W / K := by dsimp [τ₀]; field_simp [hW_pos.ne', hK.ne']
  rw [hratio] at hmass
  have hτ_pos : 0 < τ₀ * (2 : ℝ) ^ j := lt_of_lt_of_le hτ₀_pos hτ_lo
  exact ⟨τ₀ * (2 : ℝ) ^ j, hne, hτ_pos, hτ_lo, hτ_hi,
    fun _ hx ↦ (mem_dyadicShell_iff.mp hx).2, hmass,
    sum_mul_le_two_mul_tau_sum_dyadicShell hw, two_mul_tau_sum_dyadicShell_le hw hτ_pos.le⟩

/-- **General positive-scale weighted dyadic pigeonhole principle with minimum upper bound**:
adds $w(x) \le f(x)$ on $\{x \in \Omega : K / (2W) \le f(x)\}$ to conclude
$2\tau \sum_{x \in D} w(x) \le \min\{2\tau W, 4\tau^2 |D|\}$. -/
theorem exists_dyadicShell_sum_mul_ge_le_min {Ω : Finset α} {w f : α → ℝ} {M K : ℝ}
    (hw : ∀ x ∈ Ω, 0 ≤ w x) (hfM : ∀ x ∈ Ω, f x ≤ M)
    (hwf : ∀ x ∈ Ω, K / (2 * ∑ x ∈ Ω, w x) ≤ f x → w x ≤ f x)
    (hK : 0 < K) (hsum : K ≤ ∑ x ∈ Ω, f x * w x) :
    ∃ τ : ℝ,
      (dyadicShell Ω f τ).Nonempty ∧
      0 < τ ∧
      K / (2 * ∑ x ∈ Ω, w x) ≤ τ ∧ τ ≤ M ∧
      (∀ x ∈ dyadicShell Ω f τ, τ ≤ f x ∧ f x < 2 * τ) ∧
      K / (2 + 2 * Real.logb 2 (2 * M * (∑ x ∈ Ω, w x) / K)) ≤
        ∑ x ∈ dyadicShell Ω f τ, f x * w x ∧
      ∑ x ∈ dyadicShell Ω f τ, f x * w x ≤ 2 * τ * ∑ x ∈ dyadicShell Ω f τ, w x ∧
      2 * τ * ∑ x ∈ dyadicShell Ω f τ, w x ≤
        min (2 * τ * ∑ x ∈ Ω, w x) (4 * τ ^ 2 * (#(dyadicShell Ω f τ) : ℝ)) := by
  obtain ⟨τ, hne, hτ_pos, hτ_lo, hτ_hi, hreg, hmass, hmid, hW⟩ :=
    exists_dyadicShell_sum_mul_ge hw hfM hK hsum
  exact ⟨τ, hne, hτ_pos, hτ_lo, hτ_hi, hreg, hmass, hmid,
    le_min hW (two_mul_tau_sum_le_four_mul_sq_card_dyadicShell_of_le fun x hx hf ↦
      hwf x hx (hτ_lo.trans hf))⟩

/-- **Unit-gap sharp weighted dyadic pigeonhole principle**: for $0 \le w$, $f \le M$, and
$f(x) w(x) > 0 \implies 1 \le f(x)$ on $\Omega$, with $0 < K \le \sum_{x \in \Omega} f(x) w(x)$,
there exists $\tau \in [\max(1, K / (2W)), M]$ with nonempty dyadic shell
$D = \mathrm{dyadicShell}(\Omega, f, \tau)$ satisfying
$K / (2 + 2\log_2 M) \le \sum_{x \in D} f(x) w(x) \le 2\tau \sum_{x \in D} w(x) \le 2\tau W$. -/
theorem exists_dyadicShell_sum_mul_ge_of_one_le {Ω : Finset α} {w f : α → ℝ} {M K : ℝ}
    (hw : ∀ x ∈ Ω, 0 ≤ w x) (hfM : ∀ x ∈ Ω, f x ≤ M)
    (hf1 : ∀ x ∈ Ω, 0 < f x * w x → 1 ≤ f x) (hK : 0 < K)
    (hsum : K ≤ ∑ x ∈ Ω, f x * w x) :
    ∃ τ : ℝ,
      (dyadicShell Ω f τ).Nonempty ∧
      max 1 (K / (2 * ∑ x ∈ Ω, w x)) ≤ τ ∧ τ ≤ M ∧
      (∀ x ∈ dyadicShell Ω f τ, τ ≤ f x ∧ f x < 2 * τ) ∧
      K / (2 + 2 * Real.logb 2 M) ≤ ∑ x ∈ dyadicShell Ω f τ, f x * w x ∧
      ∑ x ∈ dyadicShell Ω f τ, f x * w x ≤ 2 * τ * ∑ x ∈ dyadicShell Ω f τ, w x ∧
      2 * τ * ∑ x ∈ dyadicShell Ω f τ, w x ≤ 2 * τ * ∑ x ∈ Ω, w x := by
  set W : ℝ := ∑ x ∈ Ω, w x
  have hW_pos : 0 < W := sum_pos_of_sum_mul_ge hw hK hsum
  have h1M : 1 ≤ M := one_le_of_le_of_sum_mul_ge hfM hf1 hK hsum
  set τ₀ : ℝ := max 1 (K / (2 * W))
  have h1τ₀ : 1 ≤ τ₀ := le_max_left _ _
  have hτ₀_pos : 0 < τ₀ := lt_of_lt_of_le zero_lt_one h1τ₀
  have hτ₀M : τ₀ ≤ M := max_le h1M (by
    have hKW : K / W ≤ M := div_sum_le_of_sum_mul_ge hw hfM hK hsum
    have : K / (2 * W) = (K / W) / 2 := by ring
    linarith [div_pos hK hW_pos])
  have hhigh : K / 2 ≤ ∑ x ∈ Ω.filter fun x ↦ τ₀ ≤ f x, f x * w x := by
    by_cases hcmp : 1 ≤ K / (2 * W)
    · have hτ₀_mul : τ₀ * W = K / 2 := by
        dsimp [τ₀]; rw [max_eq_right hcmp]; field_simp [hW_pos.ne']
      exact filter_low_sum_le_half_of_cutoff hw hτ₀_pos hτ₀_mul hsum
    · have hτ₀_eq : τ₀ = 1 := max_eq_left (not_le.mp hcmp).le
      have hpart := sum_filter_add_sum_filter_not Ω (fun x ↦ τ₀ ≤ f x) (fun x ↦ f x * w x)
      have hlow : ∑ x ∈ Ω.filter (fun x ↦ ¬ τ₀ ≤ f x), f x * w x ≤ 0 :=
        sum_nonpos fun x hx ↦ by
          rw [mem_filter, hτ₀_eq] at hx
          by_contra! hpos
          exact hx.2 (hf1 x hx.1 hpos)
      linarith
  obtain ⟨j, _, hne, hτ_lo, hτ_hi, hmass⟩ :=
    exists_dyadicShell_two_pow_sum_mul_ge_of_cutoff hτ₀_pos hτ₀M hfM hK hhigh
  have hlog_le : Real.logb 2 (M / τ₀) ≤ Real.logb 2 M :=
    Real.logb_le_logb_of_le one_lt_two (div_pos (lt_of_lt_of_le zero_lt_one h1M) hτ₀_pos)
      (div_le_self (zero_le_one.trans h1M) h1τ₀)
  have hden_pos : 0 < 2 + 2 * Real.logb 2 (M / τ₀) := by
    linarith [Real.logb_nonneg one_lt_two ((one_le_div hτ₀_pos).mpr hτ₀M)]
  exact ⟨τ₀ * (2 : ℝ) ^ j, hne, hτ_lo, hτ_hi, fun _ hx ↦ (mem_dyadicShell_iff.mp hx).2,
    (div_le_div_of_nonneg_left hK.le hden_pos (by linarith)).trans hmass,
    sum_mul_le_two_mul_tau_sum_dyadicShell hw,
    two_mul_tau_sum_dyadicShell_le hw (hτ₀_pos.le.trans hτ_lo)⟩

/-- **Unit-gap sharp weighted dyadic pigeonhole principle with minimum upper bound**: adds
$w(x) \le f(x)$ on $\{x \in \Omega : 1 \le f(x)\}$ to conclude
$2\tau \sum_{x \in D} w(x) \le \min\{2\tau W, 4\tau^2 |D|\}$. -/
theorem exists_dyadicShell_sum_mul_ge_le_min_of_one_le {Ω : Finset α} {w f : α → ℝ} {M K : ℝ}
    (hw : ∀ x ∈ Ω, 0 ≤ w x) (hfM : ∀ x ∈ Ω, f x ≤ M)
    (hf1 : ∀ x ∈ Ω, 0 < f x * w x → 1 ≤ f x)
    (hwf : ∀ x ∈ Ω, 1 ≤ f x → w x ≤ f x)
    (hK : 0 < K) (hsum : K ≤ ∑ x ∈ Ω, f x * w x) :
    ∃ τ : ℝ,
      (dyadicShell Ω f τ).Nonempty ∧
      max 1 (K / (2 * ∑ x ∈ Ω, w x)) ≤ τ ∧ τ ≤ M ∧
      (∀ x ∈ dyadicShell Ω f τ, τ ≤ f x ∧ f x < 2 * τ) ∧
      K / (2 + 2 * Real.logb 2 M) ≤ ∑ x ∈ dyadicShell Ω f τ, f x * w x ∧
      ∑ x ∈ dyadicShell Ω f τ, f x * w x ≤ 2 * τ * ∑ x ∈ dyadicShell Ω f τ, w x ∧
      2 * τ * ∑ x ∈ dyadicShell Ω f τ, w x ≤
        min (2 * τ * ∑ x ∈ Ω, w x) (4 * τ ^ 2 * (#(dyadicShell Ω f τ) : ℝ)) := by
  obtain ⟨τ, hne, hτ_lo, hτ_hi, hreg, hmass, hmid, hW⟩ :=
    exists_dyadicShell_sum_mul_ge_of_one_le hw hfM hf1 hK hsum
  exact ⟨τ, hne, hτ_lo, hτ_hi, hreg, hmass, hmid,
    le_min hW (two_mul_tau_sum_le_four_mul_sq_card_dyadicShell_of_le fun x hx hf ↦
      hwf x hx (((le_max_left _ _).trans hτ_lo).trans hf))⟩

end DyadicPigeonhole

/-! ### 4. Natural-Logarithm Conversion Bounds and Degree Specialization -/

section LogarithmicBounds

/-- For every $M \ge 2$, $2 + 2\log_2 M \le (4 / \log 2)\log M$. -/
theorem two_add_two_mul_logb_le_div_log_mul_log {M : ℝ} (hM : 2 ≤ M) :
    2 + 2 * Real.logb 2 M ≤ (4 / Real.log 2) * Real.log M := by
  have h1 : 1 ≤ Real.log M / Real.log 2 :=
    (one_le_div (Real.log_pos one_lt_two)).mpr (Real.log_le_log zero_lt_two hM)
  rw [Real.logb]
  have hrhs : (4 / Real.log 2) * Real.log M = 4 * (Real.log M / Real.log 2) := by ring
  linarith

/-- For every $M \ge 2$, $2 + 2\log_2 M \le 6\log M$ (since $\log 2 > 2 / 3$). -/
theorem two_add_two_mul_logb_le_six_mul_log {M : ℝ} (hM : 2 ≤ M) :
    2 + 2 * Real.logb 2 M ≤ 6 * Real.log M := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcoeff : 4 / Real.log 2 ≤ 6 := (div_le_iff₀ hlog2).mpr (by linarith)
  exact (two_add_two_mul_logb_le_div_log_mul_log hM).trans
    (mul_le_mul_of_nonneg_right hcoeff (hlog2.le.trans (Real.log_le_log zero_lt_two hM)))

/-- For $M \ge 2$ and $K \ge 0$, $(\log 2 / 4)(K / \log M) \le K / (2 + 2\log_2 M)$. -/
theorem div_two_add_two_mul_logb_ge_log {M K : ℝ} (hM : 2 ≤ M) (hK : 0 ≤ K) :
    Real.log 2 / 4 * (K / Real.log M) ≤ K / (2 + 2 * Real.logb 2 M) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogM : 0 < Real.log M := lt_of_lt_of_le hlog2 (Real.log_le_log zero_lt_two hM)
  have hden : 0 < 2 + 2 * Real.logb 2 M := by
    linarith [Real.logb_nonneg one_lt_two (by linarith : (1 : ℝ) ≤ M)]
  calc Real.log 2 / 4 * (K / Real.log M)
      = K / ((4 / Real.log 2) * Real.log M) := by field_simp [hlog2.ne', hlogM.ne']
    _ ≤ K / (2 + 2 * Real.logb 2 M) :=
        div_le_div_of_nonneg_left hK hden (two_add_two_mul_logb_le_div_log_mul_log hM)

/-- For $M \ge 2$ and $K \ge 0$, $K / (6\log M) \le K / (2 + 2\log_2 M)$. -/
theorem div_six_mul_log_le_div_two_add_two_mul_logb {M K : ℝ} (hM : 2 ≤ M) (hK : 0 ≤ K) :
    K / (6 * Real.log M) ≤ K / (2 + 2 * Real.logb 2 M) :=
  div_le_div_of_nonneg_left hK
    (by linarith [Real.logb_nonneg one_lt_two (by linarith : (1 : ℝ) ≤ M)])
    (two_add_two_mul_logb_le_six_mul_log hM)

variable {α : Type*}

/-- Natural-logarithm form of `Finset.exists_dyadicShell_sum_mul_ge_of_one_le` for $2 \le M$:
provides both $(\log 2 / 4)(K / \log M)$ and $K / (6\log M)$ lower bounds. -/
theorem exists_dyadicShell_sum_mul_ge_log_of_one_le {Ω : Finset α} {w f : α → ℝ} {M K : ℝ}
    (hM : 2 ≤ M) (hw : ∀ x ∈ Ω, 0 ≤ w x) (hfM : ∀ x ∈ Ω, f x ≤ M)
    (hf1 : ∀ x ∈ Ω, 0 < f x * w x → 1 ≤ f x) (hK : 0 < K)
    (hsum : K ≤ ∑ x ∈ Ω, f x * w x) :
    ∃ τ : ℝ,
      (dyadicShell Ω f τ).Nonempty ∧
      max 1 (K / (2 * ∑ x ∈ Ω, w x)) ≤ τ ∧ τ ≤ M ∧
      (∀ x ∈ dyadicShell Ω f τ, τ ≤ f x ∧ f x < 2 * τ) ∧
      Real.log 2 / 4 * (K / Real.log M) ≤ ∑ x ∈ dyadicShell Ω f τ, f x * w x ∧
      K / (6 * Real.log M) ≤ ∑ x ∈ dyadicShell Ω f τ, f x * w x ∧
      ∑ x ∈ dyadicShell Ω f τ, f x * w x ≤ 2 * τ * ∑ x ∈ dyadicShell Ω f τ, w x ∧
      2 * τ * ∑ x ∈ dyadicShell Ω f τ, w x ≤ 2 * τ * ∑ x ∈ Ω, w x := by
  obtain ⟨τ, hne, hτ_lo, hτ_hi, hreg, hmass, hmid, hW⟩ :=
    exists_dyadicShell_sum_mul_ge_of_one_le hw hfM hf1 hK hsum
  exact ⟨τ, hne, hτ_lo, hτ_hi, hreg,
    (div_two_add_two_mul_logb_ge_log hM hK.le).trans hmass,
    (div_six_mul_log_le_div_two_add_two_mul_logb hM hK.le).trans hmass, hmid, hW⟩

/-- Specialization of the unit-gap dyadic pigeonhole principle to an $\mathbb{N}$-valued degree
function $\mathrm{deg} : \alpha \to \mathbb{N}$ with unit weight $w \equiv 1$ and $2 \le M$:
yields $(\log 2 / 8)(K / \log M) \le \tau |D|$ and $K / (12\log M) \le \tau |D|$. -/
theorem exists_dyadicShell_natCast_sum_ge {Ω : Finset α} {deg : α → ℕ} {M K : ℝ}
    (hM : 2 ≤ M) (hdeg : ∀ x ∈ Ω, (deg x : ℝ) ≤ M) (hK : 0 < K)
    (hsum : K ≤ ∑ x ∈ Ω, (deg x : ℝ)) :
    ∃ τ : ℝ,
      (dyadicShell Ω (fun x ↦ (deg x : ℝ)) τ).Nonempty ∧
      1 ≤ τ ∧ τ ≤ M ∧
      (∀ x ∈ dyadicShell Ω (fun x ↦ (deg x : ℝ)) τ,
        τ ≤ (deg x : ℝ) ∧ (deg x : ℝ) < 2 * τ) ∧
      Real.log 2 / 8 * (K / Real.log M) ≤
        τ * (#(dyadicShell Ω (fun x ↦ (deg x : ℝ)) τ) : ℝ) ∧
      K / (12 * Real.log M) ≤
        τ * (#(dyadicShell Ω (fun x ↦ (deg x : ℝ)) τ) : ℝ) := by
  obtain ⟨τ, hne, hτ_lo, hτ_hi, hreg, hlog_exact, hlog_six, hmid, _⟩ :=
    exists_dyadicShell_sum_mul_ge_log_of_one_le hM
      (fun _ _ ↦ zero_le_one) hdeg
      (fun x _ hpos ↦ by rw [mul_one] at hpos; exact Nat.one_le_cast.mpr (Nat.cast_pos.mp hpos))
      hK (by simpa using hsum)
  have hsum1 : ∑ _x ∈ dyadicShell Ω (fun x ↦ (deg x : ℝ)) τ, (1 : ℝ) =
      (#(dyadicShell Ω (fun x ↦ (deg x : ℝ)) τ) : ℝ) := by simp
  rw [hsum1] at hmid
  have h1 : Real.log 2 / 8 * (K / Real.log M) = Real.log 2 / 4 * (K / Real.log M) / 2 := by ring
  have h2 : K / (12 * Real.log M) = K / (6 * Real.log M) / 2 := by ring
  exact ⟨τ, hne, (le_max_left _ _).trans hτ_lo, hτ_hi, hreg, by linarith, by linarith⟩

end LogarithmicBounds

/-! ### 5. Sharpness Counterexamples and Non-Vacuity Witnesses -/

section SharpnessAndWitnesses

/-- **Sharpness against omitting $w \le f$**: over any nonempty type $\alpha$, $\Omega = \{x_0\}$,
$f \equiv 1$, $w \equiv 10$, $M = 1$, $K = 10$ refute
$2\tau \sum_{x \in D} w(x) \le \min\{2\tau W, 4\tau^2 |D|\}$. -/
theorem not_forall_dyadicPigeonhole_without_weight_le (α : Type*) [Nonempty α] :
    ¬ (∀ (Ω : Finset α) (w f : α → ℝ) (M K : ℝ),
        Ω.Nonempty →
        (∀ x ∈ Ω, 0 < w x) →
        (∀ x ∈ Ω, 0 < f x) →
        (∀ x ∈ Ω, 1 ≤ f x) →
        (∀ x ∈ Ω, f x ≤ M) →
        0 < K →
        K ≤ ∑ x ∈ Ω, f x * w x →
        ∃ D ⊆ Ω, ∃ τ : ℝ,
          (∀ x ∈ D, τ ≤ f x ∧ f x < 2 * τ) ∧
          K / (2 * ∑ x ∈ Ω, w x) ≤ τ ∧ τ ≤ M ∧
          K / (2 + 2 * Real.logb 2 M) ≤ ∑ x ∈ D, f x * w x ∧
          ∑ x ∈ D, f x * w x ≤ 2 * τ * ∑ x ∈ D, w x ∧
          2 * τ * ∑ x ∈ D, w x ≤
            min (2 * τ * ∑ x ∈ Ω, w x) (4 * τ ^ 2 * (#D : ℝ))) := by
  intro hall
  let x₀ : α := Classical.arbitrary α
  obtain ⟨D, hDsub, τ, hDreg, _, hτM, hKlo, _, hmin⟩ :=
    hall {x₀} (fun _ ↦ 10) (fun _ ↦ 1) 1 10 (singleton_nonempty x₀)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
      (by norm_num) (by simp)
  rw [Real.logb_one] at hKlo
  rcases subset_singleton_iff.mp hDsub with rfl | rfl
  · simp only [sum_empty] at hKlo; norm_num at hKlo
  · obtain ⟨_, h1lt⟩ := hDreg x₀ (mem_singleton_self x₀)
    have h4 := hmin.trans (min_le_right _ _)
    simp only [sum_singleton, card_singleton, Nat.cast_one, mul_one] at h4
    nlinarith

/-- **Sharpness against omitting the unit-gap condition $1 \le f$**: over any nonempty type
$\alpha$, $\Omega = \{x_0\}$, $w = f \equiv 5 / 8$, $M = 5 / 8$, $K = 25 / 64$ satisfy
$0 < 2 + 2\log_2 M = \log_2(25/16) < 1$, refuting
$K / (2 + 2\log_2 M) \le \sum_{x \in D} f(x) w(x)$. -/
theorem not_forall_dyadicPigeonhole_without_one_le (α : Type*) [Nonempty α] :
    ¬ (∀ (Ω : Finset α) (w f : α → ℝ) (M K : ℝ),
        Ω.Nonempty →
        (∀ x ∈ Ω, 0 < w x) →
        (∀ x ∈ Ω, 0 < f x) →
        (∀ x ∈ Ω, f x ≤ M) →
        (∀ x ∈ Ω, w x ≤ f x) →
        0 < K →
        K ≤ ∑ x ∈ Ω, f x * w x →
        ∃ D ⊆ Ω, ∃ τ : ℝ,
          (∀ x ∈ D, τ ≤ f x ∧ f x < 2 * τ) ∧
          K / (2 * ∑ x ∈ Ω, w x) ≤ τ ∧ τ ≤ M ∧
          K / (2 + 2 * Real.logb 2 M) ≤ ∑ x ∈ D, f x * w x) := by
  intro hall
  let x₀ : α := Classical.arbitrary α
  obtain ⟨D, hDsub, _, _, _, _, hKlo⟩ :=
    hall {x₀} (fun _ ↦ 5 / 8) (fun _ ↦ 5 / 8) (5 / 8) (25 / 64) (singleton_nonempty x₀)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
      (by norm_num) (by rw [sum_singleton]; norm_num)
  have hlog_eq : 2 + 2 * Real.logb 2 (5 / 8 : ℝ) = Real.logb 2 (25 / 16 : ℝ) := by
    have hdiv : (5 / 8 : ℝ) = (5 / 4 : ℝ) / 2 := by norm_num
    have hsq : (25 / 16 : ℝ) = (5 / 4 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [hdiv, Real.logb_div (by norm_num) (by norm_num), Real.logb_self_eq_one one_lt_two,
      hsq, Real.logb_pow]
    push_cast; ring
  have hden_pos : 0 < Real.logb 2 (25 / 16 : ℝ) := Real.logb_pos one_lt_two (by norm_num)
  have hden_lt : Real.logb 2 (25 / 16 : ℝ) < 1 := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)]; norm_num
  have hsum_le : ∑ _x ∈ D, (5 / 8 : ℝ) * (5 / 8 : ℝ) ≤ 25 / 64 :=
    (sum_le_sum_of_subset_of_nonneg hDsub fun _ _ _ ↦ by norm_num).trans_eq
      (by rw [sum_singleton]; norm_num)
  rw [hlog_eq] at hKlo
  have hgt : (25 / 64 : ℝ) < (25 / 64 : ℝ) / Real.logb 2 (25 / 16 : ℝ) :=
    (lt_div_iff₀ hden_pos).mpr (by nlinarith)
  linarith

/-- **Sharpness against weakening $0 < K$ to $0 \le K$**: over any nonempty type $\alpha$,
$\Omega = \{x_0\}$, $w \equiv 1$, $f \equiv 0$, $M = 2$, and $K = 0$ satisfy
$\Omega \neq \emptyset$, $w > 0$, $0 \le f \le M$, $2 \le M$, the unit-gap condition
$f w > 0 \implies 1 \le f$, the weight bound $1 \le f \implies w \le f$, and
$0 \le K \le \sum_{x \in \Omega} f(x) w(x)$, yet no nonempty subset $D \subseteq \Omega$ and
scale $\tau \in \mathbb{R}$ satisfy $\tau \le f(x) < 2\tau$ on $D$ (in particular, every
`dyadicShell Ω f τ` is empty). -/
theorem not_forall_dyadicPigeonhole_without_pos (α : Type*) [Nonempty α] :
    ¬ (∀ (Ω : Finset α) (w f : α → ℝ) (M K : ℝ),
        Ω.Nonempty →
        (∀ x ∈ Ω, 0 < w x) →
        (∀ x ∈ Ω, 0 ≤ f x) →
        2 ≤ M →
        (∀ x ∈ Ω, f x ≤ M) →
        (∀ x ∈ Ω, 0 < f x * w x → 1 ≤ f x) →
        (∀ x ∈ Ω, 1 ≤ f x → w x ≤ f x) →
        0 ≤ K →
        K ≤ ∑ x ∈ Ω, f x * w x →
        ∃ D ⊆ Ω, ∃ τ : ℝ,
          D.Nonempty ∧
          (∀ x ∈ D, τ ≤ f x ∧ f x < 2 * τ)) := by
  intro hall
  let x₀ : α := Classical.arbitrary α
  obtain ⟨D, _, τ, hDne, hDreg⟩ :=
    hall {x₀} (fun _ ↦ 1) (fun _ ↦ 0) 2 0 (singleton_nonempty x₀)
      (fun _ _ ↦ by norm_num) (fun _ _ ↦ le_rfl) (by norm_num)
      (fun _ _ ↦ by norm_num) (fun _ _ h ↦ by norm_num at h)
      (fun _ _ h ↦ by norm_num at h) le_rfl (by simp)
  obtain ⟨x, hxD⟩ := hDne
  obtain ⟨hlo, hhi⟩ := hDreg x hxD
  linarith

private lemma mem_triple_cases {a b c x : ℤ} (hx : x ∈ ({a, b, c} : Finset ℤ)) :
    x = a ∨ x = b ∨ x = c := by
  simpa only [mem_insert, mem_singleton] using hx

/-- **Explicit dyadic-shell witness on `Finset ℤ`**: for $\Omega = \{0, 1, 2\}$ and non-constant
$f(n) = 2n + 1$, the shells at scales $1$, $3$, and $8$ evaluate to $\{0\}$, $\{1, 2\}$, and
$\emptyset$. -/
theorem dyadicShell_int_witness_shells :
    let Ω : Finset ℤ := {0, 1, 2}
    let f : ℤ → ℝ := fun n ↦ 2 * (n : ℝ) + 1
    dyadicShell Ω f 1 = {0} ∧ dyadicShell Ω f 3 = {1, 2} ∧ dyadicShell Ω f 8 = ∅ := by
  dsimp only
  refine ⟨?_, ?_, dyadicShell_eq_empty_of_lt fun n hn ↦ ?_⟩
  · ext n; simp only [mem_dyadicShell_iff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, _, hhi⟩
      · rfl
      · norm_num at hhi
      · norm_num at hhi
    · rintro rfl; norm_num
  · ext n; simp only [mem_dyadicShell_iff, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hlo, _⟩
      · norm_num at hlo
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;> norm_num
  · rcases mem_triple_cases hn with rfl | rfl | rfl <;> norm_num

/-- **Positive non-vacuity witness (high threshold branch $K / (2W) > 1$)**: on
$\Omega = \{0, 1, 2\} \subseteq \mathbb{Z}$ with $f(n) = 2n + 1$, $w(n) = n + 1$, $M = 5$, and
$K = 22$ ($W = 6$, $K / (2W) = 11 / 6 > 1$). -/
theorem exists_dyadicShell_int_witness_unit_gap :
    let Ω : Finset ℤ := {0, 1, 2}
    let w : ℤ → ℝ := fun n ↦ (n : ℝ) + 1
    let f : ℤ → ℝ := fun n ↦ 2 * (n : ℝ) + 1
    ∃ τ : ℝ,
      (dyadicShell Ω f τ).Nonempty ∧
      (11 / 6 : ℝ) ≤ τ ∧ τ ≤ 5 ∧
      22 / (2 + 2 * Real.logb 2 5) ≤ ∑ x ∈ dyadicShell Ω f τ, f x * w x ∧
      2 * τ * ∑ x ∈ dyadicShell Ω f τ, w x ≤
        min (2 * τ * 6) (4 * τ ^ 2 * (#(dyadicShell Ω f τ) : ℝ)) := by
  dsimp only
  have hW : ∑ x ∈ ({0, 1, 2} : Finset ℤ), ((x : ℝ) + 1) = 6 := by
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]; norm_num
  have hsum : (22 : ℝ) ≤ ∑ x ∈ ({0, 1, 2} : Finset ℤ), (2 * (x : ℝ) + 1) * ((x : ℝ) + 1) := by
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]; norm_num
  obtain ⟨τ, hne, hτ_lo, hτ_hi, _, hmass, _, hmin⟩ :=
    exists_dyadicShell_sum_mul_ge_le_min_of_one_le
      (Ω := ({0, 1, 2} : Finset ℤ)) (w := fun n ↦ (n : ℝ) + 1)
      (f := fun n ↦ 2 * (n : ℝ) + 1) (M := 5) (K := 22)
      (fun _ hx ↦ by rcases mem_triple_cases hx with rfl | rfl | rfl <;> norm_num)
      (fun _ hx ↦ by rcases mem_triple_cases hx with rfl | rfl | rfl <;> norm_num)
      (fun _ hx _ ↦ by rcases mem_triple_cases hx with rfl | rfl | rfl <;> norm_num)
      (fun _ hx _ ↦ by rcases mem_triple_cases hx with rfl | rfl | rfl <;> norm_num)
      (by norm_num) hsum
  rw [hW] at hτ_lo hmin
  have hmax : max (1 : ℝ) (22 / (2 * 6)) = 11 / 6 := by norm_num
  rw [hmax] at hτ_lo
  exact ⟨τ, hne, hτ_lo, hτ_hi, hmass, hmin⟩

/-- **Positive non-vacuity witness (low threshold branch $K / (2W) < 1$)**: on
$\Omega = \{0, 1, 2\} \subseteq \mathbb{Z}$ with $f(n) = 2n + 1$, $w(n) = n + 1$, $M = 5$, and
$K = 6$ ($K / (2W) = 1 / 2 < 1$, exercising $\max(1, K / (2W)) = 1$). -/
theorem exists_dyadicShell_int_witness_unit_gap_low_threshold :
    let Ω : Finset ℤ := {0, 1, 2}
    let w : ℤ → ℝ := fun n ↦ (n : ℝ) + 1
    let f : ℤ → ℝ := fun n ↦ 2 * (n : ℝ) + 1
    ∃ τ : ℝ,
      (dyadicShell Ω f τ).Nonempty ∧
      1 ≤ τ ∧ τ ≤ 5 ∧
      6 / (2 + 2 * Real.logb 2 5) ≤ ∑ x ∈ dyadicShell Ω f τ, f x * w x := by
  dsimp only
  have hsum : (6 : ℝ) ≤ ∑ x ∈ ({0, 1, 2} : Finset ℤ), (2 * (x : ℝ) + 1) * ((x : ℝ) + 1) := by
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]; norm_num
  obtain ⟨τ, hne, hτ_lo, hτ_hi, _, hmass, _, _⟩ :=
    exists_dyadicShell_sum_mul_ge_of_one_le
      (Ω := ({0, 1, 2} : Finset ℤ)) (w := fun n ↦ (n : ℝ) + 1)
      (f := fun n ↦ 2 * (n : ℝ) + 1) (M := 5) (K := 6)
      (fun _ hx ↦ by rcases mem_triple_cases hx with rfl | rfl | rfl <;> norm_num)
      (fun _ hx ↦ by rcases mem_triple_cases hx with rfl | rfl | rfl <;> norm_num)
      (fun _ hx _ ↦ by rcases mem_triple_cases hx with rfl | rfl | rfl <;> norm_num)
      (by norm_num) hsum
  exact ⟨τ, hne, (le_max_left _ _).trans hτ_lo, hτ_hi, hmass⟩

/-- **Signed-objective witness**: on $\Omega = \{-1, 0, 1\} \subseteq \mathbb{Z}$ with
$f(n) = 3n + 1$ ($f(-1) = -2 < 0$) and $w \equiv 1$ ($W = 3$, $\sum f w = 3$, $M = 4$, $K = 3$),
confirming that `Finset.exists_dyadicShell_sum_mul_ge` does not require $0 \le f$. -/
theorem exists_dyadicShell_int_witness_signed_f :
    let Ω : Finset ℤ := {-1, 0, 1}
    let w : ℤ → ℝ := fun _ ↦ 1
    let f : ℤ → ℝ := fun n ↦ 3 * (n : ℝ) + 1
    f (-1) < 0 ∧
    ∃ τ : ℝ,
      (dyadicShell Ω f τ).Nonempty ∧
      (1 / 2 : ℝ) ≤ τ ∧ τ ≤ 4 ∧
      3 / (2 + 2 * Real.logb 2 8) ≤ ∑ x ∈ dyadicShell Ω f τ, f x * w x := by
  dsimp only
  refine ⟨by norm_num, ?_⟩
  have hW : ∑ _x ∈ ({-1, 0, 1} : Finset ℤ), (1 : ℝ) = 3 := by
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]; norm_num
  have hsum : (3 : ℝ) ≤ ∑ x ∈ ({-1, 0, 1} : Finset ℤ), (3 * (x : ℝ) + 1) * (1 : ℝ) := by
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]; norm_num
  obtain ⟨τ, hne, _, hτ_lo, hτ_hi, _, hmass, _, _⟩ :=
    exists_dyadicShell_sum_mul_ge
      (Ω := ({-1, 0, 1} : Finset ℤ)) (w := fun _ ↦ 1) (f := fun n ↦ 3 * (n : ℝ) + 1)
      (M := 4) (K := 3) (fun _ _ ↦ zero_le_one)
      (fun _ hx ↦ by rcases mem_triple_cases hx with rfl | rfl | rfl <;> norm_num)
      (by norm_num) hsum
  rw [hW] at hτ_lo hmass
  have hnum : 3 / (2 * (3 : ℝ)) = 1 / 2 := by norm_num
  have harg : 2 * 4 * (3 : ℝ) / 3 = 8 := by norm_num
  rw [hnum] at hτ_lo; rw [harg] at hmass
  exact ⟨τ, hne, hτ_lo, hτ_hi, hmass⟩

end SharpnessAndWitnesses

end Finset
