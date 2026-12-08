module

public import PaperLib.Analysis.Asymptotics.PoincareScale

/-!
# Gevrey Formal Series and Gevrey Asymptotic Expansions

This module develops vector-valued Gevrey-$s$ formal coefficient sequences (`IsGevreySeries`) and
uniform Gevrey-$s$ asymptotic expansions on subsets of $\mathbb{R}$ (`HasGevreyExpansionOn`),
their bridge to all-orders Poincaré expansions, algebraic and continuous-linear-map closure,
Cauchy-product closure for $s \ge 0$, local analyticity at Gevrey order $s = 0$, the flat
Gevrey-$1$ exponential kernel $e^{-a / x}$, and non-vacuity / non-tautology witnesses.

## Main declarations

- `Asymptotics.IsGevreySeries`, `Asymptotics.HasGevreyExpansionOn`: Gevrey-$s$ formal growth
  $\|c_k\| \le C A^k (k!)^s$ and uniform Gevrey-$s$ remainder bounds on $U \subseteq \mathbb{R}$,
  bridged to `Asymptotics.HasAllOrdersPoincareExpansion`.
- `Asymptotics.IsGevreySeries.cauchy_mul`, `Asymptotics.HasGevreyExpansionOn.mul`: Cauchy-product
  closure of formal Gevrey-$s$ series and Gevrey-$s$ expansions for $s \ge 0$.
- `Asymptotics.hasSum_of_gevrey_zero_bound`, `Asymptotics.HasGevreyExpansionOn.exists_pos_hasSum`:
  local convergence of Gevrey-$0$ asymptotic expansions.
- `Asymptotics.hasGevreyExpansionOn_exp_neg_div`,
  `Asymptotics.not_hasGevreyExpansionOn_zero_exp_neg_div`,
  `Asymptotics.not_hasGevreyExpansionOn_inv`: Gevrey-$1$ flatness versus Gevrey-$0$ analyticity
  and non-vacuity / non-tautology witnesses.
-/

@[expose] public section

open Filter Finset Set
open scoped Topology BigOperators

namespace Asymptotics

/-! ### Gevrey Formal Series and Gevrey Asymptotic Expansions -/

section GevreySeriesDefs

variable {E : Type*} [SeminormedAddCommGroup E]

/-- A formal coefficient sequence $c : \mathbb{N} \to E$ is of *Gevrey order $s \in \mathbb{R}$* if
there exist $C > 0$ and $A > 0$ such that $\|c_k\| \le C A^k (k!)^s$ for all $k \in \mathbb{N}$. -/
def IsGevreySeries (s : ℝ) (c : ℕ → E) : Prop :=
  ∃ C > 0, ∃ A > 0, ∀ k : ℕ, ‖c k‖ ≤ C * A ^ k * (k.factorial : ℝ) ^ s

/-- Definitional unfolding of `IsGevreySeries` as a predicate on $(s, c)$. -/
lemma isGevreySeries_def :
    IsGevreySeries (E := E) =
      fun s c ↦ ∃ C > 0, ∃ A > 0, ∀ k : ℕ, ‖c k‖ ≤ C * A ^ k * (k.factorial : ℝ) ^ s := rfl

/-- Characterization of `IsGevreySeries s c` by the Gevrey-$s$ factorial growth bound. -/
@[simp, grind =]
lemma isGevreySeries_iff {s : ℝ} {c : ℕ → E} :
    IsGevreySeries s c ↔
      ∃ C > 0, ∃ A > 0, ∀ k : ℕ, ‖c k‖ ≤ C * A ^ k * (k.factorial : ℝ) ^ s := Iff.rfl

/-- Monotonicity of `IsGevreySeries` in the Gevrey order $s_1 \le s_2$. -/
theorem IsGevreySeries.mono {s₁ s₂ : ℝ} {c : ℕ → E} (hs : s₁ ≤ s₂) (hc : IsGevreySeries s₁ c) :
    IsGevreySeries s₂ c := by
  obtain ⟨C, hC, A, hA, hb⟩ := hc
  refine ⟨C, hC, A, hA, fun k ↦ (hb k).trans ?_⟩
  gcongr
  exact Nat.one_le_cast.mpr k.factorial_pos

/-- The zero sequence is a Gevrey-$s$ formal series for every $s \in \mathbb{R}$. -/
theorem IsGevreySeries.zero (s : ℝ) : IsGevreySeries s (0 : ℕ → E) :=
  ⟨1, zero_lt_one, 1, zero_lt_one, fun _ ↦ by
    simp only [Pi.zero_apply, norm_zero, one_pow, mul_one, one_mul]; positivity⟩

/-- Pointwise addition preserves `IsGevreySeries`. -/
theorem IsGevreySeries.add {s : ℝ} {c₁ c₂ : ℕ → E} (h₁ : IsGevreySeries s c₁)
    (h₂ : IsGevreySeries s c₂) : IsGevreySeries s (c₁ + c₂) := by
  obtain ⟨C₁, hC₁, A₁, hA₁, hb₁⟩ := h₁
  obtain ⟨C₂, hC₂, A₂, hA₂, hb₂⟩ := h₂
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, max A₁ A₂, lt_of_lt_of_le hA₁ (le_max_left _ _), fun k ↦ ?_⟩
  have hk₁ : A₁ ^ k ≤ (max A₁ A₂) ^ k := pow_le_pow_left₀ hA₁.le (le_max_left _ _) k
  have hk₂ : A₂ ^ k ≤ (max A₁ A₂) ^ k := pow_le_pow_left₀ hA₂.le (le_max_right _ _) k
  calc ‖(c₁ + c₂) k‖ ≤ C₁ * A₁ ^ k * (k.factorial : ℝ) ^ s + C₂ * A₂ ^ k * (k.factorial : ℝ) ^ s :=
        (norm_add_le _ _).trans (add_le_add (hb₁ k) (hb₂ k))
    _ ≤ C₁ * (max A₁ A₂) ^ k * (k.factorial : ℝ) ^ s +
          C₂ * (max A₁ A₂) ^ k * (k.factorial : ℝ) ^ s := by gcongr
    _ = (C₁ + C₂) * (max A₁ A₂) ^ k * (k.factorial : ℝ) ^ s := by ring

/-- Pointwise negation preserves `IsGevreySeries`. -/
theorem IsGevreySeries.neg {s : ℝ} {c : ℕ → E} (hc : IsGevreySeries s c) :
    IsGevreySeries s (-c) :=
  let ⟨C, hC, A, hA, hb⟩ := hc; ⟨C, hC, A, hA, fun k ↦ by simpa using hb k⟩

/-- Pointwise subtraction preserves `IsGevreySeries`. -/
theorem IsGevreySeries.sub {s : ℝ} {c₁ c₂ : ℕ → E} (h₁ : IsGevreySeries s c₁)
    (h₂ : IsGevreySeries s c₂) : IsGevreySeries s (c₁ - c₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

end GevreySeriesDefs

section GevreyExpansionSeminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map $f : \mathbb{R} \to E$ admits a *Gevrey asymptotic expansion of order $s$* on $U \subseteq
\mathbb{R}$ with formal coefficients $c : \mathbb{N} \to E$ if there exist $C > 0$ and $A > 0$ such
that $\|f(x) - \sum_{k < N} x^k \cdot c_k\| \le C A^N (N!)^s |x|^N$ for all $N \in \mathbb{N}$ and
$x \in U$. -/
def HasGevreyExpansionOn (s : ℝ) (U : Set ℝ) (f : ℝ → E) (c : ℕ → E) : Prop :=
  ∃ C > 0, ∃ A > 0, ∀ N : ℕ, ∀ x ∈ U,
    ‖f x - ∑ k ∈ range N, x ^ k • c k‖ ≤ C * A ^ N * (N.factorial : ℝ) ^ s * |x| ^ N

/-- Definitional unfolding of `HasGevreyExpansionOn` as a predicate on $(s, U, f, c)$. -/
lemma hasGevreyExpansionOn_def :
    HasGevreyExpansionOn (E := E) = fun s U f c ↦ ∃ C > 0, ∃ A > 0, ∀ N : ℕ, ∀ x ∈ U,
      ‖f x - ∑ k ∈ range N, x ^ k • c k‖ ≤ C * A ^ N * (N.factorial : ℝ) ^ s * |x| ^ N := rfl

/-- Characterization of `HasGevreyExpansionOn s U f c` by the uniform Gevrey-$s$ remainder bound.
-/
@[simp, grind =]
lemma hasGevreyExpansionOn_iff {s : ℝ} {U : Set ℝ} {f : ℝ → E} {c : ℕ → E} :
    HasGevreyExpansionOn s U f c ↔ ∃ C > 0, ∃ A > 0, ∀ N : ℕ, ∀ x ∈ U,
      ‖f x - ∑ k ∈ range N, x ^ k • c k‖ ≤ C * A ^ N * (N.factorial : ℝ) ^ s * |x| ^ N := Iff.rfl

/-- Every Gevrey-$s$ asymptotic expansion on $U \subseteq \mathbb{R}$ induces an all-orders
Poincaré asymptotic expansion along $\mathcal{N}_U(0)$ with respect to the power scale $x^k$. -/
theorem HasGevreyExpansionOn.hasAllOrdersPoincareExpansion {s : ℝ} {U : Set ℝ} {f : ℝ → E}
    {c : ℕ → E} (h : HasGevreyExpansionOn s U f c) :
    HasAllOrdersPoincareExpansion (𝓝[U] (0 : ℝ)) (fun k x ↦ x ^ k) f c := by
  rw [hasAllOrdersPoincareExpansion_iff]
  obtain ⟨C, _, A, _, hbound⟩ := h
  intro N
  rw [hasPoincareExpansion_iff, isBigO_iff]
  refine ⟨C * A ^ N * (N.factorial : ℝ) ^ s, eventually_mem_nhdsWithin.mono fun x hx ↦ ?_⟩
  simpa [Real.norm_eq_abs, abs_pow] using hbound N x hx

/-- A Gevrey-$s$ asymptotic expansion on $(0, \delta)$ with $\delta > 0$ induces an all-orders
Poincaré asymptotic expansion along the right-hand neighborhood filter $\mathcal{N}_{>0}(0)$. -/
theorem HasGevreyExpansionOn.hasAllOrdersPoincareExpansion_nhdsGT {s δ : ℝ} {f : ℝ → E}
    {c : ℕ → E} (hδ : 0 < δ) (h : HasGevreyExpansionOn s (Ioo 0 δ) f c) :
    HasAllOrdersPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k x ↦ x ^ k) f c := by
  have hfilter : 𝓝[Ioo (0 : ℝ) δ] (0 : ℝ) = 𝓝[>] (0 : ℝ) := by
    rw [← Ioi_inter_Iio, inter_comm,
      nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hδ))]
  simpa [hfilter] using h.hasAllOrdersPoincareExpansion

/-- When $0$ is a cluster point of $U \setminus \{0\}$, the formal coefficients of any Gevrey-$s$
expansion on $U$ form a Gevrey-$s$ formal series. -/
theorem HasGevreyExpansionOn.isGevreySeries {s : ℝ} {U : Set ℝ} {f : ℝ → E} {c : ℕ → E}
    (hU : (𝓝[U \ {0}] (0 : ℝ)).NeBot) (hf : HasGevreyExpansionOn s U f c) :
    IsGevreySeries s c := by
  obtain ⟨C, hC, A, hA, hbound⟩ := hf
  refine ⟨C, hC, A, hA, fun k ↦ ?_⟩
  let L : ℝ := C * A ^ k * (k.factorial : ℝ) ^ s
  let M : ℝ := C * A ^ (k + 1) * ((k + 1).factorial : ℝ) ^ s
  have hlim : Tendsto (fun x : ℝ ↦ L + M * |x|) (𝓝[U \ {0}] (0 : ℝ)) (𝓝 L) := by
    simpa using ((by fun_prop : Continuous fun x : ℝ ↦ L + M * |x|).tendsto
      (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ x in 𝓝[U \ {0}] (0 : ℝ), L + M * |x| ≥ ‖c k‖ := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hdiff : x ^ k • c k =
        (f x - ∑ j ∈ range k, x ^ j • c j) - (f x - ∑ j ∈ range (k + 1), x ^ j • c j) := by
      rw [sum_range_succ]; abel
    have hnorm : ‖c k‖ * |x| ^ k ≤ (L + M * |x|) * |x| ^ k := by
      calc ‖c k‖ * |x| ^ k = ‖x ^ k • c k‖ := by rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
        _ ≤ L * |x| ^ k + M * |x| ^ (k + 1) := by
            rw [hdiff]
            exact (norm_sub_le _ _).trans (add_le_add (hbound k x hx.1) (hbound (k + 1) x hx.1))
        _ = (L + M * |x|) * |x| ^ k := by rw [pow_succ]; ring
    exact le_of_mul_le_mul_right hnorm (pow_pos (abs_pos.mpr hx.2) k)
  exact @ge_of_tendsto ℝ ℝ _ _ _ _ _ _ _ hU hlim hev

/-- Monotonicity of `HasGevreyExpansionOn` in the Gevrey order $s_1 \le s_2$. -/
theorem HasGevreyExpansionOn.mono_order {s₁ s₂ : ℝ} {U : Set ℝ} {f : ℝ → E} {c : ℕ → E}
    (hs : s₁ ≤ s₂) (hf : HasGevreyExpansionOn s₁ U f c) : HasGevreyExpansionOn s₂ U f c := by
  obtain ⟨C, hC, A, hA, hb⟩ := hf
  refine ⟨C, hC, A, hA, fun N x hx ↦ (hb N x hx).trans ?_⟩
  gcongr
  exact Nat.one_le_cast.mpr N.factorial_pos

/-- Domain restriction $U_1 \subseteq U_2$ preserves `HasGevreyExpansionOn`. -/
theorem HasGevreyExpansionOn.mono_set {s : ℝ} {U₁ U₂ : Set ℝ} {f : ℝ → E} {c : ℕ → E}
    (hU : U₁ ⊆ U₂) (hf : HasGevreyExpansionOn s U₂ f c) : HasGevreyExpansionOn s U₁ f c :=
  let ⟨C, hC, A, hA, hb⟩ := hf; ⟨C, hC, A, hA, fun N x hx ↦ hb N x (hU hx)⟩

/-- The zero map admits a Gevrey-$s$ expansion on any set $U \subseteq \mathbb{R}$. -/
theorem HasGevreyExpansionOn.zero (s : ℝ) (U : Set ℝ) :
    HasGevreyExpansionOn s U (0 : ℝ → E) (0 : ℕ → E) :=
  ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ ↦ by
    simp only [Pi.zero_apply, smul_zero, sum_const_zero, sub_self, norm_zero, one_pow, mul_one,
      one_mul]
    positivity⟩

/-- Pointwise addition preserves `HasGevreyExpansionOn`. -/
theorem HasGevreyExpansionOn.add {s : ℝ} {U : Set ℝ} {f₁ f₂ : ℝ → E} {c₁ c₂ : ℕ → E}
    (h₁ : HasGevreyExpansionOn s U f₁ c₁) (h₂ : HasGevreyExpansionOn s U f₂ c₂) :
    HasGevreyExpansionOn s U (f₁ + f₂) (c₁ + c₂) := by
  obtain ⟨C₁, hC₁, A₁, hA₁, hb₁⟩ := h₁
  obtain ⟨C₂, hC₂, A₂, hA₂, hb₂⟩ := h₂
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, max A₁ A₂, lt_of_lt_of_le hA₁ (le_max_left _ _),
    fun N x hx ↦ ?_⟩
  have hrew : (f₁ + f₂) x - ∑ k ∈ range N, x ^ k • (c₁ + c₂) k =
      (f₁ x - ∑ k ∈ range N, x ^ k • c₁ k) + (f₂ x - ∑ k ∈ range N, x ^ k • c₂ k) := by
    simp only [Pi.add_apply, smul_add, sum_add_distrib]; abel
  have hk₁ : A₁ ^ N ≤ (max A₁ A₂) ^ N := pow_le_pow_left₀ hA₁.le (le_max_left _ _) N
  have hk₂ : A₂ ^ N ≤ (max A₁ A₂) ^ N := pow_le_pow_left₀ hA₂.le (le_max_right _ _) N
  calc ‖(f₁ + f₂) x - ∑ k ∈ range N, x ^ k • (c₁ + c₂) k‖
      ≤ C₁ * A₁ ^ N * (N.factorial : ℝ) ^ s * |x| ^ N +
          C₂ * A₂ ^ N * (N.factorial : ℝ) ^ s * |x| ^ N := by
        rw [hrew]; exact (norm_add_le _ _).trans (add_le_add (hb₁ N x hx) (hb₂ N x hx))
    _ ≤ C₁ * (max A₁ A₂) ^ N * (N.factorial : ℝ) ^ s * |x| ^ N +
          C₂ * (max A₁ A₂) ^ N * (N.factorial : ℝ) ^ s * |x| ^ N := by gcongr
    _ = (C₁ + C₂) * (max A₁ A₂) ^ N * (N.factorial : ℝ) ^ s * |x| ^ N := by ring

/-- Explicit-radius analyticity at Gevrey order $s = 0$: if $\|f(y) - \sum_{k < N} y^k c_k\| \le
C A^N (N!)^0 |y|^N$ on $U$, then $\sum_{k=0}^\infty x^k c_k$ converges to $f(x)$ for every $x \in
U$ with $|x| < A^{-1}$. -/
theorem hasSum_of_gevrey_zero_bound {U : Set ℝ} {f : ℝ → E} {c : ℕ → E} {C A x : ℝ} (hA : 0 < A)
    (hbound : ∀ N : ℕ, ∀ y ∈ U,
      ‖f y - ∑ k ∈ range N, y ^ k • c k‖ ≤ C * A ^ N * (N.factorial : ℝ) ^ (0 : ℝ) * |y| ^ N)
    (hxU : x ∈ U) (hx : |x| < A⁻¹) :
    HasSum (fun k : ℕ ↦ x ^ k • c k) (f x) := by
  have hAx0 : 0 ≤ A * |x| := mul_nonneg hA.le (abs_nonneg x)
  have hAx1 : A * |x| < 1 := (mul_lt_mul_of_pos_left hx hA).trans_eq (mul_inv_cancel₀ hA.ne')
  have hb : ∀ N : ℕ, ‖f x - ∑ k ∈ range N, x ^ k • c k‖ ≤ C * (A * |x|) ^ N := fun N ↦ by
    simpa [mul_pow, mul_assoc] using hbound N x hxU
  have hsumm : Summable (fun k : ℕ ↦ ‖x ^ k • c k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ (?_ : ‖x ^ k • c k‖ ≤ C * (1 + A * |x|) * (A * |x|) ^ k))
      ((summable_geometric_of_lt_one hAx0 hAx1).mul_left (C * (1 + A * |x|)))
    have hdiff : x ^ k • c k =
        (f x - ∑ j ∈ range k, x ^ j • c j) - (f x - ∑ j ∈ range (k + 1), x ^ j • c j) := by
      rw [sum_range_succ]; abel
    calc ‖x ^ k • c k‖ ≤ C * (A * |x|) ^ k + C * (A * |x|) ^ (k + 1) := by
          rw [hdiff]; exact (norm_sub_le _ _).trans (add_le_add (hb k) (hb (k + 1)))
      _ = C * (1 + A * |x|) * (A * |x|) ^ k := by rw [pow_succ]; ring
  have hlim : Tendsto (fun N : ℕ ↦ C * (A * |x|) ^ N) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hAx0 hAx1).const_mul C
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm, tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ by rw [norm_sub_rev]; exact hb N) hlim

/-- Every Gevrey-$0$ expansion on $U \subseteq \mathbb{R}$ converges to $f(x)$ on $U \cap (-R, R)$
for some positive radius $R > 0$. -/
theorem HasGevreyExpansionOn.exists_pos_hasSum {U : Set ℝ} {f : ℝ → E} {c : ℕ → E}
    (hf : HasGevreyExpansionOn 0 U f c) :
    ∃ R > 0, ∀ x ∈ U, |x| < R → HasSum (fun k : ℕ ↦ x ^ k • c k) (f x) :=
  let ⟨_, _, A, hA, hb⟩ := hf
  ⟨A⁻¹, inv_pos.mpr hA, fun _ hxU hxR ↦ hasSum_of_gevrey_zero_bound hA hb hxU hxR⟩

end GevreyExpansionSeminormed

section GevreyOperatorsAndWitnesses

/-- Uniqueness of formal Gevrey coefficients when $0$ is a cluster point of $U \setminus \{0\}$. -/
theorem HasGevreyExpansionOn.coeff_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : ℝ} {U : Set ℝ} {f : ℝ → E} {c d : ℕ → E} (hU : (𝓝[U \ {0}] (0 : ℝ)).NeBot)
    (hc : HasGevreyExpansionOn s U f c) (hd : HasGevreyExpansionOn t U f d) : c = d := by
  have hscale : IsAsymptoticScale (𝓝[U \ {0}] (0 : ℝ)) (fun k (x : ℝ) ↦ x ^ k) :=
    isAsymptoticScale_pow_nhds_zero.mono nhdsWithin_le_nhds
  have hne : ∀ k : ℕ, ∀ᶠ x in 𝓝[U \ {0}] (0 : ℝ), x ^ k ≠ 0 := fun k ↦
    eventually_mem_nhdsWithin.mono fun _ hx ↦ pow_ne_zero k hx.2
  exact @HasAllOrdersPoincareExpansion.coeff_unique _ _ _ _ _ _ _ _ hU _ _ _ hscale hne
    (hc.mono_set Set.sdiff_subset).hasAllOrdersPoincareExpansion
    (hd.mono_set Set.sdiff_subset).hasAllOrdersPoincareExpansion

/-- Constant scalar multiplication preserves `IsGevreySeries`. -/
theorem IsGevreySeries.const_smul {𝕜 E : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup E]
    [Module 𝕜 E] [NormSMulClass 𝕜 E] {s : ℝ} {c : ℕ → E} (a : 𝕜) (hc : IsGevreySeries s c) :
    IsGevreySeries s (fun k ↦ a • c k) := by
  obtain ⟨C, hC, A, hA, hb⟩ := hc
  refine ⟨(‖a‖ + 1) * C, by positivity, A, hA, fun k ↦ ?_⟩
  calc ‖a • c k‖ ≤ (‖a‖ + 1) * (C * A ^ k * (k.factorial : ℝ) ^ s) :=
        (norm_smul_le a (c k)).trans
          (mul_le_mul (by linarith) (hb k) (norm_nonneg _) (by positivity))
    _ = (‖a‖ + 1) * C * A ^ k * (k.factorial : ℝ) ^ s := by ring

/-- Postcomposition with a continuous linear map preserves `IsGevreySeries`. -/
theorem _root_.ContinuousLinearMap.comp_isGevreySeries {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (L : E →L[𝕜] F) {s : ℝ} {c : ℕ → E}
    (hc : IsGevreySeries s c) : IsGevreySeries s (fun k ↦ L (c k)) := by
  obtain ⟨C, hC, A, hA, hb⟩ := hc
  refine ⟨(‖L‖ + 1) * C, by positivity, A, hA, fun k ↦ ?_⟩
  calc ‖L (c k)‖ ≤ (‖L‖ + 1) * (C * A ^ k * (k.factorial : ℝ) ^ s) :=
        (L.le_opNorm (c k)).trans (mul_le_mul (by linarith) (hb k) (norm_nonneg _) (by positivity))
    _ = (‖L‖ + 1) * C * A ^ k * (k.factorial : ℝ) ^ s := by ring

/-- Postcomposition with $L : E \to_L[\mathbb{R}] F$ preserves `HasGevreyExpansionOn`. -/
theorem _root_.ContinuousLinearMap.comp_hasGevreyExpansionOn {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {s : ℝ} {U : Set ℝ} {f : ℝ → E} {c : ℕ → E}
    (hf : HasGevreyExpansionOn s U f c) :
    HasGevreyExpansionOn s U (fun x ↦ L (f x)) (fun k ↦ L (c k)) := by
  obtain ⟨C, hC, A, hA, hb⟩ := hf
  refine ⟨(‖L‖ + 1) * C, by positivity, A, hA, fun N x hx ↦ ?_⟩
  have hrew : L (f x) - ∑ k ∈ range N, x ^ k • L (c k) = L (f x - ∑ k ∈ range N, x ^ k • c k) := by
    rw [map_sub, map_sum]; simp only [map_smul]
  rw [hrew]
  calc ‖L (f x - ∑ k ∈ range N, x ^ k • c k)‖
      ≤ (‖L‖ + 1) * (C * A ^ N * (N.factorial : ℝ) ^ s * |x| ^ N) :=
        (L.le_opNorm _).trans (mul_le_mul (by linarith) (hb N x hx) (norm_nonneg _) (by positivity))
    _ = (‖L‖ + 1) * C * A ^ N * (N.factorial : ℝ) ^ s * |x| ^ N := by ring

/-- Constant real scalar multiplication preserves `HasGevreyExpansionOn`. -/
theorem HasGevreyExpansionOn.const_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} {U : Set ℝ} {f : ℝ → E} {c : ℕ → E} (a : ℝ) (hf : HasGevreyExpansionOn s U f c) :
    HasGevreyExpansionOn s U (fun x ↦ a • f x) (fun k ↦ a • c k) :=
  (a • ContinuousLinearMap.id ℝ E).comp_hasGevreyExpansionOn hf

/-- Pointwise negation preserves `HasGevreyExpansionOn`. -/
theorem HasGevreyExpansionOn.neg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} {U : Set ℝ} {f : ℝ → E} {c : ℕ → E} (hf : HasGevreyExpansionOn s U f c) :
    HasGevreyExpansionOn s U (-f) (-c) := by simpa using hf.const_smul (-1 : ℝ)

/-- Pointwise subtraction preserves `HasGevreyExpansionOn`. -/
theorem HasGevreyExpansionOn.sub {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} {U : Set ℝ} {f₁ f₂ : ℝ → E} {c₁ c₂ : ℕ → E}
    (h₁ : HasGevreyExpansionOn s U f₁ c₁) (h₂ : HasGevreyExpansionOn s U f₂ c₂) :
    HasGevreyExpansionOn s U (f₁ - f₂) (c₁ - c₂) := by simpa [sub_eq_add_neg] using h₁.add h₂.neg

private lemma not_forall_factorial_le_mul_pow {C : ℝ} (A : ℝ) (hC : 0 < C)
    (h : ∀ k : ℕ, (k.factorial : ℝ) ≤ C * A ^ k) : False := by
  obtain ⟨k, hk⟩ := ((Real.summable_pow_div_factorial A).tendsto_atTop_zero.eventually
    (gt_mem_nhds (inv_pos.mpr hC))).exists
  exact not_lt_of_ge ((le_div_iff₀ (Nat.cast_pos.mpr k.factorial_pos)).mpr <|
    (mul_le_mul_of_nonneg_left (h k) (inv_nonneg.mpr hC.le)).trans_eq
      (inv_mul_cancel_left₀ hC.ne' (A ^ k))) hk

/-- The factorial sequence $c_k = k!$ is a Gevrey-$1$ formal series on $\mathbb{R}$. -/
theorem isGevreySeries_factorial : IsGevreySeries 1 (fun k : ℕ ↦ (k.factorial : ℝ)) :=
  ⟨1, zero_lt_one, 1, zero_lt_one, fun _ ↦ by simp⟩

/-- The factorial sequence $c_k = k!$ is not a Gevrey-$0$ formal series on $\mathbb{R}$. -/
theorem not_isGevreySeries_zero_factorial :
    ¬ IsGevreySeries 0 (fun k : ℕ ↦ (k.factorial : ℝ)) := fun ⟨_, hC, A, _, hb⟩ ↦
  not_forall_factorial_le_mul_pow A hC fun k ↦ by simpa using hb k

/-- The squared-factorial sequence $c_k = (k!)^2$ is not a Gevrey-$1$ formal series on
$\mathbb{R}$. -/
theorem not_isGevreySeries_one_factorial_sq :
    ¬ IsGevreySeries 1 (fun k : ℕ ↦ ((k.factorial : ℝ)) ^ 2) := by
  rintro ⟨C, hC, A, _, hbound⟩
  refine not_forall_factorial_le_mul_pow A hC fun k ↦ ?_
  have hk := hbound k
  rw [Real.rpow_one, Real.norm_of_nonneg (sq_nonneg _), sq] at hk
  exact le_of_mul_le_mul_right hk (Nat.cast_pos.mpr k.factorial_pos)

/-- Non-vacuity witness for `IsGevreySeries` of order $1$ on $\mathbb{R}$. -/
theorem exists_isGevreySeries_one : ∃ c : ℕ → ℝ, IsGevreySeries 1 c :=
  ⟨fun k ↦ (k.factorial : ℝ), isGevreySeries_factorial⟩

/-- Non-tautology witness for `IsGevreySeries` of order $1$ on $\mathbb{R}$. -/
theorem exists_not_isGevreySeries_one : ∃ c : ℕ → ℝ, ¬ IsGevreySeries 1 c :=
  ⟨fun k ↦ ((k.factorial : ℝ)) ^ 2, not_isGevreySeries_one_factorial_sq⟩

private lemma factorial_mul_factorial_le_add (i j : ℕ) :
    i.factorial * j.factorial ≤ (i + j).factorial := by
  rw [← Nat.add_choose_mul_factorial_mul_factorial i j, mul_assoc]
  exact Nat.le_mul_of_pos_left _ (Nat.choose_pos (Nat.le_add_left j i))

private lemma rpow_factorial_mul_le {s : ℝ} (hs : 0 ≤ s) (i j : ℕ) :
    (i.factorial : ℝ) ^ s * (j.factorial : ℝ) ^ s ≤ ((i + j).factorial : ℝ) ^ s := by
  rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (factorial_mul_factorial_le_add i j)) hs

private lemma factorial_sub_mul_factorial_succ_le {N j : ℕ} (hj : j < N) :
    (N - j).factorial * (j + 1).factorial ≤ N.factorial := by
  let m := N - 1 - j
  have hsymm : (m + (j + 1)).choose (j + 1) = (m + (j + 1)).choose m := by
    simpa [add_comm] using Nat.choose_symm_add (a := j + 1) (b := m)
  rw [show N - j = m + 1 by omega, show N = m + (j + 1) by omega,
    ← Nat.add_choose_mul_factorial_mul_factorial m (j + 1), hsymm, Nat.factorial_succ]
  have hchoose : m + 1 ≤ (m + (j + 1)).choose m := by
    simpa [Nat.choose_succ_self_right] using
      Nat.choose_le_choose m (by omega : m + 1 ≤ m + (j + 1))
  calc (m + 1) * m.factorial * (j + 1).factorial
      = (m + 1) * (m.factorial * (j + 1).factorial) := by ring
    _ ≤ (m + (j + 1)).choose m * (m.factorial * (j + 1).factorial) :=
        Nat.mul_le_mul_right _ hchoose
    _ = (m + (j + 1)).choose m * m.factorial * (j + 1).factorial := by ring

private lemma card_add_one_le_two_pow (k : ℕ) : (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by
  exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self

/-- Cauchy product closure of `IsGevreySeries` of nonnegative order $s \ge 0$ in a seminormed
ring. -/
theorem IsGevreySeries.cauchy_mul {K : Type*} [SeminormedRing K] {s : ℝ} {c d : ℕ → K}
    (hs : 0 ≤ s) (hc : IsGevreySeries s c) (hd : IsGevreySeries s d) :
    IsGevreySeries s (fun k ↦ ∑ ij ∈ antidiagonal k, c ij.1 * d ij.2) := by
  obtain ⟨C₁, hC₁, A₁, hA₁, hb₁⟩ := hc
  obtain ⟨C₂, hC₂, A₂, hA₂, hb₂⟩ := hd
  let B := max A₁ A₂
  have hB : 0 < B := lt_of_lt_of_le hA₁ (le_max_left _ _)
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, 2 * B, by positivity, fun k ↦ ?_⟩
  have hterm : ∀ ij ∈ antidiagonal k,
      ‖c ij.1 * d ij.2‖ ≤ C₁ * C₂ * B ^ k * (k.factorial : ℝ) ^ s := by
    intro ij hij
    have hsum : ij.1 + ij.2 = k := mem_antidiagonal.mp hij
    have hpow : A₁ ^ ij.1 * A₂ ^ ij.2 ≤ B ^ k := by
      rw [← hsum, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ hA₁.le (le_max_left _ _) _)
        (pow_le_pow_left₀ hA₂.le (le_max_right _ _) _) (by positivity) (by positivity)
    have hfac : (ij.1.factorial : ℝ) ^ s * (ij.2.factorial : ℝ) ^ s ≤ (k.factorial : ℝ) ^ s := by
      simpa [hsum] using rpow_factorial_mul_le hs ij.1 ij.2
    calc ‖c ij.1 * d ij.2‖
        ≤ (C₁ * A₁ ^ ij.1 * (ij.1.factorial : ℝ) ^ s) *
            (C₂ * A₂ ^ ij.2 * (ij.2.factorial : ℝ) ^ s) :=
          (norm_mul_le _ _).trans (mul_le_mul (hb₁ ij.1) (hb₂ ij.2) (norm_nonneg _) (by positivity))
      _ = C₁ * C₂ * (A₁ ^ ij.1 * A₂ ^ ij.2) *
            ((ij.1.factorial : ℝ) ^ s * (ij.2.factorial : ℝ) ^ s) := by ring
      _ ≤ C₁ * C₂ * B ^ k * (k.factorial : ℝ) ^ s := by gcongr
  calc ‖∑ ij ∈ antidiagonal k, c ij.1 * d ij.2‖
      ≤ ∑ _ij ∈ antidiagonal k, C₁ * C₂ * B ^ k * (k.factorial : ℝ) ^ s :=
        (norm_sum_le _ _).trans (sum_le_sum hterm)
    _ = ((k + 1 : ℕ) : ℝ) * (C₁ * C₂ * B ^ k * (k.factorial : ℝ) ^ s) := by
        simp [Nat.card_antidiagonal]
    _ ≤ (2 : ℝ) ^ k * (C₁ * C₂ * B ^ k * (k.factorial : ℝ) ^ s) := by
        push_cast; exact mul_le_mul_of_nonneg_right (card_add_one_le_two_pow k) (by positivity)
    _ = C₁ * C₂ * (2 * B) ^ k * (k.factorial : ℝ) ^ s := by rw [mul_pow]; ring

private lemma mul_sub_sum_antidiagonal_eq {K : Type*} [Ring K] [Module ℝ K]
    [IsScalarTower ℝ K K] [SMulCommClass ℝ K K] (x : ℝ) (y z : K) (c d : ℕ → K) (N : ℕ) :
    y * z - ∑ k ∈ range N, x ^ k • ∑ ij ∈ antidiagonal k, c ij.1 * d ij.2 =
      y * (z - ∑ j ∈ range N, x ^ j • d j) +
        ∑ j ∈ range N, (y - ∑ i ∈ range (N - j), x ^ i • c i) * (x ^ j • d j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sub_add_eq_sub_sub, ih, sum_range_succ, sum_range_succ,
      Nat.add_sub_cancel_left]
    have hsplit : ∑ j ∈ range N, (y - ∑ i ∈ range (N + 1 - j), x ^ i • c i) * (x ^ j • d j) =
        ∑ j ∈ range N, (y - ∑ i ∈ range (N - j), x ^ i • c i) * (x ^ j • d j) -
          ∑ j ∈ range N, x ^ N • (c (N - j) * d j) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < N := Finset.mem_range.mp hj
      rw [show N + 1 - j = (N - j) + 1 by omega, sum_range_succ, sub_add_eq_sub_sub, sub_mul,
        smul_mul_smul_comm, ← pow_add, Nat.sub_add_cancel hjlt.le]
    have hlast : (y - ∑ i ∈ range 1, x ^ i • c i) * (x ^ N • d N) =
        y * (x ^ N • d N) - x ^ N • (c 0 * d N) := by
      rw [sum_range_one, pow_zero, one_smul, sub_mul, mul_smul_comm (x ^ N) (c 0) (d N)]
    have hanti : ∑ ij ∈ antidiagonal N, c ij.1 * d ij.2 =
        ∑ j ∈ range N, c (N - j) * d j + c 0 * d N := by
      rw [← Finset.Nat.sum_antidiagonal_swap]
      dsimp only [Prod.swap]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j i ↦ c i * d j) N,
        sum_range_succ, Nat.sub_self]
    have hrhs : y * (z - (∑ j ∈ range N, x ^ j • d j + x ^ N • d N)) =
        y * (z - ∑ j ∈ range N, x ^ j • d j) - y * (x ^ N • d N) := by
      rw [sub_add_eq_sub_sub, mul_sub]
    rw [hrhs, hsplit, hlast, hanti, smul_add, smul_sum]
    abel

/-- Cauchy product closure of `HasGevreyExpansionOn` of nonnegative order $s \ge 0$ on any bounded
subset $U \subseteq \mathbb{R}$. -/
theorem HasGevreyExpansionOn.mul {K : Type*} [SeminormedCommRing K] [NormedAlgebra ℝ K]
    {s : ℝ} {U : Set ℝ} {f g : ℝ → K} {c d : ℕ → K} (hs : 0 ≤ s)
    (hU : ∃ R ≥ 0, ∀ x ∈ U, |x| ≤ R) (hf : HasGevreyExpansionOn s U f c)
    (hg : HasGevreyExpansionOn s U g d) :
    HasGevreyExpansionOn s U (fun x ↦ f x * g x)
      (fun k ↦ ∑ ij ∈ antidiagonal k, c ij.1 * d ij.2) := by
  obtain ⟨R, hR0, hR⟩ := hU
  obtain ⟨C₁, hC₁, A₁, hA₁, hb₁⟩ := hf
  obtain ⟨C₂, hC₂, A₂, hA₂, hb₂⟩ := hg
  let B := max A₁ A₂
  have hB : 0 < B := lt_of_lt_of_le hA₁ (le_max_left _ _)
  let C := C₁ * C₂ * (1 + A₂ * R)
  refine ⟨C, by positivity, 2 * B, by positivity, fun N x hx ↦ ?_⟩
  have hxR : |x| ≤ R := hR x hx
  have hf0 : ‖f x‖ ≤ C₁ := by simpa using hb₁ 0 x hx
  have hmain : ‖f x * (g x - ∑ j ∈ range N, x ^ j • d j)‖ ≤
      C * B ^ N * (N.factorial : ℝ) ^ s * |x| ^ N := by
    have hpow : A₂ ^ N ≤ B ^ N := pow_le_pow_left₀ hA₂.le (le_max_right _ _) N
    have hC_le : C₁ * C₂ ≤ C := by dsimp [C]; nlinarith [mul_nonneg hA₂.le hR0, mul_pos hC₁ hC₂]
    calc ‖f x * (g x - ∑ j ∈ range N, x ^ j • d j)‖
        ≤ (C₁ * C₂) * A₂ ^ N * (N.factorial : ℝ) ^ s * |x| ^ N :=
          ((norm_mul_le _ _).trans (mul_le_mul hf0 (hb₂ N x hx) (norm_nonneg _) hC₁.le)).trans_eq
            (by ring)
      _ ≤ C * B ^ N * (N.factorial : ℝ) ^ s * |x| ^ N := by gcongr
  have hterm : ∀ j ∈ range N,
      ‖(f x - ∑ i ∈ range (N - j), x ^ i • c i) * (x ^ j • d j)‖ ≤
        C * B ^ N * (N.factorial : ℝ) ^ s * |x| ^ N := by
    intro j hj
    have hjlt : j < N := Finset.mem_range.mp hj
    have hdj : x ^ j • d j =
        (g x - ∑ k ∈ range j, x ^ k • d k) - (g x - ∑ k ∈ range (j + 1), x ^ k • d k) := by
      rw [sum_range_succ]; abel
    have hx_pow : |x| ^ (j + 1) ≤ |x| ^ j * R := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_left hxR (by positivity)
    have hdj_norm : ‖x ^ j • d j‖ ≤
        C₂ * A₂ ^ j * (j.factorial : ℝ) ^ s * |x| ^ j +
          C₂ * A₂ ^ (j + 1) * ((j + 1).factorial : ℝ) ^ s * (|x| ^ j * R) := by
      calc ‖x ^ j • d j‖
          ≤ C₂ * A₂ ^ j * (j.factorial : ℝ) ^ s * |x| ^ j +
              C₂ * A₂ ^ (j + 1) * ((j + 1).factorial : ℝ) ^ s * |x| ^ (j + 1) := by
            rw [hdj]; exact (norm_sub_le _ _).trans (add_le_add (hb₂ j x hx) (hb₂ (j + 1) x hx))
        _ ≤ C₂ * A₂ ^ j * (j.factorial : ℝ) ^ s * |x| ^ j +
              C₂ * A₂ ^ (j + 1) * ((j + 1).factorial : ℝ) ^ s * (|x| ^ j * R) := by gcongr
    have hpowB : A₁ ^ (N - j) * A₂ ^ j ≤ B ^ N := by
      conv_rhs => rw [← Nat.sub_add_cancel hjlt.le, pow_add]
      exact mul_le_mul (pow_le_pow_left₀ hA₁.le (le_max_left _ _) _)
        (pow_le_pow_left₀ hA₂.le (le_max_right _ _) _) (by positivity) (by positivity)
    have hfac2 : (((N - j).factorial : ℝ) ^ s) * (((j + 1).factorial : ℝ) ^ s) ≤
        (N.factorial : ℝ) ^ s := by
      rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (factorial_sub_mul_factorial_succ_le hjlt)) hs
    have hfac1 : (((N - j).factorial : ℝ) ^ s) * ((j.factorial : ℝ) ^ s) ≤
        (N.factorial : ℝ) ^ s :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ j))) hs) (by positivity)).trans hfac2
    have hxpow : |x| ^ (N - j) * |x| ^ j = |x| ^ N := by
      rw [← pow_add, Nat.sub_add_cancel hjlt.le]
    calc ‖(f x - ∑ i ∈ range (N - j), x ^ i • c i) * (x ^ j • d j)‖
        ≤ (C₁ * A₁ ^ (N - j) * ((N - j).factorial : ℝ) ^ s * |x| ^ (N - j)) *
            (C₂ * A₂ ^ j * (j.factorial : ℝ) ^ s * |x| ^ j +
              C₂ * A₂ ^ (j + 1) * ((j + 1).factorial : ℝ) ^ s * (|x| ^ j * R)) :=
          (norm_mul_le _ _).trans
            (mul_le_mul (hb₁ (N - j) x hx) hdj_norm (norm_nonneg _) (by positivity))
      _ = C₁ * C₂ * (A₁ ^ (N - j) * A₂ ^ j) *
            (((N - j).factorial : ℝ) ^ s * (j.factorial : ℝ) ^ s) * |x| ^ N +
          C₁ * C₂ * (A₂ * R) * (A₁ ^ (N - j) * A₂ ^ j) *
            (((N - j).factorial : ℝ) ^ s * ((j + 1).factorial : ℝ) ^ s) * |x| ^ N := by
          rw [pow_succ, ← hxpow]; ring
      _ ≤ C₁ * C₂ * B ^ N * (N.factorial : ℝ) ^ s * |x| ^ N +
            C₁ * C₂ * (A₂ * R) * B ^ N * (N.factorial : ℝ) ^ s * |x| ^ N := by gcongr
      _ = C * B ^ N * (N.factorial : ℝ) ^ s * |x| ^ N := by dsimp [C]; ring
  rw [mul_sub_sum_antidiagonal_eq x (f x) (g x) c d N]
  calc ‖f x * (g x - ∑ j ∈ range N, x ^ j • d j) +
          ∑ j ∈ range N, (f x - ∑ i ∈ range (N - j), x ^ i • c i) * (x ^ j • d j)‖
      ≤ C * B ^ N * (N.factorial : ℝ) ^ s * |x| ^ N +
          ∑ _j ∈ range N, C * B ^ N * (N.factorial : ℝ) ^ s * |x| ^ N :=
        (norm_add_le _ _).trans (add_le_add hmain ((norm_sum_le _ _).trans (sum_le_sum hterm)))
    _ = ((N + 1 : ℕ) : ℝ) * (C * B ^ N * (N.factorial : ℝ) ^ s * |x| ^ N) := by
        simp [sum_const]; ring
    _ ≤ (2 : ℝ) ^ N * (C * B ^ N * (N.factorial : ℝ) ^ s * |x| ^ N) := by
        push_cast; exact mul_le_mul_of_nonneg_right (card_add_one_le_two_pow N) (by positivity)
    _ = C * (2 * B) ^ N * (N.factorial : ℝ) ^ s * |x| ^ N := by rw [mul_pow]; ring

private lemma exp_neg_div_le_factorial_mul_pow {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (N : ℕ) :
    Real.exp (-a / x) ≤ (a⁻¹) ^ N * (N.factorial : ℝ) * x ^ N := by
  have hy : 0 < a / x := div_pos ha hx
  calc Real.exp (-a / x) = (Real.exp (a / x))⁻¹ := by rw [neg_div, Real.exp_neg]
    _ ≤ ((a / x) ^ N / (N.factorial : ℝ))⁻¹ :=
        inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp (a / x) hy.le N)
    _ = (a⁻¹) ^ N * (N.factorial : ℝ) * x ^ N := by
        rw [inv_div, div_pow, div_eq_mul_inv, inv_div, div_eq_mul_inv, inv_pow]; ring

/-- For every $a > 0$, the flat exponential kernel $x \mapsto e^{-a / x}$ admits a Gevrey-$1$
expansion on $(0, \infty)$ with identically zero formal coefficients. -/
theorem hasGevreyExpansionOn_exp_neg_div {a : ℝ} (ha : 0 < a) :
    HasGevreyExpansionOn 1 (Ioi 0) (fun x ↦ Real.exp (-a / x)) 0 := by
  refine ⟨1, zero_lt_one, a⁻¹, inv_pos.mpr ha, fun N x (hx : 0 < x) ↦ ?_⟩
  simp only [Pi.zero_apply, smul_zero, sum_const_zero, sub_zero, Real.rpow_one, one_mul,
    Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_pos hx]
  exact exp_neg_div_le_factorial_mul_pow ha hx N

/-- Nontrivial Gevrey-$1$ flatness witness: for every $a > 0$, $x \mapsto e^{-a / x}$ is Gevrey-$1$
asymptotic to $0$ on $(0, \infty)$ while remaining strictly nonzero at every $x > 0$. -/
theorem hasGevreyExpansionOn_exp_neg_div_and_ne_zero {a : ℝ} (ha : 0 < a) :
    HasGevreyExpansionOn 1 (Ioi 0) (fun x ↦ Real.exp (-a / x)) 0 ∧
      ∀ x > 0, Real.exp (-a / x) ≠ 0 :=
  ⟨hasGevreyExpansionOn_exp_neg_div ha, fun x _ ↦ (Real.exp_pos (-a / x)).ne'⟩

/-- For every $a \in \mathbb{R}$, the exponential map $x \mapsto e^{-a / x}$ does not admit a
Gevrey-$0$ expansion with zero coefficients on $(0, \infty)$. -/
theorem not_hasGevreyExpansionOn_zero_exp_neg_div (a : ℝ) :
    ¬ HasGevreyExpansionOn 0 (Ioi 0) (fun x ↦ Real.exp (-a / x)) 0 := by
  intro h
  obtain ⟨R, hR, hsum⟩ := h.exists_pos_hasSum
  have hxU : R / 2 ∈ Ioi (0 : ℝ) := half_pos hR
  have h0 : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (Real.exp (-a / (R / 2))) := by
    simpa using hsum (R / 2) hxU (by rw [abs_of_pos hxU]; linarith)
  exact (Real.exp_pos (-a / (R / 2))).ne' (hasSum_zero.unique h0).symm

/-- Non-vacuity witness for `HasGevreyExpansionOn` of order $1$ on $(0, \infty)$. -/
theorem exists_hasGevreyExpansionOn_one :
    ∃ (f : ℝ → ℝ) (c : ℕ → ℝ), HasGevreyExpansionOn 1 (Ioi 0) f c :=
  ⟨fun x ↦ Real.exp (-1 / x), 0, hasGevreyExpansionOn_exp_neg_div zero_lt_one⟩

/-- For every order $s \in \mathbb{R}$ and coefficient sequence $c : \mathbb{N} \to \mathbb{R}$,
$x \mapsto x^{-1}$ does not admit a uniform Gevrey-$s$ expansion on $(0, \infty)$. -/
theorem not_hasGevreyExpansionOn_inv (s : ℝ) (c : ℕ → ℝ) :
    ¬ HasGevreyExpansionOn s (Ioi 0) (fun x ↦ x⁻¹) c := by
  rintro ⟨C, hC, _, _, hb⟩
  have h0 := hb 0 (C + 1)⁻¹ (inv_pos.mpr (by linarith))
  simp only [range_zero, sum_empty, sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
    Real.one_rpow, mul_one, inv_inv, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < C + 1)] at h0
  linarith

/-- Uniform non-tautology witness for `HasGevreyExpansionOn` of any order $s \in \mathbb{R}$ on
$(0, \infty)$. -/
theorem exists_not_hasGevreyExpansionOn (s : ℝ) :
    ∃ f : ℝ → ℝ, ∀ c : ℕ → ℝ, ¬ HasGevreyExpansionOn s (Ioi 0) f c :=
  ⟨fun x ↦ x⁻¹, not_hasGevreyExpansionOn_inv s⟩

/-- Same-order non-tautology witness for `HasGevreyExpansionOn` of order $1$ on $(0, \infty)$. -/
theorem exists_not_hasGevreyExpansionOn_one :
    ∃ (f : ℝ → ℝ) (c : ℕ → ℝ), ¬ HasGevreyExpansionOn 1 (Ioi 0) f c :=
  ⟨fun x ↦ x⁻¹, 0, not_hasGevreyExpansionOn_inv 1 0⟩

/-- Non-tautology witness for `HasGevreyExpansionOn` of order $0$ on $(0, \infty)$. -/
theorem exists_not_hasGevreyExpansionOn_zero :
    ∃ (f : ℝ → ℝ) (c : ℕ → ℝ), ¬ HasGevreyExpansionOn 0 (Ioi 0) f c :=
  ⟨fun x ↦ Real.exp (-1 / x), 0, not_hasGevreyExpansionOn_zero_exp_neg_div 1⟩

end GevreyOperatorsAndWitnesses

end Asymptotics
