module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Nahm-Type $q$-Series and Multi-Parameter $q$-Pochhammer Products

This module develops multi-parameter infinite $q$-Pochhammer products and their real $[0, 1)$
positivity and Weierstrass lower bounds, general rank-$k$ Nahm-type $q$-series with arbitrary
step-size denominators and real quadratic-linear exponents, unconditional summability and
positivity for symmetric positive-definite matrices $A \in \mathrm{M}_k(\mathbb{R})$ on
$q \in (0, 1)$ (together with divergence at $A = 0$ demonstrating sharpness of positive
definiteness), and the positive-definite binary quadratic matrix
$A = \bigl(\begin{smallmatrix} 2 a_{11} & a_{12} \\ a_{12} & 2 a_{22} \end{smallmatrix}\bigr)$
with its explicit $\mathbb{N} \times \mathbb{N}$ double-sum representation for rank-$2$ Nahm-type
$q$-series.

## Main declarations

* `QSeries.qPochhammerInfProd`: the multi-parameter infinite $q$-Pochhammer product
  $(z_1, \dots, z_m; q)_\infty = \prod_{t=1}^m (z_t; q)_\infty$ over a normed field.
* `QSeries.qPochhammerInfProd_ne_zero`, `QSeries.qPochhammer_le_one`,
  `QSeries.qPochhammerInf_le_one`, `QSeries.qPochhammerInf_pos`,
  `QSeries.qPochhammerInf_le_qPochhammer`, `QSeries.one_sub_div_one_sub_le_qPochhammerInf`,
  `QSeries.qPochhammerInfProd_pos`: nonvanishing on the open unit disk, strict positivity and
  monotonicity on $[0, 1)$, and the Weierstrass lower bound $(a; q)_\infty \ge 1 - a / (1 - q)$.
* `QSeries.nahmExponent`, `QSeries.nahmTerm`, `QSeries.nahmSeries`, `QSeries.standardNahmSeries`:
  quadratic-linear exponent, summand, and general rank-$k$ Nahm-type $q$-series on $\mathbb{N}^k$.
* `QSeries.nahmTerm_pos`, `QSeries.summable_nahmTerm`, `QSeries.sum_le_nahmSeries`,
  `QSeries.nahmSeries_pos`, `QSeries.not_summable_nahmTerm_zero_matrix`: termwise positivity,
  summability and finite-partial-sum lower bounds for positive-definite matrices $A$, and
  divergence at $A = 0$.
* `QSeries.rankTwoQuadMatrix`, `QSeries.rankTwoQuadMatrix_isSymm`,
  `QSeries.rankTwoQuadMatrix_posDef`, `QSeries.nahmSeries_rankTwoQuadMatrix_eq_tsum_prod`:
  symmetric $2 \times 2$ quadratic-form matrix, positive definiteness criterion
  $a_{11} > 0 \land a_{12}^2 < 4 a_{11} a_{22}$, and explicit $\mathbb{N} \times \mathbb{N}$
  double-sum formula.
-/

public section

namespace QSeries

open Matrix
open scoped Matrix

/-! ### Multi-parameter infinite $q$-Pochhammer products and real $[0, 1)$ bounds -/

section MultiQPochhammer

/-- The multi-parameter infinite $q$-Pochhammer product
$(z_1, \dots, z_m; q)_\infty = \prod_{t=1}^m (z_t; q)_\infty$ over a normed field `𝕜`. -/
noncomputable def qPochhammerInfProd {𝕜 : Type*} [NormedField 𝕜] (zs : List 𝕜) (q : 𝕜) : 𝕜 :=
  (zs.map fun z ↦ TauCeti.qPochhammerInf z q).prod

/-- Explicit list-product expansion of `qPochhammerInfProd zs q`. -/
theorem qPochhammerInfProd_def {𝕜 : Type*} [NormedField 𝕜] (zs : List 𝕜) (q : 𝕜) :
    qPochhammerInfProd zs q = (zs.map fun z ↦ TauCeti.qPochhammerInf z q).prod := by rfl

/-- For the empty parameter list, `qPochhammerInfProd [] q = 1`. -/
@[simp, grind =]
theorem qPochhammerInfProd_nil {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) :
    qPochhammerInfProd ([] : List 𝕜) q = 1 := by simp [qPochhammerInfProd_def]

/-- For a singleton parameter list `[z]`, `qPochhammerInfProd [z] q` equals `(z; q)_\infty`. -/
@[grind =]
theorem qPochhammerInfProd_singleton {𝕜 : Type*} [NormedField 𝕜] (z q : 𝕜) :
    qPochhammerInfProd [z] q = TauCeti.qPochhammerInf z q := by simp [qPochhammerInfProd_def]

/-- Prepending a parameter `z` multiplies `qPochhammerInfProd zs q` on the left by
`(z; q)_\infty`. -/
@[simp, grind =]
theorem qPochhammerInfProd_cons {𝕜 : Type*} [NormedField 𝕜] (z : 𝕜) (zs : List 𝕜) (q : 𝕜) :
    qPochhammerInfProd (z :: zs) q = TauCeti.qPochhammerInf z q * qPochhammerInfProd zs q := by
  simp [qPochhammerInfProd_def]

/-- Concatenating two parameter lists multiplies their infinite $q$-Pochhammer products. -/
theorem qPochhammerInfProd_append {𝕜 : Type*} [NormedField 𝕜] (zs₁ zs₂ : List 𝕜) (q : 𝕜) :
    qPochhammerInfProd (zs₁ ++ zs₂) q = qPochhammerInfProd zs₁ q * qPochhammerInfProd zs₂ q := by
  simp [qPochhammerInfProd_def]

/-- On the open unit disk `‖q‖ < 1`, if every parameter `z ∈ zs` satisfies `‖z‖ < 1`, then the
multi-parameter infinite $q$-Pochhammer product `qPochhammerInfProd zs q` is nonzero. -/
theorem qPochhammerInfProd_ne_zero {𝕜 : Type*} [NormedField 𝕜] {zs : List 𝕜} {q : 𝕜}
    (hq : ‖q‖ < 1) (hzs : ∀ z ∈ zs, ‖z‖ < 1) : qPochhammerInfProd zs q ≠ 0 := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [qPochhammerInfProd_cons]
    exact mul_ne_zero
      (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (hzs z List.mem_cons_self))
      (ih fun w hw ↦ hzs w (List.mem_cons_of_mem z hw))

/-- For $a, q \in [0, 1]$ and any length $m \in \mathbb{N}$, the finite $q$-Pochhammer symbol
satisfies $(a; q)_m \le 1$. -/
theorem qPochhammer_le_one {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (m : ℕ) : TauCeti.qPochhammer a q m ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ]
    have hx0 : 0 ≤ a * q ^ m := mul_nonneg ha0 (pow_nonneg hq0 m)
    have hx1 : a * q ^ m ≤ 1 := (mul_le_of_le_one_right ha0 (pow_le_one₀ hq0 hq1)).trans ha1
    nlinarith

/-- For $a \in [0, 1]$ and $q \in [0, 1)$, the infinite $q$-Pochhammer symbol satisfies
$(a; q)_\infty \le 1$. -/
theorem qPochhammerInf_le_one {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    TauCeti.qPochhammerInf a q ≤ 1 := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  exact le_of_tendsto' (TauCeti.tendsto_qPochhammer hq a) fun m ↦
    qPochhammer_le_one ha0 ha1 hq0 hq1.le m

/-- For $a, q \in [0, 1)$, the infinite $q$-Pochhammer symbol $(a; q)_\infty$ is strictly
positive. -/
theorem qPochhammerInf_pos {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    0 < TauCeti.qPochhammerInf a q := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have ha : ‖a‖ < 1 := by rwa [Real.norm_of_nonneg ha0]
  have hnn : 0 ≤ TauCeti.qPochhammerInf a q :=
    ge_of_tendsto' (TauCeti.tendsto_qPochhammer hq a) fun m ↦
      (TauCeti.qPochhammer_pos ha1 hq0 hq1.le m).le
  exact hnn.lt_of_ne' (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ha)

/-- For $a, q \in [0, 1)$ and any $m \in \mathbb{N}$, the infinite $q$-Pochhammer symbol is bounded
above by its $m$-th finite prefix: $(a; q)_\infty \le (a; q)_m$. -/
theorem qPochhammerInf_le_qPochhammer {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (m : ℕ) : TauCeti.qPochhammerInf a q ≤ TauCeti.qPochhammer a q m := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a m]
  refine mul_le_of_le_one_right (TauCeti.qPochhammer_pos ha1 hq0 hq1.le m).le ?_
  exact qPochhammerInf_le_one (mul_nonneg ha0 (pow_nonneg hq0 m))
    ((mul_le_of_le_one_right ha0 (pow_le_one₀ hq0 hq1.le)).trans ha1.le) hq0 hq1

private lemma one_sub_sum_le_qPochhammer {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (m : ℕ) :
    1 - (∑ k ∈ Finset.range m, a * q ^ k) ≤ TauCeti.qPochhammer a q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, TauCeti.qPochhammer_succ]
    set S : ℝ := ∑ k ∈ Finset.range m, a * q ^ k
    have hS : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ mul_nonneg ha0 (pow_nonneg hq0 k)
    have hx0 : 0 ≤ a * q ^ m := mul_nonneg ha0 (pow_nonneg hq0 m)
    have hx1 : a * q ^ m ≤ 1 := (mul_le_of_le_one_right ha0 (pow_le_one₀ hq0 hq1)).trans ha1
    have hstep : 1 - (S + a * q ^ m) ≤ (1 - S) * (1 - a * q ^ m) := by nlinarith
    exact hstep.trans (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1))

/-- **Weierstrass lower bound** for the real infinite $q$-Pochhammer symbol: for $a \in [0, 1]$ and
$q \in [0, 1)$, $1 - a / (1 - q) \le (a; q)_\infty$. -/
theorem one_sub_div_one_sub_le_qPochhammerInf {a q : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q < 1) : 1 - a / (1 - q) ≤ TauCeti.qPochhammerInf a q := by
  have hq : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  refine ge_of_tendsto' (TauCeti.tendsto_qPochhammer hq a) fun m ↦ ?_
  refine (sub_le_sub_left ?_ 1).trans (one_sub_sum_le_qPochhammer ha0 ha1 hq0 hq1.le m)
  rw [← Finset.mul_sum, le_div_iff₀ h1q]
  have hgeom : (∑ k ∈ Finset.range m, q ^ k) * (1 - q) = 1 - q ^ m := by
    have h := geom_sum_mul_neg q m
    linarith
  calc a * (∑ k ∈ Finset.range m, q ^ k) * (1 - q)
      = a * ((∑ k ∈ Finset.range m, q ^ k) * (1 - q)) := by ring
    _ = a * (1 - q ^ m) := by rw [hgeom]
    _ ≤ a * 1 := mul_le_mul_of_nonneg_left (sub_le_self 1 (pow_nonneg hq0 m)) ha0
    _ = a := mul_one a

/-- For $q \in [0, 1)$ and any list `zs` of real parameters in $[0, 1)$, the multi-parameter
infinite $q$-Pochhammer product `qPochhammerInfProd zs q` is strictly positive. -/
theorem qPochhammerInfProd_pos {zs : List ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hzs : ∀ z ∈ zs, 0 ≤ z ∧ z < 1) : 0 < qPochhammerInfProd zs q := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [qPochhammerInfProd_cons]
    obtain ⟨hz0, hz1⟩ := hzs z List.mem_cons_self
    exact mul_pos (qPochhammerInf_pos hz0 hz1 hq0 hq1)
      (ih fun w hw ↦ hzs w (List.mem_cons_of_mem z hw))

end MultiQPochhammer

/-! ### General rank-$k$ Nahm-type $q$-series -/

section NahmSeries

/-- The quadratic-linear exponent
$\frac{1}{2} n^{\mathsf{T}} A n + n^{\mathsf{T}} B + C$ of a rank-$k$ Nahm-type $q$-series at
multi-index `n : Fin k → ℕ`. -/
noncomputable def nahmExponent {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (B : Fin k → ℝ) (C : ℝ)
    (n : Fin k → ℕ) : ℝ :=
  (1 / 2 : ℝ) * (∑ i, ∑ j, (n i : ℝ) * A i j * (n j : ℝ)) + (∑ i, (n i : ℝ) * B i) + C

/-- Explicit formula for `nahmExponent A B C n`. -/
theorem nahmExponent_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (B : Fin k → ℝ) (C : ℝ)
    (n : Fin k → ℕ) :
    nahmExponent A B C n =
      (1 / 2 : ℝ) * (∑ i, ∑ j, (n i : ℝ) * A i j * (n j : ℝ)) + (∑ i, (n i : ℝ) * B i) + C := by
  rfl

/-- At the zero multi-index `0 : Fin k → ℕ`, `nahmExponent A B C 0` evaluates to `C`. -/
@[simp, grind =]
theorem nahmExponent_zero_vec {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (B : Fin k → ℝ) (C : ℝ) :
    nahmExponent A B C 0 = C := by simp [nahmExponent_def]

/-- The summand
$q^{\frac{1}{2} n^{\mathsf{T}} A n + n^{\mathsf{T}} B + C} / \prod_{i=1}^k (q^{J_i}; q^{J_i})_{n_i}$
of the general rank-$k$ Nahm-type $q$-series at multi-index `n : Fin k → ℕ`. -/
noncomputable def nahmTerm {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (B : Fin k → ℝ) (C : ℝ)
    (J : Fin k → ℕ) (q : ℝ) (n : Fin k → ℕ) : ℝ :=
  Real.rpow q (nahmExponent A B C n) /
    ∏ i : Fin k, TauCeti.qPochhammer (q ^ J i) (q ^ J i) (n i)

/-- Explicit quotient formula for `nahmTerm A B C J q n`. -/
theorem nahmTerm_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (B : Fin k → ℝ) (C : ℝ)
    (J : Fin k → ℕ) (q : ℝ) (n : Fin k → ℕ) :
    nahmTerm A B C J q n = Real.rpow q (nahmExponent A B C n) /
      ∏ i : Fin k, TauCeti.qPochhammer (q ^ J i) (q ^ J i) (n i) := by rfl

/-- At the zero multi-index `0 : Fin k → ℕ`, `nahmTerm A B C J q 0` evaluates to `q ^ C`. -/
@[simp, grind =]
theorem nahmTerm_zero_vec {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (B : Fin k → ℝ) (C : ℝ)
    (J : Fin k → ℕ) (q : ℝ) : nahmTerm A B C J q 0 = q ^ C := by simp [nahmTerm_def]

/-- The general rank-$k$ Nahm-type $q$-series
$F_{A, B, C, J}(q) = \sum_{n \in \mathbb{N}^k} \mathrm{nahmTerm}_{A, B, C, J}(q, n)$. -/
noncomputable def nahmSeries {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (B : Fin k → ℝ) (C : ℝ)
    (J : Fin k → ℕ) (q : ℝ) : ℝ :=
  ∑' n : Fin k → ℕ, nahmTerm A B C J q n

/-- Explicit `tsum` expansion of `nahmSeries A B C J q`. -/
theorem nahmSeries_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (B : Fin k → ℝ) (C : ℝ)
    (J : Fin k → ℕ) (q : ℝ) :
    nahmSeries A B C J q = ∑' n : Fin k → ℕ, nahmTerm A B C J q n := by rfl

/-- The standard unit-step ($J = (1, \dots, 1)$) rank-$k$ Nahm sum $F_{A, B, C}(q)$. -/
noncomputable def standardNahmSeries {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (B : Fin k → ℝ)
    (C : ℝ) (q : ℝ) : ℝ :=
  nahmSeries A B C (fun _ ↦ 1) q

/-- Explicit specialization of `standardNahmSeries A B C q` to `nahmSeries` with unit steps. -/
theorem standardNahmSeries_def {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (B : Fin k → ℝ)
    (C : ℝ) (q : ℝ) :
    standardNahmSeries A B C q = nahmSeries A B C (fun _ ↦ 1) q := by rfl

/-- For arbitrary $A \in \mathrm{M}_k(\mathbb{R})$, $B \in \mathbb{R}^k$, $C \in \mathbb{R}$,
positive step sizes $J_i > 0$, and $q \in (0, 1)$, every summand `nahmTerm A B C J q n` is strictly
positive. -/
theorem nahmTerm_pos {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (B : Fin k → ℝ) (C : ℝ)
    {J : Fin k → ℕ} (hJ : ∀ i, 0 < J i) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (n : Fin k → ℕ) : 0 < nahmTerm A B C J q n := by
  rw [nahmTerm_def]
  refine div_pos (Real.rpow_pos_of_pos hq0 _) (Finset.prod_pos fun i _ ↦ ?_)
  have hqJ0 : 0 ≤ q ^ J i := pow_nonneg hq0.le (J i)
  have hqJ1 : q ^ J i < 1 := pow_lt_one₀ hq0.le hq1 (hJ i).ne'
  exact TauCeti.qPochhammer_pos hqJ1 hqJ0 hqJ1.le (n i)

private lemma summable_pow_sum_fin {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (k : ℕ) :
    Summable fun n : Fin k → ℕ ↦ q ^ (∑ i : Fin k, n i) := by
  induction k with
  | zero => exact .of_finite
  | succ k ih =>
    let e : (Fin (k + 1) → ℕ) ≃ ℕ × (Fin k → ℕ) := Fin.consEquiv (fun _ ↦ ℕ) |>.symm
    rw [← e.symm.summable_iff]
    have h1 : Summable fun m : ℕ ↦ ‖q ^ m‖ := by
      simpa only [Real.norm_of_nonneg (pow_nonneg hq0 _)] using summable_geometric_of_lt_one hq0 hq1
    have h2 : Summable fun m : Fin k → ℕ ↦ ‖q ^ (∑ i : Fin k, m i)‖ := by
      simpa only [Real.norm_of_nonneg (pow_nonneg hq0 _)] using ih
    refine (summable_mul_of_summable_norm h1 h2).congr fun p ↦ ?_
    dsimp only [e]; rw [← pow_add]; congr 1; simp

private lemma exists_pos_simplex_quad_bound {k : ℕ} (hk : 0 < k)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    ∃ α : ℝ, 0 < α ∧ ∀ n : Fin k → ℕ,
      α * (∑ i : Fin k, (n i : ℝ)) ^ 2 ≤
        ∑ i : Fin k, ∑ j : Fin k, (n i : ℝ) * A i j * (n j : ℝ) := by
  let S : Set (Fin k → ℝ) :=
    (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) ∩ {x | ∑ i : Fin k, x i = 1}
  have hS_comp : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
  let i₀ : Fin k := ⟨0, hk⟩
  have hS_ne : S.Nonempty := by
    refine ⟨Pi.single i₀ 1, fun i _ ↦ ?_, by simp⟩
    rcases eq_or_ne i i₀ with rfl | hi <;> simp [*]
  let Q : (Fin k → ℝ) → ℝ := fun x ↦ ∑ i : Fin k, ∑ j : Fin k, x i * A i j * x j
  have hQ_cont : Continuous Q :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_apply i).mul continuous_const).mul (continuous_apply j)
  obtain ⟨x₀, hx₀S, hx₀_min⟩ := hS_comp.exists_isMinOn hS_ne hQ_cont.continuousOn
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by have hsum := hx₀S.2; simp [h] at hsum
  have hQ_eq : ∀ x : Fin k → ℝ, Q x = star x ⬝ᵥ (A *ᵥ x) := fun x ↦ by
    simp [Q, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  have hα_pos : 0 < Q x₀ := by rw [hQ_eq]; exact hA.dotProduct_mulVec_pos hx₀_ne
  refine ⟨Q x₀, hα_pos, fun n ↦ ?_⟩
  set N : ℝ := ∑ i : Fin k, (n i : ℝ)
  have hN_nn : 0 ≤ N := Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg (n i)
  rcases hN_nn.eq_or_lt with hN0 | hN_pos
  · have hn0 : ∀ i : Fin k, (n i : ℝ) = 0 := fun i ↦
      le_antisymm
        ((Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (n j)) (Finset.mem_univ i)).trans
          hN0.symm.le) (Nat.cast_nonneg (n i))
    simp [← hN0, hn0]
  · let y : Fin k → ℝ := fun i ↦ (n i : ℝ) / N
    have hyS : y ∈ S := by
      refine ⟨fun i _ ↦ ⟨div_nonneg (Nat.cast_nonneg (n i)) hN_pos.le, ?_⟩, ?_⟩
      · exact (div_le_one hN_pos).mpr
          (Finset.single_le_sum (fun j _ ↦ Nat.cast_nonneg (n j)) (Finset.mem_univ i))
      · dsimp only [y]; rw [Set.mem_ofPred_eq, ← Finset.sum_div]; exact div_self hN_pos.ne'
    have hmin : Q x₀ ≤ Q y := hx₀_min hyS
    have hyQ : Q y = Q (fun i ↦ (n i : ℝ)) / N ^ 2 := by
      dsimp only [Q, y]; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [hyQ, le_div_iff₀ (sq_pos_of_pos hN_pos)] at hmin

/-- **Convergence of positive-definite Nahm-type $q$-series**: for any symmetric positive-definite
matrix `A : Matrix (Fin k) (Fin k) ℝ`, arbitrary `B : Fin k → ℝ` and `C : ℝ`, positive step vector
`J` (`∀ i, 0 < J i`), and `q ∈ (0, 1)`, the family `nahmTerm A B C J q` is summable over
`Fin k → ℕ`. -/
theorem summable_nahmTerm {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef)
    (B : Fin k → ℝ) (C : ℝ) {J : Fin k → ℕ} (hJ : ∀ i, 0 < J i) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) : Summable (nahmTerm A B C J q) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact .of_finite
  · obtain ⟨α, hα, hquad⟩ := exists_pos_simplex_quad_bound hk hA
    let β : ℝ := ∑ i : Fin k, |B i|
    let K₀ : ℝ := (β + 1) ^ 2 / (2 * α) - C
    let P : ℝ := ∏ i : Fin k, TauCeti.qPochhammerInf (q ^ J i) (q ^ J i)
    have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦
      qPochhammerInf_pos (pow_nonneg hq0.le (J i)) (pow_lt_one₀ hq0.le hq1 (hJ i).ne')
        (pow_nonneg hq0.le (J i)) (pow_lt_one₀ hq0.le hq1 (hJ i).ne')
    refine Summable.of_nonneg_of_le (fun n ↦ (nahmTerm_pos A B C hJ hq0 hq1 n).le) (fun n ↦ ?_)
      ((summable_pow_sum_fin hq0.le hq1 k).mul_left (Real.rpow q (-K₀) / P))
    set M : ℕ := ∑ i : Fin k, n i
    have hM_eq : (M : ℝ) = ∑ i : Fin k, (n i : ℝ) := by simp [M]
    have hlin : -(β * (M : ℝ)) ≤ ∑ i : Fin k, (n i : ℝ) * B i := by
      rw [hM_eq, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hBi : -|B i| ≤ B i := neg_abs_le (B i)
      have hleβ : |B i| ≤ β :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (B j)) (Finset.mem_univ i)
      nlinarith [Nat.cast_nonneg (α := ℝ) (n i)]
    have hexp : (M : ℝ) - K₀ ≤ nahmExponent A B C n := by
      rw [nahmExponent_def]
      have hq_bound := hquad n; rw [← hM_eq] at hq_bound
      have hsq : 0 ≤ (α / 2) * ((M : ℝ) - (β + 1) / α) ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      have hid : (α / 2) * (M : ℝ) ^ 2 - β * (M : ℝ) + C - ((M : ℝ) - K₀) =
          (α / 2) * ((M : ℝ) - (β + 1) / α) ^ 2 := by
        dsimp only [K₀]; field_simp [hα.ne']; ring
      linarith
    have hnum : Real.rpow q (nahmExponent A B C n) ≤ Real.rpow q (-K₀) * q ^ M := by
      calc Real.rpow q (nahmExponent A B C n)
          ≤ Real.rpow q ((M : ℝ) - K₀) := Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hexp
        _ = Real.rpow q (-K₀ + (M : ℝ)) := by ring_nf
        _ = Real.rpow q (-K₀) * Real.rpow q (M : ℝ) := Real.rpow_add hq0 (-K₀) (M : ℝ)
        _ = Real.rpow q (-K₀) * q ^ M := by rw [Real.rpow_eq_pow q (M : ℝ), Real.rpow_natCast]
    have hden : P ≤ ∏ i : Fin k, TauCeti.qPochhammer (q ^ J i) (q ^ J i) (n i) := by
      dsimp only [P]; gcongr with i _
      · intro j _
        exact (qPochhammerInf_pos (pow_nonneg hq0.le (J j)) (pow_lt_one₀ hq0.le hq1 (hJ j).ne')
          (pow_nonneg hq0.le (J j)) (pow_lt_one₀ hq0.le hq1 (hJ j).ne')).le
      · exact qPochhammerInf_le_qPochhammer (pow_nonneg hq0.le (J i))
          (pow_lt_one₀ hq0.le hq1 (hJ i).ne') (pow_nonneg hq0.le (J i))
          (pow_lt_one₀ hq0.le hq1 (hJ i).ne') (n i)
    have hD_pos : 0 < ∏ i : Fin k, TauCeti.qPochhammer (q ^ J i) (q ^ J i) (n i) :=
      hP_pos.trans_le hden
    rw [nahmTerm_def, ← mul_div_right_comm, div_le_div_iff₀ hD_pos hP_pos]
    exact mul_le_mul hnum hden hP_pos.le
      (mul_nonneg (Real.rpow_pos_of_pos hq0 (-K₀)).le (pow_nonneg hq0.le M))

/-- Any finite partial sum of `nahmTerm A B C J q` over `S : Finset (Fin k → ℕ)` is bounded above
by the full Nahm series `nahmSeries A B C J q` when `A` is positive definite and `q ∈ (0, 1)`. -/
theorem sum_le_nahmSeries {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef)
    (B : Fin k → ℝ) (C : ℝ) {J : Fin k → ℕ} (hJ : ∀ i, 0 < J i) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (S : Finset (Fin k → ℕ)) :
    ∑ n ∈ S, nahmTerm A B C J q n ≤ nahmSeries A B C J q := by
  rw [nahmSeries_def]
  exact (summable_nahmTerm hA B C hJ hq0 hq1).sum_le_tsum S fun n _ ↦
    (nahmTerm_pos A B C hJ hq0 hq1 n).le

/-- For any symmetric positive-definite matrix `A`, arbitrary `B` and `C`, positive steps `J`, and
`q ∈ (0, 1)`, the Nahm series `nahmSeries A B C J q` is strictly positive. -/
theorem nahmSeries_pos {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef)
    (B : Fin k → ℝ) (C : ℝ) {J : Fin k → ℕ} (hJ : ∀ i, 0 < J i) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) : 0 < nahmSeries A B C J q := by
  classical
  calc 0 < nahmTerm A B C J q 0 := nahmTerm_pos A B C hJ hq0 hq1 0
    _ = ∑ n ∈ ({0} : Finset (Fin k → ℕ)), nahmTerm A B C J q n := by simp
    _ ≤ nahmSeries A B C J q := sum_le_nahmSeries hA B C hJ hq0 hq1 {0}

/-- **Sharpness of positive definiteness**: when the quadratic form matrix vanishes
(`A = (0 : Matrix (Fin 1) (Fin 1) ℝ)`, which is positive semidefinite but not positive definite),
`nahmTerm 0 0 0 ![1] q` is not summable for any `q ∈ (0, 1)`. -/
theorem not_summable_nahmTerm_zero_matrix {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ¬ Summable (nahmTerm (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ![1] q) := by
  intro hsum
  have hinj : Function.Injective (fun m : ℕ ↦ (![m] : Fin 1 → ℕ)) := fun m₁ m₂ h ↦ by
    simpa using congr_fun h 0
  have hsub : Summable (fun m : ℕ ↦ nahmTerm (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ![1] q ![m]) :=
    hsum.comp_injective hinj
  have hge : ∀ m : ℕ, 1 ≤ nahmTerm (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ![1] q ![m] := fun m ↦ by
    rw [nahmTerm_def, nahmExponent_def]
    simp only [Matrix.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
      Real.rpow_eq_pow, Real.rpow_zero, Pi.zero_apply, Fin.prod_univ_one, Matrix.cons_val_zero,
      pow_one]
    exact (one_le_div (TauCeti.qPochhammer_pos hq1 hq0.le hq1.le m)).mpr
      (qPochhammer_le_one hq0.le hq1.le hq0.le hq1.le m)
  have hlim : (1 : ℝ) ≤ 0 := ge_of_tendsto' hsub.tendsto_atTop_zero hge
  linarith

end NahmSeries

/-! ### Explicit double-sum representation for rank-2 Nahm series -/

section RankTwoNahmSeries

/-- The symmetric $2 \times 2$ quadratic-form matrix
$\bigl(\begin{smallmatrix} 2 a_{11} & a_{12} \\ a_{12} & 2 a_{22} \end{smallmatrix}\bigr)$
representing the binary quadratic form
$\frac{1}{2} n^{\mathsf{T}} A n = a_{11} n_1^2 + a_{12} n_1 n_2 + a_{22} n_2^2$. -/
noncomputable def rankTwoQuadMatrix (a₁₁ a₁₂ a₂₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2 * a₁₁, a₁₂], ![a₁₂, 2 * a₂₂]]

/-- Explicit `Matrix.of` representation of `rankTwoQuadMatrix a₁₁ a₁₂ a₂₂`. -/
theorem rankTwoQuadMatrix_def (a₁₁ a₁₂ a₂₂ : ℝ) :
    rankTwoQuadMatrix a₁₁ a₁₂ a₂₂ = Matrix.of ![![2 * a₁₁, a₁₂], ![a₁₂, 2 * a₂₂]] := by rfl

/-- Entrywise evaluation of `rankTwoQuadMatrix a₁₁ a₁₂ a₂₂`. -/
@[simp, grind =]
theorem rankTwoQuadMatrix_apply (a₁₁ a₁₂ a₂₂ : ℝ) (i j : Fin 2) :
    rankTwoQuadMatrix a₁₁ a₁₂ a₂₂ i j = ![![2 * a₁₁, a₁₂], ![a₁₂, 2 * a₂₂]] i j := by rfl

/-- For all `a₁₁ a₁₂ a₂₂ : ℝ`, the matrix `rankTwoQuadMatrix a₁₁ a₁₂ a₂₂` is symmetric. -/
theorem rankTwoQuadMatrix_isSymm (a₁₁ a₁₂ a₂₂ : ℝ) :
    (rankTwoQuadMatrix a₁₁ a₁₂ a₂₂).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- If `0 < a₁₁` and `a₁₂ ^ 2 < 4 * a₁₁ * a₂₂`, then `rankTwoQuadMatrix a₁₁ a₁₂ a₂₂` is
positive definite over `ℝ`. -/
theorem rankTwoQuadMatrix_posDef {a₁₁ a₁₂ a₂₂ : ℝ} (ha₁₁ : 0 < a₁₁)
    (hdet : a₁₂ ^ 2 < 4 * a₁₁ * a₂₂) : (rankTwoQuadMatrix a₁₁ a₁₂ a₂₂).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (rankTwoQuadMatrix_isSymm a₁₁ a₁₂ a₂₂)) fun x hx ↦ ?_
  have ha_ne : a₁₁ ≠ 0 := ha₁₁.ne'
  have hexp : star x ⬝ᵥ (rankTwoQuadMatrix a₁₁ a₁₂ a₂₂ *ᵥ x) =
      2 * a₁₁ * (x 0 + (a₁₂ / (2 * a₁₁)) * x 1) ^ 2 +
        ((4 * a₁₁ * a₂₂ - a₁₂ ^ 2) / (2 * a₁₁)) * x 1 ^ 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue, star_trivial,
      rankTwoQuadMatrix_apply, cons_val_zero, cons_val_one]
    field_simp [ha_ne]
    ring
  rw [hexp]
  by_contra! hle
  apply hx
  ext i
  set u : ℝ := x 0 + (a₁₂ / (2 * a₁₁)) * x 1
  set c₂ : ℝ := (4 * a₁₁ * a₂₂ - a₁₂ ^ 2) / (2 * a₁₁)
  have hc₂ : 0 < c₂ := div_pos (sub_pos.mpr hdet) (by positivity)
  have ht₁ : 0 ≤ 2 * a₁₁ * u ^ 2 := mul_nonneg (by positivity) (sq_nonneg u)
  have ht₂ : 0 ≤ c₂ * x 1 ^ 2 := mul_nonneg hc₂.le (sq_nonneg (x 1))
  have hx1 : x 1 = 0 := by
    by_contra hx1_ne
    have hpos : 0 < c₂ * x 1 ^ 2 := mul_pos hc₂ (sq_pos_of_ne_zero hx1_ne)
    linarith
  have hu : u = 0 := by
    by_contra hu_ne
    have hpos : 0 < 2 * a₁₁ * u ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero hu_ne)
    linarith
  have hx0 : x 0 = 0 := by linear_combination hu - (a₁₂ / (2 * a₁₁)) * hx1
  fin_cases i <;> [exact hx0; exact hx1]

/-- Explicit $\mathbb{N} \times \mathbb{N}$ double-sum representation of a positive-definite
rank-$2$ Nahm series with natural-number coefficients `(a₁₁, a₁₂, a₂₂)`, linear shift `(b₁, b₂)`,
and positive step sizes `(J₁, J₂)` on `q ∈ (0, 1)`. -/
theorem nahmSeries_rankTwoQuadMatrix_eq_tsum_prod {a₁₁ a₁₂ a₂₂ : ℕ} (ha₁₁ : 0 < a₁₁)
    (hdet : a₁₂ ^ 2 < 4 * a₁₁ * a₂₂) (b₁ b₂ : ℕ) {J₁ J₂ : ℕ} (hJ₁ : 0 < J₁) (hJ₂ : 0 < J₂)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    nahmSeries (rankTwoQuadMatrix a₁₁ a₁₂ a₂₂) ![(b₁ : ℝ), (b₂ : ℝ)] 0 ![J₁, J₂] q =
      ∑' p : ℕ × ℕ,
        q ^ (a₁₁ * p.1 ^ 2 + a₁₂ * p.1 * p.2 + a₂₂ * p.2 ^ 2 + b₁ * p.1 + b₂ * p.2) /
          (TauCeti.qPochhammer (q ^ J₁) (q ^ J₁) p.1 *
            TauCeti.qPochhammer (q ^ J₂) (q ^ J₂) p.2) := by
  have hposDef : (rankTwoQuadMatrix (a₁₁ : ℝ) (a₁₂ : ℝ) (a₂₂ : ℝ)).PosDef :=
    rankTwoQuadMatrix_posDef (Nat.cast_pos.mpr ha₁₁) (by exact_mod_cast hdet)
  have hJ_pos : ∀ i : Fin 2, 0 < (![J₁, J₂] : Fin 2 → ℕ) i := fun i ↦ by
    fin_cases i <;> simp [hJ₁, hJ₂]
  rw [nahmSeries_def]
  have hprod : HasSum (fun p : ℕ × ℕ ↦
      nahmTerm (rankTwoQuadMatrix a₁₁ a₁₂ a₂₂) ![(b₁ : ℝ), (b₂ : ℝ)] 0 ![J₁, J₂] q
        ((finTwoArrowEquiv ℕ).symm p))
      (∑' n : Fin 2 → ℕ,
        nahmTerm (rankTwoQuadMatrix a₁₁ a₁₂ a₂₂) ![(b₁ : ℝ), (b₂ : ℝ)] 0 ![J₁, J₂] q n) :=
    (finTwoArrowEquiv ℕ).symm.hasSum_iff.mpr
      (summable_nahmTerm hposDef ![(b₁ : ℝ), (b₂ : ℝ)] 0 hJ_pos hq0 hq1).hasSum
  refine (hprod.congr_fun fun p ↦ ?_).tsum_eq.symm
  rw [nahmTerm_def, nahmExponent_def]
  have hexp :
      (1 / 2 : ℝ) * (∑ i : Fin 2, ∑ j : Fin 2,
          (((finTwoArrowEquiv ℕ).symm p i : ℕ) : ℝ) *
            rankTwoQuadMatrix (a₁₁ : ℝ) (a₁₂ : ℝ) (a₂₂ : ℝ) i j *
            (((finTwoArrowEquiv ℕ).symm p j : ℕ) : ℝ)) +
        (∑ i : Fin 2, (((finTwoArrowEquiv ℕ).symm p i : ℕ) : ℝ) * ![(b₁ : ℝ), (b₂ : ℝ)] i) + 0 =
      ((a₁₁ * p.1 ^ 2 + a₁₂ * p.1 * p.2 + a₂₂ * p.2 ^ 2 + b₁ * p.1 + b₂ * p.2 : ℕ) : ℝ) := by
    simp [Fin.sum_univ_two]
    ring
  rw [hexp, Real.rpow_eq_pow, Real.rpow_natCast]
  simp [Fin.prod_univ_two]

end RankTwoNahmSeries

end QSeries
