module

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.Analysis.SpecialFunctions.Wright
public import TauCeti.Analysis.SpecialFunctions.Gamma.Multiplication

/-!
# Gauss's Multiplication Formula, Riemann–Liouville Scaling, and Euler–Cauchy Factorization

Establishes four foundational special-function and differential-operator tools underlying the
generalized Wright (Fox–Wright) series ${}_p\Psi_q$ and Fox $H$-functions $H_{p,q}^{m,l}$:

1. **Gauss's multiplication formula** corollaries built on `TauCeti`'s
   `Real.prod_Gamma_add_div` and `Complex.prod_Gamma_add_div`: the entire reciprocal Gamma
   multiplication formula, pole-equivalence, $r = 1, 2$ specializations, and the $1$-indexed
   shifted Gamma ratio identity;
2. **Shifted Gamma step-product identity** relating $\prod_{i=1}^m \Gamma(i/a + b + 1)$ to
   $\prod_{i=1}^m \Gamma(i/a + b)$ over $\mathbb{C}$ and $\mathbb{R}$;
3. **Positive-dilation scaling laws** for left-sided Riemann–Liouville fractional integrability,
   fractional integrals $I_{0^+}^\beta$, arbitrary-order derivatives $D_{0^+}^{n,\nu}$, and
   order-$\alpha$ derivatives $D_{0^+}^\alpha$ on real normed spaces;
4. **Polynomial factorization of Euler–Cauchy differential operators** on $(0, \infty)$ over
   $\mathbb{C}$ and $\mathbb{R}$, expressing $\sum_{k=0}^n a_k z^k y^{(k)}(z)$ both via the
   characteristic polynomial $\widetilde{P}(\theta)$ in the Euler operator $\theta = z \frac{d}{dz}$
   and, when $\widetilde{P}$ splits into linear factors, as sequential first-order Euler shifts
   $a_n ((\theta - s_{n-1}) \circ \cdots \circ (\theta - s_0))(y)(z)$.

## Main declarations

- `Real.prod_Gamma_add_div_one`, `Real.prod_Gamma_add_div_two`:
  specializations of `Real.prod_Gamma_add_div` at $r = 1, 2$ on $(0, \infty)$.
- `Complex.prod_inv_Gamma_add_div`, `Complex.mul_ne_neg_natCast_iff_forall_add_div`,
  `Complex.prod_inv_Gamma_add_div_one`, `Complex.prod_Gamma_add_div_two`,
  `Complex.prod_Gamma_add_one_div_sub_div_Gamma`:
  entire reciprocal complex Gauss multiplication formula, pole equivalence, $r = 1, 2$
  specializations, and $1$-indexed shifted Gamma ratio corollary.
- `Complex.inv_Gamma_add_nat_mul_prod_Gamma_add_one`,
  `Complex.inv_Gamma_add_nat_mul_prod_fin_Gamma_add_one`,
  `Real.inv_Gamma_add_nat_mul_prod_Gamma_add_one`,
  `Real.inv_Gamma_add_nat_mul_prod_fin_Gamma_add_one`: shifted Gamma step-product identities.
- `MeasureTheory.riemannLiouvilleIntegrable_comp_mul_left_of_pos_iff`,
  `MeasureTheory.riemannLiouvilleIntegral_comp_mul_left_of_pos`,
  `MeasureTheory.riemannLiouvilleDerivOrder_comp_mul_left_of_pos`,
  `MeasureTheory.riemannLiouvilleDeriv_comp_mul_left`: positive-dilation scaling of left-sided
  Riemann–Liouville fractional operators anchored at $0$.
- `Complex.realEulerDeriv`, `Complex.realEulerPolyOp`, `Complex.realEulerLinearChain`,
  `Real.eulerLinearChain`, `Polynomial.eulerCauchyCharPoly`: complex-valued real-argument Euler
  operators, sequential linear Euler shift chains, and Euler–Cauchy characteristic polynomials.
- `Complex.realEulerPolyOp_prod_X_sub_natCast`,
  `Complex.sum_mul_pow_iteratedDeriv_eq_realEulerPolyOp`,
  `Complex.sum_mul_pow_iteratedDeriv_eq_realEulerLinearChain`,
  `Real.eulerPolyOp_prod_X_sub_natCast`,
  `Real.sum_mul_pow_iteratedDeriv_eq_eulerPolyOp`,
  `Real.sum_mul_pow_iteratedDeriv_eq_eulerLinearChain`: falling-factorial, characteristic
  polynomial, and factored chain identities on $(0, \infty)$ (with `ContDiffOn` corollaries
  `Complex.realEulerPolyOp_prod_X_sub_natCast_of_contDiffOn`,
  `Complex.sum_mul_pow_iteratedDeriv_eq_realEulerPolyOp_of_contDiffOn`,
  `Complex.sum_mul_pow_iteratedDeriv_eq_realEulerLinearChain_of_contDiffOn`,
  `Real.eulerPolyOp_prod_X_sub_natCast_of_contDiffOn`,
  `Real.sum_mul_pow_iteratedDeriv_eq_eulerPolyOp_of_contDiffOn`,
  `Real.sum_mul_pow_iteratedDeriv_eq_eulerLinearChain_of_contDiffOn`).
-/

public section

open Filter Set
open scoped ContDiff Topology

/-! ### Part 1: Gauss's Multiplication Formula for the Gamma Function -/

namespace Real

section GaussMultiplication

/-- Specialization of `Real.prod_Gamma_add_div` to $r = 1$. -/
theorem prod_Gamma_add_div_one {x : ℝ} (_hx : 0 < x) :
    (∏ j ∈ Finset.range 1, Real.Gamma (x + (j : ℝ) / (1 : ℝ))) = Real.Gamma x := by
  have h := prod_Gamma_add_div (m := 1) Nat.one_pos x
  norm_num at h ⊢

/-- Specialization of `Real.prod_Gamma_add_div` to $r = 2$ (Legendre's duplication formula on
$(0, \infty)$). -/
theorem prod_Gamma_add_div_two {x : ℝ} (_hx : 0 < x) :
    Real.Gamma x * Real.Gamma (x + 1 / 2) =
      Real.sqrt Real.pi * (2 : ℝ) ^ (1 - 2 * x) * Real.Gamma (2 * x) := by
  have h := prod_Gamma_add_div (m := 2) (by decide) x
  rw [Finset.prod_range_succ, Finset.prod_range_one] at h
  simp only [Nat.cast_zero, zero_div, add_zero, Nat.cast_one, Nat.cast_ofNat] at h
  rw [h, show ((2 : ℝ) - 1) / 2 = (1 / 2 : ℝ) by norm_num,
    mul_rpow two_pos.le Real.pi_pos.le, Real.sqrt_eq_rpow Real.pi,
    mul_right_comm ((2 : ℝ) ^ (1 / 2 : ℝ)) (Real.pi ^ (1 / 2 : ℝ)), ← rpow_add two_pos,
    show (1 / 2 : ℝ) + (1 / 2 - 2 * x) = 1 - 2 * x by ring]
  ring

end GaussMultiplication

end Real

namespace Complex

section GaussMultiplication

/-- **Gauss's multiplication formula** for the entire reciprocal Gamma function on $\mathbb{C}$:
for every integer $r \ge 1$ and $z \in \mathbb{C}$,
$\prod_{j=0}^{r-1} \Gamma(z + j/r)^{-1} = (2\pi)^{-(r-1)/2} r^{rz - 1/2} \Gamma(rz)^{-1}$. -/
theorem prod_inv_Gamma_add_div {r : ℕ} (hr : 1 ≤ r) (z : ℂ) :
    (∏ j ∈ Finset.range r, (Complex.Gamma (z + (j : ℂ) / (r : ℂ)))⁻¹) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-(((r : ℂ) - 1) / 2)) *
        (r : ℂ) ^ ((r : ℂ) * z - 1 / 2) * (Complex.Gamma ((r : ℂ) * z))⁻¹ := by
  have h := congr_arg Inv.inv (Complex.prod_Gamma_add_div (m := r) (by omega) z)
  rw [← Finset.prod_inv_distrib, mul_inv, mul_inv, ← cpow_neg, ← cpow_neg, neg_sub] at h
  simpa only [ofReal_mul, ofReal_ofNat] using h

/-- Nonpositive integer pole equivalence for Gauss's multiplication formula: for $r \ge 1$ and
$z \in \mathbb{C}$, $rz \notin -\mathbb{N}$ if and only if $z + j/r \notin -\mathbb{N}$ for every
$0 \le j < r$. -/
theorem mul_ne_neg_natCast_iff_forall_add_div {r : ℕ} (hr : 1 ≤ r) (z : ℂ) :
    (∀ k : ℕ, (r : ℂ) * z ≠ -(k : ℂ)) ↔
      ∀ j ∈ Finset.range r, ∀ k : ℕ, z + (j : ℂ) / (r : ℂ) ≠ -(k : ℂ) := by
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro hz j _ k hjk
    have hm := congr_arg ((r : ℂ) * ·) hjk
    rw [mul_add, mul_div_cancel₀ _ hr_ne, mul_neg] at hm
    refine hz (r * k + j) ?_
    rw [Nat.cast_add, Nat.cast_mul]; linear_combination hm
  · intro hj k hrz
    have hdiv : (r : ℂ) * ((k / r : ℕ) : ℂ) + ((k % r : ℕ) : ℂ) = (k : ℂ) := by
      exact_mod_cast Nat.div_add_mod k r
    refine hj (k % r) (Finset.mem_range.mpr (Nat.mod_lt k (by omega))) (k / r) ?_
    apply mul_left_cancel₀ hr_ne
    rw [mul_add, mul_div_cancel₀ _ hr_ne, hrz, mul_neg]; linear_combination hdiv

/-- Specialization of `Complex.prod_inv_Gamma_add_div` to $r = 1$. -/
theorem prod_inv_Gamma_add_div_one (z : ℂ) :
    (∏ j ∈ Finset.range 1, (Complex.Gamma (z + (j : ℂ) / (1 : ℂ)))⁻¹) = (Complex.Gamma z)⁻¹ := by
  have h := prod_inv_Gamma_add_div (r := 1) le_rfl z
  norm_num at h ⊢

/-- Specialization of `Complex.prod_Gamma_add_div` to $r = 2$ (Legendre's complex duplication
formula away from poles). -/
theorem prod_Gamma_add_div_two {z : ℂ} (_hz : ∀ k : ℕ, (2 : ℂ) * z ≠ -(k : ℂ)) :
    Complex.Gamma z * Complex.Gamma (z + 1 / 2) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (2 : ℂ) ^ ((1 : ℂ) / 2 - 2 * z) *
        Complex.Gamma (2 * z) := by
  have h := Complex.prod_Gamma_add_div (m := 2) (by decide) z
  rw [Finset.prod_range_succ, Finset.prod_range_one] at h
  simpa [ofReal_mul, ofReal_ofNat, show ((2 : ℂ) - 1) / 2 = (1 / 2 : ℂ) by norm_num] using h

/-- $1$-indexed shifted Gamma product ratio corollary of Gauss's multiplication formula: for
$r \ge 1$ and $s \in \mathbb{C}$ with $1 - rs \notin -\mathbb{N}$,
$\bigl(\prod_{j=0}^{r-1} \Gamma((j + 1)/r - s)\bigr) / \Gamma(1 - rs) =
((2\pi)^{(r-1)/2} / \sqrt{r}) (r^r)^s$. -/
theorem prod_Gamma_add_one_div_sub_div_Gamma {r : ℕ} (hr : 1 ≤ r) {s : ℂ}
    (hs : ∀ k : ℕ, 1 - (r : ℂ) * s ≠ -(k : ℂ)) :
    (∏ j ∈ Finset.range r, Complex.Gamma (((j + 1 : ℕ) : ℂ) / (r : ℂ) - s)) /
        Complex.Gamma (1 - (r : ℂ) * s) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (((r : ℂ) - 1) / 2) / ((Real.sqrt r : ℝ) : ℂ) *
        (((r : ℝ) ^ r : ℝ) : ℂ) ^ s := by
  have hr_pos : 0 < (r : ℝ) := by positivity
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let z : ℂ := (1 : ℂ) / (r : ℂ) - s
  have hrz : (r : ℂ) * z = 1 - (r : ℂ) * s := by
    dsimp only [z]; rw [mul_sub, mul_one_div_cancel hr_ne]
  have hprod_eq : (∏ j ∈ Finset.range r, Complex.Gamma (((j + 1 : ℕ) : ℂ) / (r : ℂ) - s)) =
      ∏ j ∈ Finset.range r, Complex.Gamma (z + (j : ℂ) / (r : ℂ)) :=
    Finset.prod_congr rfl fun _ _ ↦ congr_arg Complex.Gamma (by dsimp only [z]; push_cast; ring)
  rw [hprod_eq, Complex.prod_Gamma_add_div (m := r) (by omega) z, hrz,
    mul_div_cancel_right₀ _ (Complex.Gamma_ne_zero hs)]
  have hrpow_pos : 0 < (r : ℝ) ^ r := pow_pos hr_pos r
  have hexp_r : (r : ℂ) ^ ((1 : ℂ) / 2 - (1 - (r : ℂ) * s)) =
      (((Real.sqrt (r : ℝ) : ℝ) : ℂ))⁻¹ * (((r : ℝ) ^ r : ℝ) : ℂ) ^ s := by
    have hlog_r : Complex.log (r : ℂ) = ((Real.log (r : ℝ) : ℝ) : ℂ) := by
      rw [← ofReal_natCast, ← ofReal_log hr_pos.le]
    have hlog_rr : Complex.log (((r : ℝ) ^ r : ℝ) : ℂ) =
        (((r : ℝ) * Real.log (r : ℝ) : ℝ) : ℂ) := by
      rw [← ofReal_log hrpow_pos.le, Real.log_pow]
    have hsqrt_exp : ((Real.sqrt (r : ℝ) : ℝ) : ℂ) =
        Complex.exp (((Real.log (r : ℝ) / 2 : ℝ) : ℂ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr_pos, ofReal_exp]
      congr 1; push_cast; ring
    rw [cpow_def_of_ne_zero hr_ne, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hrpow_pos.ne'),
      hlog_r, hlog_rr, hsqrt_exp, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hexp_r, ofReal_mul, ofReal_ofNat]; ring

end GaussMultiplication

/-! ### Part 2: Shifted Gamma Step-Product Identity -/

section ShiftedStepProd

/-- **Shifted Gamma step-product identity** over $\mathbb{C}$: for
$a \in \mathbb{C} \setminus \{0\}$, $m \in \mathbb{N}$, and $b \in \mathbb{C}$ with
$1 + ab \notin -\mathbb{N}$,
$\Gamma(1 + ab + m)^{-1} \prod_{i=0}^{m-1} \Gamma((i+1)/a + b + 1) =
(a^m \Gamma(1 + ab))^{-1} \prod_{i=0}^{m-1} \Gamma((i+1)/a + b)$. -/
theorem inv_Gamma_add_nat_mul_prod_Gamma_add_one {a : ℂ} (ha : a ≠ 0) (m : ℕ) {b : ℂ}
    (hb : ∀ k : ℕ, 1 + a * b ≠ -(k : ℂ)) :
    (Complex.Gamma (1 + a * b + (m : ℂ)))⁻¹ *
        (∏ i ∈ Finset.range m, Complex.Gamma (((i + 1 : ℕ) : ℂ) / a + b + 1)) =
      (a ^ m * Complex.Gamma (1 + a * b))⁻¹ *
        (∏ i ∈ Finset.range m, Complex.Gamma (((i + 1 : ℕ) : ℂ) / a + b)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hw : 1 + a * b + (m : ℂ) ≠ 0 := fun h0 ↦ hb m (by linear_combination h0)
    have hu_eq : ((m + 1 : ℕ) : ℂ) / a + b = (1 + a * b + (m : ℂ)) / a := by
      rw [Nat.cast_add, Nat.cast_one]; field_simp [ha]; ring
    have hu : ((m + 1 : ℕ) : ℂ) / a + b ≠ 0 := hu_eq ▸ div_ne_zero hw ha
    have hcancel : (1 + a * b + (m : ℂ))⁻¹ * (((m + 1 : ℕ) : ℂ) / a + b) = a⁻¹ := by
      rw [hu_eq]; field_simp [hw, ha]
    have hG_m : Complex.Gamma (1 + a * b + ((m + 1 : ℕ) : ℂ)) =
        (1 + a * b + (m : ℂ)) * Complex.Gamma (1 + a * b + (m : ℂ)) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.Gamma_add_one _ hw]
    rw [hG_m, Finset.prod_range_succ, Finset.prod_range_succ,
      Complex.Gamma_add_one _ hu, mul_inv, pow_succ, mul_inv, mul_inv]
    rw [mul_inv] at ih
    linear_combination
      ((Complex.Gamma (1 + a * b + (m : ℂ)))⁻¹ *
        (∏ i ∈ Finset.range m, Complex.Gamma (((i + 1 : ℕ) : ℂ) / a + b + 1)) *
        Complex.Gamma (((m + 1 : ℕ) : ℂ) / a + b)) * hcancel +
      (a⁻¹ * Complex.Gamma (((m + 1 : ℕ) : ℂ) / a + b)) * ih

/-- `Fin m`-indexed shifted Gamma step-product identity over $\mathbb{C}$. -/
theorem inv_Gamma_add_nat_mul_prod_fin_Gamma_add_one {a : ℂ} (ha : a ≠ 0) (m : ℕ) {b : ℂ}
    (hb : ∀ k : ℕ, 1 + a * b ≠ -(k : ℂ)) :
    (Complex.Gamma (1 + a * b + (m : ℂ)))⁻¹ *
        (∏ i : Fin m, Complex.Gamma (((i.1 + 1 : ℕ) : ℂ) / a + b + 1)) =
      (a ^ m * Complex.Gamma (1 + a * b))⁻¹ *
        (∏ i : Fin m, Complex.Gamma (((i.1 + 1 : ℕ) : ℂ) / a + b)) := by
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ Complex.Gamma (((i + 1 : ℕ) : ℂ) / a + b + 1)) m,
    Fin.prod_univ_eq_prod_range (fun i ↦ Complex.Gamma (((i + 1 : ℕ) : ℂ) / a + b)) m]
  exact inv_Gamma_add_nat_mul_prod_Gamma_add_one ha m hb

end ShiftedStepProd

end Complex

namespace Real

section ShiftedStepProd

/-- **Shifted Gamma step-product identity** over $\mathbb{R}$: for
$a \in \mathbb{R} \setminus \{0\}$, $m \in \mathbb{N}$, and $b \in \mathbb{R}$ with
$1 + ab \notin -\mathbb{N}$,
$\Gamma(1 + ab + m)^{-1} \prod_{i=0}^{m-1} \Gamma((i+1)/a + b + 1) =
(a^m \Gamma(1 + ab))^{-1} \prod_{i=0}^{m-1} \Gamma((i+1)/a + b)$. -/
theorem inv_Gamma_add_nat_mul_prod_Gamma_add_one {a : ℝ} (ha : a ≠ 0) (m : ℕ) {b : ℝ}
    (hb : ∀ k : ℕ, 1 + a * b ≠ -(k : ℝ)) :
    (Real.Gamma (1 + a * b + (m : ℝ)))⁻¹ *
        (∏ i ∈ Finset.range m, Real.Gamma (((i + 1 : ℕ) : ℝ) / a + b + 1)) =
      (a ^ m * Real.Gamma (1 + a * b))⁻¹ *
        (∏ i ∈ Finset.range m, Real.Gamma (((i + 1 : ℕ) : ℝ) / a + b)) := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hb' : ∀ k : ℕ, 1 + (a : ℂ) * (b : ℂ) ≠ -(k : ℂ) := fun k hk ↦
    hb k (Complex.ofReal_inj.mp (by simpa using hk))
  rw [← Complex.ofReal_inj]
  simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_prod, Complex.ofReal_pow,
    ← Complex.Gamma_ofReal, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_natCast] using Complex.inv_Gamma_add_nat_mul_prod_Gamma_add_one ha' m hb'

/-- `Fin m`-indexed shifted Gamma step-product identity over $\mathbb{R}$. -/
theorem inv_Gamma_add_nat_mul_prod_fin_Gamma_add_one {a : ℝ} (ha : a ≠ 0) (m : ℕ) {b : ℝ}
    (hb : ∀ k : ℕ, 1 + a * b ≠ -(k : ℝ)) :
    (Real.Gamma (1 + a * b + (m : ℝ)))⁻¹ *
        (∏ i : Fin m, Real.Gamma (((i.1 + 1 : ℕ) : ℝ) / a + b + 1)) =
      (a ^ m * Real.Gamma (1 + a * b))⁻¹ *
        (∏ i : Fin m, Real.Gamma (((i.1 + 1 : ℕ) : ℝ) / a + b)) := by
  rw [Fin.prod_univ_eq_prod_range (fun i ↦ Real.Gamma (((i + 1 : ℕ) : ℝ) / a + b + 1)) m,
    Fin.prod_univ_eq_prod_range (fun i ↦ Real.Gamma (((i + 1 : ℕ) : ℝ) / a + b)) m]
  exact inv_Gamma_add_nat_mul_prod_Gamma_add_one ha m hb

end ShiftedStepProd

end Real

/-! ### Part 3: Positive-Dilation Scaling of Riemann–Liouville Fractional Operators -/

namespace MeasureTheory

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma preimage_const_mul_Ioo_zero {c : ℝ} (hc : 0 < c) (x : ℝ) :
    (fun t : ℝ ↦ c * t) ⁻¹' Ioo 0 (c * x) = Ioo 0 x := by
  ext t
  simp only [mem_preimage, mem_Ioo, mul_pos_iff_of_pos_left hc, mul_lt_mul_iff_right₀ hc]

private lemma rl_scaled_integrand_indicator {c : ℝ} (hc : 0 < c) (β : ℝ) (f : ℝ → E) (x t : ℝ) :
    (Ioo 0 x).indicator (fun u ↦ ((x - u) ^ (β - 1) / Real.Gamma β) • f (c * u)) t =
      c ^ (1 - β) •
        (Ioo 0 (c * x)).indicator
          (fun u ↦ ((c * x - u) ^ (β - 1) / Real.Gamma β) • f u) (c * t) := by
  have hpre : c * t ∈ Ioo 0 (c * x) ↔ t ∈ Ioo 0 x := by
    rw [← mem_preimage, preimage_const_mul_Ioo_zero hc x]
  by_cases ht : t ∈ Ioo 0 x
  · rw [indicator_of_mem ht, indicator_of_mem (hpre.mpr ht),
      show c * x - c * t = c * (x - t) by ring, Real.mul_rpow hc.le (sub_pos.mpr ht.2).le,
      smul_smul, mul_div_assoc', ← mul_assoc, ← Real.rpow_add hc,
      show (1 - β) + (β - 1) = 0 by ring, Real.rpow_zero, one_mul]
  · rw [indicator_of_notMem ht, indicator_of_notMem (mt hpre.mp ht), smul_zero]

/-- Positive-dilation invariance of left-sided Riemann–Liouville integrability anchored at $0$:
for $c > 0$, $t \mapsto f(ct)$ is Riemann–Liouville integrable of order $\beta$ at $x$ if and only
if $f$ is Riemann–Liouville integrable of order $\beta$ at $cx$. -/
theorem riemannLiouvilleIntegrable_comp_mul_left_of_pos_iff {c : ℝ} (hc : 0 < c) {β : ℝ}
    {f : ℝ → E} {x : ℝ} :
    RiemannLiouvilleIntegrable β 0 (fun t ↦ f (c * t)) x ↔
      RiemannLiouvilleIntegrable β 0 f (c * x) := by
  rw [riemannLiouvilleIntegrable_iff, riemannLiouvilleIntegrable_iff,
    ← integrable_indicator_iff (measurableSet_Ioo : MeasurableSet (Ioo 0 x)),
    ← integrable_indicator_iff (measurableSet_Ioo : MeasurableSet (Ioo 0 (c * x))),
    show (Ioo 0 x).indicator (fun t ↦ ((x - t) ^ (β - 1) / Real.Gamma β) • f (c * t)) =
      c ^ (1 - β) • fun t ↦ (Ioo 0 (c * x)).indicator
        (fun u ↦ ((c * x - u) ^ (β - 1) / Real.Gamma β) • f u) (c * t) from
      funext (rl_scaled_integrand_indicator hc β f x),
    integrable_smul_iff (Real.rpow_pos_of_pos hc _).ne']
  exact integrable_comp_mul_left_iff _ hc.ne'

/-- Positive-dilation scaling of the left-sided Riemann–Liouville fractional integral anchored at
$0$: for $c > 0$, $(I_{0^+}^\beta (t \mapsto f(ct)))(x) = c^{-\beta} (I_{0^+}^\beta f)(cx)$. -/
theorem riemannLiouvilleIntegral_comp_mul_left_of_pos {c : ℝ} (hc : 0 < c) (β : ℝ) (f : ℝ → E)
    (x : ℝ) :
    riemannLiouvilleIntegral β 0 (fun t ↦ f (c * t)) x =
      c ^ (-β) • riemannLiouvilleIntegral β 0 f (c * x) := by
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
    ← integral_indicator (measurableSet_Ioo : MeasurableSet (Ioo 0 x)),
    ← integral_indicator (measurableSet_Ioo : MeasurableSet (Ioo 0 (c * x))),
    show (Ioo 0 x).indicator (fun t ↦ ((x - t) ^ (β - 1) / Real.Gamma β) • f (c * t)) =
      fun t ↦ c ^ (1 - β) • (Ioo 0 (c * x)).indicator
        (fun u ↦ ((c * x - u) ^ (β - 1) / Real.Gamma β) • f u) (c * t) from
      funext (rl_scaled_integrand_indicator hc β f x),
    integral_smul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hc),
    smul_smul, ← Real.rpow_neg_one c, ← Real.rpow_add hc,
    show (1 - β) + (-1 : ℝ) = -β by ring]

private lemma iteratedDeriv_comp_mul_left_aux (n : ℕ) (c : ℝ) (g : ℝ → E) (x : ℝ) :
    iteratedDeriv n (fun y ↦ g (c * y)) x = c ^ n • iteratedDeriv n g (c * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,
      show iteratedDeriv n (fun y ↦ g (c * y)) = c ^ n • fun y ↦ iteratedDeriv n g (c * y) from
        funext ih,
      deriv_const_smul_field, deriv_comp_mul_left, smul_smul, mul_comm (c ^ n) c, ← pow_succ',
      iteratedDeriv_succ]

/-- Positive-dilation scaling of the arbitrary-order left-sided Riemann–Liouville fractional
derivative anchored at $0$: for $c > 0$,
$(D_{0^+}^{n,\nu} (t \mapsto f(ct)))(x) = c^\nu (D_{0^+}^{n,\nu} f)(cx)$. -/
theorem riemannLiouvilleDerivOrder_comp_mul_left_of_pos {c : ℝ} (hc : 0 < c) (n : ℕ) (ν : ℝ)
    (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDerivOrder n ν 0 (fun t ↦ f (c * t)) x =
      c ^ ν • riemannLiouvilleDerivOrder n ν 0 f (c * x) := by
  rw [riemannLiouvilleDerivOrder_def, riemannLiouvilleDerivOrder_def,
    show riemannLiouvilleIntegral ((n : ℝ) - ν) 0 (fun t ↦ f (c * t)) =
      c ^ (-((n : ℝ) - ν)) • fun y ↦ riemannLiouvilleIntegral ((n : ℝ) - ν) 0 f (c * y) from
      funext (riemannLiouvilleIntegral_comp_mul_left_of_pos hc ((n : ℝ) - ν) f),
    iteratedDeriv_const_smul_field, iteratedDeriv_comp_mul_left_aux, smul_smul,
    ← Real.rpow_natCast c n, ← Real.rpow_add hc, show -((n : ℝ) - ν) + (n : ℝ) = ν by ring]

/-- Positive-dilation scaling of the left-sided Riemann–Liouville fractional derivative anchored at
$0$: for $c > 0$, $(D_{0^+}^\alpha (t \mapsto f(ct)))(x) = c^\alpha (D_{0^+}^\alpha f)(cx)$. -/
theorem riemannLiouvilleDeriv_comp_mul_left {c : ℝ} (hc : 0 < c) (α : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDeriv α 0 (fun t ↦ f (c * t)) x =
      c ^ α • riemannLiouvilleDeriv α 0 f (c * x) := by
  rw [← riemannLiouvilleDerivOrder_one, ← riemannLiouvilleDerivOrder_one]
  exact riemannLiouvilleDerivOrder_comp_mul_left_of_pos hc 1 α f x

end Scaling

end MeasureTheory

/-! ### Part 4: Factorization of Euler–Cauchy Differential Operators on $(0, \infty)$ -/

namespace Polynomial

/-- Characteristic polynomial
$\widetilde{P}(X) = \sum_{k=0}^{n} a_k \prod_{j=0}^{k-1} (X - j) \in R[X]$
of the order-$n$ Euler–Cauchy differential operator
$\sum_{k=0}^{n} a_k z^k \frac{\mathrm{d}^k}{\mathrm{d}z^k}$. -/
noncomputable def eulerCauchyCharPoly {R : Type*} [CommRing R] (n : ℕ)
    (a : Fin (n + 1) → R) : Polynomial R :=
  ∑ k : Fin (n + 1), Polynomial.C (a k) *
    ∏ j ∈ Finset.range k.1, (Polynomial.X - Polynomial.C (j : R))

/-- Definitional unfolding of `Polynomial.eulerCauchyCharPoly`. -/
lemma eulerCauchyCharPoly_def {R : Type*} [CommRing R] (n : ℕ) (a : Fin (n + 1) → R) :
    eulerCauchyCharPoly n a =
      ∑ k : Fin (n + 1), Polynomial.C (a k) *
        ∏ j ∈ Finset.range k.1, (Polynomial.X - Polynomial.C (j : R)) := by
  rw [eulerCauchyCharPoly]

@[simp, grind =] theorem eulerCauchyCharPoly_zero {R : Type*} [CommRing R] (a : Fin 1 → R) :
    eulerCauchyCharPoly 0 a = Polynomial.C (a 0) := by simp [eulerCauchyCharPoly_def]

/-- Ring homomorphisms commute with `Polynomial.eulerCauchyCharPoly`. -/
@[simp, grind =] theorem eulerCauchyCharPoly_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (n : ℕ) (a : Fin (n + 1) → R) :
    (eulerCauchyCharPoly n a).map φ = eulerCauchyCharPoly n (fun k ↦ φ (a k)) := by
  simp [eulerCauchyCharPoly_def, Polynomial.map_sum, Polynomial.map_prod]

end Polynomial

namespace Real

/-- Sequential composition $((\theta - s_{n-1}) \circ \cdots \circ (\theta - s_0))(y)(z)$ of
shifted real Euler differential operators on $\mathbb{R} \to \mathbb{R}$. -/
noncomputable def eulerLinearChain : ∀ (n : ℕ), (Fin n → ℝ) → (ℝ → ℝ) → ℝ → ℝ
  | 0, _, y, z => y z
  | n + 1, s, y, z =>
    eulerDeriv (eulerLinearChain n (Fin.init s) y) z -
      s (Fin.last n) * eulerLinearChain n (Fin.init s) y z

@[simp, grind =] theorem eulerLinearChain_zero (s : Fin 0 → ℝ) (y : ℝ → ℝ) (z : ℝ) :
    eulerLinearChain 0 s y z = y z := by rw [eulerLinearChain]

@[simp, grind =] theorem eulerLinearChain_succ (n : ℕ) (s : Fin (n + 1) → ℝ)
    (y : ℝ → ℝ) (z : ℝ) :
    eulerLinearChain (n + 1) s y z =
      eulerDeriv (eulerLinearChain n (Fin.init s) y) z -
        s (Fin.last n) * eulerLinearChain n (Fin.init s) y z := by rw [eulerLinearChain]

end Real

private lemma deriv_ofReal_comp_aux (f : ℝ → ℝ) (z : ℝ) :
    deriv (fun x : ℝ ↦ (f x : ℂ)) z = ((deriv f z : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f z
  · exact hf.hasDerivAt.ofReal_comp.deriv
  · have hnf : ¬ DifferentiableAt ℝ (fun x : ℝ ↦ (f x : ℂ)) z := fun hg ↦
      hf (by simpa [Function.comp_def] using Complex.reCLM.differentiableAt.comp z hg)
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hnf,
      Complex.ofReal_zero]

private lemma ofReal_iteratedDeriv_aux (k : ℕ) (y : ℝ → ℝ) (z : ℝ) :
    ((iteratedDeriv k y z : ℝ) : ℂ) = iteratedDeriv k (fun x : ℝ ↦ (y x : ℂ)) z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ,
      show iteratedDeriv k (fun u : ℝ ↦ (y u : ℂ)) =
        fun u ↦ ((iteratedDeriv k y u : ℝ) : ℂ) from funext fun u ↦ (ih u).symm,
      deriv_ofReal_comp_aux]

private lemma differentiableOn_iteratedDeriv_of_contDiffOn_aux {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {y : ℝ → F}
    (hy : ContDiffOn ℝ n y (Ioi 0)) :
    ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k y) (Ioi 0) := fun _ hk ↦
  (hy.differentiableOn_iteratedDerivWithin (by norm_cast)
    isOpen_Ioi.uniqueDiffOn).congr (iteratedDerivWithin_of_isOpen isOpen_Ioi).symm

namespace Complex

section EulerOperators

/-- Euler differential operator $(\theta f)(z) = z f'(z)$ on complex-valued functions of a real
variable. -/
noncomputable def realEulerDeriv (f : ℝ → ℂ) (z : ℝ) : ℂ := (z : ℂ) * deriv f z

/-- Definitional unfolding of `Complex.realEulerDeriv`. -/
lemma realEulerDeriv_def (f : ℝ → ℂ) (z : ℝ) : realEulerDeriv f z = (z : ℂ) * deriv f z := by
  rw [realEulerDeriv]

@[simp, grind =] theorem realEulerDeriv_apply (f : ℝ → ℂ) (z : ℝ) :
    realEulerDeriv f z = (z : ℂ) * deriv f z := by rw [realEulerDeriv]

/-- Real-to-complex coercion compatibility for `Real.eulerDeriv` and `Complex.realEulerDeriv`. -/
@[norm_cast] theorem ofReal_eulerDeriv (f : ℝ → ℝ) (z : ℝ) :
    ((Real.eulerDeriv f z : ℝ) : ℂ) = realEulerDeriv (fun x ↦ (f x : ℂ)) z := by
  rw [Real.eulerDeriv_apply, realEulerDeriv_def, deriv_ofReal_comp_aux, ofReal_mul]

private lemma ofReal_iterate_eulerDeriv (k : ℕ) (f : ℝ → ℝ) (z : ℝ) :
    ((Real.eulerDeriv^[k] f z : ℝ) : ℂ) = realEulerDeriv^[k] (fun x ↦ (f x : ℂ)) z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ofReal_eulerDeriv,
      show (fun x ↦ ((Real.eulerDeriv^[k] f x : ℝ) : ℂ)) =
        realEulerDeriv^[k] (fun x ↦ (f x : ℂ)) from funext ih]

/-- Monomial eigenrelation $\theta(x^n)(z) = n z^n$ for `Complex.realEulerDeriv`. -/
theorem realEulerDeriv_pow (n : ℕ) (z : ℝ) :
    realEulerDeriv (fun x : ℝ ↦ (x : ℂ) ^ n) z = (n : ℂ) * (z : ℂ) ^ n := by
  rw [show (fun x : ℝ ↦ (x : ℂ) ^ n) = fun x : ℝ ↦ ((x ^ n : ℝ) : ℂ) from
    funext fun x ↦ (ofReal_pow x n).symm, ← ofReal_eulerDeriv, Real.eulerDeriv_pow,
    ofReal_mul, ofReal_natCast, ofReal_pow]

/-- Iterated monomial eigenrelation $\theta^k(x^n)(z) = n^k z^n$ for `Complex.realEulerDeriv`. -/
theorem realEulerDeriv_iterate_pow (k n : ℕ) (z : ℝ) :
    realEulerDeriv^[k] (fun x : ℝ ↦ (x : ℂ) ^ n) z = (n : ℂ) ^ k * (z : ℂ) ^ n := by
  rw [show (fun x : ℝ ↦ (x : ℂ) ^ n) = fun x : ℝ ↦ ((x ^ n : ℝ) : ℂ) from
    funext fun x ↦ (ofReal_pow x n).symm, ← ofReal_iterate_eulerDeriv,
    Real.eulerDeriv_iterate_pow, ofReal_mul, ofReal_pow, ofReal_natCast, ofReal_pow]

/-- Polynomial Euler differential operator $P(\theta) f(z) = \sum_k p_k (\theta^k f)(z)$ on
$\mathbb{R} \to \mathbb{C}$. -/
noncomputable def realEulerPolyOp (P : Polynomial ℂ) (f : ℝ → ℂ) (z : ℝ) : ℂ :=
  P.sum fun k c ↦ c * (realEulerDeriv^[k] f z)

/-- Definitional unfolding of `Complex.realEulerPolyOp`. -/
lemma realEulerPolyOp_def (P : Polynomial ℂ) (f : ℝ → ℂ) (z : ℝ) :
    realEulerPolyOp P f z = P.sum fun k c ↦ c * (realEulerDeriv^[k] f z) := by
  rw [realEulerPolyOp]

/-- Evaluation formula for `Complex.realEulerPolyOp`. -/
lemma realEulerPolyOp_apply (P : Polynomial ℂ) (f : ℝ → ℂ) (z : ℝ) :
    realEulerPolyOp P f z = P.sum fun k c ↦ c * (realEulerDeriv^[k] f z) := by
  rw [realEulerPolyOp]

/-- Additivity in the polynomial: $(P + Q)(\theta) f(z) = P(\theta) f(z) + Q(\theta) f(z)$. -/
theorem realEulerPolyOp_add (P Q : Polynomial ℂ) (f : ℝ → ℂ) (z : ℝ) :
    realEulerPolyOp (P + Q) f z = realEulerPolyOp P f z + realEulerPolyOp Q f z := by
  simp only [realEulerPolyOp_def]
  exact Polynomial.sum_add_index P Q _ (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Scalar linearity in the polynomial: $(c \bullet P)(\theta) f(z) = c \cdot P(\theta) f(z)$. -/
theorem realEulerPolyOp_smul (c : ℂ) (P : Polynomial ℂ) (f : ℝ → ℂ) (z : ℝ) :
    realEulerPolyOp (c • P) f z = c * realEulerPolyOp P f z := by
  simp only [realEulerPolyOp_def]
  rw [Polynomial.sum_smul_index P c (fun k b ↦ b * realEulerDeriv^[k] f z) (fun _ ↦ zero_mul _)]
  simp only [Polynomial.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem realEulerPolyOp_C (c : ℂ) (f : ℝ → ℂ) (z : ℝ) :
    realEulerPolyOp (Polynomial.C c) f z = c * f z := by
  simp [realEulerPolyOp_apply, Polynomial.sum_C_index]

@[simp, grind =] theorem realEulerPolyOp_X (f : ℝ → ℂ) (z : ℝ) :
    realEulerPolyOp Polynomial.X f z = realEulerDeriv f z := by
  simp [realEulerPolyOp_apply, Polynomial.sum_X_index]

@[simp, grind =] theorem realEulerPolyOp_zero (f : ℝ → ℂ) (z : ℝ) :
    realEulerPolyOp 0 f z = 0 := by simp [realEulerPolyOp_apply]

@[simp, grind =] theorem realEulerPolyOp_one (f : ℝ → ℂ) (z : ℝ) :
    realEulerPolyOp 1 f z = f z := by rw [← Polynomial.C_1, realEulerPolyOp_C, one_mul]

private lemma realEulerPolyOp_C_mul_X_pow (c : ℂ) (k : ℕ) (f : ℝ → ℂ) (z : ℝ) :
    realEulerPolyOp (Polynomial.C c * Polynomial.X ^ k) f z = c * realEulerDeriv^[k] f z := by
  rw [realEulerPolyOp_def, Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.sum_monomial_index c (fun j b ↦ b * realEulerDeriv^[j] f z) (zero_mul _)]

/-- Compatibility of `Real.eulerPolyOp` and `Complex.realEulerPolyOp` under `Complex.ofReal`. -/
theorem ofReal_eulerPolyOp (P : Polynomial ℝ) (f : ℝ → ℝ) (z : ℝ) :
    ((Real.eulerPolyOp P f z : ℝ) : ℂ) =
      realEulerPolyOp (P.map Complex.ofRealHom) (fun x ↦ (f x : ℂ)) z := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [Real.eulerPolyOp_add, ofReal_add, Polynomial.map_add, realEulerPolyOp_add, ih₁, ih₂]
  | monomial k b =>
    have hreal : Real.eulerPolyOp (Polynomial.monomial k b) f z = b * Real.eulerDeriv^[k] f z := by
      rw [Real.eulerPolyOp_def,
        Polynomial.sum_monomial_index b (fun j a ↦ a * Real.eulerDeriv^[j] f z) (zero_mul _)]
    rw [hreal, Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      realEulerPolyOp_C_mul_X_pow, ofReal_mul, ofRealHom_eq_coe, ofReal_iterate_eulerDeriv]

private lemma realEulerPolyOp_finset_sum {ι : Type*} (s : Finset ι) (P : ι → Polynomial ℂ)
    (f : ℝ → ℂ) (z : ℝ) :
    realEulerPolyOp (∑ i ∈ s, P i) f z = ∑ i ∈ s, realEulerPolyOp (P i) f z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, realEulerPolyOp_add, ih, Finset.sum_insert ha]

/-- Sequential composition $((\theta - s_{n-1}) \circ \cdots \circ (\theta - s_0))(y)(z)$ of
shifted Euler differential operators on $\mathbb{R} \to \mathbb{C}$. -/
noncomputable def realEulerLinearChain : ∀ (n : ℕ), (Fin n → ℂ) → (ℝ → ℂ) → ℝ → ℂ
  | 0, _, y, z => y z
  | n + 1, s, y, z =>
    realEulerDeriv (realEulerLinearChain n (Fin.init s) y) z -
      s (Fin.last n) * realEulerLinearChain n (Fin.init s) y z

@[simp, grind =] theorem realEulerLinearChain_zero (s : Fin 0 → ℂ) (y : ℝ → ℂ) (z : ℝ) :
    realEulerLinearChain 0 s y z = y z := by rw [realEulerLinearChain]

@[simp, grind =] theorem realEulerLinearChain_succ (n : ℕ) (s : Fin (n + 1) → ℂ)
    (y : ℝ → ℂ) (z : ℝ) :
    realEulerLinearChain (n + 1) s y z =
      realEulerDeriv (realEulerLinearChain n (Fin.init s) y) z -
        s (Fin.last n) * realEulerLinearChain n (Fin.init s) y z := by rw [realEulerLinearChain]

@[simp, norm_cast] theorem ofReal_eulerLinearChain (n : ℕ) (s : Fin n → ℝ) (y : ℝ → ℝ) (z : ℝ) :
    ((Real.eulerLinearChain n s y z : ℝ) : ℂ) =
      realEulerLinearChain n (fun i ↦ (s i : ℂ)) (fun x ↦ (y x : ℂ)) z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hinit : (fun i : Fin n ↦ ((Fin.init s i : ℝ) : ℂ)) =
        Fin.init (fun i : Fin (n + 1) ↦ (s i : ℂ)) := rfl
    rw [Real.eulerLinearChain_succ, ofReal_sub, ofReal_mul, ofReal_eulerDeriv,
      show (fun x ↦ ((Real.eulerLinearChain n (Fin.init s) y x : ℝ) : ℂ)) =
        realEulerLinearChain n (Fin.init (fun i ↦ (s i : ℂ))) (fun x ↦ (y x : ℂ)) from
        funext fun x ↦ by rw [ih, hinit],
      ih (Fin.init s) z, hinit, realEulerLinearChain_succ]

/-! #### Iterated Euler Expansion and $C^n$-Minimal Factorization Lemmas -/

private lemma hasDerivAt_ofReal_pow (j : ℕ) (w : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ j) ((j : ℂ) * (w : ℂ) ^ (j - 1)) w := by
  simpa [ofReal_pow, ofReal_mul, ofReal_natCast] using (hasDerivAt_pow j w).ofReal_comp

private lemma mul_deriv_pow_mul_iteratedDeriv (j : ℕ) {y : ℝ → ℂ} {w : ℝ}
    (hyj : DifferentiableAt ℝ (iteratedDeriv j y) w) :
    (w : ℂ) * deriv (fun u : ℝ ↦ (u : ℂ) ^ j * iteratedDeriv j y u) w =
      (j : ℂ) * (w : ℂ) ^ j * iteratedDeriv j y w +
        (w : ℂ) ^ (j + 1) * iteratedDeriv (j + 1) y w := by
  have hd : deriv (fun u : ℝ ↦ (u : ℂ) ^ j * iteratedDeriv j y u) w =
      (j : ℂ) * (w : ℂ) ^ (j - 1) * iteratedDeriv j y w +
        (w : ℂ) ^ j * deriv (iteratedDeriv j y) w :=
    ((hasDerivAt_ofReal_pow j w).mul hyj.hasDerivAt).deriv
  rw [hd, ← iteratedDeriv_succ]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · calc (w : ℂ) * ((j : ℂ) * (w : ℂ) ^ (j - 1) * iteratedDeriv j y w +
          (w : ℂ) ^ j * iteratedDeriv (j + 1) y w)
        = (j : ℂ) * ((w : ℂ) * (w : ℂ) ^ (j - 1)) * iteratedDeriv j y w +
          ((w : ℂ) * (w : ℂ) ^ j) * iteratedDeriv (j + 1) y w := by ring
      _ = (j : ℂ) * (w : ℂ) ^ j * iteratedDeriv j y w +
          (w : ℂ) ^ (j + 1) * iteratedDeriv (j + 1) y w := by
          rw [← pow_succ', Nat.sub_add_cancel hj, ← pow_succ']

private lemma exists_iterate_realEulerDeriv_eq_sum (m : ℕ) :
    ∃ c : ℕ → ℂ, ∀ {y : ℝ → ℂ},
      (∀ k < m, DifferentiableOn ℝ (iteratedDeriv k y) (Ioi 0)) →
      ∀ w ∈ Ioi (0 : ℝ),
        realEulerDeriv^[m] y w =
          ∑ j ∈ Finset.range (m + 1), c j * ((w : ℂ) ^ j * iteratedDeriv j y w) := by
  induction m with
  | zero => exact ⟨fun _ ↦ 1, fun _ _ _ ↦ by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    let d : ℕ → ℂ := fun j ↦
      (if j ≤ m then c j * (j : ℂ) else 0) + (if 1 ≤ j then c (j - 1) else 0)
    refine ⟨d, fun {y} hy w hw ↦ ?_⟩
    have hym : ∀ k < m, DifferentiableOn ℝ (iteratedDeriv k y) (Ioi 0) :=
      fun k hk ↦ hy k (Nat.lt_succ_of_lt hk)
    let G : ℝ → ℂ := fun u ↦
      ∑ j ∈ Finset.range (m + 1), c j * ((u : ℂ) ^ j * iteratedDeriv j y u)
    have hev : realEulerDeriv^[m] y =ᶠ[𝓝 w] G := by
      filter_upwards [isOpen_Ioi.mem_nhds hw] with u hu using hc hym u hu
    have hdiff : ∀ j ∈ Finset.range (m + 1),
        DifferentiableAt ℝ (fun u : ℝ ↦ c j * ((u : ℂ) ^ j * iteratedDeriv j y u)) w := fun j hj ↦
      (differentiableAt_const (c j)).mul ((hasDerivAt_ofReal_pow j w).differentiableAt.mul
        ((hy j (Finset.mem_range.mp hj)).differentiableAt (isOpen_Ioi.mem_nhds hw)))
    rw [Function.iterate_succ_apply', realEulerDeriv_def, hev.deriv_eq]
    have hdG : deriv G w = ∑ j ∈ Finset.range (m + 1),
        c j * deriv (fun u : ℝ ↦ (u : ℂ) ^ j * iteratedDeriv j y u) w := by
      dsimp only [G]; rw [deriv_fun_sum hdiff]
      exact Finset.sum_congr rfl fun j _ ↦ congr_fun (deriv_const_mul_field' (c j)) w
    rw [hdG, Finset.mul_sum]
    have hstep : ∀ j ∈ Finset.range (m + 1),
        (w : ℂ) * (c j * deriv (fun u : ℝ ↦ (u : ℂ) ^ j * iteratedDeriv j y u) w) =
          (c j * (j : ℂ)) * ((w : ℂ) ^ j * iteratedDeriv j y w) +
            c j * ((w : ℂ) ^ (j + 1) * iteratedDeriv (j + 1) y w) := by
      intro j hj
      have hyj := (hy j (Finset.mem_range.mp hj)).differentiableAt (isOpen_Ioi.mem_nhds hw)
      rw [mul_left_comm (w : ℂ) (c j), mul_deriv_pow_mul_iteratedDeriv j hyj]; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hs1 : (∑ j ∈ Finset.range (m + 1),
          (c j * (j : ℂ)) * ((w : ℂ) ^ j * iteratedDeriv j y w)) =
        ∑ j ∈ Finset.range (m + 2),
          (if j ≤ m then c j * (j : ℂ) else 0) * ((w : ℂ) ^ j * iteratedDeriv j y w) := by
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [show ¬ m + 1 ≤ m by omega, ↓reduceIte, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
    have hs2 : (∑ j ∈ Finset.range (m + 1),
          c j * ((w : ℂ) ^ (j + 1) * iteratedDeriv (j + 1) y w)) =
        ∑ j ∈ Finset.range (m + 2),
          (if 1 ≤ j then c (j - 1) else 0) * ((w : ℂ) ^ j * iteratedDeriv j y w) := by
      rw [Finset.sum_range_succ' _ (m + 1)]; simp
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [d]; ring

private lemma differentiableOn_iterate_realEulerDeriv {m : ℕ} {y : ℝ → ℂ}
    (hy : ∀ k < m + 1, DifferentiableOn ℝ (iteratedDeriv k y) (Ioi 0)) :
    DifferentiableOn ℝ (realEulerDeriv^[m] y) (Ioi 0) := by
  obtain ⟨c, hc⟩ := exists_iterate_realEulerDeriv_eq_sum m
  refine DifferentiableOn.congr (f := fun u : ℝ ↦
      ∑ j ∈ Finset.range (m + 1), c j * ((u : ℂ) ^ j * iteratedDeriv j y u)) ?_
    (fun w hw ↦ hc (fun k hk ↦ hy k (Nat.lt_succ_of_lt hk)) w hw)
  refine DifferentiableOn.fun_sum fun j hj ↦ ?_
  have hpow : DifferentiableOn ℝ (fun u : ℝ ↦ (u : ℂ) ^ j) (Ioi 0) :=
    fun w _ ↦ (hasDerivAt_ofReal_pow j w).differentiableAt.differentiableWithinAt
  exact (differentiableOn_const (c j)).mul (hpow.mul (hy j (Finset.mem_range.mp hj)))

private lemma realEulerPolyOp_X_sub_C_mul {n : ℕ} {R : Polynomial ℂ} (c : ℂ) {y : ℝ → ℂ}
    (hR : ∀ j ∈ R.support, j < n)
    (hy : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k y) (Ioi 0))
    {w : ℝ} (hw : w ∈ Ioi (0 : ℝ)) :
    realEulerPolyOp ((Polynomial.X - Polynomial.C c) * R) y w =
      realEulerDeriv (realEulerPolyOp R y) w - c * realEulerPolyOp R y w := by
  have hX_mul : realEulerPolyOp (Polynomial.X * R) y w =
      realEulerDeriv (realEulerPolyOp R y) w := by
    have hXR_sum : Polynomial.X * R =
        ∑ j ∈ R.support, Polynomial.C (R.coeff j) * Polynomial.X ^ (j + 1) := by
      conv_lhs => rw [R.as_sum_support_C_mul_X_pow]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hXR_sum, realEulerPolyOp_finset_sum,
      Finset.sum_congr rfl fun j _ ↦ realEulerPolyOp_C_mul_X_pow (R.coeff j) (j + 1) y w]
    have hdiff : ∀ j ∈ R.support,
        DifferentiableAt ℝ (fun u ↦ R.coeff j * realEulerDeriv^[j] y u) w := fun j hj ↦
      (differentiableAt_const _).mul ((differentiableOn_iterate_realEulerDeriv
        fun k hk ↦ hy k (lt_of_lt_of_le hk (hR j hj))).differentiableAt (isOpen_Ioi.mem_nhds hw))
    have hfun : realEulerPolyOp R y =
        fun u ↦ ∑ j ∈ R.support, R.coeff j * realEulerDeriv^[j] y u := rfl
    rw [hfun, realEulerDeriv_def, deriv_fun_sum hdiff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [deriv_const_mul_field', Function.iterate_succ_apply', realEulerDeriv_def]; ring
  rw [sub_mul, show Polynomial.X * R - Polynomial.C c * R = Polynomial.X * R + (-c) • R by
    rw [Polynomial.C_mul', neg_smul, sub_eq_add_neg],
    realEulerPolyOp_add, realEulerPolyOp_smul, hX_mul]; ring

private lemma support_prod_X_sub_C_le {m : ℕ} (s : Fin m → ℂ) :
    ∀ j ∈ (∏ i : Fin m, (Polynomial.X - Polynomial.C (s i))).support, j ≤ m := by
  induction m with
  | zero =>
    intro j hj
    rw [Fin.prod_univ_zero, Polynomial.mem_support_iff, Polynomial.coeff_one] at hj
    by_cases h0 : j = 0 <;> simp [h0] at hj ⊢
  | succ m ih =>
    intro j hj
    rw [Fin.prod_univ_castSucc] at hj
    have h1 : (∏ i : Fin m, (Polynomial.X - Polynomial.C (s i.castSucc))).natDegree ≤ m := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk; by_contra hne
      exact absurd (ih (Fin.init s) k (Polynomial.mem_support_iff.mpr hne)) (by omega)
    have h2 : (Polynomial.X - Polynomial.C (s (Fin.last m))).natDegree ≤ 1 := by compute_degree!
    exact (Polynomial.le_natDegree_of_mem_supp j hj).trans
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 h2))

private lemma realEulerPolyOp_prod_X_sub_C_eq_chain {n m : ℕ} (hm : m ≤ n) (s : Fin m → ℂ)
    {y : ℝ → ℂ} (hy : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k y) (Ioi 0)) :
    EqOn (realEulerPolyOp (∏ i : Fin m, (Polynomial.X - Polynomial.C (s i))) y)
      (realEulerLinearChain m s y) (Ioi 0) := by
  induction m with
  | zero => intro _ _; simp
  | succ m ih =>
    intro w hw
    have hprod : (∏ i : Fin (m + 1), (Polynomial.X - Polynomial.C (s i))) =
        (Polynomial.X - Polynomial.C (s (Fin.last m))) *
          ∏ i : Fin m, (Polynomial.X - Polynomial.C (Fin.init s i)) := by
      rw [Fin.prod_univ_castSucc, mul_comm]; rfl
    have hsupp : ∀ j ∈ (∏ i : Fin m, (Polynomial.X - Polynomial.C (Fin.init s i))).support,
        j < n := fun j hj ↦
      lt_of_le_of_lt (support_prod_X_sub_C_le (Fin.init s) j hj) (Nat.lt_of_succ_le hm)
    have heq_on := ih (Nat.le_of_succ_le hm) (Fin.init s)
    have hev : realEulerPolyOp (∏ i : Fin m, (Polynomial.X - Polynomial.C (Fin.init s i))) y
        =ᶠ[𝓝 w] realEulerLinearChain m (Fin.init s) y := by
      filter_upwards [isOpen_Ioi.mem_nhds hw] with u hu using heq_on hu
    rw [hprod, realEulerPolyOp_X_sub_C_mul (s (Fin.last m)) hsupp hy hw,
      realEulerLinearChain_succ, realEulerDeriv_def, realEulerDeriv_def, hev.deriv_eq, heq_on hw]

private lemma realEulerLinearChain_natCast_eq_pow_mul_iteratedDeriv {n k : ℕ} (hk : k ≤ n)
    {y : ℝ → ℂ} (hy : ∀ j < n, DifferentiableOn ℝ (iteratedDeriv j y) (Ioi 0)) :
    EqOn (realEulerLinearChain k (fun i : Fin k ↦ (i.1 : ℂ)) y)
      (fun w ↦ (w : ℂ) ^ k * iteratedDeriv k y w) (Ioi 0) := by
  induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    intro w hw
    have hinit : Fin.init (fun i : Fin (k + 1) ↦ (i.1 : ℂ)) = fun i : Fin k ↦ (i.1 : ℂ) := by
      ext i; simp [Fin.init]
    have heq_on := ih (Nat.le_of_succ_le hk)
    have hev : realEulerLinearChain k (fun i : Fin k ↦ (i.1 : ℂ)) y =ᶠ[𝓝 w]
        fun u ↦ (u : ℂ) ^ k * iteratedDeriv k y u := by
      filter_upwards [isOpen_Ioi.mem_nhds hw] with u hu using heq_on hu
    have hyk := (hy k (Nat.lt_of_succ_le hk)).differentiableAt (isOpen_Ioi.mem_nhds hw)
    rw [realEulerLinearChain_succ, hinit, Fin.val_last, realEulerDeriv_def,
      hev.deriv_eq, heq_on hw, mul_deriv_pow_mul_iteratedDeriv k hyk]; ring

/-- **Falling-factorial Euler operator identity** on $(0, \infty)$ over $\mathbb{C}$: for every
$n$-times differentiable function $y \colon (0, \infty) \to \mathbb{C}$, $k \le n$, and $z > 0$,
$\bigl(\prod_{j=0}^{k-1} (\theta - j)\bigr)(y)(z) = z^k y^{(k)}(z)$. -/
theorem realEulerPolyOp_prod_X_sub_natCast {n k : ℕ} (hk : k ≤ n) {y : ℝ → ℂ}
    (hy : ∀ j < n, DifferentiableOn ℝ (iteratedDeriv j y) (Ioi 0)) {z : ℝ} (hz : 0 < z) :
    realEulerPolyOp (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℂ))) y z =
      (z : ℂ) ^ k * iteratedDeriv k y z := by
  rw [← Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ Polynomial.X - Polynomial.C (j : ℂ)) k,
    realEulerPolyOp_prod_X_sub_C_eq_chain hk _ hy hz,
    realEulerLinearChain_natCast_eq_pow_mul_iteratedDeriv hk hy hz]

/-- `ContDiffOn` specialization of `Complex.realEulerPolyOp_prod_X_sub_natCast`. -/
theorem realEulerPolyOp_prod_X_sub_natCast_of_contDiffOn {n k : ℕ} (hk : k ≤ n) {y : ℝ → ℂ}
    (hy : ContDiffOn ℝ n y (Ioi 0)) {z : ℝ} (hz : 0 < z) :
    realEulerPolyOp (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℂ))) y z =
      (z : ℂ) ^ k * iteratedDeriv k y z :=
  realEulerPolyOp_prod_X_sub_natCast hk (differentiableOn_iteratedDeriv_of_contDiffOn_aux hy) hz

/-- **Euler–Cauchy characteristic polynomial identity** on $(0, \infty)$ over $\mathbb{C}$: for
every $n$-times differentiable function $y \colon (0, \infty) \to \mathbb{C}$, coefficients
$a_0, \dots, a_n \in \mathbb{C}$, and $z > 0$,
$\sum_{k=0}^n a_k z^k y^{(k)}(z) = (\widetilde{P}(\theta) y)(z)$. -/
theorem sum_mul_pow_iteratedDeriv_eq_realEulerPolyOp {n : ℕ} (a : Fin (n + 1) → ℂ) {y : ℝ → ℂ}
    (hy : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k y) (Ioi 0)) {z : ℝ} (hz : 0 < z) :
    (∑ k : Fin (n + 1), a k * (z : ℂ) ^ k.1 * iteratedDeriv k.1 y z) =
      realEulerPolyOp (Polynomial.eulerCauchyCharPoly n a) y z := by
  rw [Polynomial.eulerCauchyCharPoly_def, realEulerPolyOp_finset_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.C_mul', realEulerPolyOp_smul,
    realEulerPolyOp_prod_X_sub_natCast (Nat.lt_succ_iff.mp k.2) hy hz, mul_assoc]

/-- `ContDiffOn` specialization of `Complex.sum_mul_pow_iteratedDeriv_eq_realEulerPolyOp`. -/
theorem sum_mul_pow_iteratedDeriv_eq_realEulerPolyOp_of_contDiffOn {n : ℕ}
    (a : Fin (n + 1) → ℂ) {y : ℝ → ℂ} (hy : ContDiffOn ℝ n y (Ioi 0)) {z : ℝ} (hz : 0 < z) :
    (∑ k : Fin (n + 1), a k * (z : ℂ) ^ k.1 * iteratedDeriv k.1 y z) =
      realEulerPolyOp (Polynomial.eulerCauchyCharPoly n a) y z :=
  sum_mul_pow_iteratedDeriv_eq_realEulerPolyOp a
    (differentiableOn_iteratedDeriv_of_contDiffOn_aux hy) hz

/-- **Factored Euler–Cauchy linear chain identity** on $(0, \infty)$ over $\mathbb{C}$: if
$\widetilde{P}(X) = a_{\mathrm{top}} \prod_{i=0}^{n-1} (X - s_i)$ in $\mathbb{C}[X]$, then for
every $n$-times differentiable function $y \colon (0, \infty) \to \mathbb{C}$ and $z > 0$,
$\sum_{k=0}^n a_k z^k y^{(k)}(z) =
a_{\mathrm{top}} ((\theta - s_{n-1}) \circ \cdots \circ (\theta - s_0))(y)(z)$. -/
theorem sum_mul_pow_iteratedDeriv_eq_realEulerLinearChain {n : ℕ} (a : Fin (n + 1) → ℂ)
    (a_top : ℂ) (s : Fin n → ℂ)
    (hfact : Polynomial.eulerCauchyCharPoly n a =
      Polynomial.C a_top * ∏ i : Fin n, (Polynomial.X - Polynomial.C (s i)))
    {y : ℝ → ℂ} (hy : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k y) (Ioi 0))
    {z : ℝ} (hz : 0 < z) :
    (∑ k : Fin (n + 1), a k * (z : ℂ) ^ k.1 * iteratedDeriv k.1 y z) =
      a_top * realEulerLinearChain n s y z := by
  rw [sum_mul_pow_iteratedDeriv_eq_realEulerPolyOp a hy hz, hfact,
    Polynomial.C_mul', realEulerPolyOp_smul, realEulerPolyOp_prod_X_sub_C_eq_chain le_rfl s hy hz]

/-- `ContDiffOn` specialization of `Complex.sum_mul_pow_iteratedDeriv_eq_realEulerLinearChain`. -/
theorem sum_mul_pow_iteratedDeriv_eq_realEulerLinearChain_of_contDiffOn {n : ℕ}
    (a : Fin (n + 1) → ℂ) (a_top : ℂ) (s : Fin n → ℂ)
    (hfact : Polynomial.eulerCauchyCharPoly n a =
      Polynomial.C a_top * ∏ i : Fin n, (Polynomial.X - Polynomial.C (s i)))
    {y : ℝ → ℂ} (hy : ContDiffOn ℝ n y (Ioi 0)) {z : ℝ} (hz : 0 < z) :
    (∑ k : Fin (n + 1), a k * (z : ℂ) ^ k.1 * iteratedDeriv k.1 y z) =
      a_top * realEulerLinearChain n s y z :=
  sum_mul_pow_iteratedDeriv_eq_realEulerLinearChain a a_top s hfact
    (differentiableOn_iteratedDeriv_of_contDiffOn_aux hy) hz

end EulerOperators

end Complex

namespace Real

section EulerCauchyFactorization

private lemma differentiableOn_ofReal_iteratedDeriv {n : ℕ} {y : ℝ → ℝ}
    (hy : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k y) (Ioi 0)) :
    ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k (fun x : ℝ ↦ (y x : ℂ))) (Ioi 0) := by
  intro k hk
  rw [show iteratedDeriv k (fun x : ℝ ↦ (y x : ℂ)) =
      fun x : ℝ ↦ ((iteratedDeriv k y x : ℝ) : ℂ) from
      funext fun x ↦ (ofReal_iteratedDeriv_aux k y x).symm]
  exact Complex.ofRealCLM.differentiable.comp_differentiableOn (hy k hk)

/-- **Falling-factorial Euler operator identity** on $(0, \infty)$ over $\mathbb{R}$: for every
$n$-times differentiable function $y \colon (0, \infty) \to \mathbb{R}$, $k \le n$, and $z > 0$,
$\bigl(\prod_{j=0}^{k-1} (\theta - j)\bigr)(y)(z) = z^k y^{(k)}(z)$. -/
theorem eulerPolyOp_prod_X_sub_natCast {n k : ℕ} (hk : k ≤ n) {y : ℝ → ℝ}
    (hy : ∀ j < n, DifferentiableOn ℝ (iteratedDeriv j y) (Ioi 0)) {z : ℝ} (hz : 0 < z) :
    eulerPolyOp (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℝ))) y z =
      z ^ k * iteratedDeriv k y z := by
  have hmap : (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℝ))).map
      Complex.ofRealHom = ∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℂ)) := by
    simp [Polynomial.map_prod]
  rw [← Complex.ofReal_inj, Complex.ofReal_eulerPolyOp, hmap,
    Complex.realEulerPolyOp_prod_X_sub_natCast hk (differentiableOn_ofReal_iteratedDeriv hy) hz,
    Complex.ofReal_mul, Complex.ofReal_pow, ofReal_iteratedDeriv_aux]

/-- `ContDiffOn` specialization of `Real.eulerPolyOp_prod_X_sub_natCast`. -/
theorem eulerPolyOp_prod_X_sub_natCast_of_contDiffOn {n k : ℕ} (hk : k ≤ n) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ n y (Ioi 0)) {z : ℝ} (hz : 0 < z) :
    eulerPolyOp (∏ j ∈ Finset.range k, (Polynomial.X - Polynomial.C (j : ℝ))) y z =
      z ^ k * iteratedDeriv k y z :=
  eulerPolyOp_prod_X_sub_natCast hk (differentiableOn_iteratedDeriv_of_contDiffOn_aux hy) hz

/-- **Euler–Cauchy characteristic polynomial identity** on $(0, \infty)$ over $\mathbb{R}$: for
every $n$-times differentiable function $y \colon (0, \infty) \to \mathbb{R}$, coefficients
$a_0, \dots, a_n \in \mathbb{R}$, and $z > 0$,
$\sum_{k=0}^n a_k z^k y^{(k)}(z) = (\widetilde{P}(\theta) y)(z)$. -/
theorem sum_mul_pow_iteratedDeriv_eq_eulerPolyOp {n : ℕ} (a : Fin (n + 1) → ℝ) {y : ℝ → ℝ}
    (hy : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k y) (Ioi 0)) {z : ℝ} (hz : 0 < z) :
    (∑ k : Fin (n + 1), a k * z ^ k.1 * iteratedDeriv k.1 y z) =
      eulerPolyOp (Polynomial.eulerCauchyCharPoly n a) y z := by
  rw [← Complex.ofReal_inj, Complex.ofReal_eulerPolyOp, Polynomial.eulerCauchyCharPoly_map]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ofReal_iteratedDeriv_aux,
    Complex.ofRealHom_eq_coe]
  exact Complex.sum_mul_pow_iteratedDeriv_eq_realEulerPolyOp (fun k ↦ (a k : ℂ))
    (differentiableOn_ofReal_iteratedDeriv hy) hz

/-- `ContDiffOn` specialization of `Real.sum_mul_pow_iteratedDeriv_eq_eulerPolyOp`. -/
theorem sum_mul_pow_iteratedDeriv_eq_eulerPolyOp_of_contDiffOn {n : ℕ} (a : Fin (n + 1) → ℝ)
    {y : ℝ → ℝ} (hy : ContDiffOn ℝ n y (Ioi 0)) {z : ℝ} (hz : 0 < z) :
    (∑ k : Fin (n + 1), a k * z ^ k.1 * iteratedDeriv k.1 y z) =
      eulerPolyOp (Polynomial.eulerCauchyCharPoly n a) y z :=
  sum_mul_pow_iteratedDeriv_eq_eulerPolyOp a
    (differentiableOn_iteratedDeriv_of_contDiffOn_aux hy) hz

/-- **Factored Euler–Cauchy linear chain identity** on $(0, \infty)$ over $\mathbb{R}$: if
$\widetilde{P}(X) = a_{\mathrm{top}} \prod_{i=0}^{n-1} (X - s_i)$ in $\mathbb{R}[X]$, then for
every $n$-times differentiable function $y \colon (0, \infty) \to \mathbb{R}$ and $z > 0$,
$\sum_{k=0}^n a_k z^k y^{(k)}(z) =
a_{\mathrm{top}} ((\theta - s_{n-1}) \circ \cdots \circ (\theta - s_0))(y)(z)$. -/
theorem sum_mul_pow_iteratedDeriv_eq_eulerLinearChain {n : ℕ} (a : Fin (n + 1) → ℝ)
    (a_top : ℝ) (s : Fin n → ℝ)
    (hfact : Polynomial.eulerCauchyCharPoly n a =
      Polynomial.C a_top * ∏ i : Fin n, (Polynomial.X - Polynomial.C (s i)))
    {y : ℝ → ℝ} (hy : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k y) (Ioi 0))
    {z : ℝ} (hz : 0 < z) :
    (∑ k : Fin (n + 1), a k * z ^ k.1 * iteratedDeriv k.1 y z) =
      a_top * eulerLinearChain n s y z := by
  have hfact_c : Polynomial.eulerCauchyCharPoly n (fun k ↦ (a k : ℂ)) =
      Polynomial.C (a_top : ℂ) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (s i : ℂ)) := by
    simpa [Polynomial.eulerCauchyCharPoly_map, Polynomial.map_prod] using
      congr_arg (Polynomial.map Complex.ofRealHom) hfact
  rw [← Complex.ofReal_inj, Complex.ofReal_mul, Complex.ofReal_eulerLinearChain]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, ofReal_iteratedDeriv_aux]
  exact Complex.sum_mul_pow_iteratedDeriv_eq_realEulerLinearChain
    (fun k ↦ (a k : ℂ)) (a_top : ℂ) (fun i ↦ (s i : ℂ)) hfact_c
    (differentiableOn_ofReal_iteratedDeriv hy) hz

/-- `ContDiffOn` specialization of `Real.sum_mul_pow_iteratedDeriv_eq_eulerLinearChain`. -/
theorem sum_mul_pow_iteratedDeriv_eq_eulerLinearChain_of_contDiffOn {n : ℕ}
    (a : Fin (n + 1) → ℝ) (a_top : ℝ) (s : Fin n → ℝ)
    (hfact : Polynomial.eulerCauchyCharPoly n a =
      Polynomial.C a_top * ∏ i : Fin n, (Polynomial.X - Polynomial.C (s i)))
    {y : ℝ → ℝ} (hy : ContDiffOn ℝ n y (Ioi 0)) {z : ℝ} (hz : 0 < z) :
    (∑ k : Fin (n + 1), a k * z ^ k.1 * iteratedDeriv k.1 y z) =
      a_top * eulerLinearChain n s y z :=
  sum_mul_pow_iteratedDeriv_eq_eulerLinearChain a a_top s hfact
    (differentiableOn_iteratedDeriv_of_contDiffOn_aux hy) hz

end EulerCauchyFactorization

end Real
