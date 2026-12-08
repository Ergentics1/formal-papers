module

public import PaperLib.Analysis.Vilenkin.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Vilenkin Characters, Fourier Series, and Dirichlet and Fejér Kernels

Harmonic analysis on the compact Vilenkin group $G_m = \prod_{k \in \mathbb{N}} \mathbb{Z}_{m_k}$
with normalized Haar probability measure $\mu = \text{vilenkinMeasure } m$: generalized Rademacher
functions $r_k$, mixed-radix Vilenkin characters $\psi_n$, completeness of the Vilenkin orthonormal
basis in $L^2(G_m, \mu; \mathbb{C})$, Fourier coefficients, partial sums, Fejér means, Dirichlet and
Fejér kernels, convolution formulas, conditional expectation at generalized moduli $M_n$, and Paley
shifted Dirichlet kernel identities.

## Main declarations

* `VilenkinHarmonic.vilenkinRademacher`, `VilenkinHarmonic.vilenkinChar`: generalized Rademacher
  functions $r_k(x)$ and Vilenkin characters $\psi_n(x) = \prod_{k \in \mathbb{N}} r_k(x)^{n_k}$.
* `VilenkinHarmonic.sum_zmod_exp_pow`, `VilenkinHarmonic.integral_vilenkinChar`,
  `VilenkinHarmonic.integral_vilenkinChar_mul_star`: cyclic root-of-unity orthogonality on
  `ZMod (m k)` and Haar orthogonality of the Vilenkin system.
* `VilenkinHarmonic.vilenkinCharL2`, `VilenkinHarmonic.orthonormal_vilenkinCharL2`,
  `VilenkinHarmonic.vilenkinHilbertBasis`: $L^2(G_m)$ character family, orthonormality,
  completeness, $L^2$ partial-sum convergence, and Parseval's identity.
* `VilenkinHarmonic.vilenkinFourierCoeff`, `VilenkinHarmonic.vilenkinPartialSum`,
  `VilenkinHarmonic.vilenkinFejerMean`, `VilenkinHarmonic.vilenkinDirichletKernel`,
  `VilenkinHarmonic.vilenkinFejerKernel`: Fourier operators and kernels, convolution formulas, exact
  evaluation $D_{M_n} = M_n \mathbf{1}_{I_n}$, interval averaging, and shifted identities.
-/

@[expose] public section

namespace VilenkinHarmonic

open MeasureTheory Measure Set Finset Filter
open scoped BigOperators ENNReal Topology InnerProductSpace

/-! ### 1. Generalized Rademacher Functions and Finite-Group Orthogonality -/

private lemma star_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, RCLike.conj_mul, hz]; norm_num

private lemma mul_star_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [mul_comm, star_mul_self_of_norm_eq_one hz]

private lemma eq_star_of_mul_eq_one_of_norm_eq_one {z w : ℂ} (hz : ‖z‖ = 1) (hwz : w * z = 1) :
    w = star z :=
  mul_right_cancel₀ (fun h0 ↦ by simp [h0] at hz) (hwz.trans (star_mul_self_of_norm_eq_one hz).symm)

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma continuous_prod_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- The `k`-th generalized Rademacher function `r_k(x) = exp(2πi · (x k).val / m k)`. -/
noncomputable def vilenkinRademacher (m : ℕ → ℕ) (k : ℕ) (x : VilenkinGroup m) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((x k).val : ℂ) / (m k : ℂ))

theorem vilenkinRademacher_def (m : ℕ → ℕ) (k : ℕ) (x : VilenkinGroup m) :
    vilenkinRademacher m k x =
      Complex.exp (2 * Real.pi * Complex.I * ((x k).val : ℂ) / (m k : ℂ)) := rfl

@[simp, grind =] theorem vilenkinRademacher_zero (m : ℕ → ℕ) (k : ℕ) :
    vilenkinRademacher m k 0 = 1 := by simp [vilenkinRademacher_def]

/-- If `x k = 0`, then `vilenkinRademacher m k x = 1`. -/
theorem vilenkinRademacher_of_eq_zero {m : ℕ → ℕ} {k : ℕ} {x : VilenkinGroup m} (hx : x k = 0) :
    vilenkinRademacher m k x = 1 := by simp [vilenkinRademacher_def, hx]

/-- Every generalized Rademacher function has pointwise unit norm. -/
@[simp, grind =] theorem norm_vilenkinRademacher (m : ℕ → ℕ) (k : ℕ) (x : VilenkinGroup m) :
    ‖vilenkinRademacher m k x‖ = 1 := by
  rw [vilenkinRademacher_def]
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((x k).val : ℂ) / (m k : ℂ) =
      ((2 * Real.pi * ((x k).val : ℝ) / (m k : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h]; exact Complex.norm_exp_ofReal_mul_I _

/-- Every generalized Rademacher value is nonzero. -/
theorem vilenkinRademacher_ne_zero (m : ℕ → ℕ) (k : ℕ) (x : VilenkinGroup m) :
    vilenkinRademacher m k x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [norm_vilenkinRademacher]; exact one_ne_zero)

/-- Each `vilenkinRademacher m k x` is an `m k`-th root of unity. -/
@[simp, grind =] theorem vilenkinRademacher_pow_self (m : ℕ → ℕ) (k : ℕ) (x : VilenkinGroup m) :
    vilenkinRademacher m k x ^ m k = 1 := by
  rcases eq_or_ne (m k) 0 with h0 | hne
  · simp [h0]
  · have hc : (m k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hne
    rw [vilenkinRademacher_def, ← Complex.exp_nat_mul]
    have hmul : (m k : ℂ) * (2 * Real.pi * Complex.I * ((x k).val : ℂ) / (m k : ℂ)) =
        ((x k).val : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hc]
    rw [hmul]; exact Complex.exp_nat_mul_two_pi_mul_I (x k).val

/-- Character multiplicativity `r_k(x + y) = r_k(x) * r_k(y)` on `VilenkinGroup m`. -/
theorem vilenkinRademacher_add (m : ℕ → ℕ) (k : ℕ) (x y : VilenkinGroup m) :
    vilenkinRademacher m k (x + y) = vilenkinRademacher m k x * vilenkinRademacher m k y := by
  rcases eq_or_ne (m k) 0 with h0 | hne
  · simp [vilenkinRademacher_def, h0]
  · have : NeZero (m k) := ⟨hne⟩; have hc : (m k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hne
    rw [vilenkinRademacher_def, vilenkinRademacher_def, vilenkinRademacher_def, ← Complex.exp_add]
    set a := (x k).val; set b := (y k).val; set q := (a + b) / m k
    have hval : ((x + y) k).val + m k * q = a + b := by
      rw [Pi.add_apply, ZMod.val_add]; exact Nat.mod_add_div (a + b) (m k)
    have hcast : ((a : ℂ) + (b : ℂ)) = (((x + y) k).val : ℂ) + (m k : ℂ) * (q : ℂ) := by
      exact_mod_cast hval.symm
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (m k : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) / (m k : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (((x + y) k).val : ℂ) / (m k : ℂ) +
          (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [← add_div, ← mul_add, hcast]; field_simp [hc]
    rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- Negation conjugates `vilenkinRademacher`: `r_k(-x) = star (r_k(x))`. -/
theorem vilenkinRademacher_neg (m : ℕ → ℕ) (k : ℕ) (x : VilenkinGroup m) :
    vilenkinRademacher m k (-x) = star (vilenkinRademacher m k x) :=
  eq_star_of_mul_eq_one_of_norm_eq_one (norm_vilenkinRademacher m k x)
    (by rw [← vilenkinRademacher_add, neg_add_cancel, vilenkinRademacher_zero])

/-- Subtraction formula `r_k(x - y) = r_k(x) * star (r_k(y))`. -/
theorem vilenkinRademacher_sub (m : ℕ → ℕ) (k : ℕ) (x y : VilenkinGroup m) :
    vilenkinRademacher m k (x - y) =
      vilenkinRademacher m k x * star (vilenkinRademacher m k y) := by
  rw [sub_eq_add_neg, vilenkinRademacher_add, vilenkinRademacher_neg]

/-- Continuity of `vilenkinRademacher m k` on `VilenkinGroup m`. -/
@[fun_prop] theorem continuous_vilenkinRademacher (m : ℕ → ℕ) (k : ℕ) :
    Continuous (vilenkinRademacher m k) :=
  (continuous_of_discreteTopology (f := fun j : ZMod (m k) ↦
    Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / (m k : ℂ)))).comp (continuous_apply k)

/-- Measurability of `vilenkinRademacher m k` on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_vilenkinRademacher (m : ℕ → ℕ) (k : ℕ) :
    Measurable (vilenkinRademacher m k) :=
  (Measurable.of_discrete (f := fun j : ZMod (m k) ↦
    Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / (m k : ℂ)))).comp (measurable_pi_apply k)

private lemma exp_two_pi_I_mul_div_eq_one_iff {N : ℕ} [NeZero N] (d : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ)) = 1 ↔ N ∣ d := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [Complex.exp_eq_one_iff]; constructor
  · rintro ⟨q, hq⟩
    have hmul : 2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((q : ℂ) * (N : ℂ)) := by
      rw [← div_mul_cancel₀ (2 * (Real.pi : ℂ) * Complex.I * (d : ℂ)) hN, hq]; ring
    have hd_z : (d : ℤ) = q * (N : ℤ) := by exact_mod_cast mul_left_cancel₀ h2piI hmul
    exact Int.ofNat_dvd.mp ⟨q, by rw [hd_z, mul_comm]⟩
  · rintro ⟨q, rfl⟩; refine ⟨q, ?_⟩; push_cast; field_simp [hN]

private lemma sum_zmod_val {N : ℕ} [NeZero N] (f : ℕ → ℂ) :
    (∑ j : ZMod N, f j.val) = ∑ u ∈ Finset.range N, f u :=
  Finset.sum_bij (fun (j : ZMod N) _ ↦ j.val) (fun j _ ↦ Finset.mem_range.mpr (ZMod.val_lt j))
    (fun _ _ _ _ h ↦ ZMod.val_injective N h)
    (fun u hu ↦ ⟨(u : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hu)⟩)
    (fun _ _ ↦ rfl)

/-- When `m k ≠ 0`, `vilenkinRademacher m k x = 1` if and only if `x k = 0`. -/
@[simp] theorem vilenkinRademacher_eq_one_iff (m : ℕ → ℕ) (k : ℕ) [NeZero (m k)]
    (x : VilenkinGroup m) : vilenkinRademacher m k x = 1 ↔ x k = 0 := by
  rw [vilenkinRademacher_def, exp_two_pi_I_mul_div_eq_one_iff]
  exact ⟨fun h ↦ (ZMod.val_eq_zero (x k)).mp (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt (x k))),
    fun hx ↦ by simp [hx]⟩

/-- Orthogonality of powers of the primitive `m k`-th root of unity over `ZMod (m k)`. -/
theorem sum_zmod_exp_pow (m : ℕ → ℕ) (k : ℕ) [NeZero (m k)] (d : ℕ) :
    ∑ j : ZMod (m k), (Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / (m k : ℂ))) ^ d =
      if m k ∣ d then (m k : ℂ) else 0 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (m k : ℂ))
  have hterm : ∀ j : ZMod (m k), (Complex.exp
      (2 * Real.pi * Complex.I * (j.val : ℂ) / (m k : ℂ))) ^ d = ω ^ j.val := fun j ↦ by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm, sum_zmod_val (fun u ↦ ω ^ u)]; split_ifs with hdvd
  · have hω1 : ω = 1 := (exp_two_pi_I_mul_div_eq_one_iff d).mpr hdvd; simp [hω1]
  · have hωne : ω ≠ 1 := fun h1 ↦ hdvd ((exp_two_pi_I_mul_div_eq_one_iff d).mp h1)
    have hωpow : ω ^ m k = 1 := by
      dsimp only [ω]; rw [← Complex.exp_nat_mul]
      have hN : (m k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (m k))
      have hmul : (m k : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (m k : ℂ)) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hN]
      rw [hmul]; exact Complex.exp_nat_mul_two_pi_mul_I d
    rw [geom_sum_eq hωne (m k), hωpow, sub_self, zero_div]

/-- Dual character sum `∑ d < m k, r_k(x) ^ d = if x k = 0 then m k else 0`. -/
theorem sum_range_vilenkinRademacher_pow (m : ℕ → ℕ) (k : ℕ) [NeZero (m k)] (x : VilenkinGroup m) :
    ∑ d ∈ Finset.range (m k), vilenkinRademacher m k x ^ d = if x k = 0 then (m k : ℂ) else 0 := by
  rw [← sum_zmod_val (fun d ↦ vilenkinRademacher m k x ^ d)]
  have hswap : ∀ j : ZMod (m k), vilenkinRademacher m k x ^ j.val =
      (Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / (m k : ℂ))) ^ (x k).val := fun j ↦ by
    rw [vilenkinRademacher_def, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hswap, sum_zmod_exp_pow]
  have hdvd : m k ∣ (x k).val ↔ x k = 0 :=
    ⟨fun h ↦ (ZMod.val_eq_zero (x k)).mp (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt (x k))),
      fun hx ↦ by simp [hx]⟩
  simp [hdvd]

/-! ### 2. Vilenkin Characters and Paley Digit-Block Multiplicativity -/

private lemma vilenkinDigit_eq_zero_of_lt_of_le {m : ℕ → ℕ} {n r k : ℕ}
    (hn : n < vilenkinModulus m r) (hrk : r ≤ k) : vilenkinDigit m n k = 0 := by
  rcases Nat.eq_zero_or_pos (vilenkinModulus m k) with h0 | hpos
  · rw [vilenkinDigit_def, h0, Nat.div_zero, Nat.zero_mod]
  · exact vilenkinDigit_eq_zero_of_lt
      (hn.trans_le (Nat.le_of_dvd hpos (vilenkinModulus_dvd_vilenkinModulus m hrk)))

private lemma exists_vilenkinRademacher_pow_digit_eq_one_above (m : ℕ → ℕ) (n : ℕ) :
    ∃ R : ℕ, ∀ k ≥ R, ∀ x : VilenkinGroup m,
      vilenkinRademacher m k x ^ vilenkinDigit m n k = 1 := by
  by_cases hzero : ∃ k₀, m k₀ = 0
  · obtain ⟨k₀, hk₀⟩ := hzero; refine ⟨k₀ + 1, fun k hk x ↦ ?_⟩
    have hM0 : vilenkinModulus m k = 0 := by
      induction k, hk using Nat.le_induction with
      | base => rw [vilenkinModulus_succ, hk₀, zero_mul]
      | succ k _ ih => rw [vilenkinModulus_succ, ih, mul_zero]
    rw [vilenkinDigit_def, hM0, Nat.div_zero, Nat.zero_mod, pow_zero]
  · push Not at hzero; have : ∀ k, NeZero (m k) := fun k ↦ ⟨hzero k⟩
    by_cases hfin : ∃ R, ∀ k ≥ R, m k ≤ 1
    · obtain ⟨R, hR⟩ := hfin; refine ⟨R, fun k hk x ↦ ?_⟩
      have hm1 : m k = 1 := by have := hzero k; have := hR k hk; omega
      rw [vilenkinDigit_def, hm1, Nat.mod_one, pow_zero]
    · push Not at hfin
      have hgrow : ∀ t : ℕ, ∃ R : ℕ, t < vilenkinModulus m R := fun t ↦ by
        induction t with
        | zero => exact ⟨0, by simp⟩
        | succ t ih =>
          obtain ⟨R, hR⟩ := ih; obtain ⟨k, hkR, hmk⟩ := hfin R; refine ⟨k + 1, ?_⟩
          have hle := vilenkinModulus_mono m hkR; rw [vilenkinModulus_succ]; nlinarith
      obtain ⟨R, hR⟩ := hgrow n
      exact ⟨R, fun k hk x ↦ by rw [vilenkinDigit_eq_zero_of_lt_of_le hR hk, pow_zero]⟩

/-- The `n`-th Vilenkin character `ψ_n(x) = ∏ᶠ k, r_k(x) ^ (vilenkinDigit m n k)`. -/
noncomputable def vilenkinChar (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) : ℂ :=
  ∏ᶠ k : ℕ, vilenkinRademacher m k x ^ vilenkinDigit m n k

theorem vilenkinChar_def (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    vilenkinChar m n x = ∏ᶠ k : ℕ, vilenkinRademacher m k x ^ vilenkinDigit m n k := rfl

private lemma vilenkinChar_eq_prod_range_of_forall_ge {m : ℕ → ℕ} {n R : ℕ}
    (hR : ∀ k ≥ R, ∀ x : VilenkinGroup m, vilenkinRademacher m k x ^ vilenkinDigit m n k = 1)
    (x : VilenkinGroup m) :
    vilenkinChar m n x = ∏ k ∈ Finset.range R, vilenkinRademacher m k x ^ vilenkinDigit m n k := by
  rw [vilenkinChar_def]; refine finprod_eq_prod_of_mulSupport_subset _ fun k hk ↦ ?_
  rw [Function.mem_mulSupport] at hk; rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge; exact hk (hR k (Nat.le_of_not_lt hge) x)

/-- Finite-product formula for `vilenkinChar m n x` whenever `n < vilenkinModulus m r`. -/
theorem vilenkinChar_eq_prod_range {m : ℕ → ℕ} {n r : ℕ} (hn : n < vilenkinModulus m r)
    (x : VilenkinGroup m) :
    vilenkinChar m n x = ∏ k ∈ Finset.range r, vilenkinRademacher m k x ^ vilenkinDigit m n k :=
  vilenkinChar_eq_prod_range_of_forall_ge
    (fun _ hk _ ↦ by rw [vilenkinDigit_eq_zero_of_lt_of_le hn hk, pow_zero]) x

@[simp, grind =] theorem vilenkinChar_zero (m : ℕ → ℕ) (x : VilenkinGroup m) :
    vilenkinChar m 0 x = 1 := by simp [vilenkinChar_def, finprod_one]

@[simp, grind =] theorem vilenkinChar_apply_zero (m : ℕ → ℕ) (n : ℕ) :
    vilenkinChar m n 0 = 1 := by simp [vilenkinChar_def, finprod_one]

/-- Every Vilenkin character has pointwise unit norm. -/
@[simp, grind =] theorem norm_vilenkinChar (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    ‖vilenkinChar m n x‖ = 1 := by
  obtain ⟨R, hR⟩ := exists_vilenkinRademacher_pow_digit_eq_one_above m n
  rw [vilenkinChar_eq_prod_range_of_forall_ge hR x, norm_prod]
  exact prod_eq_one fun k _ ↦ by rw [norm_pow, norm_vilenkinRademacher, one_pow]

/-- Every Vilenkin character value is nonzero. -/
theorem vilenkinChar_ne_zero (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    vilenkinChar m n x ≠ 0 := fun h0 ↦ by have h1 := norm_vilenkinChar m n x; simp [h0] at h1

/-- At `vilenkinModulus m k`, `ψ_{M_k} = r_k` when `∀ k, 2 ≤ m k`. -/
theorem vilenkinChar_vilenkinModulus {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (k : ℕ)
    (x : VilenkinGroup m) : vilenkinChar m (vilenkinModulus m k) x = vilenkinRademacher m k x := by
  rw [vilenkinChar_eq_prod_range (vilenkinModulus_strictMono hm (Nat.lt_succ_self k)) x]
  let d : ℕ → ℕ := fun j ↦ if j = k then 1 else 0
  have hd_lt : ∀ j < k + 1, d j < m j := fun j _ ↦ by
    dsimp only [d]; have := hm j; split_ifs <;> omega
  have hdig := vilenkinDigit_eq_of_eq_sum hd_lt (n := vilenkinModulus m k) (by simp [d])
  have hcongr : ∏ j ∈ Finset.range (k + 1),
        vilenkinRademacher m j x ^ vilenkinDigit m (vilenkinModulus m k) j =
      ∏ j ∈ Finset.range (k + 1), vilenkinRademacher m j x ^ d j :=
    Finset.prod_congr rfl fun j hj ↦ by rw [hdig j (Finset.mem_range.mp hj)]
  rw [hcongr, Finset.prod_range_succ]; simp [d]

/-- Group-character multiplicativity `ψ_n(x + y) = ψ_n(x) * ψ_n(y)`. -/
theorem vilenkinChar_add (m : ℕ → ℕ) (n : ℕ) (x y : VilenkinGroup m) :
    vilenkinChar m n (x + y) = vilenkinChar m n x * vilenkinChar m n y := by
  obtain ⟨R, hR⟩ := exists_vilenkinRademacher_pow_digit_eq_one_above m n
  rw [vilenkinChar_eq_prod_range_of_forall_ge hR (x + y),
    vilenkinChar_eq_prod_range_of_forall_ge hR x,
    vilenkinChar_eq_prod_range_of_forall_ge hR y, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [vilenkinRademacher_add, mul_pow]

/-- Negation conjugates `vilenkinChar`: `ψ_n(-x) = star (ψ_n(x))`. -/
theorem vilenkinChar_neg (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    vilenkinChar m n (-x) = star (vilenkinChar m n x) :=
  eq_star_of_mul_eq_one_of_norm_eq_one (norm_vilenkinChar m n x)
    (by rw [← vilenkinChar_add, neg_add_cancel, vilenkinChar_apply_zero])

/-- Subtraction formula `ψ_n(x - y) = ψ_n(x) * star (ψ_n(y))`. -/
theorem vilenkinChar_sub (m : ℕ → ℕ) (n : ℕ) (x y : VilenkinGroup m) :
    vilenkinChar m n (x - y) = vilenkinChar m n x * star (vilenkinChar m n y) := by
  rw [sub_eq_add_neg, vilenkinChar_add, vilenkinChar_neg]

private lemma vilenkinDigit_eq_zero_of_dvd {m : ℕ → ℕ} {A P k : ℕ}
    (hP : vilenkinModulus m A ∣ P) (hMA : 0 < vilenkinModulus m A) (hk : k < A) :
    vilenkinDigit m P k = 0 := by
  have hdvd := (vilenkinModulus_dvd_vilenkinModulus m hk).trans hP
  have hMpos := Nat.pos_of_dvd_of_pos (vilenkinModulus_dvd_vilenkinModulus m hk) hMA
  rw [vilenkinModulus_succ] at hdvd hMpos; obtain ⟨q, rfl⟩ := hdvd
  rw [vilenkinDigit_def, mul_assoc, mul_comm (vilenkinModulus m k) q, ← mul_assoc,
    Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left hMpos), Nat.mul_mod_right]

/-- Paley block multiplicativity: if `M_A ∣ P` and `r < M_A`, then `ψ_{P + r} = ψ_P * ψ_r`. -/
theorem vilenkinChar_add_of_dvd_of_lt {m : ℕ → ℕ} {A P r : ℕ}
    (hP : vilenkinModulus m A ∣ P) (hr : r < vilenkinModulus m A) (x : VilenkinGroup m) :
    vilenkinChar m (P + r) x = vilenkinChar m P x * vilenkinChar m r x := by
  obtain ⟨R₁, hR₁⟩ := exists_vilenkinRademacher_pow_digit_eq_one_above m (P + r)
  obtain ⟨R₂, hR₂⟩ := exists_vilenkinRademacher_pow_digit_eq_one_above m P
  obtain ⟨R₃, hR₃⟩ := exists_vilenkinRademacher_pow_digit_eq_one_above m r
  let R := max R₁ (max R₂ R₃)
  rw [vilenkinChar_eq_prod_range_of_forall_ge (R := R)
      (fun k hk y ↦ hR₁ k ((le_max_left _ _).trans hk) y) x,
    vilenkinChar_eq_prod_range_of_forall_ge (R := R)
      (fun k hk y ↦ hR₂ k (((le_max_left _ _).trans (le_max_right _ _)).trans hk) y) x,
    vilenkinChar_eq_prod_range_of_forall_ge (R := R)
      (fun k hk y ↦ hR₃ k (((le_max_right _ _).trans (le_max_right _ _)).trans hk) y) x,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rcases lt_or_ge k A with hk | hk
  · rw [vilenkinDigit_add_of_lt hP hr hk, vilenkinDigit_eq_zero_of_dvd hP (Nat.zero_lt_of_lt hr) hk,
      pow_zero, one_mul]
  · rw [vilenkinDigit_add_of_le hP hr hk, vilenkinDigit_eq_zero_of_lt_of_le hr hk, pow_zero,
      mul_one]

/-- Local constancy of `vilenkinChar m n` on `vilenkinInterval m A x` when `n < M_A`. -/
theorem vilenkinChar_eq_of_mem_vilenkinInterval {m : ℕ → ℕ} {A n : ℕ} {x y : VilenkinGroup m}
    (hn : n < vilenkinModulus m A) (hy : y ∈ vilenkinInterval m A x) :
    vilenkinChar m n y = vilenkinChar m n x := by
  rw [vilenkinChar_eq_prod_range hn y, vilenkinChar_eq_prod_range hn x]
  exact Finset.prod_congr rfl fun k hk ↦ by
    rw [vilenkinRademacher_def, vilenkinRademacher_def,
      mem_vilenkinInterval.mp hy k (Finset.mem_range.mp hk)]

/-- Every Vilenkin character with `n < vilenkinModulus m A` equals `1` on `I_A`. -/
theorem vilenkinChar_eq_one_of_mem_vilenkinZeroInterval {m : ℕ → ℕ} {A n : ℕ}
    {x : VilenkinGroup m} (hn : n < vilenkinModulus m A) (hx : x ∈ vilenkinZeroInterval m A) :
    vilenkinChar m n x = 1 := by
  rw [vilenkinZeroInterval_def] at hx
  rw [vilenkinChar_eq_of_mem_vilenkinInterval hn hx, vilenkinChar_apply_zero]

/-- Continuity of `vilenkinChar m n` on `VilenkinGroup m`. -/
@[fun_prop] theorem continuous_vilenkinChar (m : ℕ → ℕ) (n : ℕ) :
    Continuous (vilenkinChar m n) := by
  obtain ⟨R, hR⟩ := exists_vilenkinRademacher_pow_digit_eq_one_above m n
  rw [funext (vilenkinChar_eq_prod_range_of_forall_ge hR)]
  exact continuous_prod_finset _ fun k _ ↦ (continuous_vilenkinRademacher m k).pow _

/-- Measurability of `vilenkinChar m n` on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_vilenkinChar (m : ℕ → ℕ) (n : ℕ) :
    Measurable (vilenkinChar m n) := by
  obtain ⟨R, hR⟩ := exists_vilenkinRademacher_pow_digit_eq_one_above m n
  rw [funext (vilenkinChar_eq_prod_range_of_forall_ge hR)]
  exact Finset.measurable_prod _ fun k _ ↦ (measurable_vilenkinRademacher m k).pow_const _

/-! ### 3. Orthonormality in `L²(G_m)` -/

private lemma integrable_prod_range_coord (m : ℕ → ℕ) [∀ k, NeZero (m k)] (r : ℕ)
    (g : ∀ k, ZMod (m k) → ℂ) :
    Integrable (fun x : VilenkinGroup m ↦ ∏ k ∈ Finset.range r, g k (x k)) (vilenkinMeasure m) := by
  have hmeas : Measurable (fun x : VilenkinGroup m ↦ ∏ k ∈ Finset.range r, g k (x k)) :=
    Finset.measurable_prod _ fun k _ ↦
      (Measurable.of_discrete (f := g k)).comp (measurable_pi_apply k)
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (∏ k ∈ Finset.range r, ∑ j : ZMod (m k), ‖g k j‖) (Eventually.of_forall fun x ↦ ?_)
  rw [norm_prod]; gcongr with k _
  exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (x k))

private lemma setIntegral_vilenkinInterval_prod_range_aux (m : ℕ → ℕ) [∀ k, NeZero (m k)]
    (r : ℕ) (g : ∀ k, ZMod (m k) → ℂ) : ∀ d ≤ r, ∀ z : VilenkinGroup m,
      ∫ x in vilenkinInterval m (r - d) z,
          (∏ k ∈ Finset.range r, g k (x k)) ∂(vilenkinMeasure m) =
        ((vilenkinModulus m (r - d) : ℂ)⁻¹ * ∏ k ∈ Finset.range (r - d), g k (z k)) *
          ∏ k ∈ Finset.Ico (r - d) r, ((m k : ℂ)⁻¹ * ∑ j : ZMod (m k), g k j) := by
  intro d; induction d with
  | zero =>
    intro _ z; simp only [Nat.sub_zero, Finset.Ico_self, Finset.prod_empty, mul_one]
    have hcongr : EqOn (fun x : VilenkinGroup m ↦ ∏ k ∈ Finset.range r, g k (x k))
        (fun _ ↦ ∏ k ∈ Finset.range r, g k (z k)) (vilenkinInterval m r z) := fun x hx ↦
      Finset.prod_congr rfl fun k hk ↦ by rw [mem_vilenkinInterval.mp hx k (Finset.mem_range.mp hk)]
    rw [setIntegral_congr_fun (measurableSet_vilenkinInterval m r z) hcongr, setIntegral_const,
      Measure.real, vilenkinMeasure_vilenkinInterval, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  | succ d ih =>
    intro hd z; set s := r - (d + 1)
    have hsr : s < r := by omega
    have hsucc : s + 1 = r - d := by omega
    rw [vilenkinInterval_eq_iUnion_update m s z,
      integral_iUnion_fintype (fun j ↦ measurableSet_vilenkinInterval m (s + 1) _)
        (pairwise_disjoint_vilenkinInterval_update m s z)
        (fun _ ↦ (integrable_prod_range_coord m r g).integrableOn)]
    have hterm : ∀ j : ZMod (m s), ∫ x in vilenkinInterval m (s + 1) (Function.update z s j),
          (∏ k ∈ Finset.range r, g k (x k)) ∂(vilenkinMeasure m) =
        (((vilenkinModulus m s : ℂ)⁻¹ * ∏ k ∈ Finset.range s, g k (z k)) *
          ∏ k ∈ Finset.Ico (s + 1) r, ((m k : ℂ)⁻¹ * ∑ u : ZMod (m k), g k u)) *
          ((m s : ℂ)⁻¹ * g s j) := fun j ↦ by
      rw [hsucc, ih (by omega) (Function.update z s j), ← hsucc]
      have hprod : ∏ k ∈ Finset.range (s + 1), g k (Function.update z s j k) =
          (∏ k ∈ Finset.range s, g k (z k)) * g s j := by
        rw [Finset.prod_range_succ, Function.update_self]
        exact congrArg (· * g s j) (Finset.prod_congr rfl fun k hk ↦ by
          rw [Function.update_of_ne (Finset.mem_range.mp hk).ne])
      have hmod : ((vilenkinModulus m (s + 1) : ℂ)⁻¹) =
          (m s : ℂ)⁻¹ * (vilenkinModulus m s : ℂ)⁻¹ := by
        rw [vilenkinModulus_succ, Nat.cast_mul, mul_inv]
      rw [hprod, hmod]; ring
    simp_rw [hterm, ← Finset.mul_sum]; rw [Finset.prod_eq_prod_Ico_succ_bot hsr]; ring

private lemma integral_prod_range_coord (m : ℕ → ℕ) [∀ k, NeZero (m k)] (r : ℕ)
    (g : ∀ k, ZMod (m k) → ℂ) : ∫ x, (∏ k ∈ Finset.range r, g k (x k)) ∂(vilenkinMeasure m) =
      ∏ k ∈ Finset.range r, ((m k : ℂ)⁻¹ * ∑ j : ZMod (m k), g k j) := by
  simpa [Nat.sub_self, vilenkinInterval_zero, Nat.Ico_zero_eq_range] using
    setIntegral_vilenkinInterval_prod_range_aux m r g r le_rfl 0

private lemma sum_zmod_pow_mul_star_pow_eq_zero (m : ℕ → ℕ) (k : ℕ) [NeZero (m k)]
    {a b : ℕ} (ha : a < m k) (hba : b < a) :
    ∑ u : ZMod (m k), (Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) / (m k : ℂ))) ^ a *
      star ((Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) / (m k : ℂ))) ^ b) = 0 := by
  have hterm : ∀ u : ZMod (m k),
      (Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) / (m k : ℂ))) ^ a *
        star ((Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) / (m k : ℂ))) ^ b) =
      (Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) / (m k : ℂ))) ^ (a - b) := fun u ↦ by
    set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) / (m k : ℂ))
    have hz : z * star z = 1 := mul_star_self_of_norm_eq_one (by
      simpa [vilenkinRademacher_def, z] using norm_vilenkinRademacher m k (Function.update 0 k u))
    have hsub : a = (a - b) + b := by omega
    nth_rw 1 [hsub]; rw [pow_add, mul_assoc, star_pow, ← mul_pow, hz, one_pow, mul_one]
  simp_rw [hterm]
  have hndvd := Nat.not_dvd_of_pos_of_lt (by omega) (lt_of_le_of_lt (Nat.sub_le a b) ha)
  rw [sum_zmod_exp_pow, ite_eq_right hndvd]

/-- $L^2$ orthogonality of Vilenkin characters when `∀ k, 2 ≤ m k`. -/
theorem integral_vilenkinChar_mul_star {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (i j : ℕ) :
    ∫ x, vilenkinChar m i x * star (vilenkinChar m j x) ∂(vilenkinMeasure m) =
      if i = j then 1 else 0 := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  split_ifs with hij
  · subst hij
    have h1 : (fun x ↦ vilenkinChar m i x * star (vilenkinChar m i x)) = fun _ ↦ (1 : ℂ) :=
      funext fun x ↦ mul_star_self_of_norm_eq_one (norm_vilenkinChar m i x)
    rw [h1, integral_const, probReal_univ, one_smul]
  · let R := max i j
    have hR := Nat.lt_two_pow_self.trans_le (two_pow_le_vilenkinModulus hm R)
    have hi : i < vilenkinModulus m R := (le_max_left i j).trans_lt hR
    have hj : j < vilenkinModulus m R := (le_max_right i j).trans_lt hR
    let ω : ∀ k, ZMod (m k) → ℂ := fun k u ↦
      Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) / (m k : ℂ))
    let g : ∀ k, ZMod (m k) → ℂ := fun k u ↦
      ω k u ^ vilenkinDigit m i k * star (ω k u ^ vilenkinDigit m j k)
    have heq : (fun x ↦ vilenkinChar m i x * star (vilenkinChar m j x)) =
        fun x ↦ ∏ k ∈ Finset.range R, g k (x k) := funext fun x ↦ by
      rw [vilenkinChar_eq_prod_range hi x, vilenkinChar_eq_prod_range hj x, star_prod,
        ← Finset.prod_mul_distrib]; rfl
    rw [heq, integral_prod_range_coord m R g]
    obtain ⟨k, hk, hne⟩ : ∃ k ∈ Finset.range R, vilenkinDigit m i k ≠ vilenkinDigit m j k := by
      by_contra hall; push Not at hall
      have heq_sum : ∑ k ∈ Finset.range R, vilenkinDigit m i k * vilenkinModulus m k =
          ∑ k ∈ Finset.range R, vilenkinDigit m j k * vilenkinModulus m k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hall k hk]
      exact hij ((sum_vilenkinDigit_mul_vilenkinModulus hi).symm.trans
        (heq_sum.trans (sum_vilenkinDigit_mul_vilenkinModulus hj)))
    refine Finset.prod_eq_zero hk ?_
    have hsum0 : ∑ u : ZMod (m k), g k u = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hconj : ∀ u : ZMod (m k), g k u =
            star (ω k u ^ vilenkinDigit m j k * star (ω k u ^ vilenkinDigit m i k)) := fun u ↦ by
          dsimp only [g]; rw [star_mul, star_star, mul_comm]
        simp_rw [hconj, ← star_sum]
        rw [sum_zmod_pow_mul_star_pow_eq_zero m k (vilenkinDigit_lt m j k) hlt, star_zero]
      · exact sum_zmod_pow_mul_star_pow_eq_zero m k (vilenkinDigit_lt m i k) hgt
    rw [hsum0, mul_zero]

/-- Haar integral of `vilenkinChar m n` when `∀ k, 2 ≤ m k`. -/
theorem integral_vilenkinChar {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    ∫ x, vilenkinChar m n x ∂(vilenkinMeasure m) = if n = 0 then 1 else 0 := by
  simpa using integral_vilenkinChar_mul_star hm n 0

/-- Every Vilenkin character belongs to `MemLp · 2 (vilenkinMeasure m)` when `∀ k, 2 ≤ m k`. -/
theorem memLp_vilenkinChar {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    MemLp (vilenkinChar m n) 2 (vilenkinMeasure m) := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  exact MemLp.of_bound (measurable_vilenkinChar m n).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ (norm_vilenkinChar m n x).le)

/-- The `n`-th Vilenkin character as an element of `Lp ℂ 2 (vilenkinMeasure m)`. -/
noncomputable def vilenkinCharL2 (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    Lp ℂ 2 (vilenkinMeasure m) := (memLp_vilenkinChar hm n).toLp (vilenkinChar m n)

theorem vilenkinCharL2_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    vilenkinCharL2 m hm n = (memLp_vilenkinChar hm n).toLp (vilenkinChar m n) := rfl

/-- Almost-everywhere evaluation of `vilenkinCharL2`. -/
theorem coeFn_vilenkinCharL2 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    (⇑(vilenkinCharL2 m hm n) : VilenkinGroup m → ℂ) =ᵐ[vilenkinMeasure m] vilenkinChar m n :=
  (memLp_vilenkinChar hm n).coeFn_toLp

/-- Inner product of two Vilenkin characters in `Lp ℂ 2 (vilenkinMeasure m)`. -/
theorem inner_vilenkinCharL2 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (i j : ℕ) :
    ⟪vilenkinCharL2 m hm i, vilenkinCharL2 m hm j⟫_ℂ = if i = j then 1 else 0 := by
  rw [L2.inner_def]
  have hcongr : (fun x ↦ ⟪vilenkinCharL2 m hm i x, vilenkinCharL2 m hm j x⟫_ℂ) =ᵐ[vilenkinMeasure m]
      fun x ↦ vilenkinChar m j x * star (vilenkinChar m i x) := by
    filter_upwards [coeFn_vilenkinCharL2 hm i, coeFn_vilenkinCharL2 hm j] with x hi hj
    rw [hi, hj, RCLike.inner_apply]; rfl
  rw [integral_congr_ae hcongr, integral_vilenkinChar_mul_star hm j i]; simp [eq_comm]

/-- The Vilenkin character sequence `vilenkinCharL2 m hm` is orthonormal in `L²(G_m)`. -/
theorem orthonormal_vilenkinCharL2 (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    Orthonormal ℂ (vilenkinCharL2 m hm) := orthonormal_iff_ite.mpr (inner_vilenkinCharL2 hm)

/-! ### 4. Fourier Series, Fejér Means, and Dirichlet and Fejér Kernels -/

/-- The `k`-th Vilenkin–Fourier coefficient `∫ x, f x * star (ψ_k(x)) ∂μ`. -/
noncomputable def vilenkinFourierCoeff (m : ℕ → ℕ) (f : VilenkinGroup m → ℂ) (k : ℕ) : ℂ :=
  ∫ x, f x * star (vilenkinChar m k x) ∂(vilenkinMeasure m)

theorem vilenkinFourierCoeff_def (m : ℕ → ℕ) (f : VilenkinGroup m → ℂ) (k : ℕ) :
    vilenkinFourierCoeff m f k = ∫ x, f x * star (vilenkinChar m k x) ∂(vilenkinMeasure m) := rfl

@[simp, grind =] theorem vilenkinFourierCoeff_zero (m : ℕ → ℕ) (k : ℕ) :
    vilenkinFourierCoeff m 0 k = 0 := by simp [vilenkinFourierCoeff_def]

@[simp, grind =] theorem vilenkinFourierCoeff_zero_right (m : ℕ → ℕ) (f : VilenkinGroup m → ℂ) :
    vilenkinFourierCoeff m f 0 = ∫ x, f x ∂(vilenkinMeasure m) := by simp [vilenkinFourierCoeff_def]

/-- The `n`-th Vilenkin–Fourier partial sum `S_n f(x) = ∑ k < n, f̂(k) * ψ_k(x)`. -/
noncomputable def vilenkinPartialSum (m : ℕ → ℕ) (n : ℕ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) : ℂ := ∑ k ∈ range n, vilenkinFourierCoeff m f k * vilenkinChar m k x

theorem vilenkinPartialSum_def (m : ℕ → ℕ) (n : ℕ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) :
    vilenkinPartialSum m n f x = ∑ k ∈ range n, vilenkinFourierCoeff m f k * vilenkinChar m k x :=
  rfl

@[simp, grind =] theorem vilenkinPartialSum_zero (m : ℕ → ℕ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) : vilenkinPartialSum m 0 f x = 0 := by simp [vilenkinPartialSum_def]

@[simp, grind =] theorem vilenkinPartialSum_zero_fun (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    vilenkinPartialSum m n 0 x = 0 := by simp [vilenkinPartialSum_def]

/-- Recurrence `S_{n + 1} f(x) = S_n f(x) + f̂(n) * ψ_n(x)`. -/
theorem vilenkinPartialSum_succ (m : ℕ → ℕ) (n : ℕ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) : vilenkinPartialSum m (n + 1) f x =
      vilenkinPartialSum m n f x + vilenkinFourierCoeff m f n * vilenkinChar m n x :=
  Finset.sum_range_succ _ n

/-- Continuity of `vilenkinPartialSum m n f` on `VilenkinGroup m`. -/
@[fun_prop] theorem continuous_vilenkinPartialSum (m : ℕ → ℕ) (n : ℕ) (f : VilenkinGroup m → ℂ) :
    Continuous (vilenkinPartialSum m n f) :=
  continuous_sum_finset _ fun k _ ↦ continuous_const.mul (continuous_vilenkinChar m k)

/-- Measurability of `vilenkinPartialSum m n f` on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_vilenkinPartialSum (m : ℕ → ℕ) (n : ℕ) (f : VilenkinGroup m → ℂ) :
    Measurable (vilenkinPartialSum m n f) :=
  Finset.measurable_sum _ fun k _ ↦ (measurable_vilenkinChar m k).const_mul _

/-- The `n`-th Vilenkin–Fejér (Cesàro) mean
`σ_n f(x) = n⁻¹ * ∑ k ∈ range n, S_{k + 1} f(x) = n⁻¹ * ∑_{k = 1}^n S_k f(x)`. -/
noncomputable def vilenkinFejerMean (m : ℕ → ℕ) (n : ℕ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) : ℂ :=
  (n : ℂ)⁻¹ * ∑ k ∈ range n, vilenkinPartialSum m (k + 1) f x

theorem vilenkinFejerMean_def (m : ℕ → ℕ) (n : ℕ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) :
    vilenkinFejerMean m n f x =
      (n : ℂ)⁻¹ * ∑ k ∈ range n, vilenkinPartialSum m (k + 1) f x := rfl

@[simp, grind =] theorem vilenkinFejerMean_zero (m : ℕ → ℕ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) : vilenkinFejerMean m 0 f x = 0 := by simp [vilenkinFejerMean_def]

@[simp, grind =] theorem vilenkinFejerMean_one (m : ℕ → ℕ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) :
    vilenkinFejerMean m 1 f x = ∫ t, f t ∂(vilenkinMeasure m) := by
  simp [vilenkinFejerMean_def, vilenkinPartialSum_def]

@[simp, grind =] theorem vilenkinFejerMean_zero_fun (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    vilenkinFejerMean m n 0 x = 0 := by simp [vilenkinFejerMean_def]

/-- Continuity of `vilenkinFejerMean m n f` on `VilenkinGroup m`. -/
@[fun_prop] theorem continuous_vilenkinFejerMean (m : ℕ → ℕ) (n : ℕ) (f : VilenkinGroup m → ℂ) :
    Continuous (vilenkinFejerMean m n f) :=
  continuous_const.mul (continuous_sum_finset _ fun k _ ↦ continuous_vilenkinPartialSum m (k + 1) f)

/-- Measurability of `vilenkinFejerMean m n f` on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_vilenkinFejerMean (m : ℕ → ℕ) (n : ℕ) (f : VilenkinGroup m → ℂ) :
    Measurable (vilenkinFejerMean m n f) :=
  (Finset.measurable_sum _ fun k _ ↦ measurable_vilenkinPartialSum m (k + 1) f).const_mul _

/-- The `n`-th Vilenkin–Dirichlet kernel `D_n(x) = ∑ k < n, ψ_k(x)`. -/
noncomputable def vilenkinDirichletKernel (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) : ℂ :=
  ∑ k ∈ Finset.range n, vilenkinChar m k x

theorem vilenkinDirichletKernel_def (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    vilenkinDirichletKernel m n x = ∑ k ∈ Finset.range n, vilenkinChar m k x := rfl

@[simp, grind =] theorem vilenkinDirichletKernel_zero (m : ℕ → ℕ) (x : VilenkinGroup m) :
    vilenkinDirichletKernel m 0 x = 0 := by simp [vilenkinDirichletKernel_def]

@[simp, grind =] theorem vilenkinDirichletKernel_one (m : ℕ → ℕ) (x : VilenkinGroup m) :
    vilenkinDirichletKernel m 1 x = 1 := by simp [vilenkinDirichletKernel_def]

@[simp, grind =] theorem vilenkinDirichletKernel_apply_zero (m : ℕ → ℕ) (n : ℕ) :
    vilenkinDirichletKernel m n 0 = (n : ℂ) := by simp [vilenkinDirichletKernel_def]

/-- Recurrence `D_{n + 1}(x) = D_n(x) + ψ_n(x)`. -/
theorem vilenkinDirichletKernel_succ (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    vilenkinDirichletKernel m (n + 1) x = vilenkinDirichletKernel m n x + vilenkinChar m n x :=
  Finset.sum_range_succ _ n

/-- Pointwise bound `‖D_n(x)‖ ≤ n`. -/
theorem norm_vilenkinDirichletKernel_le (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    ‖vilenkinDirichletKernel m n x‖ ≤ (n : ℝ) := by
  rw [vilenkinDirichletKernel_def]; exact (norm_sum_le _ _).trans_eq (by simp)

/-- Continuity of `vilenkinDirichletKernel m n` on `VilenkinGroup m`. -/
@[fun_prop] theorem continuous_vilenkinDirichletKernel (m : ℕ → ℕ) (n : ℕ) :
    Continuous (vilenkinDirichletKernel m n) :=
  continuous_sum_finset _ fun k _ ↦ continuous_vilenkinChar m k

/-- Measurability of `vilenkinDirichletKernel m n` on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_vilenkinDirichletKernel (m : ℕ → ℕ) (n : ℕ) :
    Measurable (vilenkinDirichletKernel m n) :=
  Finset.measurable_sum _ fun k _ ↦ measurable_vilenkinChar m k

/-- Integral of the `n`-th Dirichlet kernel: `∫ D_n dμ = 1` for `n ≠ 0` and `0` for `n = 0`. -/
theorem integral_vilenkinDirichletKernel {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    ∫ x, vilenkinDirichletKernel m n x ∂(vilenkinMeasure m) = if n = 0 then 0 else 1 := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  have hint : ∀ k, Integrable (vilenkinChar m k) (vilenkinMeasure m) := fun k ↦
    Integrable.of_bound (measurable_vilenkinChar m k).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ (norm_vilenkinChar m k x).le)
  simp_rw [vilenkinDirichletKernel_def]
  rw [integral_finsetSum _ fun k _ ↦ hint k]
  simp_rw [integral_vilenkinChar hm]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, Nat.pos_of_ne_zero hn]

/-- The `n`-th Vilenkin–Fejér kernel
`K_n(x) = n⁻¹ * ∑ k ∈ range n, D_{k + 1}(x) = n⁻¹ * ∑_{k = 1}^n D_k(x)`. -/
noncomputable def vilenkinFejerKernel (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) : ℂ :=
  (n : ℂ)⁻¹ * ∑ k ∈ range n, vilenkinDirichletKernel m (k + 1) x

theorem vilenkinFejerKernel_def (m : ℕ → ℕ) (n : ℕ) (x : VilenkinGroup m) :
    vilenkinFejerKernel m n x =
      (n : ℂ)⁻¹ * ∑ k ∈ range n, vilenkinDirichletKernel m (k + 1) x := rfl

@[simp, grind =] theorem vilenkinFejerKernel_zero (m : ℕ → ℕ) (x : VilenkinGroup m) :
    vilenkinFejerKernel m 0 x = 0 := by simp [vilenkinFejerKernel_def]

@[simp, grind =] theorem vilenkinFejerKernel_one (m : ℕ → ℕ) (x : VilenkinGroup m) :
    vilenkinFejerKernel m 1 x = 1 := by simp [vilenkinFejerKernel_def]

/-- Continuity of `vilenkinFejerKernel m n` on `VilenkinGroup m`. -/
@[fun_prop] theorem continuous_vilenkinFejerKernel (m : ℕ → ℕ) (n : ℕ) :
    Continuous (vilenkinFejerKernel m n) :=
  continuous_const.mul
    (continuous_sum_finset _ fun k _ ↦ continuous_vilenkinDirichletKernel m (k + 1))

/-- Measurability of `vilenkinFejerKernel m n` on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_vilenkinFejerKernel (m : ℕ → ℕ) (n : ℕ) :
    Measurable (vilenkinFejerKernel m n) :=
  (Finset.measurable_sum _ fun k _ ↦ measurable_vilenkinDirichletKernel m (k + 1)).const_mul _

/-- Integral of the `n`-th Fejér kernel: `∫ K_n dμ = 1` for `n ≠ 0` and `0` for `n = 0`. -/
theorem integral_vilenkinFejerKernel {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    ∫ x, vilenkinFejerKernel m n x ∂(vilenkinMeasure m) = if n = 0 then 0 else 1 := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  have hintD : ∀ k, Integrable (vilenkinDirichletKernel m k) (vilenkinMeasure m) := fun k ↦
    Integrable.of_bound (measurable_vilenkinDirichletKernel m k).aestronglyMeasurable (k : ℝ)
      (Eventually.of_forall (norm_vilenkinDirichletKernel_le m k))
  simp_rw [vilenkinFejerKernel_def]
  rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hintD (k + 1)]
  simp_rw [integral_vilenkinDirichletKernel hm, Nat.succ_ne_zero, ite_false]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

/-! ### 5. Linearity, Convolution Formulas, and Exact Dirichlet Kernel Evaluations -/

private lemma integrable_mul_star_vilenkinChar {m : ℕ → ℕ} {f : VilenkinGroup m → ℂ}
    (hf : Integrable f (vilenkinMeasure m)) (k : ℕ) :
    Integrable (fun x ↦ f x * star (vilenkinChar m k x)) (vilenkinMeasure m) :=
  hf.mono (hf.aestronglyMeasurable.mul
      (continuous_star.measurable.comp (measurable_vilenkinChar m k)).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by rw [norm_mul, norm_star, norm_vilenkinChar, mul_one])

private lemma integrable_mul_vilenkinChar_sub {m : ℕ → ℕ} {f : VilenkinGroup m → ℂ}
    (hf : Integrable f (vilenkinMeasure m)) (k : ℕ) (x : VilenkinGroup m) :
    Integrable (fun t ↦ f t * vilenkinChar m k (x - t)) (vilenkinMeasure m) := by
  have hsub : Measurable (fun t : VilenkinGroup m ↦ x - t) :=
    Measurable.of_eval fun j ↦
      (Measurable.of_discrete (f := fun u : ZMod (m j) ↦ x j - u)).comp (measurable_pi_apply j)
  exact hf.mono
    (hf.aestronglyMeasurable.mul ((measurable_vilenkinChar m k).comp hsub).aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ by rw [norm_mul, norm_vilenkinChar, mul_one])

/-- Additivity of `vilenkinFourierCoeff` for integrable functions. -/
theorem vilenkinFourierCoeff_add {m : ℕ → ℕ} {f g : VilenkinGroup m → ℂ}
    (hf : Integrable f (vilenkinMeasure m)) (hg : Integrable g (vilenkinMeasure m)) (k : ℕ) :
    vilenkinFourierCoeff m (f + g) k =
      vilenkinFourierCoeff m f k + vilenkinFourierCoeff m g k := by
  rw [vilenkinFourierCoeff_def, vilenkinFourierCoeff_def, vilenkinFourierCoeff_def]
  have hrew : (fun x ↦ (f + g) x * star (vilenkinChar m k x)) =
      fun x ↦ f x * star (vilenkinChar m k x) + g x * star (vilenkinChar m k x) :=
    funext fun x ↦ by simp [add_mul]
  rw [hrew, integral_add (integrable_mul_star_vilenkinChar hf k)
    (integrable_mul_star_vilenkinChar hg k)]

/-- Scalar linearity of `vilenkinFourierCoeff`. -/
theorem vilenkinFourierCoeff_const_mul (m : ℕ → ℕ) (c : ℂ) (f : VilenkinGroup m → ℂ) (k : ℕ) :
    vilenkinFourierCoeff m (fun x ↦ c * f x) k = c * vilenkinFourierCoeff m f k := by
  rw [vilenkinFourierCoeff_def, vilenkinFourierCoeff_def]; simp_rw [mul_assoc, integral_const_mul]

/-- Scalar-multiplication linearity of `vilenkinFourierCoeff`. -/
theorem vilenkinFourierCoeff_smul (m : ℕ → ℕ) (c : ℂ) (f : VilenkinGroup m → ℂ) (k : ℕ) :
    vilenkinFourierCoeff m (c • f) k = c * vilenkinFourierCoeff m f k :=
  vilenkinFourierCoeff_const_mul m c f k

/-- Additivity of `vilenkinPartialSum` for integrable functions. -/
theorem vilenkinPartialSum_add {m : ℕ → ℕ} (n : ℕ) {f g : VilenkinGroup m → ℂ}
    (hf : Integrable f (vilenkinMeasure m)) (hg : Integrable g (vilenkinMeasure m))
    (x : VilenkinGroup m) :
    vilenkinPartialSum m n (f + g) x = vilenkinPartialSum m n f x + vilenkinPartialSum m n g x := by
  rw [vilenkinPartialSum_def, vilenkinPartialSum_def, vilenkinPartialSum_def,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [vilenkinFourierCoeff_add hf hg k, add_mul]

/-- Scalar linearity of `vilenkinPartialSum`. -/
theorem vilenkinPartialSum_smul (m : ℕ → ℕ) (n : ℕ) (c : ℂ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) : vilenkinPartialSum m n (c • f) x = c * vilenkinPartialSum m n f x := by
  rw [vilenkinPartialSum_def, vilenkinPartialSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [vilenkinFourierCoeff_smul, mul_assoc]

/-- Additivity of `vilenkinFejerMean` for integrable functions. -/
theorem vilenkinFejerMean_add {m : ℕ → ℕ} (n : ℕ) {f g : VilenkinGroup m → ℂ}
    (hf : Integrable f (vilenkinMeasure m)) (hg : Integrable g (vilenkinMeasure m))
    (x : VilenkinGroup m) :
    vilenkinFejerMean m n (f + g) x = vilenkinFejerMean m n f x + vilenkinFejerMean m n g x := by
  rw [vilenkinFejerMean_def, vilenkinFejerMean_def, vilenkinFejerMean_def, ← mul_add,
    ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ vilenkinPartialSum_add (k + 1) hf hg x)

/-- Scalar linearity of `vilenkinFejerMean`. -/
theorem vilenkinFejerMean_smul (m : ℕ → ℕ) (n : ℕ) (c : ℂ) (f : VilenkinGroup m → ℂ)
    (x : VilenkinGroup m) : vilenkinFejerMean m n (c • f) x = c * vilenkinFejerMean m n f x := by
  rw [vilenkinFejerMean_def, vilenkinFejerMean_def]
  simp_rw [vilenkinPartialSum_smul, ← Finset.mul_sum]; ring

/-- Dirichlet kernel convolution identity `S_n f(x) = ∫ t, f t * D_n(x - t) ∂μ`. -/
theorem vilenkinPartialSum_eq_integral_dirichletKernel {m : ℕ → ℕ} (n : ℕ)
    {f : VilenkinGroup m → ℂ} (hf : Integrable f (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinPartialSum m n f x =
      ∫ t, f t * vilenkinDirichletKernel m n (x - t) ∂(vilenkinMeasure m) := by
  rw [vilenkinPartialSum_def]
  have hterm : ∀ k : ℕ, vilenkinFourierCoeff m f k * vilenkinChar m k x =
      ∫ t, f t * vilenkinChar m k (x - t) ∂(vilenkinMeasure m) := fun k ↦ by
    rw [vilenkinFourierCoeff_def, ← integral_mul_const]; congr 1; ext t
    rw [vilenkinChar_sub, mul_assoc, mul_comm (star (vilenkinChar m k t))]
  simp_rw [hterm]; rw [← integral_finsetSum _ fun k _ ↦ integrable_mul_vilenkinChar_sub hf k x]
  congr 1; ext t; simp only [← Finset.mul_sum, vilenkinDirichletKernel_def]

/-- Fejér kernel convolution identity `σ_n f(x) = ∫ t, f t * K_n(x - t) ∂μ`. -/
theorem vilenkinFejerMean_eq_integral_fejerKernel {m : ℕ → ℕ} (n : ℕ)
    {f : VilenkinGroup m → ℂ} (hf : Integrable f (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinFejerMean m n f x =
      ∫ t, f t * vilenkinFejerKernel m n (x - t) ∂(vilenkinMeasure m) := by
  have hintD : ∀ k : ℕ,
      Integrable (fun t ↦ f t * vilenkinDirichletKernel m k (x - t)) (vilenkinMeasure m) :=
    fun k ↦ by
      have hrew : (fun t ↦ f t * vilenkinDirichletKernel m k (x - t)) =
          fun t ↦ ∑ j ∈ Finset.range k, f t * vilenkinChar m j (x - t) :=
        funext fun t ↦ by rw [vilenkinDirichletKernel_def, Finset.mul_sum]
      rw [hrew]; exact integrable_finsetSum _ fun j _ ↦ integrable_mul_vilenkinChar_sub hf j x
  rw [vilenkinFejerMean_def]; simp_rw [vilenkinPartialSum_eq_integral_dirichletKernel _ hf x]
  rw [← integral_finsetSum _ fun k _ ↦ hintD (k + 1), ← integral_const_mul]; congr 1; ext t
  simp only [vilenkinFejerKernel_def, ← Finset.mul_sum]; ring

private lemma sum_range_mul_eq_sum_sum {α : Type*} [AddCommMonoid α] (q M : ℕ) (g : ℕ → α) :
    ∑ n ∈ range (q * M), g n = ∑ d ∈ range q, ∑ rem ∈ range M, g (d * M + rem) := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Mixed-radix sum-product factorization over `Finset.range (vilenkinModulus m r)`. -/
theorem sum_range_vilenkinModulus_prod (m : ℕ → ℕ) [∀ k, NeZero (m k)] (r : ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ n ∈ Finset.range (vilenkinModulus m r), ∏ k ∈ Finset.range r, F k (vilenkinDigit m n k) =
      ∏ k ∈ Finset.range r, ∑ d ∈ Finset.range (m k), F k d := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [vilenkinModulus_succ, sum_range_mul_eq_sum_sum]
    have hinner : ∀ d ∈ range (m r), ∑ rem ∈ range (vilenkinModulus m r),
          ∏ k ∈ range (r + 1), F k (vilenkinDigit m (d * vilenkinModulus m r + rem) k) =
        (∑ rem ∈ range (vilenkinModulus m r),
          ∏ k ∈ range r, F k (vilenkinDigit m rem k)) * F r d := fun d hd ↦ by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun rem hrem ↦ ?_
      have hrem_lt := Finset.mem_range.mp hrem; rw [Finset.prod_range_succ]
      have hdig_r : vilenkinDigit m (d * vilenkinModulus m r + rem) r = d := by
        rw [vilenkinDigit_def, add_comm, mul_comm d,
          Nat.add_mul_div_left _ _ (vilenkinModulus_pos m r), Nat.div_eq_of_lt hrem_lt, zero_add]
        exact Nat.mod_eq_of_lt (Finset.mem_range.mp hd)
      rw [hdig_r]; exact congrArg (· * F r d) (Finset.prod_congr rfl fun k hk ↦ by
        rw [vilenkinDigit_add_of_lt (dvd_mul_left _ d) hrem_lt (Finset.mem_range.mp hk)])
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ih, Finset.prod_range_succ]

/-- Exact Dirichlet kernel at `M_n`: `D_{M_n}(x) = M_n` on `I_n` and `0` outside `I_n`. -/
theorem vilenkinDirichletKernel_vilenkinModulus (m : ℕ → ℕ) [∀ k, NeZero (m k)] (n : ℕ)
    (x : VilenkinGroup m) : vilenkinDirichletKernel m (vilenkinModulus m n) x =
      @ite ℂ (x ∈ vilenkinZeroInterval m n) (Classical.propDecidable _)
        (vilenkinModulus m n : ℂ) 0 := by
  classical
  rw [vilenkinDirichletKernel_def]
  have hrew : ∑ k ∈ Finset.range (vilenkinModulus m n), vilenkinChar m k x =
      ∑ k ∈ Finset.range (vilenkinModulus m n),
        ∏ s ∈ Finset.range n, vilenkinRademacher m s x ^ vilenkinDigit m k s :=
    Finset.sum_congr rfl fun k hk ↦ vilenkinChar_eq_prod_range (Finset.mem_range.mp hk) x
  rw [hrew, sum_range_vilenkinModulus_prod m n (fun s d ↦ vilenkinRademacher m s x ^ d)]
  simp_rw [sum_range_vilenkinRademacher_pow]; split_ifs with hx
  · have hall : ∏ s ∈ Finset.range n, (if x s = 0 then (m s : ℂ) else 0) =
        ∏ s ∈ Finset.range n, (m s : ℂ) := Finset.prod_congr rfl fun s hs ↦
      ite_eq_left (mem_vilenkinZeroInterval.mp hx s (Finset.mem_range.mp hs))
    rw [hall, ← Nat.cast_prod, ← vilenkinModulus_eq_prod]
  · simp only [mem_vilenkinZeroInterval, not_forall] at hx; obtain ⟨s, hsn, hsne⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hsn) (ite_eq_right hsne)

/-- Interval-averaging formula `S_{M_n} f(x) = M_n * ∫ t in I_n(x), f t ∂μ`. -/
theorem vilenkinPartialSum_vilenkinModulus {m : ℕ → ℕ} [∀ k, NeZero (m k)] (n : ℕ)
    {f : VilenkinGroup m → ℂ} (hf : Integrable f (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinPartialSum m (vilenkinModulus m n) f x =
      (vilenkinModulus m n : ℂ) * ∫ t in vilenkinInterval m n x, f t ∂(vilenkinMeasure m) := by
  classical
  rw [vilenkinPartialSum_eq_integral_dirichletKernel (vilenkinModulus m n) hf x]
  have hind : (fun t ↦ f t * vilenkinDirichletKernel m (vilenkinModulus m n) (x - t)) =
      (vilenkinInterval m n x).indicator (fun t ↦ (vilenkinModulus m n : ℂ) * f t) := by
    ext t; rw [vilenkinDirichletKernel_vilenkinModulus]
    have hmem : x - t ∈ vilenkinZeroInterval m n ↔ t ∈ vilenkinInterval m n x := by
      simpa [vilenkinZeroInterval_def] using
        Set.ext_iff.mp (preimage_sub_left_vilenkinInterval m n x 0) t
    by_cases ht : t ∈ vilenkinInterval m n x
    · rw [ite_eq_left (hmem.mpr ht), Set.indicator_of_mem ht, mul_comm]
    · rw [ite_eq_right (mt hmem.mp ht), Set.indicator_of_notMem ht, mul_zero]
  rw [hind, integral_indicator (measurableSet_vilenkinInterval m n x), integral_const_mul]

/-- Shifted Dirichlet identity: if `M_A ∣ P` and `j ≤ M_A`, then `D_{P + j} = D_P + ψ_P D_j`. -/
theorem vilenkinDirichletKernel_add_of_dvd_of_le {m : ℕ → ℕ} {A P j : ℕ}
    (hP : vilenkinModulus m A ∣ P) (hj : j ≤ vilenkinModulus m A) (x : VilenkinGroup m) :
    vilenkinDirichletKernel m (P + j) x =
      vilenkinDirichletKernel m P x + vilenkinChar m P x * vilenkinDirichletKernel m j x := by
  rw [vilenkinDirichletKernel_def, Finset.sum_range_add, ← vilenkinDirichletKernel_def]; congr 1
  have hcongr : ∑ r ∈ Finset.range j, vilenkinChar m (P + r) x =
      ∑ r ∈ Finset.range j, vilenkinChar m P x * vilenkinChar m r x :=
    Finset.sum_congr rfl fun r hr ↦
      vilenkinChar_add_of_dvd_of_lt hP ((Finset.mem_range.mp hr).trans_le hj) x
  rw [hcongr, ← Finset.mul_sum, ← vilenkinDirichletKernel_def]

/-- Shifted Dirichlet difference `D_{M_A + j} - D_{M_A} = ψ_{M_A} * D_j` for `j ≤ M_A`. -/
theorem vilenkinDirichletKernel_vilenkinModulus_add_sub {m : ℕ → ℕ} {A j : ℕ}
    (hj : j ≤ vilenkinModulus m A) (x : VilenkinGroup m) :
    vilenkinDirichletKernel m (vilenkinModulus m A + j) x -
        vilenkinDirichletKernel m (vilenkinModulus m A) x =
      vilenkinChar m (vilenkinModulus m A) x * vilenkinDirichletKernel m j x := by
  rw [vilenkinDirichletKernel_add_of_dvd_of_le dvd_rfl hj x, add_sub_cancel_left]

/-- Off-subgroup vanishing: if `M_A ∣ P` and `x ∉ I_A`, then `D_P(x) = 0`. -/
theorem vilenkinDirichletKernel_mul_eq_zero_of_notMem {m : ℕ → ℕ} [∀ k, NeZero (m k)]
    {A P : ℕ} {x : VilenkinGroup m} (hP : vilenkinModulus m A ∣ P)
    (hx : x ∉ vilenkinZeroInterval m A) : vilenkinDirichletKernel m P x = 0 := by
  classical
  obtain ⟨q, rfl⟩ := hP; induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, vilenkinDirichletKernel_add_of_dvd_of_le (dvd_mul_right _ _) le_rfl x, ih,
      vilenkinDirichletKernel_vilenkinModulus, ite_eq_right hx, mul_zero, add_zero]

/-- On `vilenkinZeroInterval m A`, `D_j(x) = j` for every `j ≤ vilenkinModulus m A`. -/
theorem vilenkinDirichletKernel_eq_natCast_of_mem {m : ℕ → ℕ} {A j : ℕ} {x : VilenkinGroup m}
    (hj : j ≤ vilenkinModulus m A) (hx : x ∈ vilenkinZeroInterval m A) :
    vilenkinDirichletKernel m j x = (j : ℂ) := by
  rw [vilenkinDirichletKernel_def]
  have h1 : ∑ k ∈ Finset.range j, vilenkinChar m k x = ∑ _k ∈ Finset.range j, (1 : ℂ) :=
    Finset.sum_congr rfl fun k hk ↦
      vilenkinChar_eq_one_of_mem_vilenkinZeroInterval ((Finset.mem_range.mp hk).trans_le hj) hx
  simp [h1]

/-! ### 6. Construction of `vilenkinHilbertBasis` and Parseval's Identity -/

private lemma isPiSystem_vilenkinIntervals (m : ℕ → ℕ) :
    IsPiSystem {s : Set (VilenkinGroup m) | ∃ A z, s = vilenkinInterval m A z} := by
  rintro s ⟨A₁, z₁, rfl⟩ t ⟨A₂, z₂, rfl⟩ ⟨w, hws, hwt⟩; refine ⟨max A₁ A₂, w, ?_⟩
  rw [← vilenkinInterval_eq_of_mem hws, ← vilenkinInterval_eq_of_mem hwt]; ext y
  simp only [Set.mem_inter_iff, mem_vilenkinInterval, lt_max_iff]
  exact ⟨fun ⟨h1, h2⟩ k hk ↦ hk.elim (h1 k) (h2 k),
    fun h ↦ ⟨fun k hk ↦ h k (Or.inl hk), fun k hk ↦ h k (Or.inr hk)⟩⟩

private lemma measurableSpace_pi_eq_generateFrom_vilenkinIntervals (m : ℕ → ℕ)
    [∀ k, NeZero (m k)] : (inferInstance : MeasurableSpace (VilenkinGroup m)) =
      MeasurableSpace.generateFrom
        {s : Set (VilenkinGroup m) | ∃ A z, s = vilenkinInterval m A z} := by
  classical
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · refine iSup_le fun k ↦ ?_; rintro _ ⟨E, _, rfl⟩
    have hE : ((fun x : VilenkinGroup m ↦ x k) ⁻¹' E) =
        ⋃ a ∈ E.toFinset, {x : VilenkinGroup m | x k = a} := by ext x; simp
    rw [hE]; refine Finset.measurableSet_biUnion _ fun a _ ↦ ?_
    let zOf : (∀ i : Fin k, ZMod (m i)) → VilenkinGroup m := fun p ↦
      Function.update (fun j ↦ if h : j < k then p ⟨j, h⟩ else 0) k a
    have hcoord : {x : VilenkinGroup m | x k = a} =
        ⋃ p : (∀ i : Fin k, ZMod (m i)), vilenkinInterval m (k + 1) (zOf p) := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_vilenkinInterval]; constructor
      · intro hxk; refine ⟨fun i ↦ x i, fun j hj ↦ ?_⟩; dsimp only [zOf]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | rfl
        · rw [Function.update_of_ne hjk.ne, dite_eq_left hjk]
        · rw [Function.update_self, hxk]
      · rintro ⟨p, hp⟩
        have h := hp k (Nat.lt_succ_self k); dsimp only [zOf] at h; rwa [Function.update_self] at h
    rw [hcoord]; exact MeasurableSet.iUnion fun p ↦
      MeasurableSpace.measurableSet_generateFrom ⟨k + 1, zOf p, rfl⟩
  · rintro _ ⟨A, z, rfl⟩; exact measurableSet_vilenkinInterval m A z

private lemma setIntegral_vilenkinInterval_eq_zero_of_orthogonal {m : ℕ → ℕ}
    (hm : ∀ k, 2 ≤ m k) {f : Lp ℂ 2 (vilenkinMeasure m)}
    (hf : f ∈ (Submodule.span ℂ (Set.range (vilenkinCharL2 m hm))).orthogonal)
    (A : ℕ) (z : VilenkinGroup m) :
    ∫ x in vilenkinInterval m A z, f x ∂(vilenkinMeasure m) = 0 := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  have hint_f : Integrable f (vilenkinMeasure m) := (Lp.memLp f).integrable one_le_two
  have hcoeff : ∀ n : ℕ, vilenkinFourierCoeff m f n = 0 := fun n ↦ by
    have hinner : ⟪vilenkinCharL2 m hm n, f⟫_ℂ = 0 :=
      hf (vilenkinCharL2 m hm n) (Submodule.subset_span ⟨n, rfl⟩)
    rw [L2.inner_def] at hinner; rw [vilenkinFourierCoeff_def, ← hinner]
    refine integral_congr_ae ?_; filter_upwards [coeFn_vilenkinCharL2 hm n] with x hx
    rw [hx, RCLike.inner_apply]; rfl
  have hS : vilenkinPartialSum m (vilenkinModulus m A) f z = 0 := by
    simp [vilenkinPartialSum_def, hcoeff]
  rw [vilenkinPartialSum_vilenkinModulus A hint_f z] at hS
  exact (mul_eq_zero.mp hS).resolve_left (Nat.cast_ne_zero.mpr (vilenkinModulus_pos m A).ne')

/-- Completeness of `vilenkinCharL2 m hm`: the orthogonal complement of its span is `⊥`. -/
theorem orthogonal_span_range_vilenkinCharL2_eq_bot (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    (Submodule.span ℂ (Set.range (vilenkinCharL2 m hm))).orthogonal = ⊥ := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  rw [Submodule.eq_bot_iff]; intro f hf
  have hint_f : Integrable f (vilenkinMeasure m) := (Lp.memLp f).integrable one_le_two
  have huniv : ∫ x, f x ∂(vilenkinMeasure m) = 0 := by
    simpa [vilenkinInterval_zero] using setIntegral_vilenkinInterval_eq_zero_of_orthogonal hm hf 0 0
  have hall : ∀ s : Set (VilenkinGroup m), MeasurableSet s →
      ∫ x in s, f x ∂(vilenkinMeasure m) = 0 := fun s hs ↦ by
    induction s, hs using MeasurableSpace.induction_on_inter
      (measurableSpace_pi_eq_generateFrom_vilenkinIntervals m)
      (isPiSystem_vilenkinIntervals m) with
    | empty => simp
    | basic s hs =>
      rcases hs with ⟨A, z, rfl⟩; exact setIntegral_vilenkinInterval_eq_zero_of_orthogonal hm hf A z
    | compl t ht iht => simpa [iht, huniv] using integral_add_compl ht hint_f
    | iUnion g hg_disj hg_meas ihg =>
      rw [integral_iUnion hg_meas hg_disj hint_f.integrableOn]; simp [ihg]
  have hae : (f : VilenkinGroup m → ℂ) =ᵐ[vilenkinMeasure m] 0 :=
    hint_f.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ ↦ hall s hs
  rw [Lp.ext_iff]; exact hae.trans (Lp.coeFn_zero ℂ 2 (vilenkinMeasure m)).symm

/-- The Vilenkin Hilbert basis `(ψ_n)_{n ∈ ℕ}` of `Lp ℂ 2 (vilenkinMeasure m)`. -/
noncomputable def vilenkinHilbertBasis (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (vilenkinMeasure m)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_vilenkinCharL2 m hm)
    (orthogonal_span_range_vilenkinCharL2_eq_bot m hm)

@[simp, grind =] theorem coe_vilenkinHilbertBasis (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) :
    ⇑(vilenkinHilbertBasis m hm) = vilenkinCharL2 m hm :=
  HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_vilenkinCharL2 m hm)
    (orthogonal_span_range_vilenkinCharL2_eq_bot m hm)

/-- Coordinates in `vilenkinHilbertBasis` coincide with `vilenkinFourierCoeff`. -/
@[simp, grind =] theorem vilenkinHilbertBasis_repr_apply {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (f : Lp ℂ 2 (vilenkinMeasure m)) (k : ℕ) :
    (vilenkinHilbertBasis m hm).repr f k = vilenkinFourierCoeff m f k := by
  rw [(vilenkinHilbertBasis m hm).repr_apply_apply, coe_vilenkinHilbertBasis, L2.inner_def,
    vilenkinFourierCoeff_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_vilenkinCharL2 hm k] with x hx
  rw [hx, RCLike.inner_apply]; rfl

/-- Unconditional $L^2$ Fourier expansion `∑' k, f̂(k) • ψ_k = f` in `L²(G_m)`. -/
theorem hasSum_vilenkinFourierCoeff_smul_vilenkinCharL2 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (f : Lp ℂ 2 (vilenkinMeasure m)) :
    HasSum (fun k ↦ vilenkinFourierCoeff m f k • vilenkinCharL2 m hm k) f := by
  simpa using (vilenkinHilbertBasis m hm).hasSum_repr f

/-- Convergence in `Lp ℂ 2 (vilenkinMeasure m)` of the Vilenkin–Fourier partial sums to `f`. -/
theorem tendsto_sum_vilenkinFourierCoeff_smul_vilenkinCharL2 {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (f : Lp ℂ 2 (vilenkinMeasure m)) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, vilenkinFourierCoeff m f k • vilenkinCharL2 m hm k)
      atTop (𝓝 f) := (hasSum_vilenkinFourierCoeff_smul_vilenkinCharL2 hm f).tendsto_sum_nat

/-- Parseval's identity in `HasSum` form for `f : Lp ℂ 2 (vilenkinMeasure m)`. -/
theorem hasSum_norm_vilenkinFourierCoeff_sq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (f : Lp ℂ 2 (vilenkinMeasure m)) :
    HasSum (fun k ↦ ‖vilenkinFourierCoeff m f k‖ ^ 2) (‖f‖ ^ 2) := by
  have h := Complex.reCLM.hasSum ((vilenkinHilbertBasis m hm).hasSum_inner_mul_inner f f)
  have hterm : (fun k ↦ Complex.reCLM
        (⟪f, vilenkinHilbertBasis m hm k⟫_ℂ * ⟪vilenkinHilbertBasis m hm k, f⟫_ℂ)) =
      fun k ↦ ‖vilenkinFourierCoeff m f k‖ ^ 2 := funext fun k ↦ by
    have hk : ⟪vilenkinHilbertBasis m hm k, f⟫_ℂ = vilenkinFourierCoeff m f k := by
      rw [← (vilenkinHilbertBasis m hm).repr_apply_apply, vilenkinHilbertBasis_repr_apply]
    have hk' : ⟪f, vilenkinHilbertBasis m hm k⟫_ℂ = star (vilenkinFourierCoeff m f k) := by
      rw [← inner_conj_symm, hk]; rfl
    rw [hk, hk', Complex.star_def, RCLike.conj_mul, Complex.reCLM_apply]
    change (((‖vilenkinFourierCoeff m f k‖ : ℂ) ^ 2).re) = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hrhs : Complex.reCLM ⟪f, f⟫_ℂ = ‖f‖ ^ 2 := by
    rw [Complex.reCLM_apply, inner_self_eq_norm_sq_to_K]
    change (((‖f‖ : ℂ) ^ 2).re) = _; rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rwa [hterm, hrhs] at h

/-- Square-summability of the Vilenkin–Fourier coefficients of `f : Lp ℂ 2 (vilenkinMeasure m)`. -/
theorem summable_norm_vilenkinFourierCoeff_sq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (f : Lp ℂ 2 (vilenkinMeasure m)) : Summable (fun k ↦ ‖vilenkinFourierCoeff m f k‖ ^ 2) :=
  (hasSum_norm_vilenkinFourierCoeff_sq hm f).summable

/-- Parseval's identity `∑' k, ‖f̂(k)‖ ^ 2 = ‖f‖ ^ 2` on `Lp ℂ 2 (vilenkinMeasure m)`. -/
theorem tsum_norm_vilenkinFourierCoeff_sq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (f : Lp ℂ 2 (vilenkinMeasure m)) : ∑' k : ℕ, ‖vilenkinFourierCoeff m f k‖ ^ 2 = ‖f‖ ^ 2 :=
  (hasSum_norm_vilenkinFourierCoeff_sq hm f).tsum_eq

/-! ### 7. Concrete Benchmark Checks (Walsh–Paley and Ternary Vilenkin Systems) -/

/-- Walsh–Paley (`m = fun _ ↦ 2`) Hilbert basis and `D_{2^n} = 2^n · 1_{I_n}` check. -/
theorem walshPaley_hilbertBasis_and_dirichletKernel (n : ℕ) (x : VilenkinGroup (fun _ : ℕ ↦ 2)) :
    Orthonormal ℂ (vilenkinHilbertBasis (fun _ ↦ 2) (fun _ ↦ le_rfl)) ∧
      vilenkinDirichletKernel (fun _ ↦ 2) (2 ^ n) x =
        @ite ℂ (x ∈ vilenkinZeroInterval (fun _ ↦ 2) n) (Classical.propDecidable _)
          ((2 ^ n : ℕ) : ℂ) 0 := by
  classical refine ⟨(vilenkinHilbertBasis (fun _ ↦ 2) (fun _ ↦ le_rfl)).orthonormal, ?_⟩
  rw [← walshPaley_vilenkinModulus n, vilenkinDirichletKernel_vilenkinModulus]

/-- Ternary Vilenkin (`m = fun _ ↦ 3`) positive and negative root-of-unity check on `r_0(e_0)`. -/
theorem ternary_vilenkinRademacher_basisElem_zero :
    vilenkinRademacher (fun _ : ℕ ↦ 3) 0 (vilenkinBasisElem (fun _ : ℕ ↦ 3) 0) ^ 3 = 1 ∧
      vilenkinRademacher (fun _ : ℕ ↦ 3) 0 (vilenkinBasisElem (fun _ : ℕ ↦ 3) 0) ≠ 1 := by
  refine ⟨vilenkinRademacher_pow_self (fun _ ↦ 3) 0 _, ?_⟩
  rw [ne_eq, vilenkinRademacher_eq_one_iff, vilenkinBasisElem_self]; decide

end VilenkinHarmonic
