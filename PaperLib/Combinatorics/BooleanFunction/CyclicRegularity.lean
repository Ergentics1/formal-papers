module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic Fourier Regularity, Dyadic Parity Correlation, and Walsh–Fourier Bridges

This module develops cyclic Fourier analysis on $\mathbb{Z}/2^n\mathbb{Z}$, the binary expansion
transfer to the Boolean hypercube $\mathbb{F}_2^n$, the Chung–Graham dyadic parity correlation
bound (Fan Chung and Ronald Graham, *J. Combin. Theory Ser. A* 61 (1992), 64–86, Proposition 6.2),
low-degree Walsh–Fourier regularity (Ryan O'Donnell, *Analysis of Boolean Functions*, Cambridge
University Press, 2014), and the Chung–Sieger conjecture relating low-degree Walsh–Fourier
regularity to cyclic $\mathbb{Z}/2^n\mathbb{Z}$-regularity:

1. **Binary expansion bijection**: `BooleanFunction.zmodTwoPowEquivBitVec` establishes the
   canonical equivalence
   $\mathbb{Z}/2^n\mathbb{Z} \simeq (\mathrm{Fin}\,n \to \mathbb{Z}/2\mathbb{Z})$
   sending $z$ to its binary digits $z_i = \lfloor z / 2^i \rfloor \bmod 2$ and reconstructing
   $\sum_{i=0}^{n-1} u_i 2^i < 2^n$ (`BooleanFunction.val_zmodTwoPowEquivBitVec_symm`,
   `BooleanFunction.sum_bit_two_pow_val`).
2. **Cyclic $\mathbb{Z}/2^n\mathbb{Z}$-Fourier coefficients and regularity**:
   `BooleanFunction.cyclicTwoPowFourierCoeff` computes normalized character correlations on
   $\mathbb{Z}/2^n\mathbb{Z}$, satisfying complex conjugation under frequency negation
   (`BooleanFunction.cyclicTwoPowFourierCoeff_neg`,
   `BooleanFunction.norm_cyclicTwoPowFourierCoeff_neg`), unit norm bounds on $\{1, -1\}$-valued
   functions, and the pseudorandomness predicate `BooleanFunction.IsCyclicTwoPowRegular`.
3. **Chung–Graham dyadic parity correlation bound**: for the transferred parity character
   `BooleanFunction.dyadicParitySign`, all integer-frequency exponential expectations factor into
   explicit dyadic sine products (`BooleanFunction.norm_expect_dyadicParitySign_mul_exp`) bounded
   uniformly by $(2 / \sqrt{2 + \sqrt{2}}) \cdot (\sqrt{2 + \sqrt{2}} / 2)^n$
   (`BooleanFunction.prod_abs_sin_div_two_pow_le`,
   `BooleanFunction.norm_cyclicTwoPowFourierCoeff_dyadicParitySign_le`,
   `BooleanFunction.isCyclicTwoPowRegular_dyadicParitySign`).
4. **Low-degree Walsh–Fourier regularity and open conjecture**: `BooleanFunction.walshFourierCoeff`,
   Parseval's identity (`BooleanFunction.sum_walshFourierCoeff_sq`),
   `BooleanFunction.IsLowDegreeWalshRegular`, the Chung–Sieger conjecture
   `BooleanFunction.LowDegreeImpliesCyclicRegularityConjecture`, the Parseval full-degree
   impossibility bound `BooleanFunction.not_isLowDegreeWalshRegular_of_le_two_rpow`, the exact
   cosine/sine factorization and sharp $\ell^1$ bound
   `BooleanFunction.sum_norm_cyclicTwoPowFourierCoeff_walshChar_le` with optimal base
   $(1 + \sqrt{3}) / 2 < \sqrt{2}$, the unconditional non-vacuous bounded-dimension transfer
   `BooleanFunction.isCyclicTwoPowRegular_of_isLowDegreeWalshRegular_of_le`, and its bent-function
   witness `BooleanFunction.exists_isLowDegreeWalshRegular_transfer_witness`.

## Main declarations

- `BooleanFunction.zmodTwoPowEquivBitVec`, `BooleanFunction.val_zmodTwoPowEquivBitVec_symm`,
  `BooleanFunction.sum_bit_two_pow_val`: binary digit bijection between `ZMod (2 ^ n)` and
  `Fin n → ZMod 2`.
- `BooleanFunction.cyclicTwoPowFourierCoeff`, `BooleanFunction.cyclicTwoPowFourierCoeff_neg`,
  `BooleanFunction.norm_cyclicTwoPowFourierCoeff_neg`, `BooleanFunction.IsCyclicTwoPowRegular`:
  cyclic $\mathbb{Z}/2^n\mathbb{Z}$-Fourier transform and $\varepsilon$-regularity.
- `BooleanFunction.dyadicParitySign`, `BooleanFunction.norm_expect_dyadicParitySign_mul_exp`,
  `BooleanFunction.prod_abs_sin_div_two_pow_le`,
  `BooleanFunction.norm_cyclicTwoPowFourierCoeff_dyadicParitySign_le`,
  `BooleanFunction.isCyclicTwoPowRegular_dyadicParitySign`,
  `BooleanFunction.exists_const_isCyclicTwoPowRegular_dyadicParitySign`: dyadic parity sign
  character, exact sine-product factorization, and Chung–Graham exponential decay.
- `BooleanFunction.walshFourierCoeff`, `BooleanFunction.sum_walshFourierCoeff_sq`,
  `BooleanFunction.IsLowDegreeWalshRegular`,
  `BooleanFunction.LowDegreeImpliesCyclicRegularityConjecture`,
  `BooleanFunction.not_isLowDegreeWalshRegular_of_le_two_rpow`,
  `BooleanFunction.norm_cyclicTwoPowFourierCoeff_walshChar`,
  `BooleanFunction.sum_norm_cyclicTwoPowFourierCoeff_walshChar`,
  `BooleanFunction.prod_abs_cos_add_abs_sin_pi_mul_int_div_two_pow_le`,
  `BooleanFunction.sum_norm_cyclicTwoPowFourierCoeff_walshChar_le`,
  `BooleanFunction.isCyclicTwoPowRegular_of_isLowDegreeWalshRegular_of_le`,
  `BooleanFunction.exists_isLowDegreeWalshRegular_transfer_witness`: Walsh–Fourier
  regularity, open transfer conjecture, Parseval obstruction, sharp Walsh-to-cyclic $\ell^1$
  transfer, and bent-function non-vacuity witness.
-/

public section

namespace BooleanFunction

open scoped BigOperators

/-! ### 1. Binary Expansion Bijection $\mathbb{Z}/2^n\mathbb{Z} \simeq \mathbb{F}_2^n$ -/

private lemma zmod2_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma sum_bit_two_pow_lt :
    ∀ (n : ℕ) (u : Fin n → ZMod 2), ∑ i : Fin n, (u i).val * 2 ^ i.val < 2 ^ n
  | 0, _ => by simp
  | n + 1, u => by
    rw [Fin.sum_univ_succ]
    have h0 : (u 0).val < 2 := ZMod.val_lt (u 0)
    have ih := sum_bit_two_pow_lt n (fun i ↦ u i.succ)
    have htail : ∑ i : Fin n, (u i.succ).val * 2 ^ (i.succ).val =
        2 * ∑ i : Fin n, (u i.succ).val * 2 ^ i.val := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, pow_succ]; ring
    rw [Fin.val_zero, pow_zero, mul_one, htail, pow_succ]
    omega

private lemma nat_sum_div_two_pow_mod_two :
    ∀ (n m : ℕ), m < 2 ^ n → ∑ i : Fin n, ((m / 2 ^ i.val) % 2) * 2 ^ i.val = m
  | 0, m, hm => by simp at hm; simp [hm]
  | n + 1, m, hm => by
    rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, Nat.div_one]
    have hm2 : m / 2 < 2 ^ n := by rw [pow_succ] at hm; omega
    have htail : ∑ i : Fin n, ((m / 2 ^ (i.succ).val) % 2) * 2 ^ (i.succ).val =
        (∑ i : Fin n, (((m / 2) / 2 ^ i.val) % 2) * 2 ^ i.val) * 2 := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]; ring
    rw [htail, nat_sum_div_two_pow_mod_two n (m / 2) hm2]
    omega

private lemma bit_extract_sum_two_pow :
    ∀ (n : ℕ) (u : Fin n → ZMod 2) (j : Fin n),
      (((∑ i : Fin n, (u i).val * 2 ^ i.val) / 2 ^ j.val) % 2) = (u j).val
  | 0, _, j => Fin.elim0 j
  | n + 1, u, j => by
    have hsum : ∑ i : Fin (n + 1), (u i).val * 2 ^ i.val =
        (u 0).val + 2 * ∑ i : Fin n, (u i.succ).val * 2 ^ i.val := by
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_succ, pow_succ]; ring
    have h0 : (u 0).val < 2 := ZMod.val_lt (u 0)
    rw [hsum]
    refine Fin.cases ?_ (fun k ↦ ?_) j
    · rw [Fin.val_zero, pow_zero, Nat.div_one]; omega
    · rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv : ((u 0).val + 2 * ∑ i : Fin n, (u i.succ).val * 2 ^ i.val) / 2 =
          ∑ i : Fin n, (u i.succ).val * 2 ^ i.val := by omega
      rw [hdiv]
      exact bit_extract_sum_two_pow n (fun i ↦ u i.succ) k

/-- Binary expansion equivalence between `ZMod (2 ^ n)` and `Fin n → ZMod 2`, sending each residue
$z \in \mathbb{Z}/2^n\mathbb{Z}$ to its vector of binary digits
$z_i = \lfloor z / 2^i \rfloor \bmod 2$ and reconstructing $\sum_{i=0}^{n-1} u_i 2^i$. -/
def zmodTwoPowEquivBitVec (n : ℕ) : ZMod (2 ^ n) ≃ (Fin n → ZMod 2) where
  toFun z i := (((z.val / 2 ^ i.val) % 2 : ℕ) : ZMod 2)
  invFun u := ((∑ i : Fin n, (u i).val * 2 ^ i.val : ℕ) : ZMod (2 ^ n))
  left_inv z := by
    have hval : ∀ i : Fin n, ((((z.val / 2 ^ i.val) % 2 : ℕ) : ZMod 2)).val =
        (z.val / 2 ^ i.val) % 2 := fun i ↦ by
      rw [ZMod.val_natCast]; exact Nat.mod_mod _ 2
    simp only [hval, nat_sum_div_two_pow_mod_two n z.val (ZMod.val_lt z), ZMod.natCast_zmod_val]
  right_inv u := by
    ext j; dsimp
    have hlt := sum_bit_two_pow_lt n u
    rw [ZMod.val_natCast_of_lt hlt, bit_extract_sum_two_pow n u j, ZMod.natCast_zmod_val]

/-- Definitional unfolding of `zmodTwoPowEquivBitVec`. -/
theorem zmodTwoPowEquivBitVec_def (n : ℕ) :
    (zmodTwoPowEquivBitVec n : ZMod (2 ^ n) → Fin n → ZMod 2) =
      fun z i ↦ (((z.val / 2 ^ i.val) % 2 : ℕ) : ZMod 2) := by
  rfl

@[simp, grind =] theorem zmodTwoPowEquivBitVec_apply (n : ℕ) (z : ZMod (2 ^ n)) (i : Fin n) :
    zmodTwoPowEquivBitVec n z i = (((z.val / 2 ^ i.val) % 2 : ℕ) : ZMod 2) := by
  rfl

@[simp, grind =] theorem zmodTwoPowEquivBitVec_symm_apply (n : ℕ) (u : Fin n → ZMod 2) :
    (zmodTwoPowEquivBitVec n).symm u = ((∑ i : Fin n, (u i).val * 2 ^ i.val : ℕ) : ZMod (2 ^ n)) :=
  by rfl

/-- Coordinate representative of `zmodTwoPowEquivBitVec n z` in `{0, 1} ⊆ ℕ`. -/
theorem val_zmodTwoPowEquivBitVec_apply (n : ℕ) (z : ZMod (2 ^ n)) (i : Fin n) :
    (zmodTwoPowEquivBitVec n z i).val = (z.val / 2 ^ i.val) % 2 := by
  rw [zmodTwoPowEquivBitVec_apply, ZMod.val_natCast, Nat.mod_mod]

/-- Natural-number representative of `(zmodTwoPowEquivBitVec n).symm u`. -/
theorem val_zmodTwoPowEquivBitVec_symm {n : ℕ} (u : Fin n → ZMod 2) :
    ((zmodTwoPowEquivBitVec n).symm u).val = ∑ i : Fin n, (u i).val * 2 ^ i.val :=
  ZMod.val_natCast_of_lt (sum_bit_two_pow_lt n u)

/-- Binary expansion identity $\sum_{i=0}^{n-1} z_i 2^i = z$ on canonical representatives. -/
theorem sum_bit_two_pow_val {n : ℕ} (z : ZMod (2 ^ n)) :
    ∑ i : Fin n, (zmodTwoPowEquivBitVec n z i).val * 2 ^ i.val = z.val := by
  simpa [val_zmodTwoPowEquivBitVec_apply] using nat_sum_div_two_pow_mod_two n z.val (ZMod.val_lt z)

/-! ### 2. Cyclic $\mathbb{Z}/2^n\mathbb{Z}$-Fourier Coefficient and Regularity -/

/-- Normalized cyclic Fourier correlation
$\mathbb{E}_{z \in \mathbb{Z}/2^n\mathbb{Z}} [f(z) \exp(2\pi i j z / 2^n)]$ of a real-valued
function $f : \mathbb{Z}/2^n\mathbb{Z} \to \mathbb{R}$ at frequency
$j \in \mathbb{Z}/2^n\mathbb{Z}$. -/
noncomputable def cyclicTwoPowFourierCoeff {n : ℕ} (f : ZMod (2 ^ n) → ℝ)
    (j : ZMod (2 ^ n)) : ℂ :=
  𝔼 z : ZMod (2 ^ n), (f z : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (z.val : ℂ) / (2 ^ n : ℂ))

/-- Definitional unfolding of `cyclicTwoPowFourierCoeff`. -/
theorem cyclicTwoPowFourierCoeff_def {n : ℕ} (f : ZMod (2 ^ n) → ℝ) :
    cyclicTwoPowFourierCoeff f = fun j ↦ 𝔼 z : ZMod (2 ^ n), (f z : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (z.val : ℂ) / (2 ^ n : ℂ)) := by
  rfl

@[simp, grind =] theorem cyclicTwoPowFourierCoeff_apply {n : ℕ} (f : ZMod (2 ^ n) → ℝ)
    (j : ZMod (2 ^ n)) :
    cyclicTwoPowFourierCoeff f j = 𝔼 z : ZMod (2 ^ n), (f z : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (z.val : ℂ) / (2 ^ n : ℂ)) := by
  rfl

/-- Zero-frequency cyclic Fourier coefficient equals the uniform expectation of `f`. -/
theorem cyclicTwoPowFourierCoeff_zero_right {n : ℕ} (f : ZMod (2 ^ n) → ℝ) :
    cyclicTwoPowFourierCoeff f 0 = 𝔼 z : ZMod (2 ^ n), (f z : ℂ) := by
  simp [cyclicTwoPowFourierCoeff]

/-- Negating the frequency conjugates `cyclicTwoPowFourierCoeff` for real-valued `f`. -/
theorem cyclicTwoPowFourierCoeff_neg {n : ℕ} (f : ZMod (2 ^ n) → ℝ) (j : ZMod (2 ^ n)) :
    cyclicTwoPowFourierCoeff f (-j) = starRingEnd ℂ (cyclicTwoPowFourierCoeff f j) := by
  simp only [cyclicTwoPowFourierCoeff_apply, Fintype.expect_eq_sum_div_card, map_div₀, map_sum,
    map_natCast, map_mul, Complex.conj_ofReal]
  congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Complex.exp_conj]; congr 1
  have hconj : (starRingEnd ℂ)
      (2 * ↑Real.pi * Complex.I * (j.val : ℂ) * (z.val : ℂ) / (2 ^ n : ℂ)) =
        -(2 * ↑Real.pi * Complex.I * (j.val : ℂ) * (z.val : ℂ) / (2 ^ n : ℂ)) := by
    simp only [map_div₀, map_mul, map_pow, map_ofNat, map_natCast, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  rw [hconj]
  by_cases hj : j = 0
  · subst hj; simp
  · have hneg : (-j).val = 2 ^ n - j.val := by
      rw [ZMod.neg_val, ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
    have hjle : j.val ≤ 2 ^ n := (ZMod.val_lt j).le
    have hcast : ((-j).val : ℂ) = (2 ^ n : ℂ) - (j.val : ℂ) := by
      rw [hneg, Nat.cast_sub hjle, Nat.cast_pow, Nat.cast_ofNat]
    have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hexp : 2 * ↑Real.pi * Complex.I * ((-j).val : ℂ) * (z.val : ℂ) / (2 ^ n : ℂ) =
        (z.val : ℂ) * (2 * ↑Real.pi * Complex.I) +
          (-(2 * ↑Real.pi * Complex.I * (j.val : ℂ) * (z.val : ℂ) / (2 ^ n : ℂ))) := by
      rw [hcast]; field_simp [h2ne]; ring
    rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

/-- Frequency negation preserves the norm of `cyclicTwoPowFourierCoeff`. -/
theorem norm_cyclicTwoPowFourierCoeff_neg {n : ℕ} (f : ZMod (2 ^ n) → ℝ)
    (j : ZMod (2 ^ n)) :
    ‖cyclicTwoPowFourierCoeff f (-j)‖ = ‖cyclicTwoPowFourierCoeff f j‖ := by
  rw [cyclicTwoPowFourierCoeff_neg, RCLike.norm_conj]

/-- Every cyclic Fourier coefficient of a `{1, -1}`-valued function has norm at most `1`. -/
theorem norm_cyclicTwoPowFourierCoeff_le_one {n : ℕ} {f : ZMod (2 ^ n) → ℝ}
    (hf : ∀ z, f z = 1 ∨ f z = -1) (j : ZMod (2 ^ n)) :
    ‖cyclicTwoPowFourierCoeff f j‖ ≤ 1 := by
  rw [cyclicTwoPowFourierCoeff_apply, Fintype.expect_eq_sum_div_card, norm_div,
    Complex.norm_natCast]
  have hpos : (0 : ℝ) < Fintype.card (ZMod (2 ^ n)) := by positivity
  rw [div_le_one hpos]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ z : ZMod (2 ^ n), ‖(f z : ℂ) *
      Complex.exp (2 * ↑Real.pi * Complex.I * (j.val : ℂ) * (z.val : ℂ) / (2 ^ n : ℂ))‖ = 1 :=
    fun z ↦ by
      rw [norm_mul]
      have hfz : ‖(f z : ℂ)‖ = 1 := by rcases hf z with h | h <;> simp [h]
      have harg : 2 * ↑Real.pi * Complex.I * (j.val : ℂ) * (z.val : ℂ) / (2 ^ n : ℂ) =
          ↑(2 * Real.pi * (j.val : ℝ) * (z.val : ℝ) / (2 : ℝ) ^ n) * Complex.I := by
        push_cast; ring
      rw [hfz, one_mul, harg, Complex.norm_exp_ofReal_mul_I]
  simp_rw [hterm]; simp

/-- Cyclic $\mathbb{Z}/2^n\mathbb{Z}$-regularity with error bound $\varepsilon$: $f$ takes values
in $\{1, -1\}$ and has correlation strictly less than $\varepsilon$ with every nonzero additive
character of $\mathbb{Z}/2^n\mathbb{Z}$. -/
def IsCyclicTwoPowRegular {n : ℕ} (ε : ℝ) (f : ZMod (2 ^ n) → ℝ) : Prop :=
  (∀ z, f z = 1 ∨ f z = -1) ∧
    ∀ j : ZMod (2 ^ n), j ≠ 0 → ‖cyclicTwoPowFourierCoeff f j‖ < ε

/-- Definitional unfolding of `IsCyclicTwoPowRegular`. -/
theorem isCyclicTwoPowRegular_def {n : ℕ} (ε : ℝ) (f : ZMod (2 ^ n) → ℝ) :
    IsCyclicTwoPowRegular ε f = ((∀ z, f z = 1 ∨ f z = -1) ∧
      ∀ j : ZMod (2 ^ n), j ≠ 0 → ‖cyclicTwoPowFourierCoeff f j‖ < ε) := by
  rfl

@[simp, grind =] theorem isCyclicTwoPowRegular_iff {n : ℕ} {ε : ℝ} {f : ZMod (2 ^ n) → ℝ} :
    IsCyclicTwoPowRegular ε f ↔ (∀ z, f z = 1 ∨ f z = -1) ∧
      ∀ j : ZMod (2 ^ n), j ≠ 0 → ‖cyclicTwoPowFourierCoeff f j‖ < ε := by
  exact Iff.rfl

/-- Error-bound monotonicity for `IsCyclicTwoPowRegular`. -/
theorem IsCyclicTwoPowRegular.mono {n : ℕ} {ε₁ ε₂ : ℝ} {f : ZMod (2 ^ n) → ℝ}
    (hε : ε₁ ≤ ε₂) (hf : IsCyclicTwoPowRegular ε₁ f) : IsCyclicTwoPowRegular ε₂ f :=
  ⟨hf.1, fun j hj ↦ (hf.2 j hj).trans_le hε⟩

/-! ### 3. Chung–Graham Dyadic Parity Correlation Bound -/

/-- Dyadic parity sign character $(-1)^{\sum_{i=0}^{n-1} z_i}$ on `ZMod (2 ^ n)` induced by the
binary digit expansion `zmodTwoPowEquivBitVec n`. -/
def dyadicParitySign (n : ℕ) (z : ZMod (2 ^ n)) : ℝ :=
  ∏ i : Fin n, (-1 : ℝ) ^ (zmodTwoPowEquivBitVec n z i).val

/-- Definitional unfolding of `dyadicParitySign`. -/
theorem dyadicParitySign_def (n : ℕ) :
    dyadicParitySign n = fun z ↦ ∏ i : Fin n, (-1 : ℝ) ^ (zmodTwoPowEquivBitVec n z i).val := by
  rfl

@[simp, grind =] theorem dyadicParitySign_apply (n : ℕ) (z : ZMod (2 ^ n)) :
    dyadicParitySign n z = ∏ i : Fin n, (-1 : ℝ) ^ (zmodTwoPowEquivBitVec n z i).val := by
  rfl

/-- `dyadicParitySign` takes values in `{1, -1}`. -/
theorem dyadicParitySign_eq_one_or_neg_one (n : ℕ) (z : ZMod (2 ^ n)) :
    dyadicParitySign n z = 1 ∨ dyadicParitySign n z = -1 := by
  rw [dyadicParitySign_apply, Finset.prod_pow_eq_pow_sum]
  exact neg_one_pow_eq_or ℝ _

/-- Evaluating `dyadicParitySign` along `(zmodTwoPowEquivBitVec n).symm` gives the coordinatewise
product of signs. -/
theorem dyadicParitySign_symm (n : ℕ) (u : Fin n → ZMod 2) :
    dyadicParitySign n ((zmodTwoPowEquivBitVec n).symm u) =
      ∏ i : Fin n, (-1 : ℝ) ^ (u i).val := by
  rw [dyadicParitySign_apply, Equiv.apply_symm_apply]

private lemma norm_one_sub_exp_mul_I_div_two (θ : ℝ) :
    ‖(1 - Complex.exp ((θ : ℂ) * Complex.I)) / 2‖ = |Real.sin (θ / 2)| := by
  rw [norm_div, RCLike.norm_ofNat]
  have hexp : (1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I) =
      ↑(1 - Real.cos θ) + ↑(-Real.sin θ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I]; push_cast; ring
  rw [hexp, Complex.norm_add_mul_I]
  have h1 : (1 - Real.cos θ) ^ 2 + (-Real.sin θ) ^ 2 = 2 - 2 * Real.cos θ := by
    have hsc := Real.sin_sq_add_cos_sq θ; linarith
  have h2 : 2 - 2 * Real.cos θ = (2 * Real.sin (θ / 2)) ^ 2 := by
    have hc2 : Real.cos θ = Real.cos (2 * (θ / 2)) := by congr 1; ring
    rw [hc2, Real.cos_two_mul']
    have hsc2 := Real.sin_sq_add_cos_sq (θ / 2); linarith
  rw [h1, h2, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

private lemma expect_zmod2_sign_mul_exp (θ : ℝ) :
    (𝔼 b : ZMod 2, ((-1 : ℂ) ^ b.val) * Complex.exp ((b.val : ℂ) * (θ : ℂ) * Complex.I)) =
      (1 - Complex.exp ((θ : ℂ) * Complex.I)) / 2 := by
  rw [Fintype.expect_eq_sum_div_card]
  have hcard : (Fintype.card (ZMod 2) : ℂ) = 2 := by simp [ZMod.card]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  rw [hcard, huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp only [ZMod.val_zero, pow_zero, Nat.cast_zero, zero_mul, Complex.exp_zero, mul_one, hv1,
    pow_one, Nat.cast_one, one_mul]
  ring

private lemma expect_prod_zmod2 {n : ℕ} (h : Fin n → ZMod 2 → ℂ) :
    (𝔼 u : Fin n → ZMod 2, ∏ i : Fin n, h i (u i)) =
      ∏ i : Fin n, 𝔼 b : ZMod 2, h i b := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.prod_div_distrib]
  have hcard2 : (Fintype.card (ZMod 2) : ℂ) = 2 := by simp [ZMod.card]
  have hcardPi : (Fintype.card (Fin n → ZMod 2) : ℂ) = 2 ^ n := by simp [ZMod.card]
  rw [hcardPi, hcard2, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Fintype.prod_sum]

/-- Exact dyadic sine-product factorization of the exponential correlation of `dyadicParitySign`
at any integer frequency `c : ℤ`. -/
theorem norm_expect_dyadicParitySign_mul_exp (n : ℕ) (c : ℤ) :
    ‖𝔼 z : ZMod (2 ^ n), (dyadicParitySign n z : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * (z.val : ℂ) / (2 ^ n : ℂ))‖ =
      ∏ i : Fin n, |Real.sin (Real.pi * (c : ℝ) * (2 : ℝ) ^ i.val / (2 : ℝ) ^ n)| := by
  let θ : Fin n → ℝ := fun i ↦ 2 * Real.pi * (c : ℝ) * (2 : ℝ) ^ i.val / (2 : ℝ) ^ n
  let h : Fin n → ZMod 2 → ℂ := fun i b ↦
    (-1 : ℂ) ^ b.val * Complex.exp ((b.val : ℂ) * (θ i : ℂ) * Complex.I)
  have heq : (𝔼 z : ZMod (2 ^ n), (dyadicParitySign n z : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * (z.val : ℂ) / (2 ^ n : ℂ))) =
        𝔼 u : Fin n → ZMod 2, ∏ i : Fin n, h i (u i) := by
    rw [← Fintype.expect_equiv (zmodTwoPowEquivBitVec n).symm _ _ (fun _ ↦ rfl)]
    refine Finset.expect_congr rfl fun u _ ↦ ?_
    rw [dyadicParitySign_symm, val_zmodTwoPowEquivBitVec_symm, Complex.ofReal_prod]
    have hexp : 2 * ↑Real.pi * Complex.I * (c : ℂ) *
        ((∑ i : Fin n, (u i).val * 2 ^ i.val : ℕ) : ℂ) / (2 ^ n : ℂ) =
          ∑ i : Fin n, ((u i).val : ℂ) * (θ i : ℂ) * Complex.I := by
      rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [θ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      push_cast; ring
    rw [hexp, Complex.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [h]
  rw [heq, expect_prod_zmod2 h]
  simp_rw [h, expect_zmod2_sign_mul_exp, norm_prod, norm_one_sub_exp_mul_I_div_two]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1; simp only [θ]; ring_nf

private lemma sin_le_or_sin_mul_sin_two_mul_le (α : ℝ) :
    |Real.sin α| ≤ Real.sqrt (2 + Real.sqrt 2) / 2 ∨
      |Real.sin α| * |Real.sin (2 * α)| ≤ (Real.sqrt (2 + Real.sqrt 2) / 2) ^ 2 := by
  set s := Real.sqrt 2
  set ρ := Real.sqrt (2 + s) / 2
  by_cases h : |Real.sin α| ≤ ρ
  · exact Or.inl h
  · right
    push Not at h
    have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
    have hρ_pos : 0 < ρ := by positivity
    have hρ2 : ρ ^ 2 = (2 + s) / 4 := by
      simp only [ρ, div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 + s)]; norm_num
    have hsin2_gt : (2 + s) / 4 < Real.sin α ^ 2 := by
      have : ρ ^ 2 < |Real.sin α| ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hρ_pos, abs_abs]; exact h)
      rwa [sq_abs, hρ2] at this
    have hcos2_lt : Real.cos α ^ 2 < (2 - s) / 4 := by
      have hsc := Real.sin_sq_add_cos_sq α; linarith
    have hsin2_le : Real.sin α ^ 2 ≤ 1 := Real.sin_sq_le_one α
    have hsin4_le : Real.sin α ^ 2 * Real.sin α ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg (Real.sin α)]
    have hprod_sq : (|Real.sin α| * |Real.sin (2 * α)|) ^ 2 ≤ 2 - s := by
      have h1 : (|Real.sin α| * |Real.sin (2 * α)|) ^ 2 =
          (Real.sin α ^ 2 * Real.sin α ^ 2) * (4 * Real.cos α ^ 2) := by
        rw [mul_pow, sq_abs, sq_abs, Real.sin_two_mul]; ring
      rw [h1]
      have h4c : 0 ≤ 4 * Real.cos α ^ 2 := by positivity
      calc (Real.sin α ^ 2 * Real.sin α ^ 2) * (4 * Real.cos α ^ 2)
          ≤ 1 * (4 * Real.cos α ^ 2) := mul_le_mul_of_nonneg_right hsin4_le h4c
        _ ≤ 2 - s := by linarith
    have htarget : 2 - s ≤ (ρ ^ 2) ^ 2 := by
      rw [hρ2]
      have hs_lb : (13 : ℝ) / 10 < s := by
        nlinarith [sq_nonneg (s - 13 / 10)]
      nlinarith
    have hsq : (|Real.sin α| * |Real.sin (2 * α)|) ^ 2 ≤ (ρ ^ 2) ^ 2 := hprod_sq.trans htarget
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- Chung–Graham dyadic sine-product inequality: for every real angle `θ` and length `m`,
$\prod_{k=0}^{m-1} |\sin(\theta / 2^{k+1})| \le \frac{2}{\sqrt{2 + \sqrt{2}}}
\left(\frac{\sqrt{2 + \sqrt{2}}}{2}\right)^m$. -/
theorem prod_abs_sin_div_two_pow_le (θ : ℝ) :
    ∀ m : ℕ, ∏ k ∈ Finset.range m, |Real.sin (θ / (2 : ℝ) ^ (k + 1))| ≤
      (2 / Real.sqrt (2 + Real.sqrt 2)) * (Real.sqrt (2 + Real.sqrt 2) / 2) ^ m
  | 0 => by
    simp only [Finset.range_zero, Finset.prod_empty, pow_zero, mul_one]
    have hs_lt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsub_pos : 0 < Real.sqrt (2 + Real.sqrt 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hsub_lt : Real.sqrt (2 + Real.sqrt 2) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    exact (one_le_div hsub_pos).mpr hsub_lt.le
  | 1 => by
    simp only [Finset.range_one, Finset.prod_singleton, zero_add, pow_one]
    have hne : Real.sqrt (2 + Real.sqrt 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    have h1 : (2 / Real.sqrt (2 + Real.sqrt 2)) * (Real.sqrt (2 + Real.sqrt 2) / 2) = 1 := by
      field_simp [hne]
    rw [h1]
    exact Real.abs_sin_le_one _
  | m + 2 => by
    let C := 2 / Real.sqrt (2 + Real.sqrt 2)
    let ρ := Real.sqrt (2 + Real.sqrt 2) / 2
    let α := θ / (2 : ℝ) ^ (m + 1 + 1)
    have h2α : 2 * α = θ / (2 : ℝ) ^ (m + 1) := by
      simp only [α, pow_succ]; ring
    rcases sin_le_or_sin_mul_sin_two_mul_le α with h1 | h2
    · rw [Finset.prod_range_succ]
      have ih1 : ∏ k ∈ Finset.range (m + 1), |Real.sin (θ / (2 : ℝ) ^ (k + 1))| ≤
          C * ρ ^ (m + 1) := prod_abs_sin_div_two_pow_le θ (m + 1)
      have hmul := mul_le_mul ih1 h1 (abs_nonneg _) (by positivity : 0 ≤ C * ρ ^ (m + 1))
      refine hmul.trans_eq ?_
      simp only [C, ρ]; ring
    · rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc]
      have ih0 : ∏ k ∈ Finset.range m, |Real.sin (θ / (2 : ℝ) ^ (k + 1))| ≤ C * ρ ^ m :=
        prod_abs_sin_div_two_pow_le θ m
      have hpair : |Real.sin (θ / (2 : ℝ) ^ (m + 1))| * |Real.sin α| ≤ ρ ^ 2 := by
        rw [← h2α, mul_comm]; exact h2
      have hmul := mul_le_mul ih0 hpair (by positivity) (by positivity : 0 ≤ C * ρ ^ m)
      refine hmul.trans_eq ?_
      simp only [C, ρ]; ring

/-- Specialization of `prod_abs_sin_div_two_pow_le` to $\theta = \pi u$ for any integer $u$. -/
theorem prod_abs_sin_pi_mul_int_div_two_pow_le (u : ℤ) (m : ℕ) :
    ∏ k ∈ Finset.range m, |Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ (k + 1))| ≤
      (2 / Real.sqrt (2 + Real.sqrt 2)) * (Real.sqrt (2 + Real.sqrt 2) / 2) ^ m :=
  prod_abs_sin_div_two_pow_le (Real.pi * (u : ℝ)) m

/-- Chung–Graham bound on every cyclic Fourier coefficient of `dyadicParitySign n` (Fan Chung and
Ronald Graham, *J. Combin. Theory Ser. A* 61 (1992), 64–86, Proposition 6.2). -/
theorem norm_cyclicTwoPowFourierCoeff_dyadicParitySign_le (n : ℕ) (j : ZMod (2 ^ n)) :
    ‖cyclicTwoPowFourierCoeff (dyadicParitySign n) j‖ ≤
      (2 / Real.sqrt (2 + Real.sqrt 2)) * (Real.sqrt (2 + Real.sqrt 2) / 2) ^ n := by
  have hcast : cyclicTwoPowFourierCoeff (dyadicParitySign n) j =
      𝔼 z : ZMod (2 ^ n), (dyadicParitySign n z : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((j.val : ℤ) : ℂ) * (z.val : ℂ) / (2 ^ n : ℂ)) := by
    simp [cyclicTwoPowFourierCoeff]
  rw [hcast, norm_expect_dyadicParitySign_mul_exp n (j.val : ℤ)]
  have hreindex : (∏ i : Fin n,
      |Real.sin (Real.pi * ((j.val : ℤ) : ℝ) * (2 : ℝ) ^ i.val / (2 : ℝ) ^ n)|) =
        ∏ k ∈ Finset.range n,
          |Real.sin (Real.pi * ((j.val : ℤ) : ℝ) / (2 : ℝ) ^ (k + 1))| := by
    refine Finset.prod_bij (fun i _ ↦ n - 1 - i.val)
      (fun i _ ↦ Finset.mem_range.mpr (by have := i.isLt; omega))
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega))
      (fun k hk ↦ ⟨⟨n - 1 - k, by rw [Finset.mem_range] at hk; omega⟩, Finset.mem_univ _,
        by rw [Finset.mem_range] at hk; dsimp; omega⟩)
      (fun i _ ↦ ?_)
    congr 2
    have hn : i.val + (n - 1 - i.val + 1) = n := by have := i.isLt; omega
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1 - i.val + 1) * (2 : ℝ) ^ i.val := by
      rw [← pow_add, add_comm, hn]
    have h2i : (2 : ℝ) ^ i.val ≠ 0 := by positivity
    rw [hpow, mul_div_mul_right _ _ h2i]
  rw [hreindex]
  exact prod_abs_sin_pi_mul_int_div_two_pow_le (j.val : ℤ) n

/-- `dyadicParitySign n` is $\varepsilon$-cyclic-regular whenever $\varepsilon$ strictly exceeds
$(2 / \sqrt{2 + \sqrt{2}}) \cdot (\sqrt{2 + \sqrt{2}} / 2)^n$. -/
theorem isCyclicTwoPowRegular_dyadicParitySign {n : ℕ} {ε : ℝ}
    (hε : (2 / Real.sqrt (2 + Real.sqrt 2)) * (Real.sqrt (2 + Real.sqrt 2) / 2) ^ n < ε) :
    IsCyclicTwoPowRegular ε (dyadicParitySign n) :=
  ⟨dyadicParitySign_eq_one_or_neg_one n,
    fun j _ ↦ (norm_cyclicTwoPowFourierCoeff_dyadicParitySign_le n j).trans_lt hε⟩

/-- Existence of an absolute positive constant $C > 0$ ($C = 3 / 2$) such that `dyadicParitySign n`
is $C (\sqrt{2 + \sqrt{2}} / 2)^n$-cyclic-regular for every $n \in \mathbb{N}$. -/
theorem exists_const_isCyclicTwoPowRegular_dyadicParitySign :
    ∃ C > 0, ∀ n : ℕ,
      IsCyclicTwoPowRegular (C * (Real.sqrt (2 + Real.sqrt 2) / 2) ^ n) (dyadicParitySign n) := by
  refine ⟨3 / 2, by norm_num, fun n ↦ isCyclicTwoPowRegular_dyadicParitySign ?_⟩
  have hpow_pos : 0 < (Real.sqrt (2 + Real.sqrt 2) / 2) ^ n := by positivity
  refine mul_lt_mul_of_pos_right ?_ hpow_pos
  have hsub_pos : 0 < Real.sqrt (2 + Real.sqrt 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_div_iff₀ hsub_pos (by norm_num : (0 : ℝ) < 2)]
  have hgt : (4 : ℝ) / 3 < Real.sqrt (2 + Real.sqrt 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  linarith

/-! ### 4. Low-Degree Walsh–Fourier Regularity and the Chung–Sieger Conjecture -/

/-- Normalized Walsh–Fourier coefficient
$\widehat{g}(\gamma) = \mathbb{E}_{x \in \mathbb{F}_2^n} [g(x) (-1)^{\gamma \cdot x}]$ of a
real-valued Boolean function $g : (\mathrm{Fin}\,n \to \mathbb{Z}/2\mathbb{Z}) \to \mathbb{R}$. -/
noncomputable def walshFourierCoeff {n : ℕ} (g : (Fin n → ZMod 2) → ℝ)
    (γ : Fin n → ZMod 2) : ℝ :=
  𝔼 x : Fin n → ZMod 2, g x * (-1 : ℝ) ^ (γ ⬝ᵥ x).val

/-- Definitional unfolding of `walshFourierCoeff`. -/
theorem walshFourierCoeff_def {n : ℕ} (g : (Fin n → ZMod 2) → ℝ) :
    walshFourierCoeff g = fun γ ↦ 𝔼 x : Fin n → ZMod 2, g x * (-1 : ℝ) ^ (γ ⬝ᵥ x).val := by
  rfl

@[simp, grind =] theorem walshFourierCoeff_apply {n : ℕ} (g : (Fin n → ZMod 2) → ℝ)
    (γ : Fin n → ZMod 2) :
    walshFourierCoeff g γ = 𝔼 x : Fin n → ZMod 2, g x * (-1 : ℝ) ^ (γ ⬝ᵥ x).val := by
  rfl

/-- Low-degree Walsh–Fourier $(\varepsilon, d)$-regularity (Ryan O'Donnell, *Analysis of Boolean
Functions*, Cambridge University Press, 2014): $g$ takes values in $\{1, -1\}$ and satisfies
$|\widehat{g}(\gamma)| < \varepsilon$ whenever $|\gamma| \le d$. -/
def IsLowDegreeWalshRegular {n : ℕ} (ε : ℝ) (d : ℕ) (g : (Fin n → ZMod 2) → ℝ) : Prop :=
  (∀ x, g x = 1 ∨ g x = -1) ∧
    ∀ γ : Fin n → ZMod 2, hammingNorm γ ≤ d → |walshFourierCoeff g γ| < ε

/-- Definitional unfolding of `IsLowDegreeWalshRegular`. -/
theorem isLowDegreeWalshRegular_def {n : ℕ} (ε : ℝ) (d : ℕ) (g : (Fin n → ZMod 2) → ℝ) :
    IsLowDegreeWalshRegular ε d g = ((∀ x, g x = 1 ∨ g x = -1) ∧
      ∀ γ : Fin n → ZMod 2, hammingNorm γ ≤ d → |walshFourierCoeff g γ| < ε) := by
  rfl

@[simp, grind =] theorem isLowDegreeWalshRegular_iff {n : ℕ} {ε : ℝ} {d : ℕ}
    {g : (Fin n → ZMod 2) → ℝ} :
    IsLowDegreeWalshRegular ε d g ↔ (∀ x, g x = 1 ∨ g x = -1) ∧
      ∀ γ : Fin n → ZMod 2, hammingNorm γ ≤ d → |walshFourierCoeff g γ| < ε := by
  exact Iff.rfl

/-- Degree monotonicity of `IsLowDegreeWalshRegular`. -/
theorem IsLowDegreeWalshRegular.mono_deg {n d₁ d₂ : ℕ} {ε : ℝ} {g : (Fin n → ZMod 2) → ℝ}
    (hd : d₁ ≤ d₂) (hg : IsLowDegreeWalshRegular ε d₂ g) : IsLowDegreeWalshRegular ε d₁ g :=
  ⟨hg.1, fun γ hγ ↦ hg.2 γ (hγ.trans hd)⟩

/-- Error-bound monotonicity of `IsLowDegreeWalshRegular`. -/
theorem IsLowDegreeWalshRegular.mono_eps {n d : ℕ} {ε₁ ε₂ : ℝ} {g : (Fin n → ZMod 2) → ℝ}
    (hε : ε₁ ≤ ε₂) (hg : IsLowDegreeWalshRegular ε₁ d g) : IsLowDegreeWalshRegular ε₂ d g :=
  ⟨hg.1, fun γ hγ ↦ (hg.2 γ hγ).trans_le hε⟩

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [hv1, h11]

private lemma pi_zmod2_add_eq_zero_iff {n : ℕ} {x y : Fin n → ZMod 2} : x + y = 0 ↔ x = y := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ ?_⟩
  · have hi : x i + y i = 0 := congrFun h i
    rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
      rcases zmod2_eq_zero_or_one (y i) with hy | hy <;> simp_all
  · subst h; ext i; rcases zmod2_eq_zero_or_one (x i) with hx | hx <;> simp [hx, h11]

private lemma sum_walshChar_mul {n : ℕ} (x y : Fin n → ZMod 2) :
    (∑ γ : Fin n → ZMod 2, (-1 : ℝ) ^ (γ ⬝ᵥ x).val * (-1 : ℝ) ^ (γ ⬝ᵥ y).val) =
      if x = y then (2 : ℝ) ^ n else 0 := by
  have hmul : ∀ γ : Fin n → ZMod 2,
      (-1 : ℝ) ^ (γ ⬝ᵥ x).val * (-1 : ℝ) ^ (γ ⬝ᵥ y).val = (-1 : ℝ) ^ (γ ⬝ᵥ (x + y)).val :=
    fun γ ↦ by rw [dotProduct_add, neg_one_pow_zmod2_add]
  simp_rw [hmul]
  by_cases hxy : x = y
  · subst hxy
    have hzero : x + x = 0 := pi_zmod2_add_eq_zero_iff.mpr rfl
    simp [hzero, ZMod.card]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hxy h).elim]
    have hne : x + y ≠ 0 := mt pi_zmod2_add_eq_zero_iff.mp hxy
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    simp only [Pi.zero_apply] at hi₀
    have hi1 : (x + y) i₀ = 1 := (zmod2_eq_zero_or_one ((x + y) i₀)).resolve_left hi₀
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    have hshift : (∑ γ : Fin n → ZMod 2, (-1 : ℝ) ^ (γ ⬝ᵥ (x + y)).val) =
        -(∑ γ : Fin n → ZMod 2, (-1 : ℝ) ^ (γ ⬝ᵥ (x + y)).val) := by
      nth_rw 1 [← Equiv.sum_comp (Equiv.addRight (Pi.single i₀ (1 : ZMod 2)))
        (fun γ : Fin n → ZMod 2 ↦ (-1 : ℝ) ^ (γ ⬝ᵥ (x + y)).val)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      dsimp
      rw [add_dotProduct, neg_one_pow_zmod2_add, single_dotProduct, one_mul, hi1, hv1]
      ring
    linarith

/-- Walsh–Fourier inversion formula on `Fin n → ZMod 2`. -/
theorem sum_walshFourierCoeff_mul_char {n : ℕ} (g : (Fin n → ZMod 2) → ℝ)
    (x : Fin n → ZMod 2) :
    ∑ γ : Fin n → ZMod 2, walshFourierCoeff g γ * (-1 : ℝ) ^ (γ ⬝ᵥ x).val = g x := by
  have hcard : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by simp [ZMod.card]
  have hne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  simp_rw [walshFourierCoeff_apply, Fintype.expect_eq_sum_div_card, hcard, div_mul_eq_mul_div,
    ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin n → ZMod 2,
      (∑ γ : Fin n → ZMod 2, g y * (-1 : ℝ) ^ (γ ⬝ᵥ y).val * (-1 : ℝ) ^ (γ ⬝ᵥ x).val) =
        if x = y then g y * (2 : ℝ) ^ n else 0 := fun y ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum, sum_walshChar_mul y x]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      simp [hxy, hyx]
  simp_rw [hinner, Finset.sum_ite_eq Finset.univ x,
    ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ x)).elim]
  exact mul_div_cancel_right₀ (g x) hne

/-- Parseval identity for `walshFourierCoeff` on `Fin n → ZMod 2`. -/
theorem sum_walshFourierCoeff_sq {n : ℕ} (g : (Fin n → ZMod 2) → ℝ) :
    ∑ γ : Fin n → ZMod 2, (walshFourierCoeff g γ) ^ 2 = 𝔼 x : Fin n → ZMod 2, (g x) ^ 2 := by
  have hcard : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by simp [ZMod.card]
  simp_rw [sq (walshFourierCoeff g _), walshFourierCoeff_apply g, Finset.mul_expect,
    Fintype.expect_eq_sum_div_card, hcard, ← Finset.sum_div]
  rw [Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  calc ∑ γ : Fin n → ZMod 2,
        (∑ y : Fin n → ZMod 2, g y * (-1 : ℝ) ^ (γ ⬝ᵥ y).val) / (2 : ℝ) ^ n *
          (g x * (-1 : ℝ) ^ (γ ⬝ᵥ x).val)
      = (∑ γ : Fin n → ZMod 2, walshFourierCoeff g γ * (-1 : ℝ) ^ (γ ⬝ᵥ x).val) * g x := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [walshFourierCoeff_apply, Fintype.expect_eq_sum_div_card, hcard]; ring
    _ = (g x) ^ 2 := by rw [sum_walshFourierCoeff_mul_char, sq]

/-- Total squared Walsh–Fourier weight of any `{1, -1}`-valued Boolean function equals `1`. -/
theorem sum_walshFourierCoeff_sq_eq_one {n : ℕ} {g : (Fin n → ZMod 2) → ℝ}
    (hg : ∀ x, g x = 1 ∨ g x = -1) :
    ∑ γ : Fin n → ZMod 2, (walshFourierCoeff g γ) ^ 2 = 1 := by
  rw [sum_walshFourierCoeff_sq]
  have h1 : ∀ x : Fin n → ZMod 2, (g x) ^ 2 = 1 := fun x ↦ by
    rcases hg x with h | h <;> simp [h]
  simp_rw [h1, Fintype.expect_one]

/-- Open conjecture of Fan Chung and Nicholas Sieger: for every $\varepsilon > 0$, there exist a
degree threshold $k \in \mathbb{N}$ and an error threshold $\delta > 0$ (both depending only on
$\varepsilon$) such that in every dimension $n$, $(\delta, k)$ low-degree Walsh–Fourier regularity
implies $\varepsilon$-cyclic $\mathbb{Z}/2^n\mathbb{Z}$-regularity along `zmodTwoPowEquivBitVec n`.
-/
def LowDegreeImpliesCyclicRegularityConjecture : Prop :=
  ∀ ε > 0, ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧
    ∀ (n : ℕ) (g : (Fin n → ZMod 2) → ℝ),
      IsLowDegreeWalshRegular δ k g →
        IsCyclicTwoPowRegular ε (fun z ↦ g (zmodTwoPowEquivBitVec n z))

/-- Definitional unfolding of `LowDegreeImpliesCyclicRegularityConjecture`. -/
theorem lowDegreeImpliesCyclicRegularityConjecture_def :
    LowDegreeImpliesCyclicRegularityConjecture = (∀ ε > 0, ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ (n : ℕ) (g : (Fin n → ZMod 2) → ℝ),
        IsLowDegreeWalshRegular δ k g →
          IsCyclicTwoPowRegular ε (fun z ↦ g (zmodTwoPowEquivBitVec n z))) := by
  rfl

@[simp, grind =] theorem lowDegreeImpliesCyclicRegularityConjecture_iff :
    LowDegreeImpliesCyclicRegularityConjecture ↔ ∀ ε > 0, ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ (n : ℕ) (g : (Fin n → ZMod 2) → ℝ),
        IsLowDegreeWalshRegular δ k g →
          IsCyclicTwoPowRegular ε (fun z ↦ g (zmodTwoPowEquivBitVec n z)) := by
  exact Iff.rfl

/-- Parseval obstruction at full degree: no Boolean function on `Fin n → ZMod 2` can be
$(\delta, n)$-Walsh-regular for $\delta \le 2^{-n/2}$. -/
theorem not_isLowDegreeWalshRegular_of_le_two_rpow {n : ℕ} {δ : ℝ}
    (hδ : δ ≤ (2 : ℝ) ^ (-(n : ℝ) / 2)) (g : (Fin n → ZMod 2) → ℝ) :
    ¬ IsLowDegreeWalshRegular δ n g := by
  intro hg
  have hterm : ∀ γ : Fin n → ZMod 2, (walshFourierCoeff g γ) ^ 2 < ((2 : ℝ) ^ n)⁻¹ := fun γ ↦ by
    have hlt : |walshFourierCoeff g γ| < (2 : ℝ) ^ (-(n : ℝ) / 2) :=
      (hg.2 γ ((hammingNorm_le_card_fintype).trans_eq (Fintype.card_fin n))).trans_le hδ
    have hsq : (walshFourierCoeff g γ) ^ 2 < ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 := by
      nlinarith [abs_lt.mp hlt]
    have hrpow : ((2 : ℝ) ^ (-(n : ℝ) / 2)) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ) / 2)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : -(n : ℝ) / 2 * ((2 : ℕ) : ℝ) = -(n : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rwa [hrpow] at hsq
  have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun γ _ ↦ hterm γ)
  rw [sum_walshFourierCoeff_sq_eq_one hg.1, Finset.sum_const, Finset.card_univ] at hsum
  have hcard : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by simp [ZMod.card]
  rw [nsmul_eq_mul, hcard, mul_inv_cancel₀ (by positivity)] at hsum
  exact lt_irrefl 1 hsum

private lemma norm_one_add_exp_mul_I_div_two (θ : ℝ) :
    ‖(1 + Complex.exp ((θ : ℂ) * Complex.I)) / 2‖ = |Real.cos (θ / 2)| := by
  rw [norm_div, RCLike.norm_ofNat]
  have hexp : (1 : ℂ) + Complex.exp ((θ : ℂ) * Complex.I) =
      ↑(1 + Real.cos θ) + ↑(Real.sin θ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I]; push_cast; ring
  rw [hexp, Complex.norm_add_mul_I]
  have h1 : (1 + Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 2 + 2 * Real.cos θ := by
    have hsc := Real.sin_sq_add_cos_sq θ; linarith
  have h2 : 2 + 2 * Real.cos θ = (2 * Real.cos (θ / 2)) ^ 2 := by
    have hc2 : Real.cos θ = Real.cos (2 * (θ / 2)) := by congr 1; ring
    rw [hc2, Real.cos_two_mul]
    ring
  rw [h1, h2, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

private lemma expect_zmod2_walshChar_mul_exp (a : ZMod 2) (θ : ℝ) :
    (𝔼 b : ZMod 2, ((-1 : ℂ) ^ (a * b).val) * Complex.exp ((b.val : ℂ) * (θ : ℂ) * Complex.I)) =
      if a = 0 then (1 + Complex.exp ((θ : ℂ) * Complex.I)) / 2
      else (1 - Complex.exp ((θ : ℂ) * Complex.I)) / 2 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · simp only [zero_mul, ZMod.val_zero, pow_zero, one_mul, ↓reduceIte]
    rw [Fintype.expect_eq_sum_div_card]
    have hcard : (Fintype.card (ZMod 2) : ℂ) = 2 := by simp [ZMod.card]
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    rw [hcard, huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp only [ZMod.val_zero, Nat.cast_zero, zero_mul, Complex.exp_zero, hv1, Nat.cast_one,
      one_mul]
  · simp only [one_mul, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
    exact expect_zmod2_sign_mul_exp θ

private lemma neg_one_pow_zmod2_sum {ι : Type*} (s : Finset ι) (a : ι → ZMod 2) :
    (-1 : ℝ) ^ (∑ i ∈ s, a i).val = ∏ i ∈ s, (-1 : ℝ) ^ (a i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx, neg_one_pow_zmod2_add, ih]

/-- Exact cosine/sine product factorization of the cyclic $\mathbb{Z}/2^n\mathbb{Z}$-Fourier
coefficient of a Walsh character $(-1)^{\gamma \cdot \beta_n(z)}$. -/
theorem norm_cyclicTwoPowFourierCoeff_walshChar {n : ℕ} (γ : Fin n → ZMod 2)
    (j : ZMod (2 ^ n)) :
    ‖cyclicTwoPowFourierCoeff
        (fun z ↦ (-1 : ℝ) ^ (γ ⬝ᵥ zmodTwoPowEquivBitVec n z).val) j‖ =
      ∏ i : Fin n, if γ i = 0 then
        |Real.cos (Real.pi * (j.val : ℝ) * (2 : ℝ) ^ i.val / (2 : ℝ) ^ n)|
      else
        |Real.sin (Real.pi * (j.val : ℝ) * (2 : ℝ) ^ i.val / (2 : ℝ) ^ n)| := by
  let θ : Fin n → ℝ := fun i ↦ 2 * Real.pi * (j.val : ℝ) * (2 : ℝ) ^ i.val / (2 : ℝ) ^ n
  let h : Fin n → ZMod 2 → ℂ := fun i b ↦
    (-1 : ℂ) ^ (γ i * b).val * Complex.exp ((b.val : ℂ) * (θ i : ℂ) * Complex.I)
  have heq : cyclicTwoPowFourierCoeff
        (fun z ↦ (-1 : ℝ) ^ (γ ⬝ᵥ zmodTwoPowEquivBitVec n z).val) j =
      𝔼 u : Fin n → ZMod 2, ∏ i : Fin n, h i (u i) := by
    rw [cyclicTwoPowFourierCoeff_apply,
      ← Fintype.expect_equiv (zmodTwoPowEquivBitVec n).symm _ _ (fun _ ↦ rfl)]
    refine Finset.expect_congr rfl fun u _ ↦ ?_
    rw [Equiv.apply_symm_apply, val_zmodTwoPowEquivBitVec_symm]
    have hchar : (((-1 : ℝ) ^ (γ ⬝ᵥ u).val : ℝ) : ℂ) =
        ∏ i : Fin n, (-1 : ℂ) ^ (γ i * u i).val := by
      have hdot : (-1 : ℝ) ^ (γ ⬝ᵥ u).val = ∏ i : Fin n, (-1 : ℝ) ^ (γ i * u i).val := by
        simpa [dotProduct] using neg_one_pow_zmod2_sum Finset.univ (fun i ↦ γ i * u i)
      rw [hdot, Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by push_cast; rfl
    have hexp : 2 * ↑Real.pi * Complex.I * (j.val : ℂ) *
        ((∑ i : Fin n, (u i).val * 2 ^ i.val : ℕ) : ℂ) / (2 ^ n : ℂ) =
          ∑ i : Fin n, ((u i).val : ℂ) * (θ i : ℂ) * Complex.I := by
      rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [θ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      push_cast; ring
    rw [hchar, hexp, Complex.exp_sum, ← Finset.prod_mul_distrib]
  rw [heq, expect_prod_zmod2 h]
  simp_rw [h, expect_zmod2_walshChar_mul_exp, norm_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hθ : θ i / 2 = Real.pi * (j.val : ℝ) * (2 : ℝ) ^ i.val / (2 : ℝ) ^ n := by
    simp only [θ]; ring
  split_ifs
  · rw [norm_one_add_exp_mul_I_div_two, hθ]
  · rw [norm_one_sub_exp_mul_I_div_two, hθ]

/-- Exact $\ell^1$ sum of cyclic $\mathbb{Z}/2^n\mathbb{Z}$-Fourier coefficients of all Walsh
characters at frequency `j`. -/
theorem sum_norm_cyclicTwoPowFourierCoeff_walshChar (n : ℕ) (j : ZMod (2 ^ n)) :
    ∑ γ : Fin n → ZMod 2,
        ‖cyclicTwoPowFourierCoeff
          (fun z ↦ (-1 : ℝ) ^ (γ ⬝ᵥ zmodTwoPowEquivBitVec n z).val) j‖ =
      ∏ i : Fin n,
        (|Real.cos (Real.pi * (j.val : ℝ) * (2 : ℝ) ^ i.val / (2 : ℝ) ^ n)| +
          |Real.sin (Real.pi * (j.val : ℝ) * (2 : ℝ) ^ i.val / (2 : ℝ) ^ n)|) := by
  let F : Fin n → ZMod 2 → ℝ := fun i b ↦
    if b = 0 then |Real.cos (Real.pi * (j.val : ℝ) * (2 : ℝ) ^ i.val / (2 : ℝ) ^ n)|
    else |Real.sin (Real.pi * (j.val : ℝ) * (2 : ℝ) ^ i.val / (2 : ℝ) ^ n)|
  have hsum2 : ∀ i : Fin n, ∑ b : ZMod 2, F i b =
      |Real.cos (Real.pi * (j.val : ℝ) * (2 : ℝ) ^ i.val / (2 : ℝ) ^ n)| +
        |Real.sin (Real.pi * (j.val : ℝ) * (2 : ℝ) ^ i.val / (2 : ℝ) ^ n)| := fun i ↦ by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp [F, show (1 : ZMod 2) ≠ 0 by decide]
  calc ∑ γ : Fin n → ZMod 2,
        ‖cyclicTwoPowFourierCoeff
          (fun z ↦ (-1 : ℝ) ^ (γ ⬝ᵥ zmodTwoPowEquivBitVec n z).val) j‖
      = ∑ γ : Fin n → ZMod 2, ∏ i : Fin n, F i (γ i) := by
        refine Finset.sum_congr rfl fun γ _ ↦ norm_cyclicTwoPowFourierCoeff_walshChar γ j
    _ = ∏ i : Fin n, ∑ b : ZMod 2, F i b := (Fintype.prod_sum F).symm
    _ = ∏ i : Fin n,
          (|Real.cos (Real.pi * (j.val : ℝ) * (2 : ℝ) ^ i.val / (2 : ℝ) ^ n)| +
            |Real.sin (Real.pi * (j.val : ℝ) * (2 : ℝ) ^ i.val / (2 : ℝ) ^ n)|) :=
        Finset.prod_congr rfl fun i _ ↦ hsum2 i

private lemma abs_cos_add_abs_sin_le_or_mul_two_mul_le (α : ℝ) :
    |Real.cos α| + |Real.sin α| ≤ (1 + Real.sqrt 3) / 2 ∨
      (|Real.cos α| + |Real.sin α|) * (|Real.cos (2 * α)| + |Real.sin (2 * α)|) ≤
        ((1 + Real.sqrt 3) / 2) ^ 2 := by
  set s3 := Real.sqrt 3
  set b := (1 + s3) / 2
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_le : s3 ≤ 2 := by nlinarith
  have hs3_ge : 1 ≤ s3 := by nlinarith
  have hb_pos : 0 < b := by positivity
  have hb_sq : b ^ 2 = 1 + s3 / 2 := by dsimp [b]; nlinarith
  by_cases h : |Real.cos α| + |Real.sin α| ≤ b
  · exact Or.inl h
  · right
    push Not at h
    set x := |Real.sin (2 * α)|
    set y := |Real.cos (2 * α)|
    have hx_nonneg : 0 ≤ x := abs_nonneg _
    have hy_nonneg : 0 ≤ y := abs_nonneg _
    have hxy_sq : x ^ 2 + y ^ 2 = 1 := by
      simp only [x, y, sq_abs]
      exact Real.sin_sq_add_cos_sq (2 * α)
    have hA_sq : (|Real.cos α| + |Real.sin α|) ^ 2 = 1 + x := by
      have h2sc : 2 * |Real.cos α| * |Real.sin α| = x := by
        rw [show x = |Real.sin (2 * α)| from rfl, Real.sin_two_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring
      have hsc := Real.sin_sq_add_cos_sq α
      nlinarith [sq_abs (Real.cos α), sq_abs (Real.sin α)]
    have h1x_gt : b ^ 2 < 1 + x := by nlinarith
    have hx_gt : s3 / 2 < x := by linarith
    have hx_le : x ≤ 1 := by nlinarith
    have hy_lt : y < 1 / 2 := by nlinarith
    let s := x - s3 / 2
    let t := 1 / 2 - y
    let c := s3 - 1
    let a := b ^ 2
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have hs_le : s ≤ 1 := by dsimp [s]; linarith
    have hc_nonneg : 0 ≤ c := by dsimp [c]; linarith
    have hc_le : c ≤ 1 := by dsimp [c]; linarith
    have ht_ge : s3 * s ≤ t := by
      have hid : (s3 / 2 + s) ^ 2 + (1 / 2 - t) ^ 2 = 1 := by
        have hx_eq : s3 / 2 + s = x := by dsimp [s]; ring
        have hy_eq : 1 / 2 - t = y := by dsimp [t]; ring
        rw [hx_eq, hy_eq]; exact hxy_sq
      nlinarith [sq_nonneg s, sq_nonneg t]
    have hxy_le : y + x ≤ b - c * s := by
      dsimp [b, c, s, t] at *
      linarith
    have hbc : b * c = 1 := by dsimp [b, c]; nlinarith
    have hac2 : a * c ^ 2 = 1 := by
      have : a * c ^ 2 = (b * c) ^ 2 := by dsimp [a]; ring
      rw [this, hbc, one_pow]
    have hpoly : (a + s) * (b - c * s) ^ 2 - a ^ 2 = s * (-a - s + c ^ 2 * s ^ 2) := by
      have h1 : (b - c * s) ^ 2 = a - 2 * s + c ^ 2 * s ^ 2 := by
        have : (b - c * s) ^ 2 = b ^ 2 - 2 * (b * c) * s + c ^ 2 * s ^ 2 := by ring
        rw [this, hbc]; dsimp [a]; ring
      rw [h1]
      have h2 : (a + s) * (a - 2 * s + c ^ 2 * s ^ 2) - a ^ 2 =
          s * (-a + (a * c ^ 2 - 2) * s + c ^ 2 * s ^ 2) := by ring
      rw [h2, hac2]; ring
    have hc2_le : c ^ 2 ≤ 1 := by
      rw [sq]
      exact (mul_le_mul hc_le hc_le hc_nonneg (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul 1)
    have hs2_le : s ^ 2 ≤ s := by
      simpa [sq] using mul_le_mul_of_nonneg_left hs_le hs_pos.le
    have hc2s2_le : c ^ 2 * s ^ 2 ≤ s :=
      (mul_le_mul_of_nonneg_right hc2_le (sq_nonneg s)).trans (by simpa using hs2_le)
    have ha_pos : 0 < a := by positivity
    have hrhs_le : (a + s) * (b - c * s) ^ 2 ≤ a ^ 2 := by
      have hneg : s * (-a - s + c ^ 2 * s ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hs_pos.le (by linarith)
      linarith
    have hprod_sq : ((|Real.cos α| + |Real.sin α|) * (y + x)) ^ 2 ≤ a ^ 2 := by
      rw [mul_pow, hA_sq]
      have h1x_eq : 1 + x = a + s := by dsimp [a, s]; linarith
      rw [h1x_eq]
      have hsq_le : (y + x) ^ 2 ≤ (b - c * s) ^ 2 :=
        by simpa [sq] using mul_self_le_mul_self (add_nonneg hy_nonneg hx_nonneg) hxy_le
      exact (mul_le_mul_of_nonneg_left hsq_le (by linarith)).trans hrhs_le
    exact (abs_le_of_sq_le_sq' (by simpa [x, y, a] using hprod_sq) (by positivity)).2

private lemma abs_cos_add_abs_sin_pi_mul_int_div_two (u : ℤ) :
    |Real.cos (Real.pi * (u : ℝ) / 2)| + |Real.sin (Real.pi * (u : ℝ) / 2)| = 1 := by
  set q : ℤ := u / 2
  have hmod : u % 2 = 0 ∨ u % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have hu : u = 2 * q := by omega
    have harg : Real.pi * (u : ℝ) / 2 = (q : ℝ) * Real.pi := by
      rw [hu]; push_cast; ring
    rw [harg, Real.cos_int_mul_pi, Real.sin_int_mul_pi, abs_zero, add_zero]
    rw [abs_zpow, abs_neg, abs_one, one_zpow]
  · have hu : u = 2 * q + 1 := by omega
    have harg : Real.pi * (u : ℝ) / 2 = (q : ℝ) * Real.pi + Real.pi / 2 := by
      rw [hu]; push_cast; ring
    rw [harg, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_int_mul_pi,
      Real.cos_int_mul_pi, neg_zero, abs_zero, zero_add]
    rw [abs_zpow, abs_neg, abs_one, one_zpow]

/-- Sharp dyadic cosine-plus-sine product inequality: for every integer $u \in \mathbb{Z}$ and
every length $m \in \mathbb{N}$,
$\prod_{k=0}^{m-1} (|\cos(\pi u / 2^{k+1})| + |\sin(\pi u / 2^{k+1})|) \le
((1 + \sqrt{3}) / 2)^m$. -/
theorem prod_abs_cos_add_abs_sin_pi_mul_int_div_two_pow_le (u : ℤ) :
    ∀ m : ℕ, ∏ k ∈ Finset.range m,
        (|Real.cos (Real.pi * (u : ℝ) / (2 : ℝ) ^ (k + 1))| +
          |Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ (k + 1))|) ≤
      ((1 + Real.sqrt 3) / 2) ^ m
  | 0 => by simp
  | 1 => by
    simp only [Finset.range_one, Finset.prod_singleton, zero_add, pow_one]
    rw [abs_cos_add_abs_sin_pi_mul_int_div_two u]
    have h1 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  | m + 2 => by
    let r := (1 + Real.sqrt 3) / 2
    let α := Real.pi * (u : ℝ) / (2 : ℝ) ^ (m + 1 + 1)
    have h2α : 2 * α = Real.pi * (u : ℝ) / (2 : ℝ) ^ (m + 1) := by
      simp only [α, pow_succ]; ring
    rcases abs_cos_add_abs_sin_le_or_mul_two_mul_le α with h1 | h2
    · rw [Finset.prod_range_succ]
      have ih1 := prod_abs_cos_add_abs_sin_pi_mul_int_div_two_pow_le u (m + 1)
      have hmul := mul_le_mul ih1 h1 (by positivity) (by positivity : 0 ≤ r ^ (m + 1))
      refine hmul.trans_eq ?_
      ring
    · rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc]
      have ih0 := prod_abs_cos_add_abs_sin_pi_mul_int_div_two_pow_le u m
      have hpair :
          (|Real.cos (Real.pi * (u : ℝ) / (2 : ℝ) ^ (m + 1))| +
            |Real.sin (Real.pi * (u : ℝ) / (2 : ℝ) ^ (m + 1))|) *
          (|Real.cos α| + |Real.sin α|) ≤ r ^ 2 := by
        rw [← h2α, mul_comm]; exact h2
      have hmul := mul_le_mul ih0 hpair (by positivity) (by positivity : 0 ≤ r ^ m)
      refine hmul.trans_eq ?_
      simp only [r]; ring

/-- Sharp uniform $\ell^1$ bound on the Walsh-to-cyclic Fourier change-of-basis matrix: for every
dimension $n$ and frequency $j \in \mathbb{Z}/2^n\mathbb{Z}$, the sum of moduli of the cyclic
Fourier coefficients of all $2^n$ Walsh characters is at most $((1 + \sqrt{3}) / 2)^n$. -/
theorem sum_norm_cyclicTwoPowFourierCoeff_walshChar_le (n : ℕ) (j : ZMod (2 ^ n)) :
    ∑ γ : Fin n → ZMod 2,
        ‖cyclicTwoPowFourierCoeff
          (fun z ↦ (-1 : ℝ) ^ (γ ⬝ᵥ zmodTwoPowEquivBitVec n z).val) j‖ ≤
      ((1 + Real.sqrt 3) / 2) ^ n := by
  rw [sum_norm_cyclicTwoPowFourierCoeff_walshChar]
  have hreindex : (∏ i : Fin n,
      (|Real.cos (Real.pi * (j.val : ℝ) * (2 : ℝ) ^ i.val / (2 : ℝ) ^ n)| +
        |Real.sin (Real.pi * (j.val : ℝ) * (2 : ℝ) ^ i.val / (2 : ℝ) ^ n)|)) =
        ∏ k ∈ Finset.range n,
          (|Real.cos (Real.pi * ((j.val : ℤ) : ℝ) / (2 : ℝ) ^ (k + 1))| +
            |Real.sin (Real.pi * ((j.val : ℤ) : ℝ) / (2 : ℝ) ^ (k + 1))|) := by
    refine Finset.prod_bij (fun i _ ↦ n - 1 - i.val)
      (fun i _ ↦ Finset.mem_range.mpr (by have := i.isLt; omega))
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega))
      (fun k hk ↦ ⟨⟨n - 1 - k, by rw [Finset.mem_range] at hk; omega⟩, Finset.mem_univ _,
        by rw [Finset.mem_range] at hk; dsimp; omega⟩)
      (fun i _ ↦ ?_)
    have hn : i.val + (n - 1 - i.val + 1) = n := by have := i.isLt; omega
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1 - i.val + 1) * (2 : ℝ) ^ i.val := by
      rw [← pow_add, add_comm, hn]
    have h2i : (2 : ℝ) ^ i.val ≠ 0 := by positivity
    have harg : Real.pi * (j.val : ℝ) * (2 : ℝ) ^ i.val / (2 : ℝ) ^ n =
        Real.pi * ((j.val : ℤ) : ℝ) / (2 : ℝ) ^ (n - 1 - i.val + 1) := by
      rw [hpow, mul_div_mul_right _ _ h2i]; push_cast; rfl
    rw [harg]
  rw [hreindex]
  exact prod_abs_cos_add_abs_sin_pi_mul_int_div_two_pow_le (j.val : ℤ) n

private lemma one_le_abs_cos_add_abs_sin (α : ℝ) : 1 ≤ |Real.cos α| + |Real.sin α| := by
  have hsq : 1 ≤ (|Real.cos α| + |Real.sin α|) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq α
    nlinarith [sq_abs (Real.cos α), sq_abs (Real.sin α),
      mul_nonneg (abs_nonneg (Real.cos α)) (abs_nonneg (Real.sin α))]
  nlinarith [abs_nonneg (Real.cos α), abs_nonneg (Real.sin α)]

/-- Unconditional bounded-dimension transfer: when $n \le k$,
$(\varepsilon / ((1 + \sqrt{3}) / 2)^n, k)$ Walsh–Fourier regularity implies
$\varepsilon$-cyclic $\mathbb{Z}/2^n\mathbb{Z}$-regularity. Because
$(1 + \sqrt{3}) / 2 < \sqrt{2}$, the hypothesis threshold can exceed the Parseval barrier
$2^{-n/2}$ while $\varepsilon$ decays exponentially as $((1 + \sqrt{3}) / (2\sqrt{2}))^n \to 0$.
-/
theorem isCyclicTwoPowRegular_of_isLowDegreeWalshRegular_of_le {n k : ℕ} {ε : ℝ}
    (hnk : n ≤ k) {g : (Fin n → ZMod 2) → ℝ}
    (hg : IsLowDegreeWalshRegular (ε / ((1 + Real.sqrt 3) / 2) ^ n) k g) :
    IsCyclicTwoPowRegular ε (fun z ↦ g (zmodTwoPowEquivBitVec n z)) := by
  set r := (1 + Real.sqrt 3) / 2
  set δ := ε / r ^ n
  have hr_pos : 0 < r := by positivity
  have hδ_pos : 0 < δ := by
    have h0 : |walshFourierCoeff g 0| < δ :=
      hg.2 0 (by simp)
    exact lt_of_le_of_lt (abs_nonneg _) h0
  refine ⟨fun z ↦ hg.1 _, fun j _ ↦ ?_⟩
  have hexpand : cyclicTwoPowFourierCoeff (fun z ↦ g (zmodTwoPowEquivBitVec n z)) j =
      ∑ γ : Fin n → ZMod 2, (walshFourierCoeff g γ : ℂ) *
        cyclicTwoPowFourierCoeff
          (fun z ↦ (-1 : ℝ) ^ (γ ⬝ᵥ zmodTwoPowEquivBitVec n z).val) j := by
    simp only [cyclicTwoPowFourierCoeff_apply, Fintype.expect_eq_sum_div_card]
    have hpt : ∀ z : ZMod (2 ^ n), (g (zmodTwoPowEquivBitVec n z) : ℂ) =
        ∑ γ : Fin n → ZMod 2, (walshFourierCoeff g γ : ℂ) *
          ((-1 : ℝ) ^ (γ ⬝ᵥ zmodTwoPowEquivBitVec n z).val : ℂ) := fun z ↦ by
      rw [← sum_walshFourierCoeff_mul_char g (zmodTwoPowEquivBitVec n z)]
      push_cast; rfl
    simp_rw [hpt, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [mul_div_assoc', Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun z _ ↦ by push_cast; ring
  rw [hexpand]
  have hsum_ge : 1 ≤ ∑ γ : Fin n → ZMod 2,
      ‖cyclicTwoPowFourierCoeff
        (fun z ↦ (-1 : ℝ) ^ (γ ⬝ᵥ zmodTwoPowEquivBitVec n z).val) j‖ := by
    rw [sum_norm_cyclicTwoPowFourierCoeff_walshChar]
    have hprod_ge : ∀ s : Finset (Fin n),
        1 ≤ ∏ i ∈ s,
          (|Real.cos (Real.pi * (j.val : ℝ) * (2 : ℝ) ^ i.val / (2 : ℝ) ^ n)| +
            |Real.sin (Real.pi * (j.val : ℝ) * (2 : ℝ) ^ i.val / (2 : ℝ) ^ n)|) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.prod_insert hx]
        exact one_le_mul_of_one_le_of_one_le (one_le_abs_cos_add_abs_sin _) ih
    exact hprod_ge Finset.univ
  have hex_pos : ∃ γ₀ ∈ (Finset.univ : Finset (Fin n → ZMod 2)),
      0 < ‖cyclicTwoPowFourierCoeff
        (fun z ↦ (-1 : ℝ) ^ (γ₀ ⬝ᵥ zmodTwoPowEquivBitVec n z).val) j‖ := by
    by_contra hnone
    push Not at hnone
    have hle0 : ∑ γ : Fin n → ZMod 2,
        ‖cyclicTwoPowFourierCoeff
          (fun z ↦ (-1 : ℝ) ^ (γ ⬝ᵥ zmodTwoPowEquivBitVec n z).val) j‖ ≤ 0 :=
      Finset.sum_nonpos fun γ hγ ↦ hnone γ hγ
    linarith
  obtain ⟨γ₀, hγ₀_mem, hγ₀_pos⟩ := hex_pos
  have hcoeff : ∀ γ : Fin n → ZMod 2, |walshFourierCoeff g γ| < δ := fun γ ↦
    hg.2 γ ((hammingNorm_le_card_fintype).trans (by rw [Fintype.card_fin]; exact hnk))
  have hsum_lt :
      ∑ γ : Fin n → ZMod 2, ‖(walshFourierCoeff g γ : ℂ) *
          cyclicTwoPowFourierCoeff
            (fun z ↦ (-1 : ℝ) ^ (γ ⬝ᵥ zmodTwoPowEquivBitVec n z).val) j‖ <
        ∑ γ : Fin n → ZMod 2, δ *
          ‖cyclicTwoPowFourierCoeff
            (fun z ↦ (-1 : ℝ) ^ (γ ⬝ᵥ zmodTwoPowEquivBitVec n z).val) j‖ := by
    refine Finset.sum_lt_sum (fun γ _ ↦ ?_) ⟨γ₀, hγ₀_mem, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hcoeff γ).le (norm_nonneg _)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_lt_mul_of_pos_right (hcoeff γ₀) hγ₀_pos
  calc ‖∑ γ : Fin n → ZMod 2, (walshFourierCoeff g γ : ℂ) *
          cyclicTwoPowFourierCoeff
            (fun z ↦ (-1 : ℝ) ^ (γ ⬝ᵥ zmodTwoPowEquivBitVec n z).val) j‖
      ≤ ∑ γ : Fin n → ZMod 2, ‖(walshFourierCoeff g γ : ℂ) *
          cyclicTwoPowFourierCoeff
            (fun z ↦ (-1 : ℝ) ^ (γ ⬝ᵥ zmodTwoPowEquivBitVec n z).val) j‖ := norm_sum_le _ _
    _ < ∑ γ : Fin n → ZMod 2, δ *
          ‖cyclicTwoPowFourierCoeff
            (fun z ↦ (-1 : ℝ) ^ (γ ⬝ᵥ zmodTwoPowEquivBitVec n z).val) j‖ := hsum_lt
    _ = δ * ∑ γ : Fin n → ZMod 2,
          ‖cyclicTwoPowFourierCoeff
            (fun z ↦ (-1 : ℝ) ^ (γ ⬝ᵥ zmodTwoPowEquivBitVec n z).val) j‖ :=
        (Finset.mul_sum ..).symm
    _ ≤ δ * r ^ n :=
        mul_le_mul_of_nonneg_left (sum_norm_cyclicTwoPowFourierCoeff_walshChar_le n j) hδ_pos.le
    _ = ε := div_mul_cancel₀ ε (by positivity)

private def equivPairBitVec (m : ℕ) : (Fin (2 * m) → ZMod 2) ≃ (Fin m → ZMod 2 × ZMod 2) where
  toFun x i := (x ⟨2 * i.val, by omega⟩, x ⟨2 * i.val + 1, by omega⟩)
  invFun p j :=
    if j.val % 2 = 0 then (p ⟨j.val / 2, by omega⟩).1 else (p ⟨j.val / 2, by omega⟩).2
  left_inv x := by
    ext j; dsimp
    split_ifs with h
    · congr 1; apply Fin.ext; dsimp; omega
    · congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    ext i <;> dsimp
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim)]
      congr 2; apply Fin.ext; dsimp; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      congr 2; apply Fin.ext; dsimp; omega

private lemma expect_prod_zmod2_pair {m : ℕ} (h : Fin m → ZMod 2 × ZMod 2 → ℝ) :
    (𝔼 p : Fin m → ZMod 2 × ZMod 2, ∏ i : Fin m, h i (p i)) =
      ∏ i : Fin m, 𝔼 q : ZMod 2 × ZMod 2, h i q := by
  simp only [Fintype.expect_eq_sum_div_card, Finset.prod_div_distrib]
  have hcard4 : (Fintype.card (ZMod 2 × ZMod 2) : ℝ) = 4 := by simp [ZMod.card]
  have hcardPi : (Fintype.card (Fin m → ZMod 2 × ZMod 2) : ℝ) = 4 ^ m := by simp [ZMod.card]
  rw [hcardPi, hcard4, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Fintype.prod_sum]

private lemma abs_expect_bent_pair (a b : ZMod 2) :
    |𝔼 q : ZMod 2 × ZMod 2, (-1 : ℝ) ^ (q.1 * q.2 + a * q.1 + b * q.2).val| = 1 / 2 := by
  rw [Fintype.expect_eq_sum_div_card]
  have hcard : (Fintype.card (ZMod 2 × ZMod 2) : ℝ) = 4 := by simp [ZMod.card]
  rw [hcard]
  have huniv : (Finset.univ : Finset (ZMod 2 × ZMod 2)) =
      {(0, 0), (0, 1), (1, 0), (1, 1)} := by decide
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rw [huniv]
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [Finset.sum_insert, hv1, h11] <;> norm_num

private lemma sum_fin_two_mul {m : ℕ} (f : Fin (2 * m) → ZMod 2) :
    ∑ j : Fin (2 * m), f j =
      ∑ i : Fin m, (f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩) := by
  let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
    { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun j ↦ (⟨j.val / 2, by omega⟩, ⟨j.val % 2, by omega⟩)
      left_inv := fun ⟨i, b⟩ ↦ by ext <;> dsimp <;> omega
      right_inv := fun j ↦ by ext; dsimp; omega }
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  rfl

/-- Non-vacuity and exponential non-triviality of
`isCyclicTwoPowRegular_of_isLowDegreeWalshRegular_of_le`: for every $m \in \mathbb{N}$ and every
$\varepsilon > ((2 + \sqrt{3}) / 4)^m$, the inner-product bent function on
`Fin (2 * m) → ZMod 2` satisfies
`IsLowDegreeWalshRegular (ε / ((1 + Real.sqrt 3) / 2) ^ (2 * m)) (2 * m) g` and hence transfers
to an $\varepsilon$-cyclic-regular function on `ZMod (2 ^ (2 * m))`. Since
$(2 + \sqrt{3}) / 4 < 1$, this yields non-trivial $\varepsilon < 1$ instances in every positive
even dimension $2m$ with $\varepsilon$ decaying exponentially in $m$. -/
theorem exists_isLowDegreeWalshRegular_transfer_witness (m : ℕ) {ε : ℝ}
    (hε : ((2 + Real.sqrt 3) / 4) ^ m < ε) :
    ∃ g : (Fin (2 * m) → ZMod 2) → ℝ,
      IsLowDegreeWalshRegular (ε / ((1 + Real.sqrt 3) / 2) ^ (2 * m)) (2 * m) g ∧
        IsCyclicTwoPowRegular ε (fun z ↦ g (zmodTwoPowEquivBitVec (2 * m) z)) := by
  let g : (Fin (2 * m) → ZMod 2) → ℝ := fun x ↦
    ∏ i : Fin m, (-1 : ℝ) ^ (x ⟨2 * i.val, by omega⟩ * x ⟨2 * i.val + 1, by omega⟩).val
  have hg_pm : ∀ x, g x = 1 ∨ g x = -1 := fun x ↦ by
    dsimp [g]
    rw [Finset.prod_pow_eq_pow_sum]
    exact neg_one_pow_eq_or ℝ _
  have hg_walsh : ∀ γ : Fin (2 * m) → ZMod 2, |walshFourierCoeff g γ| = (1 / 2 : ℝ) ^ m := by
    intro γ
    let h : Fin m → ZMod 2 × ZMod 2 → ℝ := fun i q ↦
      (-1 : ℝ) ^ (q.1 * q.2 + γ ⟨2 * i.val, by omega⟩ * q.1 +
        γ ⟨2 * i.val + 1, by omega⟩ * q.2).val
    have heq : walshFourierCoeff g γ = 𝔼 p : Fin m → ZMod 2 × ZMod 2, ∏ i : Fin m, h i (p i) := by
      rw [walshFourierCoeff_apply,
        ← Fintype.expect_equiv (equivPairBitVec m).symm _ _ (fun _ ↦ rfl)]
      refine Finset.expect_congr rfl fun p _ ↦ ?_
      have hdot : γ ⬝ᵥ (equivPairBitVec m).symm p =
          ∑ i : Fin m, (γ ⟨2 * i.val, by omega⟩ * (p i).1 +
            γ ⟨2 * i.val + 1, by omega⟩ * (p i).2) := by
        rw [dotProduct, sum_fin_two_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hp1 : (equivPairBitVec m).symm p ⟨2 * i.val, by omega⟩ = (p i).1 := by
          have := congrFun ((equivPairBitVec m).apply_symm_apply p) i
          exact congrArg Prod.fst this
        have hp2 : (equivPairBitVec m).symm p ⟨2 * i.val + 1, by omega⟩ = (p i).2 := by
          have := congrFun ((equivPairBitVec m).apply_symm_apply p) i
          exact congrArg Prod.snd this
        rw [hp1, hp2]
      have hg_eval : g ((equivPairBitVec m).symm p) =
          ∏ i : Fin m, (-1 : ℝ) ^ ((p i).1 * (p i).2).val := by
        dsimp [g]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hp1 : (equivPairBitVec m).symm p ⟨2 * i.val, by omega⟩ = (p i).1 := by
          have := congrFun ((equivPairBitVec m).apply_symm_apply p) i
          exact congrArg Prod.fst this
        have hp2 : (equivPairBitVec m).symm p ⟨2 * i.val + 1, by omega⟩ = (p i).2 := by
          have := congrFun ((equivPairBitVec m).apply_symm_apply p) i
          exact congrArg Prod.snd this
        rw [hp1, hp2]
      rw [hg_eval, hdot, neg_one_pow_zmod2_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← neg_one_pow_zmod2_add]
      congr 2; ring
    rw [heq, expect_prod_zmod2_pair h, Finset.abs_prod]
    have hterm : ∀ i : Fin m, |𝔼 q : ZMod 2 × ZMod 2, h i q| = 1 / 2 := fun i ↦
      abs_expect_bent_pair (γ ⟨2 * i.val, by omega⟩) (γ ⟨2 * i.val + 1, by omega⟩)
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hreg : IsLowDegreeWalshRegular (ε / ((1 + Real.sqrt 3) / 2) ^ (2 * m)) (2 * m) g := by
    refine ⟨hg_pm, fun γ _ ↦ ?_⟩
    rw [hg_walsh γ, lt_div_iff₀ (by positivity)]
    have hsq : ((1 + Real.sqrt 3) / 2) ^ 2 = (2 + Real.sqrt 3) / 2 := by
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hpow : ((1 + Real.sqrt 3) / 2) ^ (2 * m) = ((2 + Real.sqrt 3) / 2) ^ m := by
      rw [pow_mul, hsq]
    rw [hpow, ← mul_pow]
    have hmul : (1 / 2 : ℝ) * ((2 + Real.sqrt 3) / 2) = (2 + Real.sqrt 3) / 4 := by ring
    rwa [hmul]
  exact ⟨g, hreg, isCyclicTwoPowRegular_of_isLowDegreeWalshRegular_of_le le_rfl hreg⟩

/-- Under `LowDegreeImpliesCyclicRegularityConjecture`, any degree above the threshold $k_0$ also
transfers $(\delta, k)$-Walsh regularity to $\varepsilon$-cyclic regularity. -/
theorem LowDegreeImpliesCyclicRegularityConjecture.of_deg_ge
    (hconj : LowDegreeImpliesCyclicRegularityConjecture) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k₀ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ ⦃k : ℕ⦄, k₀ ≤ k → ∀ (n : ℕ) (g : (Fin n → ZMod 2) → ℝ),
      IsLowDegreeWalshRegular δ k g →
        IsCyclicTwoPowRegular ε (fun z ↦ g (zmodTwoPowEquivBitVec n z)) := by
  obtain ⟨k₀, δ, hδ, h⟩ := hconj ε hε
  exact ⟨k₀, δ, hδ, fun _ hk n g hg ↦ h n g (hg.mono_deg hk)⟩

end BooleanFunction
