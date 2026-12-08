module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Content

import CslibFrontier.Foundations.Data.ZMod.PolynomialRoots
import Mathlib.Algebra.Polynomial.Taylor
import TauCeti.Algebra.Polynomial.MapZMod
import TauCeti.Data.ZMod.Count

/-!
# Prime-Power Polynomial Congruence Root Bounds

This module formalizes Stewart--Konyagin upper bounds on the number of solutions to univariate
polynomial congruences modulo prime powers `p ^ n`. Given `f : ℤ[X]` primitive modulo a prime `p`
(`Polynomial.isPrimitiveModPrime`), we define the total root finset `Polynomial.congrRootsFinset`
in `ZMod (p ^ n)`, the residue-fiber finset `Polynomial.congrRootsOverFinset` lying over
`r : ZMod p`, and the unit root finset `Polynomial.unitCongrRootsFinset` in `(ZMod (p ^ n))ˣ`.

Using a coefficient-content extraction on the Taylor-shifted polynomial
`f(r₀ + p X) = p ^ l * g(X)` (`Polynomial.exists_taylorShift_content_decomp`), strong induction on
`n` yields the sharp multiplicity-weighted fiber bound
`#(f.congrRootsOverFinset p n r) ≤ m * p ^ (n - ⌈n / m⌉₊)` where `m = rootMultiplicity r (f mod p)`,
together with the factor-free cases `m = 1` (`≤ 1`) and `n ≤ m` (`≤ p ^ (n - 1)`), the concrete
`p = 2, n = 3` counterexample `f(X) = X * (X - 2)` showing the factor `m` cannot be omitted when
`m ≥ 2`, the sharp multiplicity-sum bound, the unconditional degree-`d` bound
`#(f.congrRootsFinset p n) ≤ d * p ^ (n - ⌈n / d⌉₊) ≤ d * (p ^ n) ^ (1 - 1 / d)`, and the unit and
Laurent-polynomial specializations modulo `p ^ n`.

## Main declarations

- `Polynomial.congrRootsFinset`, `Polynomial.congrRootsOverFinset`,
  `Polynomial.unitCongrRootsFinset`, `Polynomial.isPrimitiveModPrime`: congruence root finsets
  modulo `p ^ n` and modulo-`p` primitivity.
- `Nat.ceil_natCast_div_eq`: exact identity `⌈(n : ℝ) / d⌉₊ = (n + d - 1) / d` for `0 < d`.
- `ZMod.card_filter_val_cast_prime_pow`: prime-power reduction fiber cardinality lifting.
- `Polynomial.exists_taylorShift_content_decomp`: Taylor-shift content decomposition
  `f(r₀ + p X) = p ^ l * g(X)` with `1 ≤ l ≤ m` and `natDegree (g mod p) ≤ l`.
- `Polynomial.card_congrRootsOverFinset_le`,
  `Polynomial.card_congrRootsOverFinset_le_pow_of_eq_one`,
  `Polynomial.card_congrRootsOverFinset_le_pow_of_le`,
  `Polynomial.exists_counterexample_propA1_literal`: sharp multiplicity-weighted fiber bound,
  factor-free special cases, and `X * (X - 2)` witness.
- `Polynomial.card_congrRootsFinset_le_sum_rootMultiplicity`,
  `Polynomial.card_congrRootsFinset_le_sum_rootMultiplicity_natDiv`,
  `Polynomial.card_congrRootsFinset_le_mul_pow`,
  `Polynomial.card_congrRootsFinset_le_natDegree_mul_pow`,
  `Polynomial.card_congrRootsFinset_le_mul_rpow`,
  `Polynomial.card_congrRootsFinset_le_natDegree_mul_rpow`: total prime-power root bounds.
- `Polynomial.card_unitCongrRootsFinset_le`, `Polynomial.card_unitCongrRootsFinset_le_rpow`,
  `Polynomial.filter_laurent_eval₂_eq_unitCongrRootsFinset`,
  `Polynomial.card_laurentUnitRoots_le`, `Polynomial.card_laurentUnitRoots_le_rpow`: unit and
  univariate Laurent-polynomial root bounds.
-/

@[expose] public section

open scoped Finset

section CongruenceRootFinsets

namespace Polynomial

/-- The finite set of roots of `f : Polynomial ℤ` in `ZMod (p ^ n)`. -/
noncomputable def congrRootsFinset (f : ℤ[X]) (p n : ℕ) [NeZero (p ^ n)] :
    Finset (ZMod (p ^ n)) :=
  Finset.univ.filter fun x ↦ aeval x f = 0

/-- Unfolding identity for `Polynomial.congrRootsFinset`. -/
lemma congrRootsFinset_def (f : ℤ[X]) (p n : ℕ) [NeZero (p ^ n)] :
    f.congrRootsFinset p n = Finset.univ.filter fun x ↦ aeval x f = 0 :=
  rfl

@[simp, grind =]
lemma mem_congrRootsFinset_iff {f : ℤ[X]} {p n : ℕ} [NeZero (p ^ n)] {x : ZMod (p ^ n)} :
    x ∈ f.congrRootsFinset p n ↔ aeval x f = 0 := by
  simp [congrRootsFinset]

/-- At exponent `0`, `ZMod (p ^ 0) = ZMod 1` has at most one root of `f`. -/
lemma card_congrRootsFinset_zero (f : ℤ[X]) (p : ℕ) [NeZero (p ^ 0)] :
    #(f.congrRootsFinset p 0) ≤ 1 := by
  simpa using (Finset.card_le_univ (f.congrRootsFinset p 0)).trans (by simp)

/-- For `n ≥ 1`, the finite set of roots of `f : Polynomial ℤ` in `ZMod (p ^ n)` whose reduction
modulo `p` equals `r : ZMod p` (defined as `∅` at `n = 0`). -/
noncomputable def congrRootsOverFinset (f : ℤ[X]) (p n : ℕ) [NeZero p] (r : ZMod p) :
    Finset (ZMod (p ^ n)) :=
  if hn : n = 0 then ∅
  else (f.congrRootsFinset p n).filter fun x ↦
    ZMod.castHom (dvd_pow_self p hn) (ZMod p) x = r

/-- Unfolding identity for `Polynomial.congrRootsOverFinset`. -/
lemma congrRootsOverFinset_def (f : ℤ[X]) (p n : ℕ) [NeZero p] (r : ZMod p) :
    f.congrRootsOverFinset p n r =
      if hn : n = 0 then ∅
      else (f.congrRootsFinset p n).filter fun x ↦
        ZMod.castHom (dvd_pow_self p hn) (ZMod p) x = r :=
  rfl

@[simp, grind =]
lemma congrRootsOverFinset_zero (f : ℤ[X]) (p : ℕ) [NeZero p] (r : ZMod p) :
    f.congrRootsOverFinset p 0 r = ∅ := by
  simp [congrRootsOverFinset]

lemma mem_congrRootsOverFinset_iff {f : ℤ[X]} {p n : ℕ} [NeZero p] (hn : n ≠ 0)
    {r : ZMod p} {x : ZMod (p ^ n)} :
    x ∈ f.congrRootsOverFinset p n r ↔
      aeval x f = 0 ∧ ZMod.castHom (dvd_pow_self p hn) (ZMod p) x = r := by
  rw [congrRootsOverFinset]
  split_ifs with h
  · exact absurd h hn
  · simp only [Finset.mem_filter, mem_congrRootsFinset_iff]

@[simp, grind =]
lemma mem_congrRootsOverFinset_succ {f : ℤ[X]} {p n : ℕ} [NeZero p]
    {r : ZMod p} {x : ZMod (p ^ (n + 1))} :
    x ∈ f.congrRootsOverFinset p (n + 1) r ↔
      aeval x f = 0 ∧ ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p) x = r :=
  mem_congrRootsOverFinset_iff n.succ_ne_zero

/-- The finite set of unit roots of `f : Polynomial ℤ` in `(ZMod (p ^ n))ˣ`. -/
noncomputable def unitCongrRootsFinset (f : ℤ[X]) (p n : ℕ) [NeZero (p ^ n)] :
    Finset (ZMod (p ^ n))ˣ :=
  Finset.univ.filter fun u : (ZMod (p ^ n))ˣ ↦ aeval (u : ZMod (p ^ n)) f = 0

/-- Unfolding identity for `Polynomial.unitCongrRootsFinset`. -/
lemma unitCongrRootsFinset_def (f : ℤ[X]) (p n : ℕ) [NeZero (p ^ n)] :
    f.unitCongrRootsFinset p n =
      Finset.univ.filter fun u : (ZMod (p ^ n))ˣ ↦ aeval (u : ZMod (p ^ n)) f = 0 :=
  rfl

@[simp, grind =]
lemma mem_unitCongrRootsFinset_iff {f : ℤ[X]} {p n : ℕ} [NeZero (p ^ n)]
    {u : (ZMod (p ^ n))ˣ} :
    u ∈ f.unitCongrRootsFinset p n ↔ aeval (u : ZMod (p ^ n)) f = 0 := by
  simp [unitCongrRootsFinset]

/-- Every unit root of `f` in `(ZMod (p ^ n))ˣ` injects into `f.congrRootsFinset p n`. -/
lemma card_unitCongrRootsFinset_le_card_congrRootsFinset (f : ℤ[X]) (p n : ℕ)
    [NeZero (p ^ n)] :
    #(f.unitCongrRootsFinset p n) ≤ #(f.congrRootsFinset p n) := by
  refine Finset.card_le_card_of_injOn Units.val (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ Units.ext h)
  simp only [Finset.mem_coe, mem_unitCongrRootsFinset_iff] at hu
  simp [hu]

/-- An integer polynomial `f : ℤ[X]` is primitive modulo `p` when its reduction to `(ZMod p)[X]`
is nonzero, equivalently when `p` does not divide `f.content`. -/
def isPrimitiveModPrime (f : ℤ[X]) (p : ℕ) : Prop :=
  f.map (Int.castRingHom (ZMod p)) ≠ 0

/-- Unfolding characterization of `Polynomial.isPrimitiveModPrime`. -/
lemma isPrimitiveModPrime_def (f : ℤ[X]) (p : ℕ) :
    f.isPrimitiveModPrime p ↔ f.map (Int.castRingHom (ZMod p)) ≠ 0 :=
  Iff.rfl

/-- `f.isPrimitiveModPrime p` holds iff `C (p : ℤ)` does not divide `f` in `ℤ[X]`. -/
lemma isPrimitiveModPrime_iff_not_C_dvd (f : ℤ[X]) (p : ℕ) :
    f.isPrimitiveModPrime p ↔ ¬ C (p : ℤ) ∣ f := by
  simp only [isPrimitiveModPrime, ne_eq, map_intCastRingHom_zmod_eq_zero_iff, C_eq_natCast]

/-- `f.isPrimitiveModPrime p` holds iff `(p : ℤ)` does not divide `f.content`. -/
lemma isPrimitiveModPrime_iff_not_dvd_content (f : ℤ[X]) (p : ℕ) :
    f.isPrimitiveModPrime p ↔ ¬ ((p : ℤ) ∣ f.content) := by
  rw [isPrimitiveModPrime_iff_not_C_dvd, dvd_content_iff_C_dvd]

/-- `f.isPrimitiveModPrime p` holds iff some coefficient of `f` is not divisible by `(p : ℤ)`. -/
lemma isPrimitiveModPrime_iff_exists_not_dvd_coeff (f : ℤ[X]) (p : ℕ) :
    f.isPrimitiveModPrime p ↔ ∃ k, ¬ ((p : ℤ) ∣ f.coeff k) := by
  rw [isPrimitiveModPrime_iff_not_C_dvd, C_dvd_iff_dvd_coeff, not_forall]

/-- If `(p : ℤ)` does not divide the `k`-th coefficient of `f`, then `f.isPrimitiveModPrime p`. -/
lemma isPrimitiveModPrime_of_not_dvd_coeff {f : ℤ[X]} {p k : ℕ}
    (h : ¬ ((p : ℤ) ∣ f.coeff k)) : f.isPrimitiveModPrime p :=
  (isPrimitiveModPrime_iff_exists_not_dvd_coeff f p).mpr ⟨k, h⟩

/-- If `(p : ℤ)` does not divide `f.leadingCoeff`, then `f.isPrimitiveModPrime p`. -/
lemma isPrimitiveModPrime_of_not_dvd_leadingCoeff {f : ℤ[X]} {p : ℕ}
    (h : ¬ ((p : ℤ) ∣ f.leadingCoeff)) : f.isPrimitiveModPrime p :=
  isPrimitiveModPrime_of_not_dvd_coeff h

/-- Positive non-vacuity witness for `Polynomial.isPrimitiveModPrime`: for `p > 1`,
`X * (X - C 2)` is primitive modulo `p`. -/
lemma exists_isPrimitiveModPrime {p : ℕ} (hp : 1 < p) :
    ∃ f : ℤ[X], f.isPrimitiveModPrime p := by
  refine ⟨X * (X - C 2), isPrimitiveModPrime_of_not_dvd_coeff (k := 2) ?_⟩
  have hcoeff : (X * (X - C (2 : ℤ))).coeff 2 = 1 := by
    rw [show X * (X - C (2 : ℤ)) = X ^ 2 - C 2 * X by ring]
    simp [coeff_X_pow, coeff_X]
  rw [hcoeff]
  exact mt (fun h ↦ Int.le_of_dvd zero_lt_one h) (by omega)

/-- Negative non-vacuity witness for `Polynomial.isPrimitiveModPrime`: for `p ≠ 0`,
`C (p : ℤ) * X` is nonzero and fails to be primitive modulo `p`. -/
lemma exists_not_isPrimitiveModPrime {p : ℕ} (hp : p ≠ 0) :
    ∃ f : ℤ[X], f ≠ 0 ∧ ¬ f.isPrimitiveModPrime p :=
  ⟨C (p : ℤ) * X, mul_ne_zero (C_ne_zero.mpr (Int.natCast_ne_zero.mpr hp)) X_ne_zero, by
    rw [isPrimitiveModPrime_iff_not_C_dvd, not_not]; exact dvd_mul_right _ _⟩

end Polynomial

end CongruenceRootFinsets

section CeilingAndFiberCount

namespace Nat

/-- For `d > 0`, the real ceiling `⌈(n : ℝ) / (d : ℝ)⌉₊` equals `(n + d - 1) / d` in `ℕ`. -/
theorem ceil_natCast_div_eq {n d : ℕ} (hd : 0 < d) :
    ⌈(n : ℝ) / (d : ℝ)⌉₊ = (n + d - 1) / d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hiff : ∀ k : ℕ, ⌈(n : ℝ) / (d : ℝ)⌉₊ ≤ k ↔ (n + d - 1) / d ≤ k := fun k ↦ by
    rw [Nat.ceil_le, div_le_iff₀ hd_pos, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
    have hmul : (n : ℝ) ≤ (k : ℝ) * d ↔ n ≤ k * d := by exact_mod_cast Iff.rfl
    rw [hmul]
    omega
  exact Nat.le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

end Nat

private lemma nat_ceil_div_le_self (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ⌈(n : ℝ) / (d : ℝ)⌉₊ ≤ n :=
  Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hd))

private lemma nat_ceil_div_eq_one_of_le {n d : ℕ} (hn : 1 ≤ n) (hnd : n ≤ d) :
    ⌈(n : ℝ) / (d : ℝ)⌉₊ = 1 := by
  rw [Nat.ceil_natCast_div_eq (by omega)]
  exact Nat.le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)))
    ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))

private lemma nat_ceil_div_anti (n : ℕ) {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (h : d₁ ≤ d₂) :
    ⌈(n : ℝ) / (d₂ : ℝ)⌉₊ ≤ ⌈(n : ℝ) / (d₁ : ℝ)⌉₊ :=
  Nat.ceil_mono
    (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by exact_mod_cast h))

private lemma nat_ceil_div_step {n l m : ℕ} (hl1 : 1 ≤ l) (hlm : l ≤ m) (hmn : m < n) :
    (l - 1) + ((n - l) - ⌈((n - l : ℕ) : ℝ) / (m : ℝ)⌉₊) ≤ n - ⌈(n : ℝ) / (m : ℝ)⌉₊ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hceil_step : ⌈(n : ℝ) / (m : ℝ)⌉₊ ≤ ⌈((n - l : ℕ) : ℝ) / (m : ℝ)⌉₊ + 1 := by
    rw [Nat.ceil_le, Nat.cast_add, Nat.cast_one]
    have h1 : ((n - l : ℕ) : ℝ) / m ≤ ⌈((n - l : ℕ) : ℝ) / m⌉₊ := Nat.le_ceil _
    have h2 : (l : ℝ) / m ≤ 1 := (div_le_one hm0).mpr (by exact_mod_cast hlm)
    have hn_eq : (n : ℝ) = ((n - l : ℕ) : ℝ) + (l : ℝ) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
    rw [hn_eq, add_div]; linarith
  have hle1 := nat_ceil_div_le_self (n - l) (by omega : 1 ≤ m)
  have hle2 := nat_ceil_div_le_self n (by omega : 1 ≤ m)
  omega

private lemma nat_pow_sub_ceil_le_rpow {p n d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d) :
    (p ^ (n - ⌈(n : ℝ) / (d : ℝ)⌉₊) : ℝ) ≤ ((p ^ n : ℝ) ^ ((1 : ℝ) - 1 / (d : ℝ))) := by
  have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hd_pos : (0 : ℝ) < d := by positivity
  have hexp : ((n - ⌈(n : ℝ) / (d : ℝ)⌉₊ : ℕ) : ℝ) ≤ (n : ℝ) * ((1 : ℝ) - 1 / (d : ℝ)) := by
    rw [Nat.cast_sub (nat_ceil_div_le_self n hd)]
    have hceil : (n : ℝ) / (d : ℝ) ≤ ⌈(n : ℝ) / (d : ℝ)⌉₊ := Nat.le_ceil _
    nlinarith [show (n : ℝ) * (1 - 1 / (d : ℝ)) = (n : ℝ) - (n : ℝ) / (d : ℝ) by ring]
  calc
    (p ^ (n - ⌈(n : ℝ) / (d : ℝ)⌉₊) : ℝ)
        = (p : ℝ) ^ ((n - ⌈(n : ℝ) / (d : ℝ)⌉₊ : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ (p : ℝ) ^ ((n : ℝ) * ((1 : ℝ) - 1 / (d : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le hp_ge1 hexp
    _ = ((p : ℝ) ^ (n : ℝ)) ^ ((1 : ℝ) - 1 / (d : ℝ)) := Real.rpow_mul (by positivity) _ _
    _ = ((p ^ n : ℝ) ^ ((1 : ℝ) - 1 / (d : ℝ))) := by rw [Real.rpow_natCast]

namespace ZMod

/-- Lifting a predicate `Q` from `ZMod (p ^ b)` to `ZMod (p ^ a)` for `b ≤ a` multiplies the
solution count by `p ^ (a - b)`. -/
theorem card_filter_val_cast_prime_pow {p a b : ℕ} [NeZero p] (hba : b ≤ a)
    (Q : ZMod (p ^ b) → Prop) [DecidablePred Q] :
    #{x : ZMod (p ^ a) | Q (x.val : ZMod (p ^ b))} =
      p ^ (a - b) * #{y : ZMod (p ^ b) | Q y} := by
  have hmul := ZMod.mul_card_filter_natCast_val (pow_dvd_pow p hba) Q
  have hpow : p ^ a = p ^ b * p ^ (a - b) := by rw [← pow_add, Nat.add_sub_of_le hba]
  have hmul' : p ^ b * #{x : ZMod (p ^ a) | Q (x.val : ZMod (p ^ b))} =
      p ^ b * (p ^ (a - b) * #{y : ZMod (p ^ b) | Q y}) := by
    rw [hmul]; conv_lhs => rw [hpow, mul_assoc]
  exact Nat.mul_left_cancel (pow_pos (NeZero.pos p) b) hmul'

end ZMod

end CeilingAndFiberCount

section TaylorShiftDecomposition

namespace Polynomial

private lemma coeff_comp_C_mul_X (T : ℤ[X]) (a : ℤ) (k : ℕ) :
    (T.comp (C a * X)).coeff k = a ^ k * T.coeff k := by
  conv_lhs => rw [T.as_sum_range_C_mul_X_pow]
  rw [sum_comp]
  simp only [mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow, ← mul_assoc, ← map_mul,
    finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · ring
  · rw [coeff_eq_zero_of_natDegree_lt (not_lt.mp hk), mul_zero]

private lemma aeval_intCast_zmod_eq_zero_iff (f : ℤ[X]) (m : ℕ) (k : ℤ) :
    aeval (k : ZMod m) f = 0 ↔ (m : ℤ) ∣ f.eval k := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, aeval_def]
  have hring : algebraMap ℤ (ZMod m) = Int.castRingHom (ZMod m) := RingHom.ext_int _ _
  rw [hring, show (k : ZMod m) = Int.castRingHom (ZMod m) k from rfl, eval₂_hom, eq_intCast]

private lemma eval_map_castHom {p n : ℕ} (hn : n ≠ 0) (f : ℤ[X]) (x : ZMod (p ^ n)) :
    (f.map (Int.castRingHom (ZMod p))).eval (ZMod.castHom (dvd_pow_self p hn) (ZMod p) x) =
      ZMod.castHom (dvd_pow_self p hn) (ZMod p) (aeval x f) := by
  have hring : (ZMod.castHom (dvd_pow_self p hn) (ZMod p)).comp (algebraMap ℤ (ZMod (p ^ n))) =
      Int.castRingHom (ZMod p) := RingHom.ext_int _ _
  rw [eval_map, ← hring, ← hom_eval₂, ← aeval_def]

private lemma card_congrRootsFinset_eq_zero_of_roots_eq_zero {f : ℤ[X]} {p n : ℕ}
    [Fact p.Prime] (hn : 1 ≤ n) (hf : f.isPrimitiveModPrime p)
    (hroots : (f.map (Int.castRingHom (ZMod p))).roots = 0) :
    #(f.congrRootsFinset p n) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_congrRootsFinset_iff] at hx
  have hroot : (f.map (Int.castRingHom (ZMod p))).IsRoot
      (ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p) x) := by
    rw [IsRoot, eval_map_castHom (by omega : n ≠ 0), hx, map_zero]
  have hmem := (mem_roots hf).mpr hroot
  simp [hroots] at hmem

private lemma card_congrRootsFinset_eq_sum_roots {f : ℤ[X]} {p n : ℕ}
    [Fact p.Prime] (hn : 1 ≤ n) (hf : f.isPrimitiveModPrime p) :
    #(f.congrRootsFinset p n) =
      ∑ r ∈ (f.map (Int.castRingHom (ZMod p))).roots.toFinset,
        #(f.congrRootsOverFinset p n r) := by
  have hn0 : n ≠ 0 := by omega
  have hmap : ∀ x ∈ f.congrRootsFinset p n,
      ZMod.castHom (dvd_pow_self p hn0) (ZMod p) x ∈
        (f.map (Int.castRingHom (ZMod p))).roots.toFinset := fun x hx ↦ by
    rw [mem_congrRootsFinset_iff] at hx
    rw [Multiset.mem_toFinset, mem_roots hf, IsRoot, eval_map_castHom hn0, hx, map_zero]
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg Finset.card ?_
  ext x; simp [congrRootsOverFinset, hn0]

/-- Taylor-shift content decomposition: for a prime `p`, `f : ℤ[X]` primitive modulo `p`, and
`r₀ : ℤ` whose residue modulo `p` is a root of `f mod p` of multiplicity `m ≥ 1`, writing
`f(r₀ + p X) = p ^ l * g(X)` with `g` primitive modulo `p` yields `1 ≤ l ≤ m` and
`(g mod p).natDegree ≤ l`. -/
theorem exists_taylorShift_content_decomp {f : ℤ[X]} {p : ℕ} [Fact p.Prime] {r₀ : ℤ}
    (hf : f.isPrimitiveModPrime p)
    (hm : 1 ≤ rootMultiplicity (r₀ : ZMod p) (f.map (Int.castRingHom (ZMod p)))) :
    ∃ (l : ℕ) (g : ℤ[X]),
      1 ≤ l ∧
      l ≤ rootMultiplicity (r₀ : ZMod p) (f.map (Int.castRingHom (ZMod p))) ∧
      g.isPrimitiveModPrime p ∧
      (g.map (Int.castRingHom (ZMod p))).natDegree ≤ l ∧
      f.comp (C r₀ + C (p : ℤ) * X) = C ((p : ℤ) ^ l) * g := by
  classical
  have hp : p.Prime := Fact.out
  set r : ZMod p := (r₀ : ZMod p)
  set fbar := f.map (Int.castRingHom (ZMod p))
  set m := rootMultiplicity r fbar
  set T := f.taylor r₀
  set F := f.comp (C r₀ + C (p : ℤ) * X)
  have hF_eq : F = T.comp (C (p : ℤ) * X) := by
    dsimp only [F, T]; rw [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, add_comm]
  have hF_coeff : ∀ k : ℕ, F.coeff k = (p : ℤ) ^ k * T.coeff k := fun k ↦ by
    rw [hF_eq, coeff_comp_C_mul_X]
  have hT_map : T.map (Int.castRingHom (ZMod p)) = fbar.taylor r := by
    dsimp only [T, fbar, r]; rw [map_taylor]; rfl
  have hT_ne : fbar.taylor r ≠ 0 := (taylor_eq_zero r fbar).not.mpr hf
  have hT_trail : (fbar.taylor r).natTrailingDegree = m := by
    dsimp only [m]; rw [rootMultiplicity_eq_natTrailingDegree, taylor_apply]
  have hp_dvd_T0 : (p : ℤ) ∣ T.coeff 0 := by
    have hcoeff0 : (fbar.taylor r).coeff 0 = 0 :=
      coeff_eq_zero_of_lt_natTrailingDegree (by omega)
    rw [← hT_map, coeff_map] at hcoeff0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using hcoeff0)
  have hp_ndvd_Tm : ¬ ((p : ℤ) ∣ T.coeff m) := by
    have hcoeffm : (fbar.taylor r).coeff m ≠ 0 :=
      hT_trail ▸ coeff_natTrailingDegree_ne_zero.mpr hT_ne
    rw [← hT_map, coeff_map] at hcoeffm
    exact mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using hcoeffm)
  have hp1_dvd_F : ∀ k : ℕ, (p : ℤ) ^ 1 ∣ F.coeff k := fun k ↦ by
    rw [pow_one, hF_coeff]
    rcases k with _ | k
    · simpa using hp_dvd_T0
    · exact dvd_mul_of_dvd_left (dvd_pow_self _ k.succ_ne_zero) _
  have hpm1_ndvd_Fm : ¬ ((p : ℤ) ^ (m + 1) ∣ F.coeff m) := fun hdvd ↦ by
    rw [hF_coeff, pow_succ] at hdvd
    exact hp_ndvd_Tm ((mul_dvd_mul_iff_left (pow_ne_zero m (Int.natCast_ne_zero.mpr hp.ne_zero))).mp
      hdvd)
  let S : Finset ℕ := (Finset.range (m + 1)).filter fun e ↦ ∀ k : ℕ, (p : ℤ) ^ e ∣ F.coeff k
  have h1_mem : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp1_dvd_F⟩
  let l := S.max' ⟨1, h1_mem⟩
  have hl_mem : l ∈ S := Finset.max'_mem S ⟨1, h1_mem⟩
  have hl1 : 1 ≤ l := Finset.le_max' S 1 h1_mem
  have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hl_mem).1)
  have hl_dvd : ∀ k : ℕ, (p : ℤ) ^ l ∣ F.coeff k := (Finset.mem_filter.mp hl_mem).2
  let g : ℤ[X] := F.sum fun k c ↦ monomial k (c / (p : ℤ) ^ l)
  have hg_coeff : ∀ k : ℕ, g.coeff k = F.coeff k / (p : ℤ) ^ l := fun k ↦ by
    simp only [g, sum_def, finsetSum_coeff, coeff_monomial_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with hk
    · rfl
    · rw [notMem_support_iff.mp hk, Int.zero_ediv]
  have hmul_eq : C ((p : ℤ) ^ l) * g = F := by
    ext k; rw [coeff_C_mul, hg_coeff, Int.mul_ediv_cancel' (hl_dvd k)]
  have hg_prim : g.isPrimitiveModPrime p := by
    rw [isPrimitiveModPrime_iff_exists_not_dvd_coeff]
    by_contra! hall
    have hsucc_dvd : ∀ k : ℕ, (p : ℤ) ^ (l + 1) ∣ F.coeff k := fun k ↦ by
      rw [← Int.mul_ediv_cancel' (hl_dvd k), ← hg_coeff k, pow_succ]
      exact mul_dvd_mul_left _ (hall k)
    rcases eq_or_lt_of_le hlm with hlm_eq | hl_lt
    · rw [hlm_eq] at hsucc_dvd; exact hpm1_ndvd_Fm (hsucc_dvd m)
    · exact absurd (Finset.le_max' S (l + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsucc_dvd⟩))
        (Nat.not_succ_le_self l)
  have hdeg_le : (g.map (Int.castRingHom (ZMod p))).natDegree ≤ l := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hpow_k : (p : ℤ) ^ (l + 1) ∣ F.coeff k := by
      rw [hF_coeff]; exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega)) _
    have hpow_l_ne : (p : ℤ) ^ l ≠ 0 := pow_ne_zero l (Int.natCast_ne_zero.mpr hp.ne_zero)
    rw [← hmul_eq, coeff_C_mul, pow_succ] at hpow_k
    exact (mul_dvd_mul_iff_left hpow_l_ne).mp hpow_k
  exact ⟨l, g, hl1, hlm, hg_prim, hdeg_le, hmul_eq.symm⟩

private lemma card_congrRootsOverFinset_eq_pow_mul_card {f g : ℤ[X]} {p n l : ℕ}
    [NeZero p] (hl1 : 1 ≤ l) (hln : l < n) (r : ZMod p) (r₀ : ℤ) (hr₀ : (r₀ : ZMod p) = r)
    (hcomp : f.comp (C r₀ + C (p : ℤ) * X) = C ((p : ℤ) ^ l) * g) :
    #(f.congrRootsOverFinset p n r) = p ^ (l - 1) * #(g.congrRootsFinset p (n - l)) := by
  have hp_pos : 0 < p := NeZero.pos p
  have hn0 : n ≠ 0 := by omega
  have h1n : 1 ≤ n := by omega
  have hpow_pred : ((p ^ n : ℕ) : ℤ) = (p : ℤ) * ((p ^ (n - 1) : ℕ) : ℤ) := by
    push_cast; rw [mul_comm, ← pow_succ, Nat.sub_add_cancel h1n]
  let φ : ZMod (p ^ (n - 1)) → ZMod (p ^ n) :=
    fun y ↦ ((r₀ + (p : ℤ) * (y.val : ℤ) : ℤ) : ZMod (p ^ n))
  have hφ_cast : ∀ y : ZMod (p ^ (n - 1)),
      ZMod.castHom (dvd_pow_self p hn0) (ZMod p) (φ y) = r := fun y ↦ by
    dsimp only [φ]
    rw [map_intCast]
    simp [hr₀]
  have hφ_eval : ∀ y : ZMod (p ^ (n - 1)),
      aeval (φ y) f = 0 ↔ aeval ((y.val : ℤ) : ZMod (p ^ (n - l))) g = 0 := fun y ↦ by
    rw [aeval_intCast_zmod_eq_zero_iff, aeval_intCast_zmod_eq_zero_iff]
    have hev : f.eval (r₀ + (p : ℤ) * (y.val : ℤ)) = (p : ℤ) ^ l * g.eval (y.val : ℤ) := by
      simpa [eval_comp] using congrArg (eval (y.val : ℤ)) hcomp
    have hpow_l : ((p ^ n : ℕ) : ℤ) = (p : ℤ) ^ l * ((p ^ (n - l) : ℕ) : ℤ) := by
      push_cast; rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hev, hpow_l]
    exact mul_dvd_mul_iff_left (pow_ne_zero l (Int.natCast_ne_zero.mpr hp_pos.ne'))
  let S₁ : Finset (ZMod (p ^ (n - 1))) :=
    Finset.univ.filter fun y ↦ aeval (y.val : ZMod (p ^ (n - l))) g = 0
  have hbij : #(f.congrRootsOverFinset p n r) = #S₁ := by
    refine (Finset.card_bij (fun y _ ↦ φ y) (fun y hy ↦ ?_) (fun y₁ _ y₂ _ heq ↦ ?_)
      (fun x hx ↦ ?_)).symm
    · rw [Finset.mem_filter] at hy
      rw [mem_congrRootsOverFinset_iff hn0]
      exact ⟨(hφ_eval y).mpr (by simpa [Int.cast_natCast] using hy.2), hφ_cast y⟩
    · have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp heq
      have hsub : (r₀ + (p : ℤ) * (y₂.val : ℤ)) - (r₀ + (p : ℤ) * (y₁.val : ℤ)) =
          (p : ℤ) * ((y₂.val : ℤ) - (y₁.val : ℤ)) := by ring
      rw [hsub, hpow_pred] at hdvd
      have hdvd' := (mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hp_pos.ne')).mp hdvd
      simpa [ZMod.natCast_zmod_val] using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hdvd'
    · rw [mem_congrRootsOverFinset_iff hn0] at hx
      have hxc : (r₀ : ZMod p) = ((x.val : ℤ) : ZMod p) := by
        rw [hr₀, ← hx.2, ZMod.castHom_apply, ZMod.cast_eq_val, Int.cast_natCast]
      obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hxc
      let y : ZMod (p ^ (n - 1)) := (k : ZMod (p ^ (n - 1)))
      have hy_dvd : ((p ^ (n - 1) : ℕ) : ℤ) ∣ (y.val : ℤ) - k :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub k (y.val : ℤ) (p ^ (n - 1))).mp (by simp [y])
      have hφy : φ y = x := by
        have hdvd_n : ((p ^ n : ℕ) : ℤ) ∣ (r₀ + (p : ℤ) * (y.val : ℤ)) - (x.val : ℤ) := by
          have heq_sub : (r₀ + (p : ℤ) * (y.val : ℤ)) - (x.val : ℤ) =
              (p : ℤ) * ((y.val : ℤ) - k) := by linarith
          rw [hpow_pred, heq_sub]
          exact mul_dvd_mul_left _ hy_dvd
        simpa [φ, ZMod.natCast_zmod_val] using
          ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hdvd_n).symm
      refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hφy⟩
      have hev := (hφ_eval y).mp (hφy ▸ hx.1)
      simpa [Int.cast_natCast] using hev
  rw [hbij, ZMod.card_filter_val_cast_prime_pow (by omega : n - l ≤ n - 1)
    (fun z : ZMod (p ^ (n - l)) ↦ aeval z g = 0), show n - 1 - (n - l) = l - 1 by omega]
  rfl

end Polynomial

end TaylorShiftDecomposition

section MultiplicityFiberRootBounds

namespace Polynomial

/-- Factor-free fiber root bound when `n ≤ m`: for `1 ≤ n ≤ m`, any fiber above `r : ZMod p`
contains at most `p ^ (n - 1) = p ^ (n - ⌈n / m⌉₊)` congruence roots modulo `p ^ n`. -/
theorem card_congrRootsOverFinset_le_pow_of_le (f : ℤ[X]) {p n m : ℕ} [NeZero p]
    (hn : 1 ≤ n) (hnm : n ≤ m) (r : ZMod p) :
    #(f.congrRootsOverFinset p n r) ≤ p ^ (n - ⌈(n : ℝ) / (m : ℝ)⌉₊) := by
  have hn0 : n ≠ 0 := by omega
  rw [nat_ceil_div_eq_one_of_le hn hnm]
  have hfib :
      #{x : ZMod (p ^ n) | ZMod.castHom (dvd_pow_self p hn0) (ZMod p) x = r} =
        p ^ (n - 1) := by
    rw [ZMod.card_filter_castHom_eq (dvd_pow_self p hn0) r]
    simpa [pow_one] using Nat.pow_div hn (NeZero.pos p)
  refine (Finset.card_le_card ?_).trans hfib.le
  intro x hx
  rw [mem_congrRootsOverFinset_iff hn0] at hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2⟩

/-- Sharp multiplicity-weighted prime-power fiber root bound: for a prime `p`, `n ≥ 1`, `f : ℤ[X]`
primitive modulo `p`, and a root `r : ZMod p` of `f mod p` of multiplicity `m ≥ 1`,
`#(f.congrRootsOverFinset p n r) ≤ m * p ^ (n - ⌈n / m⌉₊)`. -/
theorem card_congrRootsOverFinset_le {f : ℤ[X]} {p n : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (hf : f.isPrimitiveModPrime p) (r : ZMod p)
    (hm : 1 ≤ rootMultiplicity r (f.map (Int.castRingHom (ZMod p)))) :
    #(f.congrRootsOverFinset p n r) ≤
      rootMultiplicity r (f.map (Int.castRingHom (ZMod p))) *
        p ^ (n - ⌈(n : ℝ) / (rootMultiplicity r (f.map (Int.castRingHom (ZMod p))) : ℝ)⌉₊) := by
  induction n using Nat.strong_induction_on generalizing f r with
  | ind n ih =>
    set m := rootMultiplicity r (f.map (Int.castRingHom (ZMod p)))
    by_cases hnm : n ≤ m
    · exact (card_congrRootsOverFinset_le_pow_of_le f hn hnm r).trans (Nat.le_mul_of_pos_left _ hm)
    · have hmn : m < n := Nat.lt_of_not_ge hnm
      have hm_r0 : 1 ≤ rootMultiplicity ((r.val : ℤ) : ZMod p)
          (f.map (Int.castRingHom (ZMod p))) := by
        simpa [Int.cast_natCast, ZMod.natCast_zmod_val] using hm
      obtain ⟨l, g, hl1, hlm, hg_prim, hdeg_le, hcomp⟩ :=
        exists_taylorShift_content_decomp (r₀ := (r.val : ℤ)) hf hm_r0
      have hlm' : l ≤ m := by simpa [Int.cast_natCast, ZMod.natCast_zmod_val] using hlm
      rw [card_congrRootsOverFinset_eq_pow_mul_card hl1 (by omega) r (r.val : ℤ) (by simp) hcomp]
      set gbar := g.map (Int.castRingHom (ZMod p))
      rw [card_congrRootsFinset_eq_sum_roots (by omega) hg_prim]
      have hterm : ∀ r' ∈ gbar.roots.toFinset,
          #(g.congrRootsOverFinset p (n - l) r') ≤
            rootMultiplicity r' gbar * p ^ ((n - l) - ⌈((n - l : ℕ) : ℝ) / (m : ℝ)⌉₊) := by
        intro r' hr'
        have hm'_pos : 1 ≤ rootMultiplicity r' gbar := by
          rw [← count_roots]; exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr')
        have hm'_le_m : rootMultiplicity r' gbar ≤ m := by
          have hc : rootMultiplicity r' gbar ≤ gbar.roots.card := by
            rw [← count_roots]; exact Multiset.count_le_card r' gbar.roots
          exact hc.trans ((card_roots' gbar).trans (hdeg_le.trans hlm'))
        refine (ih (n - l) (by omega) (by omega) hg_prim r' hm'_pos).trans ?_
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
          (Nat.sub_le_sub_left (nat_ceil_div_anti (n - l) hm'_pos hm'_le_m) (n - l)))
      have hsum_le :
          ∑ r' ∈ gbar.roots.toFinset, #(g.congrRootsOverFinset p (n - l) r') ≤
            (∑ r' ∈ gbar.roots.toFinset, rootMultiplicity r' gbar) *
              p ^ ((n - l) - ⌈((n - l : ℕ) : ℝ) / (m : ℝ)⌉₊) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
      have hsum_mult : ∑ r' ∈ gbar.roots.toFinset, rootMultiplicity r' gbar ≤ m := by
        have heq : ∑ r' ∈ gbar.roots.toFinset, rootMultiplicity r' gbar = gbar.roots.card := by
          simp_rw [← count_roots]; exact Multiset.toFinset_sum_count_eq gbar.roots
        exact heq ▸ (card_roots' gbar).trans (hdeg_le.trans hlm')
      calc
        p ^ (l - 1) * ∑ r' ∈ gbar.roots.toFinset, #(g.congrRootsOverFinset p (n - l) r')
            ≤ p ^ (l - 1) * (m * p ^ ((n - l) - ⌈((n - l : ℕ) : ℝ) / (m : ℝ)⌉₊)) :=
          Nat.mul_le_mul_left _ (hsum_le.trans (Nat.mul_le_mul_right _ hsum_mult))
        _ = m * p ^ ((l - 1) + ((n - l) - ⌈((n - l : ℕ) : ℝ) / (m : ℝ)⌉₊)) := by
          rw [← mul_assoc, mul_comm (p ^ (l - 1)) m, mul_assoc, pow_add]
        _ ≤ m * p ^ (n - ⌈(n : ℝ) / (m : ℝ)⌉₊) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
            (nat_ceil_div_step hl1 hlm' hmn))

/-- Factor-free Hensel-lift fiber root bound for a simple root (`m = 1`): if `r` has multiplicity
`1` in `f mod p`, then for all `n ≥ 1`,
`#(f.congrRootsOverFinset p n r) ≤ p ^ (n - ⌈n / 1⌉₊) = 1`. -/
theorem card_congrRootsOverFinset_le_pow_of_eq_one {f : ℤ[X]} {p n : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (hf : f.isPrimitiveModPrime p) {r : ZMod p}
    (hm : rootMultiplicity r (f.map (Int.castRingHom (ZMod p))) = 1) :
    #(f.congrRootsOverFinset p n r) ≤ p ^ (n - ⌈(n : ℝ) / (1 : ℝ)⌉₊) := by
  simpa [hm] using card_congrRootsOverFinset_le hn hf r (by omega)

/-- Counterexample showing the factor `m` is necessary for `m ≥ 2`: at `p = 2, n = 3`,
`f(X) = X * (X - 2)` is primitive modulo `2`, `0 : ZMod 2` is a root of `f mod 2` of
multiplicity `2`, yet `#(f.congrRootsOverFinset 2 3 0) = 4 > 2 = 2 ^ (3 - ⌈3 / 2⌉₊)`. -/
theorem exists_counterexample_propA1_literal :
    ∃ (f : ℤ[X]) (r : ZMod 2),
      f = X * (X - C 2) ∧
      r = 0 ∧
      f.isPrimitiveModPrime 2 ∧
      (f.map (Int.castRingHom (ZMod 2))).natDegree = 2 ∧
      rootMultiplicity r (f.map (Int.castRingHom (ZMod 2))) = 2 ∧
      #(f.congrRootsOverFinset 2 3 r) = 4 ∧
      2 ^ (3 - ⌈(3 : ℝ) / (2 : ℝ)⌉₊) < #(f.congrRootsOverFinset 2 3 r) := by
  let f : ℤ[X] := X * (X - C 2)
  have hf_eq : f = X ^ 2 - C 2 * X := by dsimp [f]; ring
  have hf_prim : f.isPrimitiveModPrime 2 := by
    refine isPrimitiveModPrime_of_not_dvd_coeff (k := 2) ?_
    rw [hf_eq]; simp [coeff_X_pow, coeff_X]
  have hf_map : f.map (Int.castRingHom (ZMod 2)) = X ^ 2 := by
    have h2 : Int.castRingHom (ZMod 2) 2 = 0 := by decide
    rw [hf_eq, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C,
      map_X, h2, C_0, zero_mul, sub_zero]
  have hdeg : (f.map (Int.castRingHom (ZMod 2))).natDegree = 2 := by
    rw [hf_map, natDegree_X_pow]
  have hmult : rootMultiplicity (0 : ZMod 2) (f.map (Int.castRingHom (ZMod 2))) = 2 := by
    rw [hf_map, ← sub_zero (X : (ZMod 2)[X]), ← C_0, rootMultiplicity_X_sub_C_pow]
  have hcheck : ∀ k ∈ Finset.range 8,
      (((k : ZMod 8) * ((k : ZMod 8) - 2) = 0 ∧ (k : ZMod 2) = 0) ↔
        (k : ZMod 8) ∈ ({0, 2, 4, 6} : Finset (ZMod 8))) := by decide
  have hfin : f.congrRootsOverFinset 2 3 (0 : ZMod 2) = {0, 2, 4, 6} := by
    ext x
    rw [mem_congrRootsOverFinset_iff (by decide : 3 ≠ 0)]
    have hev : aeval x f = x * (x - 2) := by simp [f, map_ofNat]
    have hcast : ZMod.castHom (dvd_pow_self 2 (by decide : 3 ≠ 0)) (ZMod 2) x =
        (x.val : ZMod 2) := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    rw [hev, hcast]
    simpa [ZMod.natCast_zmod_val] using hcheck x.val (Finset.mem_range.mpr (ZMod.val_lt x))
  have hcard : #(f.congrRootsOverFinset 2 3 (0 : ZMod 2)) = 4 := by rw [hfin]; decide
  have hceil : ⌈(3 : ℝ) / (2 : ℝ)⌉₊ = 2 := Nat.ceil_natCast_div_eq (by decide)
  refine ⟨f, 0, rfl, rfl, hf_prim, hdeg, hmult, hcard, ?_⟩
  rw [hcard, hceil]; norm_num

end Polynomial

end MultiplicityFiberRootBounds

section TotalAndUnitCongruenceRootBounds

namespace Polynomial

/-- Sharp multiplicity-sum intermediate bound for the total congruence root count modulo `p ^ n`:
for `n ≥ 1` and `f` primitive modulo `p`, `#(f.congrRootsFinset p n)` is at most
`(∑ r, m_r) * p ^ (n - ⌈n / l⌉₊)`, where `l` is the maximum multiplicity among roots of
`f mod p`. -/
theorem card_congrRootsFinset_le_sum_rootMultiplicity {f : ℤ[X]} {p n : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (hf : f.isPrimitiveModPrime p) :
    #(f.congrRootsFinset p n) ≤
      (∑ r ∈ (f.map (Int.castRingHom (ZMod p))).roots.toFinset,
        rootMultiplicity r (f.map (Int.castRingHom (ZMod p)))) *
        p ^ (n - ⌈(n : ℝ) /
          (((f.map (Int.castRingHom (ZMod p))).roots.toFinset.sup fun r ↦
            rootMultiplicity r (f.map (Int.castRingHom (ZMod p))) : ℕ) : ℝ)⌉₊) := by
  set fbar := f.map (Int.castRingHom (ZMod p))
  set l := fbar.roots.toFinset.sup fun r ↦ rootMultiplicity r fbar
  by_cases hroots : fbar.roots = 0
  · rw [card_congrRootsFinset_eq_zero_of_roots_eq_zero hn hf hroots]; exact Nat.zero_le _
  · rw [card_congrRootsFinset_eq_sum_roots hn hf, Finset.sum_mul]
    refine Finset.sum_le_sum fun r hr ↦ ?_
    have hm1 : 1 ≤ rootMultiplicity r fbar := by
      rw [← count_roots]; exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr)
    have hml : rootMultiplicity r fbar ≤ l :=
      Finset.le_sup (f := fun s ↦ rootMultiplicity s fbar) hr
    refine (card_congrRootsOverFinset_le hn hf r hm1).trans ?_
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      (Nat.sub_le_sub_left (nat_ceil_div_anti n hm1 hml) n))

/-- Natural-division form of `Polynomial.card_congrRootsFinset_le_sum_rootMultiplicity`. -/
theorem card_congrRootsFinset_le_sum_rootMultiplicity_natDiv {f : ℤ[X]} {p n : ℕ}
    [Fact p.Prime] (hn : 1 ≤ n) (hf : f.isPrimitiveModPrime p) :
    #(f.congrRootsFinset p n) ≤
      (∑ r ∈ (f.map (Int.castRingHom (ZMod p))).roots.toFinset,
        rootMultiplicity r (f.map (Int.castRingHom (ZMod p)))) *
        p ^ (n - (n + ((f.map (Int.castRingHom (ZMod p))).roots.toFinset.sup fun r ↦
            rootMultiplicity r (f.map (Int.castRingHom (ZMod p)))) - 1) /
          ((f.map (Int.castRingHom (ZMod p))).roots.toFinset.sup fun r ↦
            rootMultiplicity r (f.map (Int.castRingHom (ZMod p))))) := by
  set fbar := f.map (Int.castRingHom (ZMod p))
  set l := fbar.roots.toFinset.sup fun r ↦ rootMultiplicity r fbar
  by_cases hroots : fbar.roots = 0
  · rw [card_congrRootsFinset_eq_zero_of_roots_eq_zero hn hf hroots]; exact Nat.zero_le _
  · obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hroots
    have hl_pos : 0 < l := by
      have hm1 : 1 ≤ rootMultiplicity r₀ fbar := by
        rw [← count_roots]; exact Multiset.count_pos.mpr hr₀
      exact lt_of_lt_of_le hm1
        (Finset.le_sup (f := fun s ↦ rootMultiplicity s fbar) (Multiset.mem_toFinset.mpr hr₀))
    have hbound := card_congrRootsFinset_le_sum_rootMultiplicity (n := n) hn hf
    dsimp only [fbar, l] at hl_pos ⊢
    rwa [Nat.ceil_natCast_div_eq hl_pos] at hbound

/-- Unconditional degree-bound form of the total prime-power congruence root bound: for prime
`p`, `f : ℤ[X]` primitive modulo `p`, and `d ≥ 1` with `(f mod p).natDegree ≤ d`,
`#(f.congrRootsFinset p n) ≤ d * p ^ (n - ⌈n / d⌉₊)`. -/
theorem card_congrRootsFinset_le_mul_pow {f : ℤ[X]} {p n d : ℕ} [Fact p.Prime]
    (hf : f.isPrimitiveModPrime p) (hd : 1 ≤ d)
    (hdeg : (f.map (Int.castRingHom (ZMod p))).natDegree ≤ d) :
    #(f.congrRootsFinset p n) ≤ d * p ^ (n - ⌈(n : ℝ) / (d : ℝ)⌉₊) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using (card_congrRootsFinset_zero f p).trans hd
  · set fbar := f.map (Int.castRingHom (ZMod p))
    set l := fbar.roots.toFinset.sup fun r ↦ rootMultiplicity r fbar
    by_cases hroots : fbar.roots = 0
    · rw [card_congrRootsFinset_eq_zero_of_roots_eq_zero hn hf hroots]; exact Nat.zero_le _
    · obtain ⟨r₀, hr₀⟩ := Multiset.exists_mem_of_ne_zero hroots
      have hl1 : 1 ≤ l := by
        have hm1 : 1 ≤ rootMultiplicity r₀ fbar := by
          rw [← count_roots]; exact Multiset.count_pos.mpr hr₀
        exact hm1.trans
          (Finset.le_sup (f := fun s ↦ rootMultiplicity s fbar) (Multiset.mem_toFinset.mpr hr₀))
      have hl_le_d : l ≤ d := by
        refine (Finset.sup_le fun r _ ↦ ?_).trans hdeg
        have hc : rootMultiplicity r fbar ≤ fbar.roots.card := by
          rw [← count_roots]; exact Multiset.count_le_card r fbar.roots
        exact hc.trans (card_roots' fbar)
      have hsum_le_d : ∑ r ∈ fbar.roots.toFinset, rootMultiplicity r fbar ≤ d := by
        have heq : ∑ r ∈ fbar.roots.toFinset, rootMultiplicity r fbar = fbar.roots.card := by
          simp_rw [← count_roots]; exact Multiset.toFinset_sum_count_eq fbar.roots
        exact heq ▸ (card_roots' fbar).trans hdeg
      refine (card_congrRootsFinset_le_sum_rootMultiplicity hn hf).trans ?_
      refine le_trans (Nat.mul_le_mul_right _ hsum_le_d) ?_
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
        (Nat.sub_le_sub_left (nat_ceil_div_anti n hl1 hl_le_d) n))

/-- Exact-degree form of the unconditional total prime-power congruence root bound: when
`d = (f mod p).natDegree ≥ 1`, `#(f.congrRootsFinset p n) ≤ d * p ^ (n - ⌈n / d⌉₊)`. -/
theorem card_congrRootsFinset_le_natDegree_mul_pow {f : ℤ[X]} {p n : ℕ} [Fact p.Prime]
    (hf : f.isPrimitiveModPrime p)
    (hd : 1 ≤ (f.map (Int.castRingHom (ZMod p))).natDegree) :
    #(f.congrRootsFinset p n) ≤
      (f.map (Int.castRingHom (ZMod p))).natDegree *
        p ^ (n - ⌈(n : ℝ) / ((f.map (Int.castRingHom (ZMod p))).natDegree : ℝ)⌉₊) :=
  card_congrRootsFinset_le_mul_pow hf hd le_rfl

/-- Real-power form of `Polynomial.card_congrRootsFinset_le_mul_pow`:
`(#(f.congrRootsFinset p n) : ℝ) ≤ d * ((p ^ n : ℝ) ^ (1 - 1 / d))`. -/
theorem card_congrRootsFinset_le_mul_rpow {f : ℤ[X]} {p n d : ℕ} [Fact p.Prime]
    (hf : f.isPrimitiveModPrime p) (hd : 1 ≤ d)
    (hdeg : (f.map (Int.castRingHom (ZMod p))).natDegree ≤ d) :
    (#(f.congrRootsFinset p n) : ℝ) ≤ d * ((p ^ n : ℝ) ^ ((1 : ℝ) - 1 / (d : ℝ))) := by
  have hnat : (#(f.congrRootsFinset p n) : ℝ) ≤
      (d : ℝ) * (p ^ (n - ⌈(n : ℝ) / (d : ℝ)⌉₊) : ℝ) := by
    exact_mod_cast card_congrRootsFinset_le_mul_pow hf hd hdeg
  exact hnat.trans (mul_le_mul_of_nonneg_left
    (nat_pow_sub_ceil_le_rpow (Fact.out : p.Prime).one_lt.le hd) (Nat.cast_nonneg d))

/-- Real-power form of `Polynomial.card_congrRootsFinset_le_natDegree_mul_pow` at exact mod-`p`
degree `d = (f mod p).natDegree ≥ 1`. -/
theorem card_congrRootsFinset_le_natDegree_mul_rpow {f : ℤ[X]} {p n : ℕ} [Fact p.Prime]
    (hf : f.isPrimitiveModPrime p)
    (hd : 1 ≤ (f.map (Int.castRingHom (ZMod p))).natDegree) :
    (#(f.congrRootsFinset p n) : ℝ) ≤
      ((f.map (Int.castRingHom (ZMod p))).natDegree : ℝ) *
        ((p ^ n : ℝ) ^ ((1 : ℝ) - 1 / ((f.map (Int.castRingHom (ZMod p))).natDegree : ℝ))) :=
  card_congrRootsFinset_le_mul_rpow hf hd le_rfl

/-- Unit-root specialization of the total prime-power congruence root bound: for prime `p`,
`f : ℤ[X]` primitive modulo `p`, and `d ≥ 1` with `(f mod p).natDegree ≤ d`,
`#(f.unitCongrRootsFinset p n) ≤ d * p ^ (n - ⌈n / d⌉₊)`. -/
theorem card_unitCongrRootsFinset_le {f : ℤ[X]} {p n d : ℕ} [Fact p.Prime]
    (hf : f.isPrimitiveModPrime p) (hd : 1 ≤ d)
    (hdeg : (f.map (Int.castRingHom (ZMod p))).natDegree ≤ d) :
    #(f.unitCongrRootsFinset p n) ≤ d * p ^ (n - ⌈(n : ℝ) / (d : ℝ)⌉₊) :=
  (card_unitCongrRootsFinset_le_card_congrRootsFinset f p n).trans
    (card_congrRootsFinset_le_mul_pow hf hd hdeg)

/-- Real-power form of `Polynomial.card_unitCongrRootsFinset_le`. -/
theorem card_unitCongrRootsFinset_le_rpow {f : ℤ[X]} {p n d : ℕ} [Fact p.Prime]
    (hf : f.isPrimitiveModPrime p) (hd : 1 ≤ d)
    (hdeg : (f.map (Int.castRingHom (ZMod p))).natDegree ≤ d) :
    (#(f.unitCongrRootsFinset p n) : ℝ) ≤ d * ((p ^ n : ℝ) ^ ((1 : ℝ) - 1 / (d : ℝ))) := by
  have hle : (#(f.unitCongrRootsFinset p n) : ℝ) ≤ (#(f.congrRootsFinset p n) : ℝ) := by
    exact_mod_cast card_unitCongrRootsFinset_le_card_congrRootsFinset f p n
  exact hle.trans (card_congrRootsFinset_le_mul_rpow hf hd hdeg)

/-- For a univariate Laurent polynomial `F = X ^ (-a) * f(X)` over `ℤ`, its unit roots in
`(ZMod (p ^ n))ˣ` coincide with `f.unitCongrRootsFinset p n`. -/
lemma filter_laurent_eval₂_eq_unitCongrRootsFinset {F : LaurentPolynomial ℤ} {f : ℤ[X]}
    {a : ℤ} (hF : F = f.toLaurent * LaurentPolynomial.T (-a)) (p n : ℕ) [NeZero (p ^ n)] :
    Finset.univ.filter
      (fun u : (ZMod (p ^ n))ˣ ↦ LaurentPolynomial.eval₂ (Int.castRingHom (ZMod (p ^ n))) u F = 0) =
      f.unitCongrRootsFinset p n := by
  ext u
  have hring : Int.castRingHom (ZMod (p ^ n)) = algebraMap ℤ (ZMod (p ^ n)) := RingHom.ext_int _ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_unitCongrRootsFinset_iff, hF,
    map_mul, LaurentPolynomial.eval₂_toLaurent, LaurentPolynomial.eval₂_T, hring, ← aeval_def]
  exact (Units.isUnit _).mul_left_eq_zero

/-- Laurent-polynomial unit root bound: for `F = X ^ (-a) * f(X)` with `f` primitive modulo `p`
and `(f mod p).natDegree ≤ d`, the number of `u : (ZMod (p ^ n))ˣ` with `F(u) = 0` is at most
`d * p ^ (n - ⌈n / d⌉₊)`. -/
theorem card_laurentUnitRoots_le {F : LaurentPolynomial ℤ} {f : ℤ[X]} {a : ℤ} {p n d : ℕ}
    [Fact p.Prime] (hF : F = f.toLaurent * LaurentPolynomial.T (-a))
    (hf : f.isPrimitiveModPrime p) (hd : 1 ≤ d)
    (hdeg : (f.map (Int.castRingHom (ZMod p))).natDegree ≤ d) :
    #{u : (ZMod (p ^ n))ˣ | LaurentPolynomial.eval₂ (Int.castRingHom (ZMod (p ^ n))) u F = 0} ≤
      d * p ^ (n - ⌈(n : ℝ) / (d : ℝ)⌉₊) := by
  rw [filter_laurent_eval₂_eq_unitCongrRootsFinset hF p n]
  exact card_unitCongrRootsFinset_le hf hd hdeg

/-- Real-power form of `Polynomial.card_laurentUnitRoots_le`. -/
theorem card_laurentUnitRoots_le_rpow {F : LaurentPolynomial ℤ} {f : ℤ[X]} {a : ℤ} {p n d : ℕ}
    [Fact p.Prime] (hF : F = f.toLaurent * LaurentPolynomial.T (-a))
    (hf : f.isPrimitiveModPrime p) (hd : 1 ≤ d)
    (hdeg : (f.map (Int.castRingHom (ZMod p))).natDegree ≤ d) :
    (#{u : (ZMod (p ^ n))ˣ |
        LaurentPolynomial.eval₂ (Int.castRingHom (ZMod (p ^ n))) u F = 0} : ℝ) ≤
      d * ((p ^ n : ℝ) ^ ((1 : ℝ) - 1 / (d : ℝ))) := by
  rw [filter_laurent_eval₂_eq_unitCongrRootsFinset hF p n]
  exact card_unitCongrRootsFinset_le_rpow hf hd hdeg

/-- Sharp unit-root witness on `(ZMod 8)ˣ`: `f(X) = (X - 1) * (X - 3)` has degree `2`, is
primitive modulo `2`, and vanishes on all `4 = 2 * 2 ^ (3 - ⌈3 / 2⌉₊)` units of `ZMod 8`. -/
lemma card_unitCongrRootsFinset_witness :
    let f : ℤ[X] := (X - C 1) * (X - C 3)
    f.isPrimitiveModPrime 2 ∧
      (f.map (Int.castRingHom (ZMod 2))).natDegree = 2 ∧
      #(f.unitCongrRootsFinset 2 3) = 4 := by
  let f : ℤ[X] := (X - C 1) * (X - C 3)
  have hf_eq : f = X ^ 2 - C 4 * X + C 3 := by
    dsimp [f]; simp only [sub_mul, mul_sub, ← C_mul]; norm_num; ring
  have hf_prim : f.isPrimitiveModPrime 2 := by
    refine isPrimitiveModPrime_of_not_dvd_coeff (k := 2) ?_
    rw [hf_eq]; simp [coeff_X_pow, coeff_X]
  have hf_map : f.map (Int.castRingHom (ZMod 2)) = (X + C 1) ^ 2 := by
    have hneg1 : -(1 : (ZMod 2)[X]) = 1 := by
      rw [← map_one C, ← map_neg C, show (-1 : ZMod 2) = 1 by decide, map_one]
    have hneg3 : -(3 : (ZMod 2)[X]) = 1 := by
      rw [← map_ofNat C 3, ← map_neg C, show (-(3 : ZMod 2)) = 1 by decide, map_one]
    simp [f, sub_eq_add_neg, hneg1, hneg3, sq]
  have hdeg : (f.map (Int.castRingHom (ZMod 2))).natDegree = 2 := by
    rw [hf_map, natDegree_pow, natDegree_X_add_C, mul_one]
  have hcheck : ∀ k ∈ Finset.range 8,
      Nat.Coprime k 8 → ((k : ZMod 8) - 1) * ((k : ZMod 8) - 3) = 0 := by decide
  have huniv : f.unitCongrRootsFinset 2 3 = Finset.univ := by
    ext u
    simp only [mem_unitCongrRootsFinset_iff, Finset.mem_univ, iff_true]
    have hev : aeval (u : ZMod (2 ^ 3)) f =
        ((u : ZMod (2 ^ 3)) - 1) * ((u : ZMod (2 ^ 3)) - 3) := by
      simp [f, map_ofNat]
    have hx : IsUnit ((u : ZMod 8).val : ZMod 8) := by simp
    have hcop : Nat.Coprime (u : ZMod 8).val 8 := (ZMod.isUnit_iff_coprime _ 8).mp hx
    rw [hev, show (u : ZMod (2 ^ 3)) = ((u : ZMod 8).val : ZMod 8) from
      (ZMod.natCast_zmod_val _).symm]
    exact hcheck _ (Finset.mem_range.mpr (ZMod.val_lt _)) hcop
  have hcard : #(f.unitCongrRootsFinset 2 3) = 4 := by
    rw [huniv, Finset.card_univ, ZMod.card_units_eq_totient]
    decide
  exact ⟨hf_prim, hdeg, hcard⟩

end Polynomial

end TotalAndUnitCongruenceRootBounds
