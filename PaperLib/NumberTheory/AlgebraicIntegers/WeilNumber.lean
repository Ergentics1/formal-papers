module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Dickson

import TauCeti.RingTheory.Polynomial.Dickson

/-!
# Quadratic Weil $q$-Numbers, Frobenius–Verschiebung Orders, and Newton Polygons

This module develops quadratic Weil $q$-numbers over $\mathbb{C}$, the Hasse–Weil trace bound
equivalence, Lucas–Dickson Frobenius power-trace recurrences, Frobenius–Verschiebung subalgebras and
$\mathbb{Z}$-orders, prime-field supersingular trace vanishing, character-twist norm-valuation sums,
and Poincaré-symmetric Newton slope polygons.

## Main declarations

- `WeilNumber.quadraticWeilRoot`, `WeilNumber.weilTraceSeq`,
  `WeilNumber.weilTraceSeq_eq_dickson_one_eval`, `WeilNumber.IsWeilQNumber`: canonical complex
  quadratic Weil root, Frobenius power-trace recurrence bridged to `Polynomial.dickson 1`, and
  quadratic Weil $q$-number predicate.
- `WeilNumber.exists_add_star_and_mul_star_iff_sq_le`,
  `WeilNumber.exists_add_star_and_mul_star_iff_abs_le`, `WeilNumber.weilQuadratic_tfae`:
  four-way equivalence between complex Frobenius–Verschiebung realizability, Weil-circle root
  existence, non-positive discriminant $a^2 \le 4q$, and the archimedean bound $|a| \le 2\sqrt{q}$.
- `WeilNumber.frobVerschiebungAlg`, `WeilNumber.frobVerschiebungSpan`,
  `WeilNumber.frobVerschiebungOrder`, `WeilNumber.eq_zero_of_dvd_of_sq_le_four_mul`,
  `WeilNumber.normValuationSum`: Frobenius–Verschiebung subalgebras and $\mathbb{Z}$-orders,
  prime-field supersingular trace vanishing ($p \ge 5$), and Ribet norm-valuation sums.
- `WeilNumber.IsNewtonPolygon`, `WeilNumber.IsOrdinaryPolygon`, `WeilNumber.IsSupersingularPolygon`,
  `WeilNumber.ordinaryPolygon`, `WeilNumber.supersingularPolygon`, `WeilNumber.mixedPolygonTwo`,
  `WeilNumber.setOf_isNewtonPolygon_finite`, `WeilNumber.isNewtonPolygon_one_iff`,
  `WeilNumber.isNewtonPolygon_two_iff`: Poincaré-symmetric lattice Newton slope polygons of
  dimension $g$, breakpoint integrality, finiteness, ordinary/supersingular uniqueness, and
  complete classifications in dimensions $1$ and $2$.
-/

@[expose] public section

namespace WeilNumber

section QuadraticWeilNumbers

/-- Canonical complex root $\frac{a + i \sqrt{4q - a^2}}{2} \in \mathbb{C}$ of the quadratic Weil
polynomial $X^2 - a X + q$ in the closed upper half-plane when $a^2 \le 4q$. -/
noncomputable def quadraticWeilRoot (q : ℕ) (a : ℤ) : ℂ :=
  ((a : ℂ) + Complex.I * (Real.sqrt (4 * (q : ℝ) - (a : ℝ) ^ 2) : ℂ)) / 2

/-- Explicit formula for `WeilNumber.quadraticWeilRoot`. -/
lemma quadraticWeilRoot_def (q : ℕ) (a : ℤ) :
    quadraticWeilRoot q a =
      ((a : ℂ) + Complex.I * (Real.sqrt (4 * (q : ℝ) - (a : ℝ) ^ 2) : ℂ)) / 2 := rfl

/-- Real part of `WeilNumber.quadraticWeilRoot q a`, equal to $a / 2$. -/
@[simp, grind =]
lemma quadraticWeilRoot_re (q : ℕ) (a : ℤ) : (quadraticWeilRoot q a).re = (a : ℝ) / 2 := by
  simp [quadraticWeilRoot, add_div]

/-- Imaginary part of `WeilNumber.quadraticWeilRoot q a`, equal to $\sqrt{4q - a^2} / 2$. -/
@[simp, grind =]
lemma quadraticWeilRoot_im (q : ℕ) (a : ℤ) :
    (quadraticWeilRoot q a).im = Real.sqrt (4 * ↑q - ↑a ^ 2) / 2 := by
  simp [quadraticWeilRoot, add_div]

/-- Integer Frobenius power-trace sequence $t_n = \pi^n + \bar{\pi}^n \in \mathbb{Z}$ associated to
trace $a \in \mathbb{Z}$ and norm $q \in \mathbb{N}$, defined by $t_0 = 2$, $t_1 = a$, and
$t_{n+2} = a t_{n+1} - q t_n$. -/
def weilTraceSeq (q : ℕ) (a : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => a
  | n + 2 => a * weilTraceSeq q a (n + 1) - (q : ℤ) * weilTraceSeq q a n

/-- Explicit match equation for `WeilNumber.weilTraceSeq`. -/
lemma weilTraceSeq_def (q : ℕ) (a : ℤ) (n : ℕ) :
    weilTraceSeq q a n =
      match n with
      | 0 => 2
      | 1 => a
      | m + 2 => a * weilTraceSeq q a (m + 1) - (q : ℤ) * weilTraceSeq q a m := by
  cases n with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Zeroth term $t_0(q, a) = 2$ of `WeilNumber.weilTraceSeq`. -/
@[simp, grind =] lemma weilTraceSeq_zero (q : ℕ) (a : ℤ) : weilTraceSeq q a 0 = 2 := rfl

/-- First term $t_1(q, a) = a$ of `WeilNumber.weilTraceSeq`. -/
@[simp, grind =] lemma weilTraceSeq_one (q : ℕ) (a : ℤ) : weilTraceSeq q a 1 = a := rfl

/-- Two-step linear recurrence $t_{n+2}(q, a) = a t_{n+1}(q, a) - q t_n(q, a)$ for
`WeilNumber.weilTraceSeq`. -/
@[simp, grind =]
lemma weilTraceSeq_add_two (q : ℕ) (a : ℤ) (n : ℕ) :
    weilTraceSeq q a (n + 2) = a * weilTraceSeq q a (n + 1) - (q : ℤ) * weilTraceSeq q a n := rfl

/-- The integer Frobenius power-trace sequence `WeilNumber.weilTraceSeq q a n` coincides with the
evaluation of the first-kind Dickson polynomial `Polynomial.dickson 1 (q : ℤ) n` at $a$. -/
theorem weilTraceSeq_eq_dickson_one_eval (q : ℕ) (a : ℤ) (n : ℕ) :
    weilTraceSeq q a n = (Polynomial.dickson 1 (q : ℤ) n).eval a := by
  induction n using Nat.twoStepInduction with
  | zero => simp [weilTraceSeq]
  | one => simp [weilTraceSeq]
  | more n ih₀ ih₁ =>
    simp only [weilTraceSeq_add_two, Polynomial.dickson_add_two, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, ih₀, ih₁]

/-- A complex number $z \in \mathbb{C}$ is a quadratic Weil $q$-number if $q > 0$, $z + \bar{z}$ is
an integer, and $z \cdot \bar{z} = q$. -/
def IsWeilQNumber (q : ℕ) (z : ℂ) : Prop :=
  0 < q ∧ (∃ a : ℤ, z + star z = ↑a) ∧ z * star z = ↑q

/-- Definitional characterization of `WeilNumber.IsWeilQNumber`. -/
@[simp, grind =]
lemma isWeilQNumber_iff {q : ℕ} {z : ℂ} :
    IsWeilQNumber q z ↔ 0 < q ∧ (∃ a : ℤ, z + star z = ↑a) ∧ z * star z = ↑q := Iff.rfl

private lemma normSq_eq_of_mul_star {q : ℕ} {z : ℂ} (hmul : z * star z = ↑q) :
    Complex.normSq z = q := by
  rw [Complex.star_def, Complex.mul_conj] at hmul; exact_mod_cast hmul

/-- For any complex number $z \in \mathbb{C}$ with $z + \bar{z} = a$ and $z \cdot \bar{z} = q$,
the squared difference $(z - \bar{z})^2$ equals the quadratic discriminant $a^2 - 4q$. -/
theorem sq_sub_star_eq_intCast_sub {q : ℕ} {a : ℤ} {z : ℂ}
    (hadd : z + star z = ↑a) (hmul : z * star z = ↑q) :
    (z - star z) ^ 2 = ((a ^ 2 - 4 * (q : ℤ) : ℤ) : ℂ) := by
  calc
    (z - star z) ^ 2 = (z + star z) ^ 2 - 4 * (z * star z) := by ring
    _ = (a : ℂ) ^ 2 - 4 * (q : ℂ) := by rw [hadd, hmul]
    _ = ((a ^ 2 - 4 * (q : ℤ) : ℤ) : ℂ) := by push_cast; ring

/-- Any $z \in \mathbb{C}$ satisfying $z + \bar{z} = a \in \mathbb{Z}$ and
$z \cdot \bar{z} = q \in \mathbb{N}$ obeys the integer Hasse–Weil bound $a^2 \le 4q$. -/
theorem trace_sq_le_four_mul_of_add_star_of_mul_star {q : ℕ} {a : ℤ} {z : ℂ}
    (hadd : z + star z = ↑a) (hmul : z * star z = ↑q) :
    a ^ 2 ≤ 4 * (q : ℤ) := by
  have hre : 2 * z.re = a := by simpa [Complex.star_def, two_mul] using congr_arg Complex.re hadd
  have hnorm : z.re ^ 2 + z.im ^ 2 = q := by
    simpa [Complex.normSq_apply, sq] using normSq_eq_of_mul_star hmul
  exact_mod_cast (by rw [← hre, ← hnorm]; linarith [sq_nonneg z.im] : (a : ℝ) ^ 2 ≤ 4 * (q : ℝ))

/-- If $z + \bar{z} = a$ and $z \cdot \bar{z} = q$, then $z$ is fixed by complex conjugation if and
only if the quadratic discriminant vanishes ($a^2 = 4q$). -/
theorem star_eq_self_iff_trace_sq_eq_four_mul {q : ℕ} {a : ℤ} {z : ℂ}
    (hadd : z + star z = ↑a) (hmul : z * star z = ↑q) :
    star z = z ↔ a ^ 2 = 4 * (q : ℤ) := by
  rw [eq_comm, ← sub_eq_zero, ← sq_eq_zero_iff, sq_sub_star_eq_intCast_sub hadd hmul,
    Int.cast_eq_zero, sub_eq_zero]

/-- If $z \cdot \bar{z} = q$ for $q \in \mathbb{N}$, then $\|z\| = \sqrt{q}$. -/
theorem norm_eq_sqrt_of_mul_star {q : ℕ} {z : ℂ} (hmul : z * star z = ↑q) :
    ‖z‖ = Real.sqrt ↑q := by
  rw [Complex.norm_def, normSq_eq_of_mul_star hmul]

/-- If $z + \bar{z} = a$ and $z \cdot \bar{z} = q$, then $z$ is a root of $X^2 - a X + q = 0$. -/
theorem quadratic_eq_zero_of_add_star_of_mul_star {q : ℕ} {a : ℤ} {z : ℂ}
    (hadd : z + star z = ↑a) (hmul : z * star z = ↑q) :
    z ^ 2 - ↑a * z + ↑q = 0 := by rw [← hadd, ← hmul]; ring

end QuadraticWeilNumbers

section WeilTraceBounds

open scoped BigOperators

/-- For $q > 0$, the Frobenius–Verschiebung equations $z + \bar{z} = a$ and $z \cdot \bar{z} = q$
hold if and only if $z$ is a root of $X^2 - a X + q = 0$ with complex norm $\|z\| = \sqrt{q}$. -/
theorem add_star_and_mul_star_iff_quadratic_and_norm {q : ℕ} (hq : 0 < q) (a : ℤ) (z : ℂ) :
    z + star z = ↑a ∧ z * star z = ↑q ↔
      z ^ 2 - ↑a * z + ↑q = 0 ∧ ‖z‖ = Real.sqrt ↑q := by
  refine ⟨fun ⟨hadd, hmul⟩ ↦ ⟨quadratic_eq_zero_of_add_star_of_mul_star hadd hmul,
    norm_eq_sqrt_of_mul_star hmul⟩, fun ⟨hquad, hnorm⟩ ↦ ?_⟩
  have hmul : z * star z = ↑q := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm,
      Real.sq_sqrt (Nat.cast_nonneg q)]
    norm_cast
  have hz_ne : z ≠ 0 := fun h0 ↦ hq.ne' (by simpa [h0, eq_comm] using hmul)
  have hfac : z * (z + star z - ↑a) = 0 := by linear_combination hquad + hmul
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hz_ne), hmul⟩

/-- The sum of `WeilNumber.quadraticWeilRoot q a` and its complex conjugate equals $a$. -/
lemma quadraticWeilRoot_add_star (q : ℕ) (a : ℤ) :
    quadraticWeilRoot q a + star (quadraticWeilRoot q a) = ↑a := by
  simp only [quadraticWeilRoot, map_div₀, map_add, map_mul, Complex.star_def,
    map_intCast, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

/-- When $a^2 \le 4q$, the product of `WeilNumber.quadraticWeilRoot q a` and its conjugate is
$q$. -/
lemma quadraticWeilRoot_mul_star {q : ℕ} {a : ℤ} (ha : a ^ 2 ≤ 4 * (q : ℤ)) :
    quadraticWeilRoot q a * star (quadraticWeilRoot q a) = ↑q := by
  have hnonneg : 0 ≤ 4 * (q : ℝ) - (a : ℝ) ^ 2 := by
    have ha_real : (a : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by exact_mod_cast ha
    linarith
  rw [Complex.star_def, Complex.mul_conj]
  norm_cast
  rw [Complex.normSq_apply, quadraticWeilRoot_re, quadraticWeilRoot_im, div_mul_div_comm,
    div_mul_div_comm, Real.mul_self_sqrt hnonneg]
  ring

/-- Equivalence between the integer Hasse–Weil trace inequality $a_1^2 \le 4 g^2 q$ of genus $g$
and the archimedean bound $|a_1| \le 2 g \sqrt{q}$. -/
theorem sq_le_four_mul_sq_mul_iff_abs_le_two_mul_sqrt (g q : ℕ) (a₁ : ℤ) :
    a₁ ^ 2 ≤ 4 * (g : ℤ) ^ 2 * (q : ℤ) ↔ |(a₁ : ℝ)| ≤ 2 * (g : ℝ) * Real.sqrt (q : ℝ) := by
  have hnonneg : 0 ≤ 2 * (g : ℝ) * Real.sqrt (q : ℝ) := by positivity
  have hsq : (2 * (g : ℝ) * Real.sqrt (q : ℝ)) ^ 2 = (4 * (g : ℤ) ^ 2 * (q : ℤ) : ℤ) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]; push_cast; ring
  rw [← Int.cast_le (R := ℝ), Int.cast_pow, ← hsq, sq_le_sq, abs_of_nonneg hnonneg]

/-- Equivalence between the quadratic integer bound $a^2 \le 4q$ and the Hasse–Weil bound
$|a| \le 2\sqrt{q}$. -/
theorem sq_le_four_mul_iff_abs_le_two_mul_sqrt (q : ℕ) (a : ℤ) :
    a ^ 2 ≤ 4 * (q : ℤ) ↔ |(a : ℝ)| ≤ 2 * Real.sqrt (q : ℝ) := by
  simpa using sq_le_four_mul_sq_mul_iff_abs_le_two_mul_sqrt 1 q a

/-- For any $q \in \mathbb{N}$ and $a \in \mathbb{Z}$, there exists $z \in \mathbb{C}$ with
$z + \bar{z} = a$ and $z \cdot \bar{z} = q$ if and only if $a^2 \le 4q$. -/
theorem exists_add_star_and_mul_star_iff_sq_le (q : ℕ) (a : ℤ) :
    (∃ z : ℂ, z + star z = ↑a ∧ z * star z = ↑q) ↔ a ^ 2 ≤ 4 * (q : ℤ) :=
  ⟨fun ⟨_, hadd, hmul⟩ ↦ trace_sq_le_four_mul_of_add_star_of_mul_star hadd hmul,
    fun ha ↦ ⟨quadraticWeilRoot q a, quadraticWeilRoot_add_star q a, quadraticWeilRoot_mul_star ha⟩⟩

/-- For any $q \in \mathbb{N}$ and $a \in \mathbb{Z}$, there exists $z \in \mathbb{C}$ with
$z + \bar{z} = a$ and $z \cdot \bar{z} = q$ if and only if $|(a : \mathbb{R})| \le 2\sqrt{q}$. -/
theorem exists_add_star_and_mul_star_iff_abs_le (q : ℕ) (a : ℤ) :
    (∃ z : ℂ, z + star z = ↑a ∧ z * star z = ↑q) ↔
      |(a : ℝ)| ≤ 2 * Real.sqrt (q : ℝ) :=
  (exists_add_star_and_mul_star_iff_sq_le q a).trans (sq_le_four_mul_iff_abs_le_two_mul_sqrt q a)

/-- Four-way equivalence for quadratic Weil polynomials $X^2 - a X + q$ when $q > 0$:
Frobenius–Verschiebung realizability, Weil-circle root existence, non-positive discriminant
$a^2 \le 4q$, and the Hasse–Weil archimedean bound $|a| \le 2\sqrt{q}$. -/
theorem weilQuadratic_tfae {q : ℕ} (hq : 0 < q) (a : ℤ) :
    List.TFAE
      [∃ z : ℂ, z + star z = ↑a ∧ z * star z = ↑q,
        ∃ z : ℂ, z ^ 2 - ↑a * z + ↑q = 0 ∧ ‖z‖ = Real.sqrt ↑q,
        a ^ 2 ≤ 4 * (q : ℤ),
        |(a : ℝ)| ≤ 2 * Real.sqrt (q : ℝ)] := by
  tfae_have 1 ↔ 2 := exists_congr (add_star_and_mul_star_iff_quadratic_and_norm hq a)
  tfae_have 1 ↔ 3 := exists_add_star_and_mul_star_iff_sq_le q a
  tfae_have 3 ↔ 4 := sq_le_four_mul_iff_abs_le_two_mul_sqrt q a
  tfae_finish

/-- If $z + \bar{z} = a$ and $z \cdot \bar{z} = q$, then for every $n \in \mathbb{N}$ the $n$-th
power trace $z^n + \bar{z}^n$ equals the integer `WeilNumber.weilTraceSeq` at $n$. -/
theorem pow_add_star_pow_eq_weilTraceSeq {q : ℕ} {a : ℤ} {z : ℂ}
    (hadd : z + star z = ↑a) (hmul : z * star z = ↑q) (n : ℕ) :
    z ^ n + (star z) ^ n = (weilTraceSeq q a n : ℂ) := by
  rw [← Polynomial.dickson_one_eval_add hmul n, hadd, weilTraceSeq_eq_dickson_one_eval]
  change Polynomial.eval (Int.castRingHom ℂ a) _ = Int.castRingHom ℂ _
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, Polynomial.map_dickson]
  simp

private lemma pow_mul_star_pow_eq_pow {q : ℕ} {z : ℂ} (hmul : z * star z = ↑q) (n : ℕ) :
    z ^ n * star (z ^ n) = ((q ^ n : ℕ) : ℂ) := by
  rw [star_pow, ← mul_pow, hmul, Nat.cast_pow]

/-- Whenever $a^2 \le 4q$, every $n$-th base-change trace $t_n$ satisfies the Hasse–Weil bound
$t_n^2 \le 4 q^n$. -/
theorem weilTraceSeq_sq_le {q : ℕ} {a : ℤ} (ha : a ^ 2 ≤ 4 * (q : ℤ)) (n : ℕ) :
    (weilTraceSeq q a n) ^ 2 ≤ 4 * ((q ^ n : ℕ) : ℤ) := by
  let z := quadraticWeilRoot q a
  have hadd : z ^ n + star (z ^ n) = (weilTraceSeq q a n : ℂ) := by
    rw [star_pow]
    exact pow_add_star_pow_eq_weilTraceSeq
      (quadraticWeilRoot_add_star q a) (quadraticWeilRoot_mul_star ha) n
  exact trace_sq_le_four_mul_of_add_star_of_mul_star hadd
    (pow_mul_star_pow_eq_pow (quadraticWeilRoot_mul_star ha) n)

/-- If $z \cdot \bar{z} = q$ for $q \in \mathbb{N}$, then $\|z^n\| = q^{n/2}$ for every
$n \in \mathbb{N}$. -/
theorem norm_pow_eq_rpow {q : ℕ} {z : ℂ} (hmul : z * star z = ↑q) (n : ℕ) :
    ‖z ^ n‖ = (↑q : ℝ) ^ ((↑n : ℝ) / 2) := by
  rw [norm_pow, norm_eq_sqrt_of_mul_star hmul, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (Nat.cast_nonneg q)]
  ring_nf

/-- Archimedean Hasse–Weil bound for $n$-th Frobenius powers: if $z \cdot \bar{z} = q$, then
$|\mathrm{Re}(z^n + \overline{z^n})| \le 2 q^{n/2}$ for every $n \in \mathbb{N}$. -/
theorem abs_re_pow_add_star_pow_le {q : ℕ} {z : ℂ} (hmul : z * star z = ↑q) (n : ℕ) :
    |(z ^ n + star (z ^ n)).re| ≤ 2 * (↑q : ℝ) ^ ((↑n : ℝ) / 2) := by
  have hre : (z ^ n + star (z ^ n)).re = 2 * (z ^ n).re := by
    rw [Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  rw [hre, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ← norm_pow_eq_rpow hmul n]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (z ^ n)) (by norm_num)

/-- Sum of $g$ quadratic Weil traces satisfies the genus-$g$ Hasse–Weil trace bound
$\bigl(\sum_{j=1}^g a_j\bigr)^2 \le 4 g^2 q$. -/
theorem sum_trace_sq_le_four_mul_sq_mul {g q : ℕ} {a : Fin g → ℤ} {z : Fin g → ℂ}
    (hadd : ∀ j, z j + star (z j) = ↑(a j)) (hmul : ∀ j, z j * star (z j) = ↑q) :
    (∑ j : Fin g, a j) ^ 2 ≤ 4 * (g : ℤ) ^ 2 * (q : ℤ) := by
  rw [sq_le_four_mul_sq_mul_iff_abs_le_two_mul_sqrt]
  push_cast
  calc
    |∑ j : Fin g, (a j : ℝ)| ≤ ∑ j : Fin g, |(a j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin g, (2 * Real.sqrt (q : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦ (sq_le_four_mul_iff_abs_le_two_mul_sqrt q (a j)).mp
          (trace_sq_le_four_mul_of_add_star_of_mul_star (hadd j) (hmul j))
    _ = 2 * (g : ℝ) * Real.sqrt (q : ℝ) := by simp; ring

/-- Every quadratic Weil $q$-number satisfies $0 < q$. -/
lemma IsWeilQNumber.pos {q : ℕ} {z : ℂ} (h : IsWeilQNumber q z) : 0 < q := h.1

/-- Every quadratic Weil $q$-number $z$ satisfies $z + \bar{z} = a$ for some $a \in \mathbb{Z}$. -/
lemma IsWeilQNumber.exists_add_star {q : ℕ} {z : ℂ} (h : IsWeilQNumber q z) :
    ∃ a : ℤ, z + star z = ↑a := h.2.1

/-- Every quadratic Weil $q$-number $z$ satisfies $z \cdot \bar{z} = q$. -/
lemma IsWeilQNumber.mul_star {q : ℕ} {z : ℂ} (h : IsWeilQNumber q z) : z * star z = ↑q := h.2.2

/-- Every quadratic Weil $q$-number has complex norm $\sqrt{q}$. -/
theorem IsWeilQNumber.norm_eq_sqrt {q : ℕ} {z : ℂ} (h : IsWeilQNumber q z) :
    ‖z‖ = Real.sqrt ↑q := norm_eq_sqrt_of_mul_star h.mul_star

/-- Every quadratic Weil $q$-number is nonzero. -/
lemma IsWeilQNumber.ne_zero {q : ℕ} {z : ℂ} (h : IsWeilQNumber q z) : z ≠ 0 :=
  fun hz0 ↦ h.pos.ne' (by simpa [hz0, eq_comm] using h.mul_star)

/-- Explicit inverse formula $z^{-1} = q^{-1} \bar{z}$ for a quadratic Weil $q$-number. -/
theorem IsWeilQNumber.inv_eq {q : ℕ} {z : ℂ} (h : IsWeilQNumber q z) :
    z⁻¹ = (q : ℂ)⁻¹ * star z := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.pos.ne'
  exact inv_eq_of_mul_eq_one_right
    (by rw [← mul_assoc, mul_comm z, mul_assoc, h.mul_star, inv_mul_cancel₀ hq])

/-- Complex conjugation preserves quadratic Weil $q$-numbers. -/
theorem isWeilQNumber_star_iff {q : ℕ} {z : ℂ} :
    IsWeilQNumber q (star z) ↔ IsWeilQNumber q z := by
  simp only [isWeilQNumber_iff, star_star]
  rw [add_comm (star z) z, mul_comm (star z) z]

/-- Closure of quadratic Weil numbers under Frobenius powers: if $z$ is a quadratic Weil
$q$-number, then $z^n$ is a quadratic Weil $q^n$-number for every $n \in \mathbb{N}$. -/
theorem IsWeilQNumber.pow {q : ℕ} {z : ℂ} (h : IsWeilQNumber q z) (n : ℕ) :
    IsWeilQNumber (q ^ n) (z ^ n) := by
  rcases h.exists_add_star with ⟨a, hadd⟩
  refine ⟨Nat.pow_pos h.pos, ⟨weilTraceSeq q a n, ?_⟩, pow_mul_star_pow_eq_pow h.mul_star n⟩
  rw [star_pow]; exact pow_add_star_pow_eq_weilTraceSeq hadd h.mul_star n

/-- Non-real ordinary quadratic Weil $2$-number $\frac{1 + i\sqrt{7}}{2} \in \mathbb{C}$ of trace
$a = 1$. -/
noncomputable def weilNumberTwoTraceOne : ℂ := quadraticWeilRoot 2 1

/-- Explicit definition of `WeilNumber.weilNumberTwoTraceOne` as `quadraticWeilRoot 2 1`. -/
lemma weilNumberTwoTraceOne_def : weilNumberTwoTraceOne = quadraticWeilRoot 2 1 := rfl

/-- Real part of `WeilNumber.weilNumberTwoTraceOne`, equal to $1 / 2$. -/
@[simp, grind =]
lemma weilNumberTwoTraceOne_re : weilNumberTwoTraceOne.re = 1 / 2 := by
  simp [weilNumberTwoTraceOne]

/-- Imaginary part of `WeilNumber.weilNumberTwoTraceOne`, equal to $\sqrt{7} / 2$. -/
@[simp, grind =]
lemma weilNumberTwoTraceOne_im : weilNumberTwoTraceOne.im = Real.sqrt 7 / 2 := by
  simp [weilNumberTwoTraceOne]; norm_num

/-- The canonical root $\frac{1 + i\sqrt{7}}{2}$ is a quadratic Weil $2$-number. -/
theorem isWeilQNumber_weilNumberTwoTraceOne : IsWeilQNumber 2 weilNumberTwoTraceOne :=
  ⟨by decide, ⟨1, quadraticWeilRoot_add_star 2 1⟩, quadraticWeilRoot_mul_star (by decide)⟩

/-- The quadratic Weil $2$-number $\frac{1 + i\sqrt{7}}{2}$ has nonzero imaginary part. -/
theorem weilNumberTwoTraceOne_im_ne_zero : weilNumberTwoTraceOne.im ≠ 0 := by
  rw [weilNumberTwoTraceOne_im]; positivity

/-- Supersingular quadratic Weil $p$-number $i\sqrt{p} \in \mathbb{C}$ of trace $a = 0$. -/
noncomputable def supersingularWeilNumber (p : ℕ) : ℂ := Complex.I * (Real.sqrt (p : ℝ) : ℂ)

/-- Explicit formula for `WeilNumber.supersingularWeilNumber`. -/
lemma supersingularWeilNumber_def (p : ℕ) :
    supersingularWeilNumber p = Complex.I * (Real.sqrt (p : ℝ) : ℂ) := rfl

/-- Real part of `WeilNumber.supersingularWeilNumber p`, equal to $0$. -/
@[simp, grind =]
lemma supersingularWeilNumber_re (p : ℕ) : (supersingularWeilNumber p).re = 0 := by
  simp [supersingularWeilNumber]

/-- Imaginary part of `WeilNumber.supersingularWeilNumber p`, equal to $\sqrt{p}$. -/
@[simp, grind =]
lemma supersingularWeilNumber_im (p : ℕ) : (supersingularWeilNumber p).im = Real.sqrt ↑p := by
  simp [supersingularWeilNumber]

/-- The trace $z + \bar{z}$ of `WeilNumber.supersingularWeilNumber p` equals $0$. -/
lemma supersingularWeilNumber_add_star (p : ℕ) :
    supersingularWeilNumber p + star (supersingularWeilNumber p) = 0 := by
  simp only [supersingularWeilNumber, map_mul, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal]
  ring

/-- The norm $z \cdot \bar{z}$ of `WeilNumber.supersingularWeilNumber p` equals $p$. -/
lemma supersingularWeilNumber_mul_star (p : ℕ) :
    supersingularWeilNumber p * star (supersingularWeilNumber p) = ↑p := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_apply, supersingularWeilNumber_re,
    supersingularWeilNumber_im, zero_mul, zero_add, Real.mul_self_sqrt (Nat.cast_nonneg p)]
  norm_cast

/-- For $p > 0$, $i\sqrt{p}$ is a quadratic Weil $p$-number. -/
theorem isWeilQNumber_supersingularWeilNumber {p : ℕ} (hp : 0 < p) :
    IsWeilQNumber p (supersingularWeilNumber p) :=
  ⟨hp, ⟨0, by simpa using supersingularWeilNumber_add_star p⟩, supersingularWeilNumber_mul_star p⟩

/-- For $p > 0$, $i\sqrt{p}$ has nonzero imaginary part. -/
theorem supersingularWeilNumber_im_ne_zero {p : ℕ} (hp : 0 < p) :
    (supersingularWeilNumber p).im ≠ 0 := by
  rw [supersingularWeilNumber_im]
  exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)).ne'

/-- Negative witness: $2 \in \mathbb{C}$ is not a quadratic Weil $2$-number. -/
theorem not_isWeilQNumber_two_two : ¬ IsWeilQNumber 2 (2 : ℂ) := by
  rw [isWeilQNumber_iff]; rintro ⟨_, _, hmul⟩; norm_num [Complex.star_def] at hmul

/-- For $p \ge 5$, any integer trace $a \in \mathbb{Z}$ divisible by $p$ satisfying the Hasse–Weil
bound $a^2 \le 4p$ must equal $0$. -/
theorem eq_zero_of_dvd_of_sq_le_four_mul {p : ℕ} (hp : 5 ≤ p) {a : ℤ}
    (hdvd : (p : ℤ) ∣ a) (hsq : a ^ 2 ≤ 4 * (p : ℤ)) : a = 0 := by
  rcases hdvd with ⟨k, rfl⟩
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hp_int : (5 : ℤ) ≤ p := by exact_mod_cast hp
    have hk2 : 1 ≤ k ^ 2 := sq_pos_of_ne_zero hk
    nlinarith [mul_le_mul_of_nonneg_left hk2 (sq_nonneg (p : ℤ))]

/-- For a prime $p \ge 5$ and an integer $a$ with $a^2 \le 4p$, $p$ and $a$ are coprime in
$\mathbb{Z}$ if and only if $a \ne 0$. -/
theorem isCoprime_natCast_iff_ne_zero_of_sq_le_four_mul {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    {a : ℤ} (hsq : a ^ 2 ≤ 4 * (p : ℤ)) :
    IsCoprime (p : ℤ) a ↔ a ≠ 0 := by
  refine ⟨fun ⟨u, v, huv⟩ ha0 ↦ ?_, fun hne ↦ ?_⟩
  · subst ha0
    have h1 : u * (p : ℤ) = 1 := by simpa using huv
    exact hp.ne_one (by exact_mod_cast Int.eq_one_of_mul_eq_one_left (Nat.cast_nonneg p) h1)
  · by_contra hncop
    have hnc : ¬ p.Coprime a.natAbs := fun hc ↦ hncop ⟨Int.gcdA p a, Int.gcdB p a, by
      have hab := Int.gcd_eq_gcd_ab p a
      rw [Int.gcd, Int.natAbs_natCast, hc, Nat.cast_one] at hab; linarith⟩
    exact hne (eq_zero_of_dvd_of_sq_le_four_mul hp5
      (Int.ofNat_dvd_left.mpr (hp.coprime_iff_not_dvd.not_left.mp hnc)) hsq)

/-- Sum of local valuations $\sum_{w \in S,\, a_w \neq 0} f(w) v_w(a_w)$ of Frobenius traces at
places in $S$, measuring the norm-valuation contribution in Ribet's character-twist argument. -/
def normValuationSum {Place : Type*} (S : Finset Place)
    (a : Place → ℤ) (v : Place → ℤ → ℕ) (resDeg : Place → ℕ) : ℕ :=
  ∑ w ∈ S with a w ≠ 0, resDeg w * v w (a w)

/-- Explicit filtered-sum formula for `WeilNumber.normValuationSum`. -/
lemma normValuationSum_def {Place : Type*} (S : Finset Place)
    (a : Place → ℤ) (v : Place → ℤ → ℕ) (resDeg : Place → ℕ) :
    normValuationSum S a v resDeg = ∑ w ∈ S with a w ≠ 0, resDeg w * v w (a w) := rfl

/-- Filtered-finset expansion of `WeilNumber.normValuationSum`. -/
@[simp, grind =]
lemma normValuationSum_eq_sum_filter {Place : Type*} (S : Finset Place)
    (a : Place → ℤ) (v : Place → ℤ → ℕ) (resDeg : Place → ℕ) :
    normValuationSum S a v resDeg = ∑ w ∈ S.filter (fun w ↦ a w ≠ 0), resDeg w * v w (a w) := rfl

/-- The norm-valuation sum over the empty set of places is $0$. -/
theorem normValuationSum_empty {Place : Type*}
    (a : Place → ℤ) (v : Place → ℤ → ℕ) (resDeg : Place → ℕ) :
    normValuationSum ∅ a v resDeg = 0 := by simp [normValuationSum]

/-- Additivity of `WeilNumber.normValuationSum` over disjoint finite sets of places. -/
theorem normValuationSum_union_disjoint {Place : Type*} [DecidableEq Place]
    {S₁ S₂ : Finset Place} (hdisj : Disjoint S₁ S₂)
    (a : Place → ℤ) (v : Place → ℤ → ℕ) (resDeg : Place → ℕ) :
    normValuationSum (S₁ ∪ S₂) a v resDeg =
      normValuationSum S₁ a v resDeg + normValuationSum S₂ a v resDeg := by
  simp only [normValuationSum_eq_sum_filter, Finset.filter_union]
  exact Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

/-- If every trace $a_w$ vanishes on $S$, then `WeilNumber.normValuationSum` equals $0$. -/
theorem normValuationSum_eq_zero_of_forall_eq_zero {Place : Type*} {S : Finset Place}
    {a : Place → ℤ} (ha : ∀ w ∈ S, a w = 0) (v : Place → ℤ → ℕ) (resDeg : Place → ℕ) :
    normValuationSum S a v resDeg = 0 := by
  rw [normValuationSum_eq_sum_filter]
  apply Finset.sum_eq_zero; intro w hw; rw [Finset.mem_filter] at hw
  exact False.elim (hw.2 (ha w hw.1))

/-- Every single place $w \in S$ with $a_w \neq 0$ contributes at least $f(w) v_w(a_w)$ to
`WeilNumber.normValuationSum`. -/
theorem le_normValuationSum_of_mem {Place : Type*} {S : Finset Place}
    {w : Place} (hw : w ∈ S) {a : Place → ℤ} (haw : a w ≠ 0)
    (v : Place → ℤ → ℕ) (resDeg : Place → ℕ) :
    resDeg w * v w (a w) ≤ normValuationSum S a v resDeg := by
  rw [normValuationSum_eq_sum_filter]
  exact Finset.single_le_sum (f := fun x ↦ resDeg x * v x (a x)) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨hw, haw⟩)

end WeilTraceBounds

section FrobeniusVerschiebungSubalgebras

variable (A : Type*) {E : Type*} [CommSemiring A] [CommSemiring E] [Algebra A E]

/-- Given a commutative $A$-algebra $E$ and $\pi, \bar{\pi} \in E$, the Frobenius–Verschiebung
subalgebra $A[\pi, \bar{\pi}] \le E$ generated by $\{\pi, \bar{\pi}\}$. -/
def frobVerschiebungAlg (π πBar : E) : Subalgebra A E :=
  Algebra.adjoin A ({π, πBar} : Set E)

/-- Explicit `Algebra.adjoin` formula for `WeilNumber.frobVerschiebungAlg`. -/
lemma frobVerschiebungAlg_def (π πBar : E) :
    frobVerschiebungAlg A π πBar = Algebra.adjoin A ({π, πBar} : Set E) := rfl

/-- The first generator $\pi$ belongs to `WeilNumber.frobVerschiebungAlg A π πBar`. -/
@[simp]
lemma left_mem_frobVerschiebungAlg (π πBar : E) : π ∈ frobVerschiebungAlg A π πBar :=
  Algebra.subset_adjoin (Set.mem_insert π {πBar})

/-- The second generator $\bar{\pi}$ belongs to `WeilNumber.frobVerschiebungAlg A π πBar`. -/
@[simp]
lemma right_mem_frobVerschiebungAlg (π πBar : E) : πBar ∈ frobVerschiebungAlg A π πBar :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem π (Set.mem_singleton πBar))

/-- Universal property of $A[\pi, \bar{\pi}]$ with respect to subalgebra inclusion. -/
@[simp]
theorem frobVerschiebungAlg_le {π πBar : E} {S : Subalgebra A E} :
    frobVerschiebungAlg A π πBar ≤ S ↔ π ∈ S ∧ πBar ∈ S := by
  simp [frobVerschiebungAlg, Algebra.adjoin_le_iff, Set.insert_subset_iff]

/-- Given a commutative $A$-algebra $E$, $g \in \mathbb{N}$, and $\pi, \bar{\pi} \in E$, the
$A$-submodule of $E$ spanned by $\{\pi^i \bar{\pi}^j \mid i, j < 2g\}$. -/
def frobVerschiebungSpan (g : ℕ) (π πBar : E) : Submodule A E :=
  Submodule.span A
    (Set.range (fun p : Fin (2 * g) × Fin (2 * g) ↦ π ^ (p.1 : ℕ) * πBar ^ (p.2 : ℕ)))

/-- Explicit `Submodule.span` formula for `WeilNumber.frobVerschiebungSpan`. -/
lemma frobVerschiebungSpan_def (g : ℕ) (π πBar : E) :
    frobVerschiebungSpan A g π πBar =
      Submodule.span A
        (Set.range (fun p : Fin (2 * g) × Fin (2 * g) ↦ π ^ (p.1 : ℕ) * πBar ^ (p.2 : ℕ))) := rfl

/-- At genus $g = 0$, the Frobenius–Verschiebung span is trivial. -/
@[simp]
theorem frobVerschiebungSpan_zero (π πBar : E) : frobVerschiebungSpan A 0 π πBar = ⊥ := by
  simp [frobVerschiebungSpan]

/-- Submodule containment criterion for the finite-degree Frobenius–Verschiebung span. -/
@[simp]
theorem frobVerschiebungSpan_le {g : ℕ} {π πBar : E} {M : Submodule A E} :
    frobVerschiebungSpan A g π πBar ≤ M ↔
      ∀ i j : Fin (2 * g), π ^ (↑i : ℕ) * πBar ^ (↑j : ℕ) ∈ M := by
  simp [frobVerschiebungSpan, Submodule.span_le, Set.range_subset_iff, Prod.forall]

/-- Every element of the finite-degree Frobenius–Verschiebung span lies in the generated
Frobenius–Verschiebung subalgebra $A[\pi, \bar{\pi}]$. -/
theorem frobVerschiebungSpan_le_frobVerschiebungAlg (g : ℕ) (π πBar : E) :
    frobVerschiebungSpan A g π πBar ≤ (frobVerschiebungAlg A π πBar).toSubmodule := by
  rw [frobVerschiebungSpan_le]
  exact fun i j ↦ Subalgebra.mul_mem _
    (Subalgebra.pow_mem _ (left_mem_frobVerschiebungAlg A π πBar) i)
    (Subalgebra.pow_mem _ (right_mem_frobVerschiebungAlg A π πBar) j)

end FrobeniusVerschiebungSubalgebras

section FrobeniusVerschiebungOrders

/-- The Frobenius–Verschiebung $\mathbb{Z}$-order $\mathbb{Z}[z, \bar{z}] \le \mathbb{C}$ generated
by a complex Frobenius root $z$ and its conjugate $\bar{z}$, defined as the underlying subring of
the $\mathbb{Z}$-subalgebra generated by $\{z, \bar{z}\}$. -/
def frobVerschiebungOrder (z : ℂ) : Subring ℂ :=
  (frobVerschiebungAlg ℤ z (star z)).toSubring

/-- Explicit definition of `WeilNumber.frobVerschiebungOrder` via `frobVerschiebungAlg`. -/
lemma frobVerschiebungOrder_def (z : ℂ) :
    frobVerschiebungOrder z = (frobVerschiebungAlg ℤ z (star z)).toSubring := rfl

/-- The generator $z$ belongs to `WeilNumber.frobVerschiebungOrder z`. -/
@[simp]
lemma self_mem_frobVerschiebungOrder (z : ℂ) : z ∈ frobVerschiebungOrder z :=
  left_mem_frobVerschiebungAlg ℤ z (star z)

-- Not `@[simp]` since `RCLike.star_def` rewrites `star z` to `(starRingEnd ℂ) z`.
/-- The complex conjugate $\bar{z}$ belongs to `WeilNumber.frobVerschiebungOrder z`. -/
lemma star_mem_frobVerschiebungOrder (z : ℂ) : star z ∈ frobVerschiebungOrder z :=
  right_mem_frobVerschiebungAlg ℤ z (star z)

/-- The complex conjugate `(starRingEnd ℂ) z` belongs to `WeilNumber.frobVerschiebungOrder z`. -/
@[simp]
lemma conj_mem_frobVerschiebungOrder (z : ℂ) :
    (starRingEnd ℂ) z ∈ frobVerschiebungOrder z := by
  rw [← Complex.star_def]; exact star_mem_frobVerschiebungOrder z

/-- The Frobenius–Verschiebung order $\mathbb{Z}[z, \bar{z}]$ coincides with the subring closure of
$\{z, \bar{z}\}$ in $\mathbb{C}$. -/
theorem frobVerschiebungOrder_eq_closure (z : ℂ) :
    frobVerschiebungOrder z = Subring.closure ({z, star z} : Set ℂ) := by
  ext x; simp [frobVerschiebungOrder, frobVerschiebungAlg, Algebra.adjoin_int]

/-- Conjugating the generator leaves $\mathbb{Z}[z, \bar{z}]$ invariant. -/
theorem frobVerschiebungOrder_star (z : ℂ) :
    frobVerschiebungOrder (star z) = frobVerschiebungOrder z := by
  simp [frobVerschiebungOrder_eq_closure, Set.pair_comm]

/-- If $z \cdot \bar{z} = q$, then $(q : \mathbb{C})$ belongs to $\mathbb{Z}[z, \bar{z}]$. -/
theorem natCast_mem_frobVerschiebungOrder {q : ℕ} {z : ℂ} (hmul : z * star z = ↑q) :
    ↑q ∈ frobVerschiebungOrder z := by
  rw [← hmul]; exact mul_mem (self_mem_frobVerschiebungOrder z) (star_mem_frobVerschiebungOrder z)

end FrobeniusVerschiebungOrders

section NewtonPolygons

open scoped BigOperators

/-- A rational slope sequence $s : \mathrm{Fin}(2g) \to \mathbb{Q}$ is a **Newton polygon** of
dimension $g$ if $s$ is monotone, satisfies $0 \le s(i) \le 1$ for all $i$, obeys Poincaré slope
duality $s(\mathrm{rev}(i)) = 1 - s(i)$, and satisfies breakpoint integrality: for every slope
$r \in \mathbb{Q}$, the product of its multiplicity with $r$ is an integer. -/
def IsNewtonPolygon (g : ℕ) (s : Fin (2 * g) → ℚ) : Prop :=
  Monotone s ∧ (∀ i : Fin (2 * g), 0 ≤ s i ∧ s i ≤ 1) ∧
    (∀ i : Fin (2 * g), s i.rev = 1 - s i) ∧
    ∀ r : ℚ, ∃ k : ℤ,
      ((Finset.univ.filter fun i : Fin (2 * g) ↦ s i = r).card : ℚ) * r = k

/-- Definitional characterization of `WeilNumber.IsNewtonPolygon`. -/
@[simp, grind =]
lemma isNewtonPolygon_iff {g : ℕ} {s : Fin (2 * g) → ℚ} :
    IsNewtonPolygon g s ↔
      Monotone s ∧ (∀ i : Fin (2 * g), 0 ≤ s i ∧ s i ≤ 1) ∧
        (∀ i : Fin (2 * g), s i.rev = 1 - s i) ∧
        ∀ r : ℚ, ∃ k : ℤ,
          ((Finset.univ.filter fun i : Fin (2 * g) ↦ s i = r).card : ℚ) * r = k := Iff.rfl

/-- Every Newton polygon of dimension $g$ is monotone. -/
lemma IsNewtonPolygon.monotone {g : ℕ} {s : Fin (2 * g) → ℚ}
    (hs : IsNewtonPolygon g s) : Monotone s := hs.1

/-- Every slope in a Newton polygon of dimension $g$ is non-negative. -/
theorem IsNewtonPolygon.nonneg {g : ℕ} {s : Fin (2 * g) → ℚ}
    (hs : IsNewtonPolygon g s) (i : Fin (2 * g)) : 0 ≤ s i := (hs.2.1 i).1

/-- Every slope in a Newton polygon of dimension $g$ is at most $1$. -/
theorem IsNewtonPolygon.le_one {g : ℕ} {s : Fin (2 * g) → ℚ}
    (hs : IsNewtonPolygon g s) (i : Fin (2 * g)) : s i ≤ 1 := (hs.2.1 i).2

/-- Every Newton polygon $s$ of dimension $g$ satisfies $s(\mathrm{rev}(i)) = 1 - s(i)$. -/
lemma IsNewtonPolygon.rev_eq {g : ℕ} {s : Fin (2 * g) → ℚ}
    (hs : IsNewtonPolygon g s) (i : Fin (2 * g)) : s i.rev = 1 - s i := hs.2.2.1 i

/-- Every Newton polygon $s$ of dimension $g$ satisfies breakpoint integrality: for every
$r \in \mathbb{Q}$, the product of the multiplicity of $r$ in $s$ with $r$ is an integer. -/
lemma IsNewtonPolygon.exists_int_card_filter_mul {g : ℕ} {s : Fin (2 * g) → ℚ}
    (hs : IsNewtonPolygon g s) (r : ℚ) :
    ∃ k : ℤ, ((Finset.univ.filter fun i : Fin (2 * g) ↦ s i = r).card : ℚ) * r = k :=
  hs.2.2.2 r

/-- In a Newton polygon of dimension $g$, the reduced denominator of every slope $r \in \mathbb{Q}$
divides its multiplicity $\#\{i \in \mathrm{Fin}(2g) \mid s(i) = r\}$. -/
theorem IsNewtonPolygon.den_dvd_card_filter {g : ℕ} {s : Fin (2 * g) → ℚ}
    (hs : IsNewtonPolygon g s) (r : ℚ) :
    r.den ∣ (Finset.univ.filter fun i : Fin (2 * g) ↦ s i = r).card := by
  rcases hs.exists_int_card_filter_mul r with ⟨k, hk⟩
  set m := (Finset.univ.filter fun i : Fin (2 * g) ↦ s i = r).card
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
  have hr : r * (r.den : ℚ) = (r.num : ℚ) := by
    nth_rw 1 [← Rat.num_div_den r]
    exact div_mul_cancel₀ _ hden_ne
  have hmul_q : (m : ℚ) * (r.num : ℚ) = (k : ℚ) * (r.den : ℚ) := by
    rw [← hr, ← mul_assoc, hk]
  have hmul_z : (m : ℤ) * r.num = k * (r.den : ℤ) := by exact_mod_cast hmul_q
  have hdvd_z : (r.den : ℤ) ∣ (m : ℤ) * r.num := ⟨k, by linarith⟩
  have hdvd_n : r.den ∣ m * r.num.natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr hdvd_z
    simpa [Int.natAbs_mul] using h
  exact r.reduced.symm.dvd_of_dvd_mul_right hdvd_n

/-- Every slope $s(i)$ occurring in a Newton polygon of dimension $g$ has reduced denominator at
most $2g$. -/
theorem IsNewtonPolygon.den_le_two_mul {g : ℕ} {s : Fin (2 * g) → ℚ}
    (hs : IsNewtonPolygon g s) (i : Fin (2 * g)) : (s i).den ≤ 2 * g := by
  have hpos : 0 < (Finset.univ.filter fun j : Fin (2 * g) ↦ s j = s i).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hle_card : (s i).den ≤ (Finset.univ.filter fun j : Fin (2 * g) ↦ s j = s i).card :=
    Nat.le_of_dvd hpos (hs.den_dvd_card_filter (s i))
  exact hle_card.trans (by
    simpa using Finset.card_le_univ (Finset.univ.filter fun j : Fin (2 * g) ↦ s j = s i))

/-- Breakpoint integrality in partial-sum form: at every breakpoint $k \in \mathbb{N}$ separating
distinct slopes of a Newton polygon $s$, the partial slope sum $\sum_{i < k} s(i)$ is an
integer. -/
theorem IsNewtonPolygon.exists_int_sum_filter_lt {g : ℕ} {s : Fin (2 * g) → ℚ}
    (hs : IsNewtonPolygon g s) (k : ℕ)
    (hk : ∀ i j : Fin (2 * g), (i : ℕ) < k → k ≤ (j : ℕ) → s i ≠ s j) :
    ∃ n : ℤ, ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * g) ↦ (i : ℕ) < k), s i = n := by
  classical
  set A := Finset.univ.filter fun i : Fin (2 * g) ↦ (i : ℕ) < k
  choose c hc using hs.exists_int_card_filter_mul
  refine ⟨∑ r ∈ A.image s, c r, ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := s) (t := A.image s)
    (fun i hi ↦ Finset.mem_image_of_mem s hi), Int.cast_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
  have hha : (a : ℕ) < k := (Finset.mem_filter.mp ha).2
  have hfilt : A.filter (fun i : Fin (2 * g) ↦ s i = s a) =
      Finset.univ.filter (fun i : Fin (2 * g) ↦ s i = s a) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, and_iff_right_iff_imp]
    intro hsi
    by_contra hge
    exact hk a i hha (Nat.not_lt.mp hge) hsi.symm
  rw [hfilt, Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
    nsmul_eq_mul, hc (s a)]

/-- Every Newton polygon $s$ of dimension $g$ satisfies $s(i) + s(\mathrm{rev}(i)) = 1$ for all
$i$. -/
theorem IsNewtonPolygon.add_rev_eq_one {g : ℕ} {s : Fin (2 * g) → ℚ}
    (hs : IsNewtonPolygon g s) (i : Fin (2 * g)) : s i + s i.rev = 1 := by
  rw [hs.rev_eq i, add_sub_cancel]

/-- Every Newton polygon $s$ of dimension $g$ has total slope sum
$\sum_{i \in \mathrm{Fin}(2g)} s(i) = g$. -/
theorem IsNewtonPolygon.sum_eq {g : ℕ} {s : Fin (2 * g) → ℚ}
    (hs : IsNewtonPolygon g s) : ∑ i : Fin (2 * g), s i = (g : ℚ) := by
  have hrev : ∑ i : Fin (2 * g), s i.rev = ∑ i : Fin (2 * g), s i :=
    Equiv.sum_comp Fin.revPerm s
  have hsym : ∑ i : Fin (2 * g), s i.rev = 2 * (g : ℚ) - ∑ i : Fin (2 * g), s i := by
    calc
      ∑ i : Fin (2 * g), s i.rev = ∑ i : Fin (2 * g), (1 - s i) :=
        Finset.sum_congr rfl fun i _ ↦ hs.rev_eq i
      _ = (∑ _i : Fin (2 * g), (1 : ℚ)) - ∑ i : Fin (2 * g), s i := Finset.sum_sub_distrib _ _
      _ = 2 * (g : ℚ) - ∑ i : Fin (2 * g), s i := by simp
  linarith

/-- For every dimension $g \in \mathbb{N}$, there are only finitely many Newton polygons of
dimension $g$. -/
theorem setOf_isNewtonPolygon_finite (g : ℕ) :
    {s : Fin (2 * g) → ℚ | IsNewtonPolygon g s}.Finite := by
  let S : Finset ℚ :=
    (Finset.Icc (0 : ℤ) (2 * g : ℤ) ×ˢ Finset.Icc 1 (2 * g)).image
      fun p ↦ (p.1 : ℚ) / (p.2 : ℚ)
  refine (Set.finite_range fun (f : Fin (2 * g) → S) (i : Fin (2 * g)) ↦ (f i : ℚ)).subset ?_
  intro s hs
  have hmem : ∀ i : Fin (2 * g), s i ∈ S := fun i ↦ by
    have hden_le : (s i).den ≤ 2 * g := hs.den_le_two_mul i
    have hden_pos : (0 : ℚ) < ((s i).den : ℚ) := Nat.cast_pos.mpr (s i).den_pos
    have hnum_nonneg : 0 ≤ (s i).num := by
      have h : (0 : ℚ) ≤ ((s i).num : ℚ) / ((s i).den : ℚ) := by
        rw [Rat.num_div_den]; exact hs.nonneg i
      have h' : (0 : ℚ) ≤ ((s i).num : ℚ) := by
        have := mul_nonneg h hden_pos.le
        rwa [div_mul_cancel₀ _ hden_pos.ne'] at this
      exact_mod_cast h'
    have hnum_le_den : (s i).num ≤ ((s i).den : ℤ) := by
      have h : ((s i).num : ℚ) / ((s i).den : ℚ) ≤ 1 := by
        rw [Rat.num_div_den]; exact hs.le_one i
      have h' : ((s i).num : ℚ) ≤ ((s i).den : ℚ) := by
        have := mul_le_mul_of_nonneg_right h hden_pos.le
        rwa [div_mul_cancel₀ _ hden_pos.ne', one_mul] at this
      exact_mod_cast h'
    have hnum_le : (s i).num ≤ (2 * g : ℤ) :=
      hnum_le_den.trans (by exact_mod_cast hden_le)
    exact Finset.mem_image.mpr
      ⟨((s i).num, (s i).den),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hnum_nonneg, hnum_le⟩,
          Finset.mem_Icc.mpr ⟨(s i).den_pos, hden_le⟩⟩,
        Rat.num_div_den (s i)⟩
  exact ⟨fun i ↦ ⟨s i, hmem i⟩, rfl⟩

/-- A slope sequence $s : \mathrm{Fin}(2g) \to \mathbb{Q}$ is **ordinary** of dimension $g$ if it
is a Newton polygon and every slope $s(i)$ lies in $\{0, 1\}$. -/
def IsOrdinaryPolygon (g : ℕ) (s : Fin (2 * g) → ℚ) : Prop :=
  IsNewtonPolygon g s ∧ ∀ i : Fin (2 * g), s i = 0 ∨ s i = 1

/-- Definitional characterization of `WeilNumber.IsOrdinaryPolygon`. -/
@[simp, grind =]
lemma isOrdinaryPolygon_iff {g : ℕ} {s : Fin (2 * g) → ℚ} :
    IsOrdinaryPolygon g s ↔
      IsNewtonPolygon g s ∧ ∀ i : Fin (2 * g), s i = 0 ∨ s i = 1 := Iff.rfl

/-- Every ordinary polygon of dimension $g$ is a Newton polygon. -/
lemma IsOrdinaryPolygon.isNewtonPolygon {g : ℕ} {s : Fin (2 * g) → ℚ}
    (hs : IsOrdinaryPolygon g s) : IsNewtonPolygon g s := hs.1

/-- Every slope of an ordinary polygon of dimension $g$ equals $0$ or $1$. -/
lemma IsOrdinaryPolygon.eq_zero_or_eq_one {g : ℕ} {s : Fin (2 * g) → ℚ}
    (hs : IsOrdinaryPolygon g s) (i : Fin (2 * g)) : s i = 0 ∨ s i = 1 := hs.2 i

/-- A slope sequence $s : \mathrm{Fin}(2g) \to \mathbb{Q}$ is **supersingular** of dimension $g$ if
it is a Newton polygon and every slope $s(i)$ equals $1/2$. -/
def IsSupersingularPolygon (g : ℕ) (s : Fin (2 * g) → ℚ) : Prop :=
  IsNewtonPolygon g s ∧ ∀ i : Fin (2 * g), s i = 1 / 2

/-- Definitional characterization of `WeilNumber.IsSupersingularPolygon`. -/
@[simp, grind =]
lemma isSupersingularPolygon_iff {g : ℕ} {s : Fin (2 * g) → ℚ} :
    IsSupersingularPolygon g s ↔
      IsNewtonPolygon g s ∧ ∀ i : Fin (2 * g), s i = 1 / 2 := Iff.rfl

/-- Every supersingular polygon of dimension $g$ is a Newton polygon. -/
lemma IsSupersingularPolygon.isNewtonPolygon {g : ℕ} {s : Fin (2 * g) → ℚ}
    (hs : IsSupersingularPolygon g s) : IsNewtonPolygon g s := hs.1

/-- Every slope of a supersingular polygon of dimension $g$ equals $1/2$. -/
lemma IsSupersingularPolygon.eq_half {g : ℕ} {s : Fin (2 * g) → ℚ}
    (hs : IsSupersingularPolygon g s) (i : Fin (2 * g)) : s i = 1 / 2 := hs.2 i

/-- Canonical ordinary Newton polygon of dimension $g$, taking value $0$ on the first $g$ indices
and $1$ on the remaining $g$ indices. -/
def ordinaryPolygon (g : ℕ) : Fin (2 * g) → ℚ := fun i ↦ if ↑i < g then 0 else 1

/-- Explicit piecewise formula for `WeilNumber.ordinaryPolygon`. -/
lemma ordinaryPolygon_def (g : ℕ) :
    ordinaryPolygon g = fun i : Fin (2 * g) ↦ if (i : ℕ) < g then 0 else 1 := rfl

/-- Evaluation of `WeilNumber.ordinaryPolygon g` at index $i$. -/
@[simp, grind =]
lemma ordinaryPolygon_apply (g : ℕ) (i : Fin (2 * g)) :
    ordinaryPolygon g i = if ↑i < g then 0 else 1 := rfl

/-- Canonical supersingular Newton polygon of dimension $g$, equal to $1/2$ at every index. -/
def supersingularPolygon (g : ℕ) : Fin (2 * g) → ℚ := fun _ ↦ 1 / 2

/-- Explicit constant-$1/2$ formula for `WeilNumber.supersingularPolygon`. -/
lemma supersingularPolygon_def (g : ℕ) : supersingularPolygon g = fun _ ↦ 1 / 2 := rfl

/-- Evaluation of `WeilNumber.supersingularPolygon g` at index $i$, equal to $1 / 2$. -/
@[simp, grind =]
lemma supersingularPolygon_apply (g : ℕ) (i : Fin (2 * g)) :
    supersingularPolygon g i = 1 / 2 := rfl

/-- For every dimension $g$, `ordinaryPolygon g` is an ordinary Newton polygon. -/
theorem isOrdinaryPolygon_ordinaryPolygon (g : ℕ) :
    IsOrdinaryPolygon g (ordinaryPolygon g) := by
  refine ⟨⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun r ↦ ?_⟩, fun i ↦ ?_⟩
  · by_cases hi : (i : ℕ) < g <;> by_cases hj : (j : ℕ) < g <;> simp [hi, hj]; omega
  · by_cases hi : (i : ℕ) < g <;> simp [hi]
  · have hi := i.isLt; by_cases h1 : (i : ℕ) < g <;> simp [h1] <;> omega
  · by_cases hr0 : r = 0
    · exact ⟨0, by simp [hr0]⟩
    · by_cases hr1 : r = 1
      · exact ⟨(Finset.univ.filter fun i : Fin (2 * g) ↦ ordinaryPolygon g i = 1).card,
          by simp [hr1]⟩
      · have hempty : (Finset.univ.filter fun i : Fin (2 * g) ↦ ordinaryPolygon g i = r) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _
          simp only [ordinaryPolygon_apply]
          split_ifs <;> exact Ne.symm ‹_›
        exact ⟨0, by rw [hempty]; simp⟩
  · by_cases hi : (i : ℕ) < g <;> simp [hi]

/-- Uniqueness of the ordinary Newton polygon: any ordinary Newton polygon of dimension $g$ equals
`ordinaryPolygon g`. -/
theorem IsOrdinaryPolygon.eq_ordinaryPolygon {g : ℕ} {s : Fin (2 * g) → ℚ}
    (hs : IsOrdinaryPolygon g s) : s = ordinaryPolygon g := by
  ext i; have hi := i.isLt
  by_cases hlt : (i : ℕ) < g <;> simp only [ordinaryPolygon_apply, hlt, ↓reduceIte]
  · have hmono := hs.isNewtonPolygon.monotone
      (show i ≤ i.rev by rw [Fin.le_def, Fin.val_rev]; omega)
    rcases hs.eq_zero_or_eq_one i with h0 | h1
    · exact h0
    linarith [hs.isNewtonPolygon.rev_eq i]
  · have hmono := hs.isNewtonPolygon.monotone
      (show i.rev ≤ i by rw [Fin.le_def, Fin.val_rev]; omega)
    rcases hs.eq_zero_or_eq_one i with h0 | h1
    · linarith [hs.isNewtonPolygon.rev_eq i]
    exact h1

/-- A rational slope sequence $s$ is an ordinary Newton polygon of dimension $g$ if and only if
$s = \mathrm{ordinaryPolygon}\; g$. -/
theorem isOrdinaryPolygon_iff_eq_ordinaryPolygon {g : ℕ} {s : Fin (2 * g) → ℚ} :
    IsOrdinaryPolygon g s ↔ s = ordinaryPolygon g :=
  ⟨IsOrdinaryPolygon.eq_ordinaryPolygon, fun h ↦ h ▸ isOrdinaryPolygon_ordinaryPolygon g⟩

/-- Every ordinary Newton polygon of dimension $g$ has exactly $g$ slopes equal to $0$. -/
theorem IsOrdinaryPolygon.card_filter_eq_zero {g : ℕ} {s : Fin (2 * g) → ℚ}
    (hs : IsOrdinaryPolygon g s) :
    (Finset.univ.filter fun i : Fin (2 * g) ↦ s i = 0).card = g := by
  rw [hs.eq_ordinaryPolygon]
  have hsub : (Finset.univ.filter fun i : Fin (2 * g) ↦ ordinaryPolygon g i = 0) =
      Finset.univ.filter fun i : Fin (2 * g) ↦ (i : ℕ) < g := by ext i; simp
  rw [hsub]
  let emb : Fin g ↪ Fin (2 * g) :=
    ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦ by simpa [Fin.ext_iff] using h⟩
  have hmap : (Finset.univ.filter fun i : Fin (2 * g) ↦ (i : ℕ) < g) = Finset.univ.map emb := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hmap, Finset.card_map, Finset.card_fin]

/-- Every ordinary Newton polygon of dimension $g$ has exactly $g$ slopes equal to $1$. -/
theorem IsOrdinaryPolygon.card_filter_eq_one {g : ℕ} {s : Fin (2 * g) → ℚ}
    (hs : IsOrdinaryPolygon g s) :
    (Finset.univ.filter fun i : Fin (2 * g) ↦ s i = 1).card = g := by
  have hcompl : (Finset.univ.filter fun i : Fin (2 * g) ↦ s i = 1) =
      (Finset.univ.filter fun i : Fin (2 * g) ↦ s i = 0)ᶜ := by
    ext i; rcases hs.eq_zero_or_eq_one i with h0 | h1 <;> [simp [h0]; simp [h1]]
  rw [hcompl, Finset.card_compl, Fintype.card_fin, hs.card_filter_eq_zero]; omega

/-- For every dimension $g$, `supersingularPolygon g` is a supersingular Newton polygon. -/
theorem isSupersingularPolygon_supersingularPolygon (g : ℕ) :
    IsSupersingularPolygon g (supersingularPolygon g) := by
  refine ⟨⟨monotone_const, fun _ ↦ ?_, fun _ ↦ ?_, fun r ↦ ?_⟩, fun _ ↦ rfl⟩
  · norm_num
  · norm_num
  · by_cases hr : r = 1 / 2
    · refine ⟨g, ?_⟩
      subst hr
      simp [supersingularPolygon]
      ring
    · have hempty :
          (Finset.univ.filter fun i : Fin (2 * g) ↦ supersingularPolygon g i = r) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _
        exact Ne.symm hr
      exact ⟨0, by rw [hempty]; simp⟩

/-- A rational slope sequence $s$ is a supersingular Newton polygon of dimension $g$ if and only if
$s = \mathrm{supersingularPolygon}\; g$. -/
theorem isSupersingularPolygon_iff_eq_supersingularPolygon
    {g : ℕ} {s : Fin (2 * g) → ℚ} :
    IsSupersingularPolygon g s ↔ s = supersingularPolygon g :=
  ⟨fun hs ↦ funext hs.eq_half, fun h ↦ h ▸ isSupersingularPolygon_supersingularPolygon g⟩

/-- Every slope in an ordinary Newton polygon is distinct from $1/2$. -/
theorem IsOrdinaryPolygon.ne_half {g : ℕ} {s : Fin (2 * g) → ℚ}
    (hs : IsOrdinaryPolygon g s) (i : Fin (2 * g)) : s i ≠ 1 / 2 := by
  rcases hs.eq_zero_or_eq_one i with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num

/-- For positive dimension $g > 0$, no ordinary Newton polygon is supersingular. -/
theorem IsOrdinaryPolygon.not_isSupersingularPolygon {g : ℕ} (hg : 0 < g)
    {s : Fin (2 * g) → ℚ} (hs : IsOrdinaryPolygon g s) :
    ¬ IsSupersingularPolygon g s := fun hss ↦
  hs.ne_half ⟨0, by omega⟩ (hss.eq_half ⟨0, by omega⟩)

/-- Mixed genus-$2$ Newton polygon $(0, 1/2, 1/2, 1)$ arising from the product of an ordinary
elliptic curve and a supersingular elliptic curve. -/
def mixedPolygonTwo : Fin (2 * 2) → ℚ := ![0, 1 / 2, 1 / 2, 1]

/-- Explicit vector formula for `WeilNumber.mixedPolygonTwo`. -/
lemma mixedPolygonTwo_def : mixedPolygonTwo = ![0, 1 / 2, 1 / 2, 1] := rfl

/-- Value of `WeilNumber.mixedPolygonTwo` at index `0`, equal to $0$. -/
@[simp, grind =] lemma mixedPolygonTwo_zero : mixedPolygonTwo 0 = 0 := rfl

/-- Value of `WeilNumber.mixedPolygonTwo` at index `1`, equal to $1 / 2$. -/
@[simp, grind =] lemma mixedPolygonTwo_one : mixedPolygonTwo 1 = 1 / 2 := rfl

/-- Value of `WeilNumber.mixedPolygonTwo` at index `2`, equal to $1 / 2$. -/
@[simp, grind =] lemma mixedPolygonTwo_two : mixedPolygonTwo 2 = 1 / 2 := rfl

/-- Value of `WeilNumber.mixedPolygonTwo` at index `3`, equal to $1$. -/
@[simp, grind =] lemma mixedPolygonTwo_three : mixedPolygonTwo 3 = 1 := rfl

/-- The slope sequence $(0, 1/2, 1/2, 1)$ is a genus-$2$ Newton polygon. -/
theorem isNewtonPolygon_mixedPolygonTwo : IsNewtonPolygon 2 mixedPolygonTwo := by
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun r ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  · fin_cases i <;> simp <;> norm_num
  · fin_cases i <;> simp [Fin.rev] <;> norm_num
  · by_cases hr0 : r = 0
    · exact ⟨0, by simp [hr0]⟩
    · by_cases hr1 : r = 1
      · exact ⟨(Finset.univ.filter fun i : Fin (2 * 2) ↦ mixedPolygonTwo i = 1).card,
          by simp [hr1]⟩
      · by_cases hrh : r = 1 / 2
        · subst hrh
          have hfilt :
              (Finset.univ.filter fun i : Fin (2 * 2) ↦ mixedPolygonTwo i = 1 / 2) = {1, 2} := by
            ext i; fin_cases i <;> simp
          have hcard : ({1, 2} : Finset (Fin (2 * 2))).card = 2 := by decide
          exact ⟨1, by rw [hfilt, hcard]; norm_num⟩
        · have hempty :
              (Finset.univ.filter fun i : Fin (2 * 2) ↦ mixedPolygonTwo i = r) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro i _
            fin_cases i
            · exact Ne.symm hr0
            · exact Ne.symm hrh
            · exact Ne.symm hrh
            · exact Ne.symm hr1
          exact ⟨0, by rw [hempty]; simp⟩

/-- The genus-$2$ mixed Newton polygon $(0, 1/2, 1/2, 1)$ is not ordinary. -/
theorem not_isOrdinaryPolygon_mixedPolygonTwo : ¬ IsOrdinaryPolygon 2 mixedPolygonTwo := fun h ↦ by
  have h1 := h.eq_zero_or_eq_one 1; rw [mixedPolygonTwo_one] at h1; norm_num at h1

/-- The genus-$2$ mixed Newton polygon $(0, 1/2, 1/2, 1)$ is not supersingular. -/
theorem not_isSupersingularPolygon_mixedPolygonTwo :
    ¬ IsSupersingularPolygon 2 mixedPolygonTwo := fun h ↦ by
  have h0 := h.eq_half 0; rw [mixedPolygonTwo_zero] at h0; norm_num at h0

/-- For $g > 0$, the constant zero sequence is not a Newton polygon of dimension $g$. -/
theorem not_isNewtonPolygon_const_zero {g : ℕ} (hg : 0 < g) :
    ¬ IsNewtonPolygon g (fun _ : Fin (2 * g) ↦ 0) := fun h ↦ by
  have hsum := h.sum_eq; simp at hsum; exact (Nat.cast_ne_zero.mpr hg.ne') hsum.symm

/-- The non-lattice slope sequence $(1/3, 2/3)$ fails breakpoint integrality and is therefore not a
Newton polygon of dimension $1$. -/
theorem not_isNewtonPolygon_one_third_two_thirds :
    ¬ IsNewtonPolygon 1 ![1 / 3, 2 / 3] := fun h ↦ by
  rcases h.exists_int_card_filter_mul (1 / 3) with ⟨k, hk⟩
  have hfilt :
      (Finset.univ.filter fun i : Fin (2 * 1) ↦ (![1 / 3, 2 / 3] : Fin (2 * 1) → ℚ) i = 1 / 3) =
        {0} := by
    ext i; fin_cases i <;> simp; norm_num
  rw [hfilt, Finset.card_singleton, Nat.cast_one, one_mul] at hk
  have h3k : (3 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (3 * (k : ℚ)) = 1)
  omega

/-- Classification of dimension-$1$ Newton polygons: a slope sequence $s : \mathrm{Fin}(2) \to
\mathbb{Q}$ is a Newton polygon of dimension $1$ if and only if it is ordinary $(0, 1)$ or
supersingular $(1/2, 1/2)$. -/
theorem isNewtonPolygon_one_iff {s : Fin (2 * 1) → ℚ} :
    IsNewtonPolygon 1 s ↔ s = ordinaryPolygon 1 ∨ s = supersingularPolygon 1 := by
  refine ⟨fun hs ↦ ?_, ?_⟩
  · have h01 : s 0 ≤ s 1 := hs.monotone (by decide)
    have hrev : s 1 = 1 - s 0 := by simpa [Fin.rev] using hs.rev_eq 0
    have h0_nonneg : 0 ≤ s 0 := hs.nonneg 0
    rcases lt_or_eq_of_le h01 with hlt | heq
    · left
      have hfilt : (Finset.univ.filter fun i : Fin (2 * 1) ↦ s i = s 0) = {0} := by
        ext i; fin_cases i
        · simp
        · simp [hlt.ne']
      rcases hs.exists_int_card_filter_mul (s 0) with ⟨k, hk⟩
      rw [hfilt, Finset.card_singleton, Nat.cast_one, one_mul] at hk
      have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast (hk ▸ h0_nonneg)
      have hk1 : (k : ℚ) < 1 / 2 := by rw [← hk]; linarith
      have hk_zero : k = 0 := by
        have h2k : (2 * k : ℤ) < 1 := by exact_mod_cast (by linarith : (2 * (k : ℚ)) < 1)
        omega
      have hs0 : s 0 = 0 := by rw [hk, hk_zero, Int.cast_zero]
      have hs1 : s 1 = 1 := by linarith
      ext i; fin_cases i <;> simp [hs0, hs1]
    · right
      have hs0 : s 0 = 1 / 2 := by linarith
      have hs1 : s 1 = 1 / 2 := by linarith
      ext i; fin_cases i <;> simp [hs0, hs1]
  · rintro (rfl | rfl)
    · exact (isOrdinaryPolygon_ordinaryPolygon 1).isNewtonPolygon
    · exact (isSupersingularPolygon_supersingularPolygon 1).isNewtonPolygon

/-- Classification of dimension-$2$ Newton polygons: a slope sequence $s : \mathrm{Fin}(4) \to
\mathbb{Q}$ is a Newton polygon of dimension $2$ if and only if it is ordinary $(0, 0, 1, 1)$,
mixed $(0, 1/2, 1/2, 1)$, or supersingular $(1/2, 1/2, 1/2, 1/2)$. -/
theorem isNewtonPolygon_two_iff {s : Fin (2 * 2) → ℚ} :
    IsNewtonPolygon 2 s ↔
      s = ordinaryPolygon 2 ∨ s = mixedPolygonTwo ∨ s = supersingularPolygon 2 := by
  refine ⟨fun hs ↦ ?_, ?_⟩
  · have h01 : s 0 ≤ s 1 := hs.monotone (by decide)
    have h12 : s 1 ≤ s 2 := hs.monotone (by decide)
    have h23 : s 2 ≤ s 3 := hs.monotone (by decide)
    have hrev0 : s 3 = 1 - s 0 := by simpa [Fin.rev] using hs.rev_eq 0
    have hrev1 : s 2 = 1 - s 1 := by simpa [Fin.rev] using hs.rev_eq 1
    have h0_nonneg : 0 ≤ s 0 := hs.nonneg 0
    have h1_le : s 1 ≤ 1 / 2 := by linarith
    have h0_le : s 0 ≤ 1 / 2 := h01.trans h1_le
    rcases lt_or_eq_of_le h0_le with h0_lt | h0_eq
    · rcases lt_or_eq_of_le h01 with h01_lt | h01_eq
      · have hfilt0 : (Finset.univ.filter fun i : Fin (2 * 2) ↦ s i = s 0) = {0} := by
          ext i; fin_cases i
          · simp
          · simp [h01_lt.ne']
          · simp [(lt_of_lt_of_le h01_lt h12).ne']
          · simp [(by linarith : s 0 < s 3).ne']
        rcases hs.exists_int_card_filter_mul (s 0) with ⟨k, hk⟩
        rw [hfilt0, Finset.card_singleton, Nat.cast_one, one_mul] at hk
        have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast (hk ▸ h0_nonneg)
        have h2k : (2 * k : ℤ) < 1 := by exact_mod_cast (by linarith : 2 * (k : ℚ) < 1)
        have hs0 : s 0 = 0 := by rw [hk, show k = 0 by omega, Int.cast_zero]
        have hs3 : s 3 = 1 := by linarith
        rcases lt_or_eq_of_le h1_le with h1_lt | h1_eq
        · exfalso
          have hfilt1 : (Finset.univ.filter fun i : Fin (2 * 2) ↦ s i = s 1) = {1} := by
            ext i; fin_cases i
            · simp [h01_lt.ne]
            · simp
            · simp [(by linarith : s 1 < s 2).ne']
            · simp [(by linarith : s 1 < s 3).ne']
          rcases hs.exists_int_card_filter_mul (s 1) with ⟨m, hm⟩
          rw [hfilt1, Finset.card_singleton, Nat.cast_one, one_mul] at hm
          have hm_pos : (0 : ℤ) < m := by exact_mod_cast (by linarith : (0 : ℚ) < m)
          have h2m : (2 * m : ℤ) < 1 := by exact_mod_cast (by linarith : 2 * (m : ℚ) < 1)
          omega
        · right; left
          have hs2 : s 2 = 1 / 2 := by linarith
          ext i; fin_cases i <;> simp [hs0, h1_eq, hs2, hs3]
      · left
        have hfilt0 : (Finset.univ.filter fun i : Fin (2 * 2) ↦ s i = s 0) = {0, 1} := by
          ext i; fin_cases i
          · simp
          · simp [h01_eq]
          · simp [(by linarith : s 0 < s 2).ne']
          · simp [(by linarith : s 0 < s 3).ne']
        rcases hs.exists_int_card_filter_mul (s 0) with ⟨k, hk⟩
        have hcard : ({0, 1} : Finset (Fin (2 * 2))).card = 2 := by decide
        rw [hfilt0, hcard, Nat.cast_ofNat] at hk
        have hk0 : (0 : ℤ) ≤ k := by exact_mod_cast (by linarith : (0 : ℚ) ≤ k)
        have hk1 : k < 1 := by exact_mod_cast (by linarith : (k : ℚ) < 1)
        have hs0 : s 0 = 0 := by
          have hk_zero : k = 0 := by omega
          rw [hk_zero, Int.cast_zero] at hk
          linarith
        have hs1 : s 1 = 0 := by linarith
        have hs2 : s 2 = 1 := by linarith
        have hs3 : s 3 = 1 := by linarith
        ext i; fin_cases i <;> simp [hs0, hs1, hs2, hs3]
    · right; right
      have hs1 : s 1 = 1 / 2 := by linarith
      have hs2 : s 2 = 1 / 2 := by linarith
      have hs3 : s 3 = 1 / 2 := by linarith
      ext i; fin_cases i <;> simp [h0_eq, hs1, hs2, hs3]
  · rintro (rfl | rfl | rfl)
    · exact (isOrdinaryPolygon_ordinaryPolygon 2).isNewtonPolygon
    · exact isNewtonPolygon_mixedPolygonTwo
    · exact (isSupersingularPolygon_supersingularPolygon 2).isNewtonPolygon

end NewtonPolygons

end WeilNumber
