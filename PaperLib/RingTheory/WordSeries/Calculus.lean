module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.RingTheory.WordSeries.Filtration
public import TauCeti.RingTheory.WordSeries.PowerSeries

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.OfFn

/-!
# Formal Calculus on Noncommutative Word Series

This module develops the formal algebraic calculus on noncommutative multivariate formal power
series `TauCeti.WordSeries ι R` ($R\langle\langle z_i : i \in \iota \rangle\rangle$ over
`FreeMonoid ι`): multiplicative inversion via word-composition sums, multivariate formal
substitution and its associativity, right and left multiplicative shift substitutions
(`z_i ↦ z_i * S` and `z_i ↦ S * z_i`) with their compositional inverses and unique solutions to
cumulant-type functional equations, the noncommutative multivariate formal inverse function
theorem, degree-homogeneous scaling, and the univariate `R`-algebra equivalence with
`PowerSeries R`.

## Main declarations

- `TauCeti.WordSeries.wordFactorizations`, `TauCeti.WordSeries.nonemptyCompositions`,
  `TauCeti.WordSeries.invOneSub`, `TauCeti.WordSeries.invUnit`,
  `PaperLib.RingTheory.WordSeries.unitOfConstantCoeffEqOne`,
  `PaperLib.RingTheory.WordSeries.isUnit_iff_isUnit_constantCoeff`: word-composition sums,
  geometric inverse `(1 - f)⁻¹`, unipotent inverse, and unit characterization by invertible
  constant term.
- `TauCeti.WordSeries.wordsOfLength`, `TauCeti.WordSeries.wordsOfLengthLe`,
  `TauCeti.WordSeries.subst`, `TauCeti.WordSeries.substAlgHom`,
  `TauCeti.WordSeries.subst_subst`: multivariate formal substitution, its `R`-algebra homomorphism,
  and associativity.
- `TauCeti.WordSeries.substRight`, `TauCeti.WordSeries.substLeft`, `TauCeti.WordSeries.invRight`,
  `TauCeti.WordSeries.invLeft`, `TauCeti.WordSeries.substRightAlgEquiv`,
  `TauCeti.WordSeries.substLeftAlgEquiv`, `TauCeti.WordSeries.existsUnique_eq_one_add_substRight`,
  `TauCeti.WordSeries.existsUnique_eq_one_add_substLeft`: multiplicative shift substitutions, their
  inverses, and unique solutions to `M = 1 + R(z M)` and `M = 1 + R(M z)`.
- `TauCeti.WordSeries.linearPart`, `TauCeti.WordSeries.linearFamily`,
  `TauCeti.WordSeries.IsFormalInvertible`, `TauCeti.WordSeries.formalInv`,
  `TauCeti.WordSeries.formalSubstAlgEquiv`,
  `TauCeti.WordSeries.isFormalInvertible_iff_isUnit_linearPart`,
  `TauCeti.WordSeries.isFormalInvertible_iff_isUnit_det_linearPart`: linear part, chain rule, and
  the noncommutative multivariate formal inverse function theorem.
- `TauCeti.WordSeries.scale`, `TauCeti.WordSeries.scaleAlgHom`,
  `PaperLib.RingTheory.WordSeries.powerSeriesAlgEquiv`: degree-homogeneous scaling and univariate
  `R`-algebra equivalence with `PowerSeries R`.
-/

public section

noncomputable section

namespace TauCeti.WordSeries

private theorem freeMonoid_mul_left_cancel {ι : Type*} {a b c : FreeMonoid ι}
    (h : a * b = a * c) : b = c := by
  apply FreeMonoid.ext; have hl := congrArg FreeMonoid.toList h
  simp only [FreeMonoid.toList_mul] at hl; exact List.append_cancel_left hl

@[simp] private theorem freeMonoid_of_eq_of {ι : Type*} {i j : ι} :
    FreeMonoid.of i = FreeMonoid.of j ↔ i = j := FreeMonoid.of_injective.eq_iff

private theorem one_eq_monomial_one {ι R : Type*} [Semiring R] :
    (1 : WordSeries ι R) = monomial 1 1 := by ext w; classical simp
private theorem X_eq_monomial {ι R : Type*} [Semiring R] (i : ι) :
    (X i : WordSeries ι R) = monomial (FreeMonoid.of i) 1 := by ext w; classical simp

private theorem coeff_finset_sum {ι α R : Type*} [AddCommMonoid R] (w : FreeMonoid ι)
    (s : Finset α) (f : α → WordSeries ι R) :
    coeff w (∑ a ∈ s, f a) = ∑ a ∈ s, coeff w (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem coeff_X_mul_left {ι R : Type*} [Semiring R] (i : ι) (v : FreeMonoid ι)
    (f : WordSeries ι R) : coeff (FreeMonoid.of i * v) (X i * f) = coeff v f := by
  rw [X_eq_monomial, coeff_monomial_mul, one_mul]

private theorem freeMonoid_length_mul {ι : Type*} {w : FreeMonoid ι}
    {p : FreeMonoid ι × FreeMonoid ι} (hp : p ∈ Finset.mulAntidiagonal w) :
    p.1.toList.length + p.2.toList.length = w.toList.length := by
  simpa only [FreeMonoid.toList_mul, List.length_append] using
    congrArg (fun v : FreeMonoid ι ↦ v.toList.length) (Finset.mem_mulAntidiagonal.mp hp)

private theorem constantCoeff_X_mul {ι R : Type*} [Semiring R] (s : WordSeries ι R) (i : ι) :
    constantCoeff (X i * s) = 0 := by simp
private theorem constantCoeff_mul_X {ι R : Type*} [Semiring R] (s : WordSeries ι R) (i : ι) :
    constantCoeff (s * X i) = 0 := by simp

private def approxLimit {ι R : Type*} (seq : ℕ → WordSeries ι R) : WordSeries ι R :=
  mk fun w ↦ coeff w (seq (w.toList.length + 1))

private theorem coeff_approxLimit_eq {ι R : Type*} {seq : ℕ → WordSeries ι R}
    (hstep : ∀ n w, w.toList.length < n + 1 → coeff w (seq (n + 1)) = coeff w (seq n))
    {n : ℕ} {w : FreeMonoid ι} (hw : w.toList.length < n + 1) :
    coeff w (approxLimit seq) = coeff w (seq n) := by
  have hst : ∀ {a b}, a ≤ b → ∀ v : FreeMonoid ι, v.toList.length < a + 1 →
      coeff v (seq b) = coeff v (seq a) := by
    intro a b hab; induction b, hab using Nat.le_induction with
    | base => intro _ _; rfl
    | succ k _ ih => intro v hv; rw [hstep k v (by omega), ih v hv]
  rw [approxLimit, coeff_mk]
  by_cases h : w.toList.length + 1 ≤ n
  · exact (hst h w (by omega)).symm
  · exact hst (by omega) w hw

/-! ### Multiplicative inversion and word-composition sums -/

section Inversion

variable {ι R : Type*}

/-- The finite set of all ordered `k`-tuples of words whose concatenation equals `w`. -/
def wordFactorizations (w : FreeMonoid ι) : ℕ → Finset (List (FreeMonoid ι))
  | 0 => by classical exact if w = 1 then {[]} else ∅
  | k + 1 => by
    classical
    exact (Finset.mulAntidiagonal w).biUnion fun p ↦ (wordFactorizations p.2 k).image (p.1 :: ·)

@[simp] theorem mem_wordFactorizations (w : FreeMonoid ι) (k : ℕ) (L : List (FreeMonoid ι)) :
    L ∈ wordFactorizations w k ↔ L.length = k ∧ L.prod = w := by
  induction k generalizing w L with
  | zero =>
    classical
    simp only [wordFactorizations]; split_ifs with hw
    · simp only [Finset.mem_singleton, List.length_eq_zero_iff]
      exact ⟨fun h ↦ by subst h; exact ⟨rfl, hw.symm⟩, fun h ↦ h.1⟩
    · simp only [Finset.notMem_empty, false_iff, not_and]; intro hlen hprod
      rw [List.length_eq_zero_iff.mp hlen, List.prod_nil] at hprod; exact hw hprod.symm
  | succ k ih =>
    classical
    simp only [wordFactorizations, Finset.mem_biUnion, Finset.mem_mulAntidiagonal, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u, v⟩, huv, L', hL', rfl⟩
      rw [ih] at hL'; exact ⟨by simp [hL'.1], by simp [List.prod_cons, hL'.2, huv]⟩
    · rintro ⟨hlen, hprod⟩; cases L with
      | nil => simp at hlen
      | cons u L' =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen; simp only [List.prod_cons] at hprod
        exact ⟨(u, L'.prod), hprod, L', (ih L'.prod L').mpr ⟨hlen, rfl⟩, rfl⟩

/-- The finite set of all compositions of `w` into nonempty subwords. -/
def nonemptyCompositions (w : FreeMonoid ι) : Finset (List (FreeMonoid ι)) := by
  classical
  exact ((Finset.range (w.toList.length + 1)).biUnion (wordFactorizations w)).filter
    fun L ↦ ∀ u ∈ L, u ≠ 1

private theorem length_le_prod_length_of_ne_one {L : List (FreeMonoid ι)} (hL : ∀ u ∈ L, u ≠ 1) :
    L.length ≤ L.prod.toList.length := by
  induction L with
  | nil => simp
  | cons u L' ih =>
    have hu_pos : 1 ≤ u.toList.length := by
      by_contra h
      exact hL u List.mem_cons_self (FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega)))
    have hL' := ih fun v hv ↦ hL v (List.mem_cons_of_mem u hv)
    simp only [List.length_cons, List.prod_cons, FreeMonoid.toList_mul, List.length_append]; omega

@[simp] theorem mem_nonemptyCompositions (w : FreeMonoid ι) (L : List (FreeMonoid ι)) :
    L ∈ nonemptyCompositions w ↔ L.prod = w ∧ ∀ u ∈ L, u ≠ 1 := by
  classical
  simp only [nonemptyCompositions, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    mem_wordFactorizations]
  refine ⟨fun ⟨⟨_, _, _, hprod⟩, hne⟩ ↦ ⟨hprod, hne⟩, fun ⟨hprod, hne⟩ ↦ ⟨⟨L.length, ?_, rfl,
    hprod⟩, hne⟩⟩
  have hle := length_le_prod_length_of_ne_one hne; rw [hprod] at hle; omega

section SemiringInv

variable [Semiring R]

/-- The `w`-th coefficient of `f ^ k` sums ordered coefficient products over `k`-factorizations. -/
theorem coeff_pow_eq_sum_wordFactorizations (f : WordSeries ι R) (w : FreeMonoid ι) (k : ℕ) :
    coeff w (f ^ k) = ∑ L ∈ wordFactorizations w k, (L.map fun u ↦ coeff u f).prod := by
  induction k generalizing w with
  | zero => classical simp only [pow_zero, coeff_one, wordFactorizations]; split_ifs <;> simp
  | succ k ih =>
    classical
    rw [pow_succ', coeff_mul, wordFactorizations, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
      simp only [List.map_cons, List.prod_cons, ← Finset.mul_sum, ih]
    · intro p hp q hq hpq; refine Finset.disjoint_left.mpr fun L hLp hLq ↦ ?_
      obtain ⟨L₁, _, rfl⟩ := Finset.mem_image.mp hLp
      obtain ⟨L₂, _, hEq⟩ := Finset.mem_image.mp hLq
      have h1 : p.1 = q.1 := (List.cons.inj hEq).1.symm
      have hp' := Finset.mem_mulAntidiagonal.mp hp; have hq' := Finset.mem_mulAntidiagonal.mp hq
      exact hpq (Prod.ext h1 (freeMonoid_mul_left_cancel (by rw [hp', ← hq', h1])))

/-- The formal geometric series `∑_{k ≥ 0} f ^ k`, truncated at word length `|w|`. -/
def invOneSub (f : WordSeries ι R) : WordSeries ι R :=
  mk fun w ↦ ∑ k ∈ Finset.range (w.toList.length + 1), coeff w (f ^ k)
theorem invOneSub_def (f : WordSeries ι R) :
    invOneSub f = mk fun w ↦ ∑ k ∈ Finset.range (w.toList.length + 1), coeff w (f ^ k) := by rfl
@[simp] theorem coeff_invOneSub (f : WordSeries ι R) (w : FreeMonoid ι) :
    coeff w (invOneSub f) = ∑ k ∈ Finset.range (w.toList.length + 1), coeff w (f ^ k) := by
  rw [invOneSub_def, coeff_mk]
@[simp] theorem constantCoeff_invOneSub (f : WordSeries ι R) :
    constantCoeff (invOneSub f) = 1 := by simp [constantCoeff_apply]

/-- When `constantCoeff f = 0`, the truncation cutoff in `coeff_invOneSub` may be raised. -/
theorem coeff_invOneSub_eq_sum_of_le {f : WordSeries ι R} (hf : constantCoeff f = 0)
    {w : FreeMonoid ι} {N : ℕ} (hN : w.toList.length ≤ N) :
    coeff w (invOneSub f) = ∑ k ∈ Finset.range (N + 1), coeff w (f ^ k) := by
  rw [coeff_invOneSub]
  exact Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦
    coeff_pow_eq_zero_of_length_lt hf (by rw [Finset.mem_range] at hk; omega)

/-- When `constantCoeff f = 0`, `coeff w (invOneSub f)` sums over nonempty compositions of `w`. -/
theorem coeff_invOneSub_eq_sum_nonemptyCompositions {f : WordSeries ι R}
    (hf : constantCoeff f = 0) (w : FreeMonoid ι) :
    coeff w (invOneSub f) = ∑ L ∈ nonemptyCompositions w, (L.map fun u ↦ coeff u f).prod := by
  classical
  rw [coeff_invOneSub]; simp_rw [coeff_pow_eq_sum_wordFactorizations]; rw [← Finset.sum_biUnion]
  · symm
    refine Finset.sum_subset (fun L hL ↦ by
      rw [nonemptyCompositions, Finset.mem_filter] at hL; exact hL.1) fun L hL hnot ↦ ?_
    rw [mem_nonemptyCompositions] at hnot; obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hL
    have hall : ¬ ∀ u ∈ L, u ≠ 1 := fun h ↦ hnot ⟨(mem_wordFactorizations w k L).mp hk |>.2, h⟩
    push Not at hall; obtain ⟨u, huL, rfl⟩ := hall
    exact List.prod_eq_zero (List.mem_map.mpr ⟨1, huL, by simpa [constantCoeff_apply] using hf⟩)
  · intro i _ j _ hij; refine Finset.disjoint_left.mpr fun L hi hj ↦ ?_
    rw [mem_wordFactorizations] at hi hj; exact hij (hi.1.symm.trans hj.1)

/-- Left geometric series identity `1 + f * invOneSub f = invOneSub f` over any semiring. -/
theorem one_add_mul_invOneSub {f : WordSeries ι R} (hf : constantCoeff f = 0) :
    1 + f * invOneSub f = invOneSub f := by
  ext w; rw [coeff_add, coeff_mul, coeff_invOneSub]
  have hmul : ∑ p ∈ Finset.mulAntidiagonal w, coeff p.1 f * coeff p.2 (invOneSub f) =
      ∑ k ∈ Finset.range (w.toList.length + 1), coeff w (f ^ (k + 1)) := by
    trans ∑ p ∈ Finset.mulAntidiagonal w,
        coeff p.1 f * ∑ k ∈ Finset.range (w.toList.length + 1), coeff p.2 (f ^ k)
    · refine Finset.sum_congr rfl fun p hp ↦ ?_; have := freeMonoid_length_mul hp
      rw [coeff_invOneSub_eq_sum_of_le hf (N := w.toList.length) (by omega)]
    · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [← coeff_mul, ← pow_succ']
  rw [hmul, Finset.sum_range_succ, coeff_pow_eq_zero_of_length_lt hf (Nat.lt_succ_self _),
    add_zero, Finset.sum_range_succ', pow_zero, add_comm]

/-- Right geometric series identity `1 + invOneSub f * f = invOneSub f` over any semiring. -/
theorem one_add_invOneSub_mul {f : WordSeries ι R} (hf : constantCoeff f = 0) :
    1 + invOneSub f * f = invOneSub f := by
  ext w; rw [coeff_add, coeff_mul, coeff_invOneSub]
  have hmul : ∑ p ∈ Finset.mulAntidiagonal w, coeff p.1 (invOneSub f) * coeff p.2 f =
      ∑ k ∈ Finset.range (w.toList.length + 1), coeff w (f ^ (k + 1)) := by
    trans ∑ p ∈ Finset.mulAntidiagonal w,
        (∑ k ∈ Finset.range (w.toList.length + 1), coeff p.1 (f ^ k)) * coeff p.2 f
    · refine Finset.sum_congr rfl fun p hp ↦ ?_; have := freeMonoid_length_mul hp
      rw [coeff_invOneSub_eq_sum_of_le hf (N := w.toList.length) (by omega)]
    · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; simp_rw [← coeff_mul, ← pow_succ]
  rw [hmul, Finset.sum_range_succ, coeff_pow_eq_zero_of_length_lt hf (Nat.lt_succ_self _),
    add_zero, Finset.sum_range_succ', pow_zero, add_comm]

end SemiringInv

section RingInv

variable [Ring R]

/-- Left inverse identity `(1 - f) * invOneSub f = 1` when `constantCoeff f = 0`. -/
theorem one_sub_mul_invOneSub {f : WordSeries ι R} (hf : constantCoeff f = 0) :
    (1 - f) * invOneSub f = 1 := by
  rw [sub_mul, one_mul, sub_eq_iff_eq_add]; exact (one_add_mul_invOneSub hf).symm

/-- Right inverse identity `invOneSub f * (1 - f) = 1` when `constantCoeff f = 0`. -/
theorem invOneSub_mul_one_sub {f : WordSeries ι R} (hf : constantCoeff f = 0) :
    invOneSub f * (1 - f) = 1 := by
  rw [mul_sub, mul_one, sub_eq_iff_eq_add]; exact (one_add_invOneSub_mul hf).symm

/-- The formal multiplicative inverse of a series with constant coefficient `1`. -/
def invUnit (f : WordSeries ι R) : WordSeries ι R := invOneSub (1 - f)
theorem invUnit_def (f : WordSeries ι R) : invUnit f = invOneSub (1 - f) := by rfl
@[simp] theorem constantCoeff_invUnit (f : WordSeries ι R) : constantCoeff (invUnit f) = 1 :=
  constantCoeff_invOneSub (1 - f)

/-- Right inverse identity `f * invUnit f = 1` when `constantCoeff f = 1`. -/
theorem mul_invUnit {f : WordSeries ι R} (hf : constantCoeff f = 1) : f * invUnit f = 1 := by
  have h := one_sub_mul_invOneSub (f := 1 - f) (by simp [hf])
  rwa [sub_sub_cancel, ← invUnit_def] at h

/-- Left inverse identity `invUnit f * f = 1` when `constantCoeff f = 1`. -/
theorem invUnit_mul {f : WordSeries ι R} (hf : constantCoeff f = 1) : invUnit f * f = 1 := by
  have h := invOneSub_mul_one_sub (f := 1 - f) (by simp [hf])
  rwa [sub_sub_cancel, ← invUnit_def] at h

/-- If two series agree on words of length `< n`, then so do their `invUnit` inverses. -/
theorem coeff_invUnit_congr {f g : WordSeries ι R} {n : ℕ}
    (hfg : ∀ w, w.toList.length < n → coeff w f = coeff w g) :
    ∀ w, w.toList.length < n → coeff w (invUnit f) = coeff w (invUnit g) := by
  have hpow : ∀ k w, w.toList.length < n → coeff w ((1 - f) ^ k) = coeff w ((1 - g) ^ k) := by
    intro k; induction k with
    | zero => intro w _; simp
    | succ k ih =>
      intro w hw; rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_; have hlen := freeMonoid_length_mul hp
      rw [ih p.1 (by omega)]; simp [sub_eq_add_neg, hfg p.2 (by omega)]
  intro w hw; rw [invUnit_def, invUnit_def, coeff_invOneSub, coeff_invOneSub]
  exact Finset.sum_congr rfl fun k _ ↦ hpow k w hw

end RingInv

end Inversion

end TauCeti.WordSeries

namespace PaperLib.RingTheory.WordSeries

section RingInv

open TauCeti TauCeti.WordSeries

variable {ι R : Type*} [Ring R]

/-- The bundled unit of `WordSeries ι R` associated to a series with constant coefficient `1`. -/
def unitOfConstantCoeffEqOne (f : WordSeries ι R) (hf : constantCoeff f = 1) :
    (WordSeries ι R)ˣ := ⟨f, invUnit f, mul_invUnit hf, invUnit_mul hf⟩
@[simp] theorem coe_unitOfConstantCoeffEqOne (f : WordSeries ι R) (hf : constantCoeff f = 1) :
    (unitOfConstantCoeffEqOne f hf : WordSeries ι R) = f := by rfl
@[simp] theorem coe_inv_unitOfConstantCoeffEqOne (f : WordSeries ι R) (hf : constantCoeff f = 1) :
    (((unitOfConstantCoeffEqOne f hf)⁻¹ : (WordSeries ι R)ˣ) : WordSeries ι R) = invUnit f := by
  rfl

/-- A word series over a ring `R` is a two-sided unit iff its constant coefficient is a unit. -/
theorem isUnit_iff_isUnit_constantCoeff (f : WordSeries ι R) :
    IsUnit f ↔ IsUnit (constantCoeff f) := by
  refine ⟨IsUnit.map constantCoeff, ?_⟩; rintro ⟨u, hu⟩
  set g : WordSeries ι R := C (↑u⁻¹ : R) * f
  have hg : constantCoeff g = 1 := by simp [g, ← hu]
  refine ⟨⟨f, invUnit g * C (↑u⁻¹ : R), ?_, by rw [mul_assoc]; exact invUnit_mul hg⟩, rfl⟩
  calc
    f * (invUnit g * C (↑u⁻¹ : R)) = C (u : R) * (g * invUnit g) * C (↑u⁻¹ : R) := by
        simp [g, ← mul_assoc, ← map_mul]
    _ = 1 := by rw [mul_invUnit hg, mul_one, ← map_mul, Units.mul_inv, map_one]

end RingInv

end PaperLib.RingTheory.WordSeries

namespace TauCeti.WordSeries

/-! ### Multivariate formal substitution -/

section Substitution

variable {ι κ τ R : Type*}

/-- The finite set of all words of exact length `k` over a finite alphabet `ι`. -/
def wordsOfLength [Fintype ι] (k : ℕ) : Finset (FreeMonoid ι) := by
  classical exact (Finset.univ : Finset (Fin k → ι)).image fun f ↦ FreeMonoid.ofList (List.ofFn f)

@[simp] theorem mem_wordsOfLength [Fintype ι] {k : ℕ} {u : FreeMonoid ι} :
    u ∈ wordsOfLength k ↔ u.toList.length = k := by
  classical
  rw [wordsOfLength, Finset.mem_image]
  refine ⟨by rintro ⟨f, _, rfl⟩; simp, fun hk ↦ ⟨fun j ↦ u.toList[j.1]'(by omega),
    Finset.mem_univ _, FreeMonoid.ext ?_⟩⟩
  rw [FreeMonoid.toList_ofList]; exact List.ext_getElem (by simp [hk]) (fun _ _ _ ↦ by simp)

/-- The finite set of all words of length at most `n` over a finite alphabet `ι`. -/
def wordsOfLengthLe [Fintype ι] (n : ℕ) : Finset (FreeMonoid ι) := by
  classical exact (Finset.range (n + 1)).biUnion wordsOfLength

@[simp] theorem mem_wordsOfLengthLe [Fintype ι] {n : ℕ} {u : FreeMonoid ι} :
    u ∈ wordsOfLengthLe n ↔ u.toList.length ≤ n := by
  classical
  rw [wordsOfLengthLe, Finset.mem_biUnion]
  refine ⟨by rintro ⟨k, hk, hu⟩; rw [Finset.mem_range] at hk; rw [mem_wordsOfLength] at hu; omega,
    fun hle ↦ ⟨u.toList.length, Finset.mem_range.mpr (by omega), mem_wordsOfLength.mpr rfl⟩⟩

/-- `FreeMonoid.lift g u` lies in `filtration |u|` when every `g i` has zero constant term. -/
theorem lift_mem_filtration [Semiring R] {g : ι → WordSeries κ R}
    (hg : ∀ i, constantCoeff (g i) = 0) (u : FreeMonoid ι) :
    FreeMonoid.lift g u ∈ filtration u.toList.length := by
  induction u using FreeMonoid.recOn with
  | ofList l =>
    induction l with
    | nil => simp
    | cons x xs ih =>
      have hx : g x ∈ filtration 1 := by rw [filtration_one, RingHom.mem_ker]; exact hg x
      simpa [FreeMonoid.ofList_cons, FreeMonoid.toList_ofList, add_comm] using
        mul_mem_filtration hx ih

/-- Coefficients of `FreeMonoid.lift g u` vanish on words shorter than `u` when `g` is
constant-free. -/
theorem coeff_lift_eq_zero_of_length_lt [Semiring R] {g : ι → WordSeries κ R}
    (hg : ∀ i, constantCoeff (g i) = 0) {u : FreeMonoid ι} {w : FreeMonoid κ}
    (hw : w.toList.length < u.toList.length) : coeff w (FreeMonoid.lift g u) = 0 :=
  (mem_filtration _ _).mp (lift_mem_filtration hg u) w hw

/-- Congruence modulo `filtration n` for `FreeMonoid.lift`. -/
theorem coeff_lift_congr [Semiring R] {g₁ g₂ : ι → WordSeries κ R} {n : ℕ}
    (hg : ∀ i w, w.toList.length < n → coeff w (g₁ i) = coeff w (g₂ i)) (u : FreeMonoid ι) :
    ∀ w, w.toList.length < n → coeff w (FreeMonoid.lift g₁ u) = coeff w (FreeMonoid.lift g₂ u) := by
  induction u using FreeMonoid.recOn with
  | ofList l =>
    induction l with
    | nil => intro w _; simp
    | cons x xs ih =>
      intro w hw; simp only [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of, coeff_mul]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hlen := freeMonoid_length_mul hp; rw [hg x p.1 (by omega), ih p.2 (by omega)]

/-- Formal substitution of `g : ι → WordSeries κ R` into `f : WordSeries ι R`. -/
def subst [Fintype ι] [Semiring R] (f : WordSeries ι R) (g : ι → WordSeries κ R) :
    WordSeries κ R :=
  mk fun w ↦ ∑ u ∈ wordsOfLengthLe w.toList.length, coeff u f * coeff w (FreeMonoid.lift g u)
theorem subst_def [Fintype ι] [Semiring R] (f : WordSeries ι R) (g : ι → WordSeries κ R) :
    subst f g = mk fun w ↦
      ∑ u ∈ wordsOfLengthLe w.toList.length, coeff u f * coeff w (FreeMonoid.lift g u) := by rfl
theorem coeff_subst [Fintype ι] [Semiring R] (f : WordSeries ι R) (g : ι → WordSeries κ R)
    (w : FreeMonoid κ) : coeff w (subst f g) =
      ∑ u ∈ wordsOfLengthLe w.toList.length, coeff u f * coeff w (FreeMonoid.lift g u) := by
  rw [subst_def, coeff_mk]

/-- When `g` is constant-free, the summation cutoff in `coeff_subst` may be raised to `N ≥ |w|`. -/
theorem coeff_subst_eq_sum_of_le [Fintype ι] [Semiring R] (f : WordSeries ι R)
    {g : ι → WordSeries κ R} (hg : ∀ i, constantCoeff (g i) = 0)
    {w : FreeMonoid κ} {N : ℕ} (hN : w.toList.length ≤ N) :
    coeff w (subst f g) = ∑ u ∈ wordsOfLengthLe N, coeff u f * coeff w (FreeMonoid.lift g u) := by
  rw [coeff_subst]
  refine Finset.sum_subset (fun u hu ↦ mem_wordsOfLengthLe.mpr (by
    have := mem_wordsOfLengthLe.mp hu; omega)) fun u _ hu ↦ ?_
  rw [mem_wordsOfLengthLe] at hu; rw [coeff_lift_eq_zero_of_length_lt hg (by omega), mul_zero]

section SubstSemiring

variable [Fintype ι] [Semiring R]

@[simp] theorem subst_zero (g : ι → WordSeries κ R) : subst (0 : WordSeries ι R) g = 0 := by
  ext w; simp [coeff_subst]
@[simp] theorem subst_add (f₁ f₂ : WordSeries ι R) (g : ι → WordSeries κ R) :
    subst (f₁ + f₂) g = subst f₁ g + subst f₂ g := by
  ext w; simp [coeff_subst, add_mul, Finset.sum_add_distrib]
@[simp] theorem subst_C (r : R) (g : ι → WordSeries κ R) :
    subst (C r : WordSeries ι R) g = C r := by
  classical
  ext w; rw [coeff_subst, Finset.sum_eq_single (1 : FreeMonoid ι)]
  · simp [coeff_C]
  · intro u _ hu; simp [coeff_C, hu]
  · intro h; exact (h (mem_wordsOfLengthLe.mpr (by simp))).elim
@[simp] theorem subst_one (g : ι → WordSeries κ R) : subst (1 : WordSeries ι R) g = 1 := by
  simpa only [map_one] using subst_C (1 : R) g

@[simp] theorem constantCoeff_subst (f : WordSeries ι R) (g : ι → WordSeries κ R) :
    constantCoeff (subst f g) = constantCoeff f := by
  rw [constantCoeff_apply, coeff_subst, Finset.sum_eq_single (1 : FreeMonoid ι)]
  · simp [constantCoeff_apply]
  · intro u hu hne; rw [mem_wordsOfLengthLe] at hu
    exact (hne (FreeMonoid.ext (List.length_eq_zero_iff.mp (by simpa using hu)))).elim
  · intro h; exact (h (mem_wordsOfLengthLe.mpr (by simp))).elim

/-- Substitution into a single monomial evaluates `FreeMonoid.lift g` scaled on the left. -/
theorem subst_monomial {g : ι → WordSeries κ R} (hg : ∀ i, constantCoeff (g i) = 0)
    (u : FreeMonoid ι) (r : R) : subst (monomial u r) g = C r * FreeMonoid.lift g u := by
  classical
  ext w; rw [coeff_subst_eq_sum_of_le _ hg (le_max_left w.toList.length u.toList.length),
    Finset.sum_eq_single u]
  · simp
  · intro v _ hvu; simp [hvu]
  · intro h; exact (h (mem_wordsOfLengthLe.mpr (le_max_right _ _))).elim

@[simp] theorem subst_X {g : ι → WordSeries κ R} (hg : ∀ i, constantCoeff (g i) = 0) (i : ι) :
    subst (X i : WordSeries ι R) g = g i := by rw [X_eq_monomial, subst_monomial hg]; simp

@[simp] theorem subst_X_self (f : WordSeries ι R) : subst f (X : ι → WordSeries ι R) = f := by
  classical
  have hlift : ∀ u : FreeMonoid ι, FreeMonoid.lift (X : ι → WordSeries ι R) u = monomial u 1 := by
    intro u; induction u using FreeMonoid.recOn with
    | ofList l =>
      induction l with
      | nil => exact one_eq_monomial_one
      | cons x xs ih =>
        rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of, ih, X_eq_monomial,
          monomial_mul_monomial, one_mul]
  ext w; rw [coeff_subst, Finset.sum_eq_single w]
  · simp [hlift]
  · intro u _ hu; simp [hlift, Ne.symm hu]
  · intro h; exact (h (mem_wordsOfLengthLe.mpr le_rfl)).elim

/-- Substitution preserves the degree filtration. -/
theorem subst_mem_filtration {f : WordSeries ι R} (g : ι → WordSeries κ R) {m : ℕ}
    (hf : f ∈ filtration m) : subst f g ∈ filtration m := by
  rw [mem_filtration] at hf ⊢; intro w hw; rw [coeff_subst]
  exact Finset.sum_eq_zero fun u hu ↦ by
    rw [hf u (lt_of_le_of_lt (mem_wordsOfLengthLe.mp hu) hw), zero_mul]

/-- Substitution depends on `f` modulo `filtration n` only through words of length `< n`. -/
theorem coeff_subst_congr_left {f₁ f₂ : WordSeries ι R} (g : ι → WordSeries κ R) {n : ℕ}
    (hf : ∀ u, u.toList.length < n → coeff u f₁ = coeff u f₂) {w : FreeMonoid κ}
    (hw : w.toList.length < n) : coeff w (subst f₁ g) = coeff w (subst f₂ g) := by
  rw [coeff_subst, coeff_subst]
  exact Finset.sum_congr rfl fun u hu ↦ by
    rw [hf u (lt_of_le_of_lt (mem_wordsOfLengthLe.mp hu) hw)]

/-- Congruence in the substituted family modulo `filtration n`. -/
theorem coeff_subst_congr_right (f : WordSeries ι R) {g₁ g₂ : ι → WordSeries κ R} {n : ℕ}
    (hg : ∀ i w, w.toList.length < n → coeff w (g₁ i) = coeff w (g₂ i)) {w : FreeMonoid κ}
    (hw : w.toList.length < n) : coeff w (subst f g₁) = coeff w (subst f g₂) := by
  rw [coeff_subst, coeff_subst]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [coeff_lift_congr hg u w hw]

/-- Sharp congruence for higher-order series `f ∈ filtration 2`. -/
theorem coeff_subst_congr_right_of_mem_filtration_two {f : WordSeries ι R}
    (hf : f ∈ filtration 2) {g₁ g₂ : ι → WordSeries κ R}
    (hg₁ : ∀ i, constantCoeff (g₁ i) = 0) (hg₂ : ∀ i, constantCoeff (g₂ i) = 0) {n : ℕ}
    (hg : ∀ i w, w.toList.length < n → coeff w (g₁ i) = coeff w (g₂ i)) {w : FreeMonoid κ}
    (hw : w.toList.length ≤ n) : coeff w (subst f g₁) = coeff w (subst f g₂) := by
  rw [mem_filtration] at hf; rw [coeff_subst, coeff_subst]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u.toList.length < 2
  · simp [hf u hu]
  · congr 1
    obtain ⟨x, xs, rfl, hxs_pos⟩ : ∃ x xs, u = FreeMonoid.of x * xs ∧ 1 ≤ xs.toList.length := by
      cases hl : u.toList with
      | nil => simp [hl] at hu
      | cons a l =>
        refine ⟨a, FreeMonoid.ofList l, FreeMonoid.ext (by simp [hl]), ?_⟩
        simp only [hl, List.length_cons] at hu; simp; omega
    simp only [map_mul, FreeMonoid.lift_eval_of, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_; have hlen := freeMonoid_length_mul hp
    by_cases hp1 : p.1.toList.length = 0
    · have h1 : p.1 = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp hp1)
      rw [h1, ← constantCoeff_apply, ← constantCoeff_apply, hg₁, hg₂, zero_mul, zero_mul]
    · by_cases hp2 : p.2.toList.length = 0
      · rw [coeff_lift_eq_zero_of_length_lt hg₁ (by omega),
          coeff_lift_eq_zero_of_length_lt hg₂ (by omega), mul_zero, mul_zero]
      · rw [hg x p.1 (by omega), coeff_lift_congr hg xs p.2 (by omega)]

end SubstSemiring

/-- Substitution is multiplicative when every `g i` has zero constant coefficient. -/
theorem subst_mul [Fintype ι] [CommSemiring R] {g : ι → WordSeries κ R}
    (hg : ∀ i, constantCoeff (g i) = 0) (f₁ f₂ : WordSeries ι R) :
    subst (f₁ * f₂) g = subst f₁ g * subst f₂ g := by
  classical
  ext w
  have hrhs : coeff w (subst f₁ g * subst f₂ g) =
      ∑ q ∈ wordsOfLengthLe w.toList.length ×ˢ wordsOfLengthLe w.toList.length,
        (coeff q.1 f₁ * coeff q.2 f₂) * coeff w (FreeMonoid.lift g (q.1 * q.2)) := by
    calc coeff w (subst f₁ g * subst f₂ g)
        = ∑ p ∈ Finset.mulAntidiagonal w,
            (∑ u₁ ∈ wordsOfLengthLe w.toList.length,
              coeff u₁ f₁ * coeff p.1 (FreeMonoid.lift g u₁)) *
            (∑ u₂ ∈ wordsOfLengthLe w.toList.length,
              coeff u₂ f₂ * coeff p.2 (FreeMonoid.lift g u₂)) := by
          rw [coeff_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hlen := freeMonoid_length_mul hp
          rw [coeff_subst_eq_sum_of_le f₁ hg (N := w.toList.length) (by omega),
            coeff_subst_eq_sum_of_le f₂ hg (N := w.toList.length) (by omega)]
      _ = ∑ q ∈ wordsOfLengthLe w.toList.length ×ˢ wordsOfLengthLe w.toList.length,
            ∑ p ∈ Finset.mulAntidiagonal w, (coeff q.1 f₁ * coeff q.2 f₂) *
              (coeff p.1 (FreeMonoid.lift g q.1) * coeff p.2 (FreeMonoid.lift g q.2)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
          exact Finset.sum_congr rfl fun q _ ↦ by ring
      _ = ∑ q ∈ wordsOfLengthLe w.toList.length ×ˢ wordsOfLengthLe w.toList.length,
            (coeff q.1 f₁ * coeff q.2 f₂) * coeff w (FreeMonoid.lift g (q.1 * q.2)) :=
          Finset.sum_congr rfl fun q _ ↦ by rw [← Finset.mul_sum, ← coeff_mul, ← map_mul]
  rw [hrhs, coeff_subst]; simp_rw [coeff_mul, Finset.sum_mul, Finset.sum_sigma']
  have hbij : ∑ s ∈ (wordsOfLengthLe (ι := ι) w.toList.length).sigma Finset.mulAntidiagonal,
      coeff s.2.1 f₁ * coeff s.2.2 f₂ * coeff w (FreeMonoid.lift g s.1) =
      ∑ q ∈ (wordsOfLengthLe (ι := ι) w.toList.length ×ˢ
          wordsOfLengthLe (ι := ι) w.toList.length).filter
            (fun q ↦ (q.1 * q.2).toList.length ≤ w.toList.length),
        (coeff q.1 f₁ * coeff q.2 f₂) * coeff w (FreeMonoid.lift g (q.1 * q.2)) := by
    refine Finset.sum_nbij' (fun s ↦ s.2) (fun q ↦ ⟨q.1 * q.2, q⟩)
      (fun s hs ↦ ?_) (fun q hq ↦ ?_) (fun s hs ↦ ?_) (fun _ _ ↦ rfl) (fun s hs ↦ ?_)
    · rw [Finset.mem_sigma, mem_wordsOfLengthLe, Finset.mem_mulAntidiagonal] at hs
      have hlen : s.2.1.toList.length + s.2.2.toList.length = s.1.toList.length := by
        simpa [FreeMonoid.toList_mul] using congrArg (fun v : FreeMonoid ι ↦ v.toList.length) hs.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_wordsOfLengthLe.mpr (by omega),
        mem_wordsOfLengthLe.mpr (by omega)⟩, hs.2 ▸ hs.1⟩
    · rw [Finset.mem_filter] at hq
      exact Finset.mem_sigma.mpr ⟨mem_wordsOfLengthLe.mpr hq.2, Finset.mem_mulAntidiagonal.mpr rfl⟩
    · rw [Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hs; exact Sigma.ext hs.2 (by simp)
    · rw [Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hs; rw [hs.2]
  rw [hbij]; refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot ↦ ?_
  simp only [Finset.mem_filter, not_and] at hnot
  rw [coeff_lift_eq_zero_of_length_lt hg (by have := hnot hq; omega), mul_zero]

/-- Substitution commutes with `FreeMonoid.lift`. -/
theorem subst_lift [Fintype κ] [CommSemiring R] {g : ι → WordSeries κ R} {h : κ → WordSeries τ R}
    (hh : ∀ j, constantCoeff (h j) = 0) (u : FreeMonoid ι) :
    subst (FreeMonoid.lift g u) h = FreeMonoid.lift (fun i ↦ subst (g i) h) u := by
  induction u using FreeMonoid.recOn with
  | ofList l =>
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of, subst_mul hh, ih, map_mul,
        FreeMonoid.lift_eval_of]

section SubstCommSemiring

variable [Fintype ι] [CommSemiring R]

@[simp] theorem subst_smul (r : R) (f : WordSeries ι R) (g : ι → WordSeries κ R) :
    subst (r • f) g = r • subst f g := by ext w; simp [coeff_subst, mul_assoc, Finset.mul_sum]

/-- Formal substitution bundled as an `R`-algebra homomorphism. -/
def substAlgHom (g : ι → WordSeries κ R) (hg : ∀ i, constantCoeff (g i) = 0) :
    WordSeries ι R →ₐ[R] WordSeries κ R :=
  { toFun := fun f ↦ subst f g, map_one' := subst_one g, map_mul' := subst_mul hg,
    map_zero' := subst_zero g, map_add' := fun f₁ f₂ ↦ subst_add f₁ f₂ g,
    commutes' := fun r ↦ subst_C r g }
@[simp] theorem substAlgHom_apply (g : ι → WordSeries κ R) (hg : ∀ i, constantCoeff (g i) = 0)
    (f : WordSeries ι R) : substAlgHom g hg f = subst f g := by rfl

/-- Associativity of multivariate formal substitution. -/
theorem subst_subst [Fintype κ] (f : WordSeries ι R) {g : ι → WordSeries κ R}
    {h : κ → WordSeries τ R} (hg : ∀ i, constantCoeff (g i) = 0)
    (hh : ∀ j, constantCoeff (h j) = 0) :
    subst (subst f g) h = subst f (fun i ↦ subst (g i) h) := by
  ext w
  trans ∑ u ∈ wordsOfLengthLe w.toList.length, coeff u f * coeff w (subst (FreeMonoid.lift g u) h)
  · rw [coeff_subst]
    trans ∑ v ∈ wordsOfLengthLe w.toList.length,
        (∑ u ∈ wordsOfLengthLe w.toList.length, coeff u f * coeff v (FreeMonoid.lift g u)) *
          coeff w (FreeMonoid.lift h v)
    · exact Finset.sum_congr rfl fun v hv ↦ by
        rw [coeff_subst_eq_sum_of_le f hg (mem_wordsOfLengthLe.mp hv)]
    · simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← coeff_subst]
  · simp_rw [subst_lift hh, coeff_subst]

end SubstCommSemiring

end Substitution

/-! ### Multiplicative shift substitutions and cumulant functional equations -/

section ShiftLimit

variable {ι R : Type*} [CommRing R]

private def shiftInvApprox (step : WordSeries ι R → WordSeries ι R) : ℕ → WordSeries ι R
  | 0 => 1
  | n + 1 => invUnit (step (shiftInvApprox step n))

private theorem shiftInvApprox_congr {step : WordSeries ι R → WordSeries ι R}
    (hstep : ∀ {s₁ s₂ n}, (∀ w, w.toList.length < n → coeff w s₁ = coeff w s₂) →
      ∀ w, w.toList.length < n + 1 → coeff w (step s₁) = coeff w (step s₂)) :
    ∀ n w, w.toList.length < n + 1 →
      coeff w (shiftInvApprox step (n + 1)) = coeff w (shiftInvApprox step n) := by
  intro n; induction n with
  | zero =>
    intro w hw; have hw1 : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    subst hw1; simp [shiftInvApprox, ← constantCoeff_apply]
  | succ n ih => intro w hw; exact coeff_invUnit_congr (fun v hv ↦ hstep ih v hv) w hw

private def shiftInvLimit (step : WordSeries ι R → WordSeries ι R) : WordSeries ι R :=
  approxLimit (shiftInvApprox step)

private theorem constantCoeff_shiftInvLimit {step : WordSeries ι R → WordSeries ι R}
    (hstep : ∀ {s₁ s₂ n}, (∀ w, w.toList.length < n → coeff w s₁ = coeff w s₂) →
      ∀ w, w.toList.length < n + 1 → coeff w (step s₁) = coeff w (step s₂)) :
    constantCoeff (shiftInvLimit step) = 1 := by
  rw [constantCoeff_apply, shiftInvLimit,
    coeff_approxLimit_eq (shiftInvApprox_congr hstep) (n := 0) (by simp)]
  simp [shiftInvApprox]

private theorem shiftInvLimit_eq_invUnit {step : WordSeries ι R → WordSeries ι R}
    (hstep : ∀ {s₁ s₂ n}, (∀ w, w.toList.length < n → coeff w s₁ = coeff w s₂) →
      ∀ w, w.toList.length < n + 1 → coeff w (step s₁) = coeff w (step s₂)) :
    shiftInvLimit step = invUnit (step (shiftInvLimit step)) := by
  ext w; rw [shiftInvLimit, approxLimit, coeff_mk, shiftInvApprox]
  exact coeff_invUnit_congr
    (fun v hv ↦ hstep (fun t ht ↦ (coeff_approxLimit_eq (shiftInvApprox_congr hstep)
      (by omega)).symm) v (by omega)) w (Nat.lt_succ_self _)

private theorem existsUnique_eq_one_add_of_retract
    (φ φinv : WordSeries ι R →ₐ[R] WordSeries ι R)
    (hφ0 : ∀ f, constantCoeff (φ f) = constantCoeff f)
    (hret : ∀ f, φ (φinv f) = f) (hsec : ∀ f, φinv (φ f) = f)
    {M : WordSeries ι R} (hM : constantCoeff M = 1) :
    ∃! r : WordSeries ι R, constantCoeff r = 0 ∧ M = 1 + φ r := by
  refine ⟨φinv M - 1, ⟨?_, by rw [map_sub, map_one, hret]; abel⟩, ?_⟩
  · have hM' : constantCoeff (φ (φinv M)) = 1 := by rwa [hret]
    rw [hφ0] at hM'; simp [hM']
  · rintro r ⟨_, hr⟩; have h := congrArg φinv hr
    rw [map_add, map_one, hsec] at h; exact eq_sub_of_add_eq' h.symm

private theorem mul_comm_of_eq_one {a b : WordSeries ι R} (ha : constantCoeff a = 1)
    (hba : b * a = 1) : a * b = 1 := by
  calc a * b = a * ((b * a) * invUnit a) := by rw [mul_assoc, mul_invUnit ha, mul_one]
    _ = 1 := by rw [hba, one_mul, mul_invUnit ha]

private theorem mul_comm_of_eq_one' {a b : WordSeries ι R} (ha : constantCoeff a = 1)
    (hab : a * b = 1) : b * a = 1 := by
  calc b * a = invUnit a * (a * b) * a := by rw [← mul_assoc, invUnit_mul ha, one_mul]
    _ = 1 := by rw [hab, mul_one, invUnit_mul ha]

end ShiftLimit

section ShiftSubstitution

variable {ι R : Type*} [Fintype ι]

section ShiftCommSemiring

variable [CommSemiring R]

/-- Right multiplicative shift substitution `z_i ↦ z_i * s` on `WordSeries ι R`. -/
def substRight (f s : WordSeries ι R) : WordSeries ι R := subst f (fun i ↦ X i * s)
/-- Left multiplicative shift substitution `z_i ↦ s * z_i` on `WordSeries ι R`. -/
def substLeft (f s : WordSeries ι R) : WordSeries ι R := subst f (fun i ↦ s * X i)
theorem substRight_def (f s : WordSeries ι R) : substRight f s = subst f (fun i ↦ X i * s) := by rfl
theorem substLeft_def (f s : WordSeries ι R) : substLeft f s = subst f (fun i ↦ s * X i) := by rfl

theorem coeff_substRight (f s : WordSeries ι R) (w : FreeMonoid ι) :
    coeff w (substRight f s) = ∑ u ∈ wordsOfLengthLe w.toList.length,
      coeff u f * coeff w (FreeMonoid.lift (fun i ↦ X i * s) u) := by
  rw [substRight_def, coeff_subst]

theorem coeff_substLeft (f s : WordSeries ι R) (w : FreeMonoid ι) :
    coeff w (substLeft f s) = ∑ u ∈ wordsOfLengthLe w.toList.length,
      coeff u f * coeff w (FreeMonoid.lift (fun i ↦ s * X i) u) := by
  rw [substLeft_def, coeff_subst]

@[simp] theorem substRight_zero (s : WordSeries ι R) : substRight (0 : WordSeries ι R) s = 0 :=
  subst_zero _
@[simp] theorem substRight_one (s : WordSeries ι R) : substRight (1 : WordSeries ι R) s = 1 :=
  subst_one _
@[simp] theorem substRight_C (r : R) (s : WordSeries ι R) : substRight (C r) s = C r := subst_C r _
@[simp] theorem substRight_X (i : ι) (s : WordSeries ι R) : substRight (X i) s = X i * s :=
  subst_X (constantCoeff_X_mul s) i
@[simp] theorem substRight_add (f₁ f₂ s : WordSeries ι R) :
    substRight (f₁ + f₂) s = substRight f₁ s + substRight f₂ s := subst_add f₁ f₂ _
@[simp] theorem substRight_smul (r : R) (f s : WordSeries ι R) :
    substRight (r • f) s = r • substRight f s := subst_smul r f _
@[simp] theorem substRight_mul (f₁ f₂ s : WordSeries ι R) :
    substRight (f₁ * f₂) s = substRight f₁ s * substRight f₂ s :=
  subst_mul (constantCoeff_X_mul s) f₁ f₂
@[simp] theorem constantCoeff_substRight (f s : WordSeries ι R) :
    constantCoeff (substRight f s) = constantCoeff f := constantCoeff_subst f _
@[simp] theorem substRight_one_right (f : WordSeries ι R) : substRight f 1 = f := by
  simp [substRight_def]

/-- Composition law for right multiplicative shift substitutions. -/
theorem substRight_substRight (f s t : WordSeries ι R) :
    substRight (substRight f s) t = substRight f (t * substRight s t) := by
  rw [substRight_def, substRight_def, subst_subst f (constantCoeff_X_mul s) (constantCoeff_X_mul t)]
  congr 1; ext i; rw [subst_mul (constantCoeff_X_mul t), subst_X (constantCoeff_X_mul t),
    mul_assoc, ← substRight_def]

/-- Right multiplicative shift substitution bundled as an `R`-algebra endomorphism. -/
def substRightAlgHom (s : WordSeries ι R) : WordSeries ι R →ₐ[R] WordSeries ι R :=
  substAlgHom (fun i ↦ X i * s) (constantCoeff_X_mul s)
@[simp] theorem substRightAlgHom_apply (s f : WordSeries ι R) :
    substRightAlgHom s f = substRight f s := by rfl

@[simp] theorem substLeft_zero (s : WordSeries ι R) : substLeft (0 : WordSeries ι R) s = 0 :=
  subst_zero _
@[simp] theorem substLeft_one (s : WordSeries ι R) : substLeft (1 : WordSeries ι R) s = 1 :=
  subst_one _
@[simp] theorem substLeft_C (r : R) (s : WordSeries ι R) : substLeft (C r) s = C r := subst_C r _
@[simp] theorem substLeft_X (i : ι) (s : WordSeries ι R) : substLeft (X i) s = s * X i :=
  subst_X (constantCoeff_mul_X s) i
@[simp] theorem substLeft_add (f₁ f₂ s : WordSeries ι R) :
    substLeft (f₁ + f₂) s = substLeft f₁ s + substLeft f₂ s := subst_add f₁ f₂ _
@[simp] theorem substLeft_smul (r : R) (f s : WordSeries ι R) :
    substLeft (r • f) s = r • substLeft f s := subst_smul r f _
@[simp] theorem substLeft_mul (f₁ f₂ s : WordSeries ι R) :
    substLeft (f₁ * f₂) s = substLeft f₁ s * substLeft f₂ s :=
  subst_mul (constantCoeff_mul_X s) f₁ f₂
@[simp] theorem constantCoeff_substLeft (f s : WordSeries ι R) :
    constantCoeff (substLeft f s) = constantCoeff f := constantCoeff_subst f _
@[simp] theorem substLeft_one_right (f : WordSeries ι R) : substLeft f 1 = f := by
  simp [substLeft_def]

/-- Composition law for left multiplicative shift substitutions. -/
theorem substLeft_substLeft (f s t : WordSeries ι R) :
    substLeft (substLeft f s) t = substLeft f (substLeft s t * t) := by
  rw [substLeft_def, substLeft_def, subst_subst f (constantCoeff_mul_X s) (constantCoeff_mul_X t)]
  congr 1; ext i; rw [subst_mul (constantCoeff_mul_X t), subst_X (constantCoeff_mul_X t),
    ← mul_assoc, ← substLeft_def]

/-- Left multiplicative shift substitution bundled as an `R`-algebra endomorphism. -/
def substLeftAlgHom (s : WordSeries ι R) : WordSeries ι R →ₐ[R] WordSeries ι R :=
  substAlgHom (fun i ↦ s * X i) (constantCoeff_mul_X s)
@[simp] theorem substLeftAlgHom_apply (s f : WordSeries ι R) :
    substLeftAlgHom s f = substLeft f s := by rfl

/-- Congruence modulo `filtration (n + 1)` for `substRight`. -/
theorem coeff_substRight_congr (f : WordSeries ι R) {s₁ s₂ : WordSeries ι R} {n : ℕ}
    (hs : ∀ w, w.toList.length < n → coeff w s₁ = coeff w s₂) {w : FreeMonoid ι}
    (hw : w.toList.length < n + 1) : coeff w (substRight f s₁) = coeff w (substRight f s₂) := by
  refine coeff_subst_congr_right f (fun i v hv ↦ ?_) hw; classical
  rw [coeff_mul, coeff_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  by_cases hp1 : p.1 = FreeMonoid.of i
  · have hlen := freeMonoid_length_mul hp
    simp only [hp1, FreeMonoid.toList_of, List.length_singleton] at hlen; rw [hs p.2 (by omega)]
  · simp [coeff_X, hp1]

/-- Congruence modulo `filtration (n + 1)` for `substLeft`. -/
theorem coeff_substLeft_congr (f : WordSeries ι R) {s₁ s₂ : WordSeries ι R} {n : ℕ}
    (hs : ∀ w, w.toList.length < n → coeff w s₁ = coeff w s₂) {w : FreeMonoid ι}
    (hw : w.toList.length < n + 1) : coeff w (substLeft f s₁) = coeff w (substLeft f s₂) := by
  refine coeff_subst_congr_right f (fun i v hv ↦ ?_) hw; classical
  rw [coeff_mul, coeff_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  by_cases hp2 : p.2 = FreeMonoid.of i
  · have hlen := freeMonoid_length_mul hp
    simp only [hp2, FreeMonoid.toList_of, List.length_singleton] at hlen; rw [hs p.1 (by omega)]
  · simp [coeff_X, hp2]

end ShiftCommSemiring

section ShiftCommRing

variable [CommRing R]

/-- The compositional inverse multiplier `invRight u` of a series `u` with `constantCoeff u = 1`. -/
def invRight (u : WordSeries ι R) : WordSeries ι R := shiftInvLimit (substRight u)
@[simp] theorem constantCoeff_invRight (u : WordSeries ι R) : constantCoeff (invRight u) = 1 :=
  constantCoeff_shiftInvLimit (fun hs _ hv ↦ coeff_substRight_congr u hs hv)
theorem invRight_eq_invUnit_substRight (u : WordSeries ι R) :
    invRight u = invUnit (substRight u (invRight u)) :=
  shiftInvLimit_eq_invUnit (fun hs _ hv ↦ coeff_substRight_congr u hs hv)

/-- Left cancellation identity `invRight u * substRight u (invRight u) = 1`. -/
theorem invRight_mul_substRight {u : WordSeries ι R} (hu : constantCoeff u = 1) :
    invRight u * substRight u (invRight u) = 1 := by
  have h := invUnit_mul (f := substRight u (invRight u)) (by rw [constantCoeff_substRight, hu])
  rwa [← invRight_eq_invUnit_substRight u] at h

/-- Right cancellation identity `substRight u (invRight u) * invRight u = 1`. -/
theorem substRight_mul_invRight {u : WordSeries ι R} (hu : constantCoeff u = 1) :
    substRight u (invRight u) * invRight u = 1 := by
  have h := mul_invUnit (f := substRight u (invRight u)) (by rw [constantCoeff_substRight, hu])
  rwa [← invRight_eq_invUnit_substRight u] at h

/-- `invRight` is an involution on series with constant coefficient `1`. -/
theorem invRight_invRight {u : WordSeries ι R} (hu : constantCoeff u = 1) :
    invRight (invRight u) = u := by
  have hvw := invRight_mul_substRight (constantCoeff_invRight u)
  have h1 := congrArg (fun f ↦ substRight f (invRight (invRight u))) (invRight_mul_substRight hu)
  rw [substRight_mul, substRight_substRight, hvw, substRight_one_right, substRight_one] at h1
  calc invRight (invRight u) = invRight (invRight u) *
      (substRight (invRight u) (invRight (invRight u)) * u) := by rw [h1, mul_one]
    _ = u := by rw [← mul_assoc, hvw, one_mul]

/-- Right shift along `invRight u` cancels right shift along `u`. -/
@[simp] theorem substRight_substRight_invRight (f : WordSeries ι R) {u : WordSeries ι R}
    (hu : constantCoeff u = 1) : substRight (substRight f u) (invRight u) = f := by
  rw [substRight_substRight, invRight_mul_substRight hu, substRight_one_right]

/-- Right shift along `u` cancels right shift along `invRight u`. -/
@[simp] theorem substRight_invRight_substRight (f : WordSeries ι R) {u : WordSeries ι R}
    (hu : constantCoeff u = 1) : substRight (substRight f (invRight u)) u = f := by
  have h := substRight_substRight_invRight f (constantCoeff_invRight u)
  rwa [invRight_invRight hu] at h

/-- Uniqueness of the right compositional inverse multiplier `invRight u`. -/
theorem existsUnique_invRight {u : WordSeries ι R} (hu : constantCoeff u = 1) :
    ∃! v : WordSeries ι R, constantCoeff v = 1 ∧ v * substRight u v = 1 := by
  refine ⟨invRight u, ⟨constantCoeff_invRight u, invRight_mul_substRight hu⟩, ?_⟩
  rintro v ⟨_, hv2⟩
  have hvu := mul_comm_of_eq_one (by rw [constantCoeff_substRight, hu]) hv2
  have hinv_u := substRight_mul_invRight (constantCoeff_invRight u)
  rw [invRight_invRight hu] at hinv_u
  have h1 := congrArg (fun f ↦ substRight f v) hinv_u
  rw [substRight_mul, substRight_substRight, hv2, substRight_one_right, substRight_one] at h1
  calc v = (invRight u * substRight u v) * v := by rw [h1, one_mul]
    _ = invRight u := by rw [mul_assoc, hvu, mul_one]

/-- Right multiplicative shift substitution as an `R`-algebra automorphism. -/
def substRightAlgEquiv (u : WordSeries ι R) (hu : constantCoeff u = 1) :
    WordSeries ι R ≃ₐ[R] WordSeries ι R :=
  AlgEquiv.ofAlgHom (substRightAlgHom u) (substRightAlgHom (invRight u))
    (AlgHom.ext fun f ↦ substRight_invRight_substRight f hu)
    (AlgHom.ext fun f ↦ substRight_substRight_invRight f hu)
@[simp] theorem substRightAlgEquiv_apply (u : WordSeries ι R) (hu : constantCoeff u = 1)
    (f : WordSeries ι R) : substRightAlgEquiv u hu f = substRight f u := by rfl
@[simp] theorem substRightAlgEquiv_symm_apply (u : WordSeries ι R) (hu : constantCoeff u = 1)
    (f : WordSeries ι R) : (substRightAlgEquiv u hu).symm f = substRight f (invRight u) := by rfl

/-- Unique solution to the right-shifted cumulant functional equation `M = 1 + substRight r M`. -/
theorem existsUnique_eq_one_add_substRight {M : WordSeries ι R} (hM : constantCoeff M = 1) :
    ∃! r : WordSeries ι R, constantCoeff r = 0 ∧ M = 1 + substRight r M :=
  existsUnique_eq_one_add_of_retract (substRightAlgHom M) (substRightAlgHom (invRight M))
    (fun f ↦ constantCoeff_substRight f M) (fun f ↦ substRight_invRight_substRight f hM)
    (fun f ↦ substRight_substRight_invRight f hM) hM

/-- The compositional inverse multiplier `invLeft u` of a series `u` with `constantCoeff u = 1`. -/
def invLeft (u : WordSeries ι R) : WordSeries ι R := shiftInvLimit (substLeft u)
@[simp] theorem constantCoeff_invLeft (u : WordSeries ι R) : constantCoeff (invLeft u) = 1 :=
  constantCoeff_shiftInvLimit (fun hs _ hv ↦ coeff_substLeft_congr u hs hv)
theorem invLeft_eq_invUnit_substLeft (u : WordSeries ι R) :
    invLeft u = invUnit (substLeft u (invLeft u)) :=
  shiftInvLimit_eq_invUnit (fun hs _ hv ↦ coeff_substLeft_congr u hs hv)

/-- Right cancellation identity `substLeft u (invLeft u) * invLeft u = 1`. -/
theorem substLeft_mul_invLeft {u : WordSeries ι R} (hu : constantCoeff u = 1) :
    substLeft u (invLeft u) * invLeft u = 1 := by
  have h := mul_invUnit (f := substLeft u (invLeft u)) (by rw [constantCoeff_substLeft, hu])
  rwa [← invLeft_eq_invUnit_substLeft u] at h

/-- Left cancellation identity `invLeft u * substLeft u (invLeft u) = 1`. -/
theorem invLeft_mul_substLeft {u : WordSeries ι R} (hu : constantCoeff u = 1) :
    invLeft u * substLeft u (invLeft u) = 1 := by
  have h := invUnit_mul (f := substLeft u (invLeft u)) (by rw [constantCoeff_substLeft, hu])
  rwa [← invLeft_eq_invUnit_substLeft u] at h

/-- `invLeft` is an involution on series with constant coefficient `1`. -/
theorem invLeft_invLeft {u : WordSeries ι R} (hu : constantCoeff u = 1) :
    invLeft (invLeft u) = u := by
  have hvw := substLeft_mul_invLeft (constantCoeff_invLeft u)
  have h1 := congrArg (fun f ↦ substLeft f (invLeft (invLeft u))) (substLeft_mul_invLeft hu)
  rw [substLeft_mul, substLeft_substLeft, hvw, substLeft_one_right, substLeft_one] at h1
  calc invLeft (invLeft u) = (u * substLeft (invLeft u) (invLeft (invLeft u))) *
      invLeft (invLeft u) := by rw [h1, one_mul]
    _ = u := by rw [mul_assoc, hvw, mul_one]

/-- Left shift along `invLeft u` cancels left shift along `u`. -/
@[simp] theorem substLeft_substLeft_invLeft (f : WordSeries ι R) {u : WordSeries ι R}
    (hu : constantCoeff u = 1) : substLeft (substLeft f u) (invLeft u) = f := by
  rw [substLeft_substLeft, substLeft_mul_invLeft hu, substLeft_one_right]

/-- Left shift along `u` cancels left shift along `invLeft u`. -/
@[simp] theorem substLeft_invLeft_substLeft (f : WordSeries ι R) {u : WordSeries ι R}
    (hu : constantCoeff u = 1) : substLeft (substLeft f (invLeft u)) u = f := by
  have h := substLeft_substLeft_invLeft f (constantCoeff_invLeft u)
  rwa [invLeft_invLeft hu] at h

/-- Uniqueness of the left compositional inverse multiplier `invLeft u`. -/
theorem existsUnique_invLeft {u : WordSeries ι R} (hu : constantCoeff u = 1) :
    ∃! v : WordSeries ι R, constantCoeff v = 1 ∧ substLeft u v * v = 1 := by
  refine ⟨invLeft u, ⟨constantCoeff_invLeft u, substLeft_mul_invLeft hu⟩, ?_⟩
  rintro v ⟨_, hv2⟩
  have hvu := mul_comm_of_eq_one' (by rw [constantCoeff_substLeft, hu]) hv2
  have hinv_u := invLeft_mul_substLeft (constantCoeff_invLeft u)
  rw [invLeft_invLeft hu] at hinv_u
  have h1 := congrArg (fun f ↦ substLeft f v) hinv_u
  rw [substLeft_mul, substLeft_substLeft, hv2, substLeft_one_right, substLeft_one] at h1
  calc v = v * (substLeft u v * invLeft u) := by rw [h1, mul_one]
    _ = invLeft u := by rw [← mul_assoc, hvu, one_mul]

/-- Left multiplicative shift substitution as an `R`-algebra automorphism. -/
def substLeftAlgEquiv (u : WordSeries ι R) (hu : constantCoeff u = 1) :
    WordSeries ι R ≃ₐ[R] WordSeries ι R :=
  AlgEquiv.ofAlgHom (substLeftAlgHom u) (substLeftAlgHom (invLeft u))
    (AlgHom.ext fun f ↦ substLeft_invLeft_substLeft f hu)
    (AlgHom.ext fun f ↦ substLeft_substLeft_invLeft f hu)
@[simp] theorem substLeftAlgEquiv_apply (u : WordSeries ι R) (hu : constantCoeff u = 1)
    (f : WordSeries ι R) : substLeftAlgEquiv u hu f = substLeft f u := by rfl
@[simp] theorem substLeftAlgEquiv_symm_apply (u : WordSeries ι R) (hu : constantCoeff u = 1)
    (f : WordSeries ι R) : (substLeftAlgEquiv u hu).symm f = substLeft f (invLeft u) := by rfl

/-- Unique solution to the left-shifted cumulant functional equation `M = 1 + substLeft r M`. -/
theorem existsUnique_eq_one_add_substLeft {M : WordSeries ι R} (hM : constantCoeff M = 1) :
    ∃! r : WordSeries ι R, constantCoeff r = 0 ∧ M = 1 + substLeft r M :=
  existsUnique_eq_one_add_of_retract (substLeftAlgHom M) (substLeftAlgHom (invLeft M))
    (fun f ↦ constantCoeff_substLeft f M) (fun f ↦ substLeft_invLeft_substLeft f hM)
    (fun f ↦ substLeft_substLeft_invLeft f hM) hM

end ShiftCommRing

end ShiftSubstitution

/-! ### Linear part and the noncommutative multivariate formal inverse function theorem -/

section InverseFunction

variable {ι κ τ R : Type*}

/-- The linear part (origin Jacobian) matrix of a family `g : ι → WordSeries κ R`. -/
def linearPart (g : ι → WordSeries κ R) : Matrix ι κ R :=
  Matrix.of fun i j ↦ coeff (FreeMonoid.of j) (g i)
theorem linearPart_def (g : ι → WordSeries κ R) :
    linearPart g = Matrix.of fun i j ↦ coeff (FreeMonoid.of j) (g i) := by rfl
@[simp] theorem linearPart_apply (g : ι → WordSeries κ R) (i : ι) (j : κ) :
    linearPart g i j = coeff (FreeMonoid.of j) (g i) := by rfl

/-- The linear word-series family associated to a matrix `A : Matrix ι κ R`. -/
def linearFamily [Fintype κ] [Semiring R] (A : Matrix ι κ R) (i : ι) : WordSeries κ R :=
  ∑ j, C (A i j) * X j
@[simp] theorem constantCoeff_linearFamily [Fintype κ] [Semiring R] (A : Matrix ι κ R) (i : ι) :
    constantCoeff (linearFamily A i) = 0 := by simp [linearFamily]

@[simp] theorem linearPart_X [Semiring R] [DecidableEq ι] :
    linearPart (X : ι → WordSeries ι R) = 1 := by
  ext i j; classical by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm]

@[simp] theorem linearPart_linearFamily [Fintype κ] [Semiring R] (A : Matrix ι κ R) :
    linearPart (linearFamily A) = A := by
  classical
  ext i j; rw [linearPart_apply, linearFamily, coeff_finset_sum, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [Ne.symm hkj]
  · intro h; exact (h (Finset.mem_univ j)).elim

@[simp] theorem linearFamily_one [Fintype ι] [DecidableEq ι] [Semiring R] :
    linearFamily (1 : Matrix ι ι R) = (X : ι → WordSeries ι R) := by
  ext i w; classical rw [linearFamily, coeff_finset_sum, Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [Ne.symm hki]
  · intro h; exact (h (Finset.mem_univ i)).elim

/-- Composition of linear families corresponds to matrix multiplication. -/
theorem subst_linearFamily_linearFamily [Fintype κ] [Fintype τ] [CommSemiring R]
    (A : Matrix ι κ R) (B : Matrix κ τ R) (i : ι) :
    subst (linearFamily A i) (linearFamily B) = linearFamily (A * B) i := by
  rw [linearFamily, ← substAlgHom_apply _ (constantCoeff_linearFamily B), map_sum]
  simp only [map_mul, substAlgHom_apply, subst_C, subst_X (constantCoeff_linearFamily B),
    linearFamily, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp only [Matrix.mul_apply, map_sum, Finset.sum_mul, ← mul_assoc, ← map_mul]

/-- Chain rule for the linear part of a formal substitution. -/
theorem linearPart_subst [Fintype κ] [CommSemiring R] (g : ι → WordSeries κ R)
    (h : κ → WordSeries τ R) :
    linearPart (fun i ↦ subst (g i) h) = linearPart g * linearPart h := by
  classical
  ext i j; rw [linearPart_apply, coeff_subst, Matrix.mul_apply]
  have h1 : wordsOfLengthLe (FreeMonoid.of j).toList.length =
      insert (1 : FreeMonoid κ) (Finset.univ.image (FreeMonoid.of : κ → FreeMonoid κ)) := by
    ext u
    simp only [FreeMonoid.toList_of, List.length_singleton, mem_wordsOfLengthLe, Finset.mem_insert,
      Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hu ↦ ?_, by rintro (rfl | ⟨a, rfl⟩) <;> simp⟩
    cases hl : u.toList with
    | nil => exact Or.inl (FreeMonoid.ext hl)
    | cons a l =>
      simp only [hl, List.length_cons] at hu
      have hl0 : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst hl0; exact Or.inr ⟨a, FreeMonoid.ext (by simp [hl])⟩
  rw [h1, Finset.sum_insert (by simp)]
  simp only [map_one, coeff_one, FreeMonoid.of_ne_one, ↓reduceIte, mul_zero, zero_add]
  rw [Finset.sum_image (fun _ _ _ _ hab ↦ FreeMonoid.of_injective hab)]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [linearPart_apply]

/-- Predicate asserting that a constant-free family `g` admits a two-sided formal inverse. -/
def IsFormalInvertible [Fintype ι] [Semiring R] (g : ι → WordSeries ι R) : Prop :=
  (∀ i, constantCoeff (g i) = 0) ∧ ∃ h : ι → WordSeries ι R,
    (∀ i, constantCoeff (h i) = 0) ∧ (∀ i, subst (g i) h = X i) ∧ (∀ i, subst (h i) g = X i)

section FormalInvProof

variable [Fintype ι] [CommRing R]

private def unitLinearInvApprox (r : ι → WordSeries ι R) : ℕ → ι → WordSeries ι R
  | 0, _ => 0
  | n + 1, i => X i - subst (r i) (unitLinearInvApprox r n)

private theorem constantCoeff_unitLinearInvApprox {r : ι → WordSeries ι R}
    (hr : ∀ i, r i ∈ filtration 2) (n : ℕ) (i : ι) :
    constantCoeff (unitLinearInvApprox r n i) = 0 := by
  cases n with
  | zero => simp [unitLinearInvApprox]
  | succ n =>
    have hr0 : constantCoeff (r i) = 0 := by
      rw [constantCoeff_apply]; exact (mem_filtration _ _).mp (hr i) 1 (by simp)
    simp [unitLinearInvApprox, hr0]

private theorem unitLinearInvApprox_congr {r : ι → WordSeries ι R}
    (hr : ∀ i, r i ∈ filtration 2) (n : ℕ) : ∀ i w, w.toList.length < n + 1 →
      coeff w (unitLinearInvApprox r (n + 1) i) = coeff w (unitLinearInvApprox r n i) := by
  induction n with
  | zero =>
    intro i w hw; have hw1 : w = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
    subst hw1; simp only [← constantCoeff_apply, constantCoeff_unitLinearInvApprox hr]
  | succ n ih =>
    intro i w hw
    rw [unitLinearInvApprox, unitLinearInvApprox, sub_eq_add_neg, sub_eq_add_neg, coeff_add,
      coeff_add, coeff_neg, coeff_neg]; congr 2
    exact coeff_subst_congr_right_of_mem_filtration_two (hr i)
      (constantCoeff_unitLinearInvApprox hr (n + 1)) (constantCoeff_unitLinearInvApprox hr n)
      (n := n + 1) ih (by omega)

private def unitLinearInv (r : ι → WordSeries ι R) (i : ι) : WordSeries ι R :=
  approxLimit (fun n ↦ unitLinearInvApprox r n i)

private theorem coeff_unitLinearInv_eq_approx {r : ι → WordSeries ι R}
    (hr : ∀ i, r i ∈ filtration 2) {n : ℕ} (i : ι) {w : FreeMonoid ι}
    (hw : w.toList.length < n + 1) :
    coeff w (unitLinearInv r i) = coeff w (unitLinearInvApprox r n i) :=
  coeff_approxLimit_eq (fun m v hv ↦ unitLinearInvApprox_congr hr m i v hv) hw

private theorem constantCoeff_unitLinearInv {r : ι → WordSeries ι R}
    (hr : ∀ i, r i ∈ filtration 2) (i : ι) : constantCoeff (unitLinearInv r i) = 0 := by
  rw [constantCoeff_apply, coeff_unitLinearInv_eq_approx hr i (n := 0) (by simp),
    ← constantCoeff_apply]; exact constantCoeff_unitLinearInvApprox hr 0 i

private theorem subst_add_unitLinearInv {r : ι → WordSeries ι R}
    (hr : ∀ i, r i ∈ filtration 2) (i : ι) : subst (X i + r i) (unitLinearInv r) = X i := by
  have h0 := constantCoeff_unitLinearInv hr; rw [subst_add, subst_X h0]; ext w; rw [coeff_add]
  have hsub : coeff w (unitLinearInv r i) =
      coeff w (X i) - coeff w (subst (r i) (unitLinearInv r)) := by
    rw [unitLinearInv, approxLimit, coeff_mk, unitLinearInvApprox, sub_eq_add_neg, coeff_add,
      coeff_neg, ← sub_eq_add_neg]; congr 1
    exact coeff_subst_congr_right_of_mem_filtration_two (hr i)
      (constantCoeff_unitLinearInvApprox hr w.toList.length) h0 (n := w.toList.length)
      (fun j t ht ↦ (coeff_unitLinearInv_eq_approx hr j (by omega)).symm) le_rfl
  rw [hsub, sub_add_cancel]

/-- The formal compositional inverse of `g : ι → WordSeries ι R` with invertible linear part. -/
def formalInv [DecidableEq ι] (g : ι → WordSeries ι R) : ι → WordSeries ι R :=
  let B := (linearPart g)⁻¹
  fun i ↦ subst (linearFamily B i) (unitLinearInv fun j ↦ subst (g j) (linearFamily B) - X j)

private theorem gTilde_sub_X_mem_filtration_two [DecidableEq ι] {g : ι → WordSeries ι R}
    (hg : ∀ i, constantCoeff (g i) = 0) (hu : IsUnit (linearPart g)) (i : ι) :
    subst (g i) (linearFamily (linearPart g)⁻¹) - X i ∈ filtration 2 := by
  rw [mem_filtration]; intro w hw
  have hmul := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  cases hl : w.toList with
  | nil =>
    have hw1 : w = 1 := FreeMonoid.ext hl
    subst hw1; simp [sub_eq_add_neg, ← constantCoeff_apply, hg]
  | cons a l =>
    simp only [hl, List.length_cons] at hw
    have hl0 : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst hl0; have hwa : w = FreeMonoid.of a := FreeMonoid.ext (by simp [hl]); subst hwa
    have hlp : linearPart (fun j ↦ subst (g j) (linearFamily (linearPart g)⁻¹)) = 1 := by
      rw [linearPart_subst, linearPart_linearFamily, hmul]
    have hij := congrArg (fun M : Matrix ι ι R ↦ M i a) hlp
    rw [linearPart_apply, ← linearPart_X (R := R) (ι := ι), linearPart_apply] at hij
    simp [sub_eq_add_neg, hij]

@[simp] theorem constantCoeff_formalInv [DecidableEq ι] (g : ι → WordSeries ι R) (i : ι) :
    constantCoeff (formalInv g i) = 0 := by simp [formalInv]

/-- Right inverse identity `subst (g i) (formalInv g) = X i` when `linearPart g` is a unit. -/
theorem subst_formalInv [DecidableEq ι] {g : ι → WordSeries ι R}
    (hg : ∀ i, constantCoeff (g i) = 0) (hu : IsUnit (linearPart g)) (i : ι) :
    subst (g i) (formalInv g) = X i := by
  have hr := gTilde_sub_X_mem_filtration_two hg hu; dsimp only [formalInv]
  rw [← subst_subst (g i) (constantCoeff_linearFamily _) (constantCoeff_unitLinearInv hr)]
  simpa [add_sub_cancel] using subst_add_unitLinearInv hr i

/-- Left inverse identity `subst (formalInv g i) g = X i` when `linearPart g` is a unit. -/
theorem formalInv_subst [DecidableEq ι] {g : ι → WordSeries ι R}
    (hg : ∀ i, constantCoeff (g i) = 0) (hu : IsUnit (linearPart g)) (i : ι) :
    subst (formalInv g i) g = X i := by
  have hg_inv := subst_formalInv hg hu
  have hdet : (linearPart g).det * (linearPart (formalInv g)).det = 1 := by
    simpa [Matrix.det_mul] using congrArg Matrix.det
      (show linearPart g * linearPart (formalInv g) = 1 by rw [← linearPart_subst]; simp [hg_inv])
  have hu' : IsUnit (linearPart (formalInv g)) := (Matrix.isUnit_iff_isUnit_det _).mpr
    ⟨⟨(linearPart (formalInv g)).det, (linearPart g).det, by rw [mul_comm]; exact hdet, hdet⟩, rfl⟩
  have hh0 := constantCoeff_formalInv g
  have hhh := subst_formalInv hh0 hu'
  have hkg : formalInv (formalInv g) = g := funext fun j ↦ by
    calc
      formalInv (formalInv g) j = subst (subst (g j) (formalInv g)) (formalInv (formalInv g)) := by
          rw [hg_inv j, subst_X (constantCoeff_formalInv _) j]
      _ = g j := by
          rw [subst_subst (g j) hh0 (constantCoeff_formalInv _)]; simp_rw [hhh, subst_X_self]
  simpa [hkg] using hhh i

/-- Existence and uniqueness of the two-sided formal compositional inverse of `g`. -/
theorem existsUnique_formalInv [DecidableEq ι] {g : ι → WordSeries ι R}
    (hg : ∀ i, constantCoeff (g i) = 0) (hu : IsUnit (linearPart g)) :
    ∃! h : ι → WordSeries ι R, (∀ i, constantCoeff (h i) = 0) ∧
      (∀ i, subst (g i) h = X i) ∧ (∀ i, subst (h i) g = X i) := by
  refine ⟨formalInv g, ⟨constantCoeff_formalInv g, subst_formalInv hg hu,
    formalInv_subst hg hu⟩, ?_⟩
  rintro h ⟨hh0, hgh, _⟩; funext i
  calc h i = subst (subst (formalInv g i) g) h := by rw [formalInv_subst hg hu i, subst_X hh0 i]
    _ = formalInv g i := by rw [subst_subst _ hg hh0]; simp_rw [hgh]; exact subst_X_self _

/-- Noncommutative multivariate formal inverse function theorem. -/
theorem isFormalInvertible_iff_isUnit_linearPart [DecidableEq ι] {g : ι → WordSeries ι R}
    (hg : ∀ i, constantCoeff (g i) = 0) : IsFormalInvertible g ↔ IsUnit (linearPart g) := by
  refine ⟨?_, fun hu ↦ ⟨hg, formalInv g, constantCoeff_formalInv g, subst_formalInv hg hu,
    formalInv_subst hg hu⟩⟩
  rintro ⟨_, h, _, hgh, hhg⟩
  exact ⟨⟨linearPart g, linearPart h, by rw [← linearPart_subst]; simp [hgh],
    by rw [← linearPart_subst]; simp [hhg]⟩, rfl⟩

/-- Determinant criterion for the noncommutative multivariate formal inverse function theorem. -/
theorem isFormalInvertible_iff_isUnit_det_linearPart [DecidableEq ι] {g : ι → WordSeries ι R}
    (hg : ∀ i, constantCoeff (g i) = 0) : IsFormalInvertible g ↔ IsUnit (linearPart g).det := by
  rw [isFormalInvertible_iff_isUnit_linearPart hg, Matrix.isUnit_iff_isUnit_det]

/-- Formal substitution along `g` with invertible linear part as an `R`-algebra automorphism. -/
def formalSubstAlgEquiv [DecidableEq ι] (g : ι → WordSeries ι R)
    (hg : ∀ i, constantCoeff (g i) = 0) (hu : IsUnit (linearPart g)) :
    WordSeries ι R ≃ₐ[R] WordSeries ι R :=
  AlgEquiv.ofAlgHom (substAlgHom g hg) (substAlgHom (formalInv g) (constantCoeff_formalInv g))
    (AlgHom.ext fun f ↦ by
      change subst (subst f (formalInv g)) g = f
      rw [subst_subst f (constantCoeff_formalInv g) hg]
      simp_rw [formalInv_subst hg hu, subst_X_self])
    (AlgHom.ext fun f ↦ by
      change subst (subst f g) (formalInv g) = f
      rw [subst_subst f hg (constantCoeff_formalInv g)]
      simp_rw [subst_formalInv hg hu, subst_X_self])
@[simp] theorem formalSubstAlgEquiv_apply [DecidableEq ι] (g : ι → WordSeries ι R)
    (hg : ∀ i, constantCoeff (g i) = 0) (hu : IsUnit (linearPart g)) (f : WordSeries ι R) :
    formalSubstAlgEquiv g hg hu f = subst f g := by rfl
@[simp] theorem formalSubstAlgEquiv_symm_apply [DecidableEq ι] (g : ι → WordSeries ι R)
    (hg : ∀ i, constantCoeff (g i) = 0) (hu : IsUnit (linearPart g)) (f : WordSeries ι R) :
    (formalSubstAlgEquiv g hg hu).symm f = subst f (formalInv g) := by rfl

end FormalInvProof

end InverseFunction

/-! ### Degree-homogeneous scaling and univariate algebra equivalence -/

section ScalingAndEquiv

variable {ι κ R : Type*}

/-- Degree-homogeneous scaling multiplying `coeff w f` by `t ^ |w|`. -/
def scale [Semiring R] (t : R) (f : WordSeries ι R) : WordSeries ι R :=
  mk fun w ↦ t ^ w.toList.length * coeff w f
theorem scale_def [Semiring R] (t : R) (f : WordSeries ι R) :
    scale t f = mk fun w ↦ t ^ w.toList.length * coeff w f := by rfl
@[simp] theorem coeff_scale [Semiring R] (t : R) (f : WordSeries ι R) (w : FreeMonoid ι) :
    coeff w (scale t f) = t ^ w.toList.length * coeff w f := by rw [scale_def, coeff_mk]
@[simp] theorem constantCoeff_scale [Semiring R] (t : R) (f : WordSeries ι R) :
    constantCoeff (scale t f) = constantCoeff f := by simp [constantCoeff_apply]
@[simp] theorem scale_zero [Semiring R] (t : R) : scale t (0 : WordSeries ι R) = 0 := by ext w; simp
@[simp] theorem scale_add [Semiring R] (t : R) (f g : WordSeries ι R) :
    scale t (f + g) = scale t f + scale t g := by ext w; simp [mul_add]
@[simp] theorem scale_C [Semiring R] (t r : R) : scale t (C r : WordSeries ι R) = C r := by
  ext w; classical by_cases hw : w = 1 <;> simp [hw]
@[simp] theorem scale_one [Semiring R] (t : R) : scale t (1 : WordSeries ι R) = 1 := by
  simpa only [map_one] using scale_C (ι := ι) t (1 : R)
@[simp] theorem scale_X [Semiring R] (t : R) (i : ι) :
    scale t (X i : WordSeries ι R) = C t * X i := by
  ext w; classical by_cases hw : w = FreeMonoid.of i <;> simp [hw]
@[simp] theorem scale_one_left [Semiring R] (f : WordSeries ι R) : scale (1 : R) f = f := by
  ext w; simp
@[simp] theorem scale_zero_left [Semiring R] (f : WordSeries ι R) :
    scale (0 : R) f = C (constantCoeff f) := by
  classical ext w; by_cases hw : w = 1
  · subst hw; simp [constantCoeff_apply]
  · simp [hw, zero_pow (fun h ↦ hw (FreeMonoid.ext (List.length_eq_zero_iff.mp h)))]

section ScaleCommSemiring

variable [CommSemiring R]

@[simp] theorem scale_smul (t r : R) (f : WordSeries ι R) : scale t (r • f) = r • scale t f := by
  ext w; simp only [coeff_scale, coeff_smul, smul_eq_mul]; ring

@[simp] theorem scale_mul (t : R) (f g : WordSeries ι R) :
    scale t (f * g) = scale t f * scale t g := by
  ext w; rw [coeff_scale, coeff_mul, coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [coeff_scale, coeff_scale, ← freeMonoid_length_mul hp, pow_add]; ring

/-- Composing two degree-homogeneous scalings multiplies the scaling parameters. -/
theorem scale_scale (s t : R) (f : WordSeries ι R) : scale s (scale t f) = scale (s * t) f := by
  ext w; simp only [coeff_scale, mul_pow, mul_assoc]

/-- Degree-homogeneous scaling bundled as an `R`-algebra endomorphism. -/
def scaleAlgHom (t : R) : WordSeries ι R →ₐ[R] WordSeries ι R :=
  { toFun := scale t, map_one' := scale_one t, map_mul' := scale_mul t,
    map_zero' := scale_zero t, map_add' := scale_add t, commutes' := scale_C t }
@[simp] theorem scaleAlgHom_apply (t : R) (f : WordSeries ι R) : scaleAlgHom t f = scale t f := by
  rfl

/-- Over a finite alphabet, `scale t f` coincides with substituting `z_i ↦ t • z_i`. -/
theorem scale_eq_subst [Fintype ι] (t : R) (f : WordSeries ι R) :
    scale t f = subst f (fun i ↦ t • X i) := by
  classical
  have hlift : ∀ u : FreeMonoid ι, FreeMonoid.lift (fun i ↦ (t • X i : WordSeries ι R)) u =
      monomial u (t ^ u.toList.length) := by
    intro u; induction u using FreeMonoid.recOn with
    | ofList l =>
      induction l with
      | nil => simpa using one_eq_monomial_one (ι := ι) (R := R)
      | cons x xs ih =>
        have hx : (t • X x : WordSeries ι R) = monomial (FreeMonoid.of x) t := by
          ext w; by_cases hw : w = FreeMonoid.of x <;> simp [hw]
        rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of, ih, hx,
          monomial_mul_monomial, FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
          List.length_singleton, pow_add, pow_one, mul_comm]
  ext w; rw [coeff_scale, coeff_subst, Finset.sum_eq_single w]
  · simp [hlift, mul_comm]
  · intro u _ hu; simp [hlift, Ne.symm hu]
  · intro h; exact (h (mem_wordsOfLengthLe.mpr le_rfl)).elim

/-- Scaling commutes with formal substitution. -/
theorem scale_subst [Fintype ι] (t : R) (f : WordSeries ι R) (g : ι → WordSeries κ R) :
    scale t (subst f g) = subst f (fun i ↦ scale t (g i)) := by
  have hlift : ∀ u : FreeMonoid ι,
      scale t (FreeMonoid.lift g u) = FreeMonoid.lift (fun i ↦ scale t (g i)) u := by
    intro u; induction u using FreeMonoid.recOn with
    | ofList l =>
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [FreeMonoid.ofList_cons, map_mul, FreeMonoid.lift_eval_of, scale_mul, ih, map_mul,
          FreeMonoid.lift_eval_of]
  ext w; rw [coeff_scale, coeff_subst, coeff_subst, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [← hlift u, coeff_scale]; ring

/-- Scaling interacts equivariantly with right multiplicative shift substitution. -/
theorem scale_substRight [Fintype ι] (t : R) (f s : WordSeries ι R) :
    scale t (substRight f s) = substRight (scale t f) (scale t s) := by
  rw [substRight_def, scale_subst, scale_eq_subst t f, substRight_def,
    subst_subst f (fun i ↦ by rw [constantCoeff_apply, coeff_smul, ← constantCoeff_apply,
      constantCoeff_X, smul_zero]) (constantCoeff_X_mul (scale t s))]
  congr 1; funext i; rw [scale_mul, scale_X, subst_smul, subst_X (constantCoeff_X_mul (scale t s)),
    Algebra.smul_def, algebraMap_eq_C, mul_assoc]

/-- Scaling interacts equivariantly with left multiplicative shift substitution. -/
theorem scale_substLeft [Fintype ι] (t : R) (f s : WordSeries ι R) :
    scale t (substLeft f s) = substLeft (scale t f) (scale t s) := by
  rw [substLeft_def, scale_subst, scale_eq_subst t f, substLeft_def,
    subst_subst f (fun i ↦ by rw [constantCoeff_apply, coeff_smul, ← constantCoeff_apply,
      constantCoeff_X, smul_zero]) (constantCoeff_mul_X (scale t s))]
  congr 1; funext i; rw [scale_mul, scale_X, subst_smul, subst_X (constantCoeff_mul_X (scale t s)),
    Algebra.smul_def, ← algebraMap_eq_C, ← mul_assoc, ← Algebra.commutes t (scale t s), mul_assoc]

end ScaleCommSemiring

end ScalingAndEquiv

end TauCeti.WordSeries

namespace PaperLib.RingTheory.WordSeries

section PowerSeriesAlgEquiv

open TauCeti TauCeti.WordSeries

variable {ι R : Type*} [CommSemiring R]

/-- Univariate `R`-algebra equivalence `PowerSeries R ≃ₐ[R] WordSeries ι R` for `[Unique ι]`. -/
def powerSeriesAlgEquiv [Unique ι] : PowerSeries R ≃ₐ[R] WordSeries ι R :=
  AlgEquiv.ofRingEquiv (f := powerSeriesEquiv) powerSeriesEquiv_C
@[simp] theorem powerSeriesAlgEquiv_apply [Unique ι] (p : PowerSeries R) :
    powerSeriesAlgEquiv p = (powerSeriesEquiv p : WordSeries ι R) := by rfl
@[simp] theorem powerSeriesAlgEquiv_symm_apply [Unique ι] (f : WordSeries ι R) :
    powerSeriesAlgEquiv.symm f = powerSeriesEquiv.symm f := by rfl
theorem powerSeriesAlgEquiv_C [Unique ι] (r : R) :
    powerSeriesAlgEquiv (PowerSeries.C r) = (C r : WordSeries ι R) := powerSeriesEquiv_C r
theorem powerSeriesAlgEquiv_X [Unique ι] :
    powerSeriesAlgEquiv (PowerSeries.X : PowerSeries R) = (X default : WordSeries ι R) :=
  powerSeriesEquiv_X

end PowerSeriesAlgEquiv

end PaperLib.RingTheory.WordSeries

namespace TauCeti.WordSeries

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private theorem coeff_one_eq_zero_of_ne {ι R : Type*} [Semiring R] {w : FreeMonoid ι}
    (hw : w ≠ 1) : coeff w (1 : WordSeries ι R) = 0 := by
  classical rw [coeff_one]; split_ifs with h <;> [exact (hw h).elim; rfl]

private theorem coeff_of_mul {ι R : Type*} [Semiring R] (i : ι) (f g : WordSeries ι R) :
    coeff (FreeMonoid.of i) (f * g) =
      coeff 1 f * coeff (FreeMonoid.of i) g + coeff (FreeMonoid.of i) f * coeff 1 g := by
  rw [coeff_mul, FreeMonoid.sum_mulAntidiagonal]
  simp only [FreeMonoid.toList_of, List.length_singleton, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add]; rfl

/-- Over any nontrivial semiring, two-variable word series are genuinely noncommutative. -/
theorem X_mul_X_ne_comm {R : Type*} [Semiring R] [Nontrivial R] :
    (X (0 : Fin 2) : WordSeries (Fin 2) R) * X 1 ≠ X 1 * X 0 := by
  intro h; have hc := congrArg (coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1)) h
  have h1 : coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1)
      ((X (0 : Fin 2) : WordSeries (Fin 2) R) * X 1) = 1 := by classical rw [coeff_X_mul_left]; simp
  have h2 : coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1)
      ((X (1 : Fin 2) : WordSeries (Fin 2) R) * X 0) = 0 := by
    classical rw [X_eq_monomial 1, X_eq_monomial 0, monomial_mul_monomial, coeff_monomial]
    have hne : FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1 ≠ FreeMonoid.of 1 * FreeMonoid.of 0 :=
      fun heq ↦ by have hl := congrArg FreeMonoid.toList heq; simp at hl
    simp [hne]
  rw [h1, h2] at hc; exact one_ne_zero hc

/-- Concrete geometric inverse witness on `Fin 2` over `ℤ` for `(1 - X 0)⁻¹`. -/
theorem invOneSub_X_zero_spec :
    (1 - (X (0 : Fin 2) : WordSeries (Fin 2) ℤ)) * invOneSub (X 0) = 1 ∧
      coeff (FreeMonoid.ofList [0, 0]) (invOneSub (X (0 : Fin 2) : WordSeries (Fin 2) ℤ)) = 1 ∧
      coeff (FreeMonoid.ofList [0, 1]) (invOneSub (X (0 : Fin 2) : WordSeries (Fin 2) ℤ)) = 0 := by
  have hsq : (X (0 : Fin 2) : WordSeries (Fin 2) ℤ) * X 0 =
      monomial (FreeMonoid.ofList [0, 0]) 1 := by
    simpa [List.map_cons, List.prod_cons] using list_prod_X (R := ℤ) [(0 : Fin 2), 0]
  have heval : ∀ a : Fin 2, coeff (FreeMonoid.ofList [0, a])
      (invOneSub (X (0 : Fin 2) : WordSeries (Fin 2) ℤ)) = if a = 0 then 1 else 0 := by
    intro a; classical rw [coeff_invOneSub]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one, pow_two, hsq]
    have h1 : FreeMonoid.ofList [(0 : Fin 2), a] ≠ 1 := fun h ↦ by
      have := congrArg FreeMonoid.toList h; simp at this
    have h2 : FreeMonoid.ofList [(0 : Fin 2), a] ≠ FreeMonoid.of 0 := fun h ↦ by
      have := congrArg FreeMonoid.toList h; simp at this
    have h3 : a = 1 → FreeMonoid.ofList [(0 : Fin 2), a] ≠ FreeMonoid.ofList [0, 0] := by
      rintro rfl h; have := congrArg FreeMonoid.toList h; simp at this
    rw [coeff_one_eq_zero_of_ne h1, coeff_X, coeff_monomial]; fin_cases a <;> split_ifs <;> simp_all
  exact ⟨one_sub_mul_invOneSub (constantCoeff_X 0), heval 0, heval 1⟩

/-- Non-vacuity witness for units: `1 + X 0` is a unit in `WordSeries (Fin 2) ℤ`. -/
theorem isUnit_one_add_X_zero_int : IsUnit ((1 : WordSeries (Fin 2) ℤ) + X 0) := by
  rw [PaperLib.RingTheory.WordSeries.isUnit_iff_isUnit_constantCoeff]; simp

/-- Non-tautology witness for units: `X 0` is not a unit in `WordSeries (Fin 2) ℤ`. -/
theorem not_isUnit_X_zero_int : ¬ IsUnit (X (0 : Fin 2) : WordSeries (Fin 2) ℤ) := by
  rw [PaperLib.RingTheory.WordSeries.isUnit_iff_isUnit_constantCoeff]; simp

/-- Catalan-number witness for right shift inversion on `u = 1 + X 0` in `WordSeries (Fin 2) ℤ`. -/
theorem invRight_one_add_X_zero_coeffs :
    let u : WordSeries (Fin 2) ℤ := 1 + X 0
    let v : WordSeries (Fin 2) ℤ := invRight u
    v * (1 + X 0 * v) = 1 ∧ coeff 1 v = 1 ∧ coeff (FreeMonoid.of 0) v = -1 ∧
      coeff (FreeMonoid.of 1) v = 0 ∧ coeff (FreeMonoid.ofList [0, 0]) v = 2 := by
  intro u v; have hu : constantCoeff u = 1 := by simp [u]
  have hrel : v * (1 + X 0 * v) = 1 := by simpa [u, v] using invRight_mul_substRight hu
  have hv0 : coeff 1 v = 1 := by rw [← constantCoeff_apply]; exact constantCoeff_invRight u
  have hrec : v + v * (X 0 * v) = 1 := by simpa [mul_add, mul_one] using hrel
  have hX1 : coeff (1 : FreeMonoid (Fin 2)) (X 0 * v) = 0 := by simp [← constantCoeff_apply]
  have hX0 : coeff (FreeMonoid.of (0 : Fin 2)) (X 0 * v) = 1 := by
    simpa [hv0] using coeff_X_mul_left (0 : Fin 2) 1 v
  have hv10 : coeff (FreeMonoid.of 0) v = -1 := by
    have hc := congrArg (coeff (FreeMonoid.of (0 : Fin 2))) hrec
    rw [coeff_add, coeff_of_mul, hv0, hX0, hX1,
      coeff_one_eq_zero_of_ne (FreeMonoid.of_ne_one _)] at hc; omega
  have hv11 : coeff (FreeMonoid.of 1) v = 0 := by
    have hc := congrArg (coeff (FreeMonoid.of (1 : Fin 2))) hrec
    have hX01 : coeff (FreeMonoid.of (1 : Fin 2)) (X 0 * v) = 0 := by classical simp [coeff_of_mul]
    rw [coeff_add, coeff_of_mul, hX01, hX1,
      coeff_one_eq_zero_of_ne (FreeMonoid.of_ne_one _)] at hc; omega
  have hv20 : coeff (FreeMonoid.ofList [0, 0]) v = 2 := by
    have hc := congrArg (coeff (FreeMonoid.ofList [(0 : Fin 2), 0])) hrec
    have hX00 : coeff (FreeMonoid.ofList [(0 : Fin 2), 0]) (X 0 * v) = -1 := by
      simpa [hv10] using coeff_X_mul_left (0 : Fin 2) (FreeMonoid.of 0) v
    have hprod : coeff (FreeMonoid.ofList [(0 : Fin 2), 0]) (v * (X 0 * v)) = -2 := by
      rw [coeff_mul, FreeMonoid.sum_mulAntidiagonal]
      simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
      change coeff 1 v * coeff (FreeMonoid.ofList [0, 0]) (X 0 * v) +
        coeff (FreeMonoid.of 0) v * coeff (FreeMonoid.of 0) (X 0 * v) +
        coeff (FreeMonoid.ofList [0, 0]) v * coeff 1 (X 0 * v) = -2
      rw [hv0, hv10, hX00, hX0, hX1]; ring
    have hne : FreeMonoid.ofList [(0 : Fin 2), 0] ≠ 1 := fun h ↦ by
      have := congrArg FreeMonoid.toList h; simp at this
    rw [coeff_add, hprod, coeff_one_eq_zero_of_ne hne] at hc; omega
  exact ⟨hrel, hv0, hv10, hv11, hv20⟩

/-- Non-vacuity witness for the formal inverse function theorem on `Fin 2` over `ℤ`. -/
theorem exists_isFormalInvertible : ∃ g : Fin 2 → WordSeries (Fin 2) ℤ, IsFormalInvertible g := by
  refine ⟨fun i ↦ X i * (1 + X 0), ?_⟩
  rw [isFormalInvertible_iff_isUnit_linearPart (constantCoeff_X_mul _)]
  have hlp : linearPart (fun i : Fin 2 ↦ (X i : WordSeries (Fin 2) ℤ) * (1 + X 0)) = 1 := by
    ext i j; classical rw [linearPart_apply, mul_add, mul_one, coeff_add]
    have hi : ∀ k : Fin 2, (X k : WordSeries (Fin 2) ℤ) ∈ filtration 1 := fun k ↦ by
      rw [filtration_one, RingHom.mem_ker]; exact constantCoeff_X k
    rw [(mem_filtration _ _).mp (mul_mem_filtration (hi i) (hi 0)) (FreeMonoid.of j) (by simp),
      add_zero]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm]
  rw [hlp]; exact isUnit_one

/-- Sharpness witness for the formal inverse function theorem on `Fin 2` over `ℤ`. -/
theorem exists_not_isFormalInvertible :
    ∃ g : Fin 2 → WordSeries (Fin 2) ℤ,
      (∀ i, constantCoeff (g i) = 0) ∧ ¬ IsFormalInvertible g := by
  refine ⟨fun i ↦ C (2 : ℤ) * X i, fun i ↦ by simp, ?_⟩
  rw [isFormalInvertible_iff_isUnit_det_linearPart (fun i ↦ by simp)]
  have hlp : linearPart (fun i : Fin 2 ↦ C (2 : ℤ) * (X i : WordSeries (Fin 2) ℤ)) =
      Matrix.diagonal fun _ ↦ (2 : ℤ) := by
    ext i j; classical rw [linearPart_apply, coeff_C_mul]; by_cases h : i = j <;> simp [h, Ne.symm]
  rw [hlp, Matrix.det_diagonal]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  intro h; have := Int.isUnit_iff.mp h; omega

end Witnesses

end TauCeti.WordSeries
