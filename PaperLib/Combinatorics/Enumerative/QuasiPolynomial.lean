module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import PaperLib.RingTheory.PowerSeries.NaturalBoundary

import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Quasi-Polynomials and the Stanley–Fatou–Kronecker Characterization

Quasi-polynomial and eventually quasi-polynomial sequences over general semirings, rings, and
fields, rational formal power series `PowerSeries.IsRational` (from
`PaperLib.RingTheory.PowerSeries.NaturalBoundary`), and the Stanley–Fatou–Kronecker
characterization of polynomial-growth integer sequences with rational generating series.

## Main declarations

- `IsQuasiPolynomialOfPeriod`, `IsQuasiPolynomial`, `EventuallyIsQuasiPolynomialOfPeriod`,
  `EventuallyIsQuasiPolynomial`, `minEventualQuasiPeriod`, `eventuallyStableFrom`.
- `EventuallyIsQuasiPolynomialOfPeriod.unique_constituents`, `.gcd`,
  `minEventualQuasiPeriod_dvd_of_period`, `isQuasiPolynomialOfPeriod_natDiv`,
  `minEventualQuasiPeriod_natDiv`, `isQuasiPolynomialOfPeriod_choose`.
- `PowerSeries.isRational_iff_exists_ne_zero`, `PowerSeries.IsRational.congr_eventually`,
  `PowerSeries.isRational_mk_geom`, `PowerSeries.isRational_mk_two_pow`,
  `PowerSeries.isRational_mk_natDiv_two`, `PowerSeries.not_isRational_mk_factorial`.
- `PowerSeries.exists_mul_one_sub_X_pow_eq_polynomial`,
  `PowerSeries.isRational_mk_of_eventuallyIsQuasiPolynomial` (Stanley's forward theorem).
- `PowerSeries.exists_monic_int_recurrence_of_isRational_mk_intCast` (Fatou's lemma).
- `PowerSeries.eventuallyIsQuasiPolynomial_of_isRational_mk_intCast`,
  `PowerSeries.isRational_mk_intCast_iff_eventuallyIsQuasiPolynomial`,
  `PowerSeries.isRational_mk_natCast_iff_eventuallyIsQuasiPolynomial` (via Kronecker's theorem).
- `EventuallyIsQuasiPolynomial.exists_poly_bound`, `not_eventuallyIsQuasiPolynomial_two_pow`.
-/

@[expose] public section

open Finset Polynomial

/-! ### Quasi-polynomials and eventual quasi-polynomials -/

section QuasiPolynomialDefs
variable (R : Type*) [Semiring R]

/-- A sequence `f : ℕ → R` is a *quasi-polynomial of period `T`* if `0 < T` and there exist
constituent polynomials `P : Fin T → R[X]` with `f n = (P (n % T)).eval (n : R)` for all `n`. -/
def IsQuasiPolynomialOfPeriod (T : ℕ) (f : ℕ → R) : Prop :=
  ∃ hT : 0 < T, ∃ P : Fin T → R[X], ∀ n : ℕ, f n = (P ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R)

/-- Unfolding definition of `IsQuasiPolynomialOfPeriod`. -/
theorem isQuasiPolynomialOfPeriod_def {T : ℕ} {f : ℕ → R} :
    IsQuasiPolynomialOfPeriod R T f ↔ ∃ hT : 0 < T, ∃ P : Fin T → R[X],
      ∀ n : ℕ, f n = (P ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R) := Iff.rfl

/-- A sequence `f : ℕ → R` is a *quasi-polynomial* if it is quasi-polynomial of some period `T`. -/
def IsQuasiPolynomial (f : ℕ → R) : Prop := ∃ T : ℕ, IsQuasiPolynomialOfPeriod R T f

/-- Unfolding definition of `IsQuasiPolynomial`. -/
theorem isQuasiPolynomial_def {f : ℕ → R} :
    IsQuasiPolynomial R f ↔ ∃ T : ℕ, IsQuasiPolynomialOfPeriod R T f := Iff.rfl

/-- A sequence `f : ℕ → R` is *eventually a quasi-polynomial of period `T`* if `0 < T` and there
exist `N : ℕ` and `P : Fin T → R[X]` with `f n = (P (n % T)).eval (n : R)` for all `n ≥ N`. -/
def EventuallyIsQuasiPolynomialOfPeriod (T : ℕ) (f : ℕ → R) : Prop :=
  ∃ hT : 0 < T, ∃ N : ℕ, ∃ P : Fin T → R[X],
    ∀ n : ℕ, N ≤ n → f n = (P ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R)

/-- Unfolding definition of `EventuallyIsQuasiPolynomialOfPeriod`. -/
theorem eventuallyIsQuasiPolynomialOfPeriod_def {T : ℕ} {f : ℕ → R} :
    EventuallyIsQuasiPolynomialOfPeriod R T f ↔ ∃ hT : 0 < T, ∃ N : ℕ, ∃ P : Fin T → R[X],
      ∀ n : ℕ, N ≤ n → f n = (P ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R) := Iff.rfl

/-- A sequence `f : ℕ → R` is *eventually a quasi-polynomial* if it is eventually quasi-polynomial
of some period `T > 0`. -/
def EventuallyIsQuasiPolynomial (f : ℕ → R) : Prop :=
  ∃ T : ℕ, EventuallyIsQuasiPolynomialOfPeriod R T f

/-- Unfolding definition of `EventuallyIsQuasiPolynomial`. -/
theorem eventuallyIsQuasiPolynomial_def {f : ℕ → R} :
    EventuallyIsQuasiPolynomial R f ↔ ∃ T : ℕ, EventuallyIsQuasiPolynomialOfPeriod R T f := Iff.rfl

/-- Minimal positive eventual quasi-period of `f : ℕ → R`, or `0` if not eventually
quasi-polynomial. -/
noncomputable def minEventualQuasiPeriod (f : ℕ → R) : ℕ := by
  classical exact if h : EventuallyIsQuasiPolynomial R f then Nat.find h else 0

/-- Minimal threshold `N` from which `f : ℕ → R` matches constituent polynomials of period `T`, or
`0` if `f` is not eventually quasi-polynomial of period `T`. -/
noncomputable def eventuallyStableFrom (T : ℕ) (f : ℕ → R) : ℕ := by
  classical
  exact if h : EventuallyIsQuasiPolynomialOfPeriod R T f then
    Nat.find (p := fun N ↦ ∃ hT : 0 < T, ∃ P : Fin T → R[X],
      ∀ n : ℕ, N ≤ n → f n = (P ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R))
      (let ⟨hT, N, P, hP⟩ := h; ⟨N, hT, P, hP⟩)
  else 0

variable {R} {T T' : ℕ} {f g : ℕ → R}

@[simp] theorem not_isQuasiPolynomialOfPeriod_zero (f : ℕ → R) :
    ¬ IsQuasiPolynomialOfPeriod R 0 f := fun ⟨h, _⟩ ↦ lt_irrefl 0 h

@[simp] theorem not_eventuallyIsQuasiPolynomialOfPeriod_zero (f : ℕ → R) :
    ¬ EventuallyIsQuasiPolynomialOfPeriod R 0 f := fun ⟨h, _⟩ ↦ lt_irrefl 0 h

theorem isQuasiPolynomialOfPeriod_one_iff :
    IsQuasiPolynomialOfPeriod R 1 f ↔ ∃ P : R[X], ∀ n : ℕ, f n = P.eval (n : R) :=
  ⟨fun ⟨_, P, hP⟩ ↦ ⟨P ⟨0, zero_lt_one⟩, fun n ↦ by simpa [Nat.mod_one] using hP n⟩,
   fun ⟨P, hP⟩ ↦ ⟨zero_lt_one, fun _ ↦ P, hP⟩⟩

theorem eventuallyIsQuasiPolynomialOfPeriod_one_iff :
    EventuallyIsQuasiPolynomialOfPeriod R 1 f ↔
      ∃ (N : ℕ) (P : R[X]), ∀ n : ℕ, N ≤ n → f n = P.eval (n : R) :=
  ⟨fun ⟨_, N, P, hP⟩ ↦ ⟨N, P ⟨0, zero_lt_one⟩, fun n hn ↦ by simpa [Nat.mod_one] using hP n hn⟩,
   fun ⟨N, P, hP⟩ ↦ ⟨zero_lt_one, N, fun _ ↦ P, hP⟩⟩

theorem IsQuasiPolynomialOfPeriod.pos (hf : IsQuasiPolynomialOfPeriod R T f) : 0 < T := hf.1

theorem EventuallyIsQuasiPolynomialOfPeriod.pos
    (hf : EventuallyIsQuasiPolynomialOfPeriod R T f) : 0 < T := hf.1

theorem IsQuasiPolynomialOfPeriod.isQuasiPolynomial
    (hf : IsQuasiPolynomialOfPeriod R T f) : IsQuasiPolynomial R f := ⟨T, hf⟩

theorem EventuallyIsQuasiPolynomialOfPeriod.eventuallyIsQuasiPolynomial
    (hf : EventuallyIsQuasiPolynomialOfPeriod R T f) : EventuallyIsQuasiPolynomial R f := ⟨T, hf⟩

theorem IsQuasiPolynomialOfPeriod.eventually (hf : IsQuasiPolynomialOfPeriod R T f) :
    EventuallyIsQuasiPolynomialOfPeriod R T f := let ⟨hT, P, hP⟩ := hf; ⟨hT, 0, P, fun n _ ↦ hP n⟩

theorem IsQuasiPolynomial.eventually (hf : IsQuasiPolynomial R f) :
    EventuallyIsQuasiPolynomial R f := let ⟨T, hT⟩ := hf; ⟨T, hT.eventually⟩

theorem IsQuasiPolynomialOfPeriod.of_dvd (hf : IsQuasiPolynomialOfPeriod R T f)
    (hdvd : T ∣ T') (hT' : 0 < T') : IsQuasiPolynomialOfPeriod R T' f :=
  let ⟨hT, P, hP⟩ := hf
  ⟨hT', fun r ↦ P ⟨r.val % T, Nat.mod_lt _ hT⟩, fun n ↦ by
    simpa [Nat.mod_mod_of_dvd n hdvd] using hP n⟩

theorem EventuallyIsQuasiPolynomialOfPeriod.of_dvd
    (hf : EventuallyIsQuasiPolynomialOfPeriod R T f) (hdvd : T ∣ T') (hT' : 0 < T') :
    EventuallyIsQuasiPolynomialOfPeriod R T' f :=
  let ⟨hT, N, P, hP⟩ := hf
  ⟨hT', N, fun r ↦ P ⟨r.val % T, Nat.mod_lt _ hT⟩, fun n hn ↦ by
    simpa [Nat.mod_mod_of_dvd n hdvd] using hP n hn⟩

/-- Every polynomial function `n ↦ P.eval (n : R)` is a quasi-polynomial of period `1`. -/
theorem isQuasiPolynomialOfPeriod_of_polynomial (P : R[X]) :
    IsQuasiPolynomialOfPeriod R 1 (fun n : ℕ ↦ P.eval (n : R)) :=
  isQuasiPolynomialOfPeriod_one_iff.mpr ⟨P, fun _ ↦ rfl⟩

/-- Every constant sequence is a quasi-polynomial of period `1`. -/
theorem isQuasiPolynomialOfPeriod_const (c : R) :
    IsQuasiPolynomialOfPeriod R 1 (fun _ : ℕ ↦ c) :=
  isQuasiPolynomialOfPeriod_one_iff.mpr ⟨C c, fun _ ↦ eval_C.symm⟩

theorem EventuallyIsQuasiPolynomialOfPeriod.congr_eventually
    (hf : EventuallyIsQuasiPolynomialOfPeriod R T f) {M : ℕ}
    (hfg : ∀ n : ℕ, M ≤ n → f n = g n) : EventuallyIsQuasiPolynomialOfPeriod R T g :=
  let ⟨hT, N, P, hP⟩ := hf
  ⟨hT, max N M, P, fun n hn ↦ by rw [← hfg n (le_of_max_le_right hn), hP n (le_of_max_le_left hn)]⟩

theorem EventuallyIsQuasiPolynomial.congr_eventually (hf : EventuallyIsQuasiPolynomial R f)
    {M : ℕ} (hfg : ∀ n : ℕ, M ≤ n → f n = g n) : EventuallyIsQuasiPolynomial R g :=
  let ⟨T, hT⟩ := hf; ⟨T, hT.congr_eventually hfg⟩

theorem IsQuasiPolynomialOfPeriod.add (hf : IsQuasiPolynomialOfPeriod R T f)
    (hg : IsQuasiPolynomialOfPeriod R T g) : IsQuasiPolynomialOfPeriod R T (fun n ↦ f n + g n) :=
  let ⟨hT, P, hP⟩ := hf; let ⟨_, Q, hQ⟩ := hg; ⟨hT, fun r ↦ P r + Q r, fun n ↦ by simp [hP n, hQ n]⟩

theorem EventuallyIsQuasiPolynomialOfPeriod.add (hf : EventuallyIsQuasiPolynomialOfPeriod R T f)
    (hg : EventuallyIsQuasiPolynomialOfPeriod R T g) :
    EventuallyIsQuasiPolynomialOfPeriod R T (fun n ↦ f n + g n) :=
  let ⟨hT, N₁, P, hP⟩ := hf; let ⟨_, N₂, Q, hQ⟩ := hg
  ⟨hT, max N₁ N₂, fun r ↦ P r + Q r, fun n hn ↦ by
    simp [hP n (le_of_max_le_left hn), hQ n (le_of_max_le_right hn)]⟩

theorem IsQuasiPolynomial.add (hf : IsQuasiPolynomial R f) (hg : IsQuasiPolynomial R g) :
    IsQuasiPolynomial R (fun n ↦ f n + g n) :=
  let ⟨T₁, h₁⟩ := hf; let ⟨T₂, h₂⟩ := hg; have hp := Nat.mul_pos h₁.pos h₂.pos
  ⟨T₁ * T₂, (h₁.of_dvd (dvd_mul_right _ _) hp).add (h₂.of_dvd (dvd_mul_left _ _) hp)⟩

theorem EventuallyIsQuasiPolynomial.add (hf : EventuallyIsQuasiPolynomial R f)
    (hg : EventuallyIsQuasiPolynomial R g) : EventuallyIsQuasiPolynomial R (fun n ↦ f n + g n) :=
  let ⟨T₁, h₁⟩ := hf; let ⟨T₂, h₂⟩ := hg; have hp := Nat.mul_pos h₁.pos h₂.pos
  ⟨T₁ * T₂, (h₁.of_dvd (dvd_mul_right _ _) hp).add (h₂.of_dvd (dvd_mul_left _ _) hp)⟩

private lemma map_eval_natCast {S : Type*} [Semiring S] (φ : R →+* S) (p : R[X]) (n : ℕ) :
    φ (p.eval (n : R)) = (p.map φ).eval (n : S) := by
  rw [eval_map, ← map_natCast φ n]
  have h := Polynomial.hom_eval₂ p (RingHom.id R) φ (n : R); rwa [RingHom.comp_id] at h

theorem IsQuasiPolynomialOfPeriod.map {S : Type*} [Semiring S] (φ : R →+* S)
    (hf : IsQuasiPolynomialOfPeriod R T f) : IsQuasiPolynomialOfPeriod S T (fun n ↦ φ (f n)) :=
  let ⟨hT, P, hP⟩ := hf
  ⟨hT, fun r ↦ (P r).map φ, fun n ↦ by dsimp only; rw [hP n, map_eval_natCast]⟩

theorem EventuallyIsQuasiPolynomialOfPeriod.map {S : Type*} [Semiring S] (φ : R →+* S)
    (hf : EventuallyIsQuasiPolynomialOfPeriod R T f) :
    EventuallyIsQuasiPolynomialOfPeriod S T (fun n ↦ φ (f n)) :=
  let ⟨hT, N, P, hP⟩ := hf
  ⟨hT, N, fun r ↦ (P r).map φ, fun n hn ↦ by dsimp only; rw [hP n hn, map_eval_natCast]⟩

theorem IsQuasiPolynomial.map {S : Type*} [Semiring S] (φ : R →+* S)
    (hf : IsQuasiPolynomial R f) : IsQuasiPolynomial S (fun n ↦ φ (f n)) :=
  let ⟨T, hT⟩ := hf; ⟨T, hT.map φ⟩

theorem EventuallyIsQuasiPolynomial.map {S : Type*} [Semiring S] (φ : R →+* S)
    (hf : EventuallyIsQuasiPolynomial R f) : EventuallyIsQuasiPolynomial S (fun n ↦ φ (f n)) :=
  let ⟨T, hT⟩ := hf; ⟨T, hT.map φ⟩

theorem minEventualQuasiPeriod_eq_zero_of_not (hf : ¬ EventuallyIsQuasiPolynomial R f) :
    minEventualQuasiPeriod R f = 0 := by classical simp [minEventualQuasiPeriod, hf]

theorem minEventualQuasiPeriod_spec (hf : EventuallyIsQuasiPolynomial R f) :
    EventuallyIsQuasiPolynomialOfPeriod R (minEventualQuasiPeriod R f) f := by
  classical simpa [minEventualQuasiPeriod, hf] using Nat.find_spec hf

theorem minEventualQuasiPeriod_le_of_period (hf : EventuallyIsQuasiPolynomialOfPeriod R T f) :
    minEventualQuasiPeriod R f ≤ T := by
  classical
  have h : EventuallyIsQuasiPolynomial R f := ⟨T, hf⟩
  simpa [minEventualQuasiPeriod, h] using Nat.find_min' h hf

theorem minEventualQuasiPeriod_pos (hf : EventuallyIsQuasiPolynomial R f) :
    0 < minEventualQuasiPeriod R f := (minEventualQuasiPeriod_spec hf).pos

theorem minEventualQuasiPeriod_pos_iff :
    0 < minEventualQuasiPeriod R f ↔ EventuallyIsQuasiPolynomial R f :=
  ⟨fun hp ↦ by by_contra hn; exact hp.ne' (minEventualQuasiPeriod_eq_zero_of_not hn),
   minEventualQuasiPeriod_pos⟩

theorem eventuallyStableFrom_eq_zero_of_not (hf : ¬ EventuallyIsQuasiPolynomialOfPeriod R T f) :
    eventuallyStableFrom R T f = 0 := by classical simp [eventuallyStableFrom, hf]

theorem eventuallyStableFrom_spec (hf : EventuallyIsQuasiPolynomialOfPeriod R T f) :
    ∃ hT : 0 < T, ∃ P : Fin T → R[X], ∀ n : ℕ, eventuallyStableFrom R T f ≤ n →
      f n = (P ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R) := by
  classical
  simpa [eventuallyStableFrom, hf] using Nat.find_spec
    (let ⟨hT, N, P, hP⟩ := hf; ⟨N, hT, P, hP⟩ : ∃ N, ∃ hT : 0 < T, ∃ P : Fin T → R[X],
      ∀ n : ℕ, N ≤ n → f n = (P ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R))

theorem eventuallyStableFrom_le {N : ℕ} (hT : 0 < T) (P : Fin T → R[X])
    (hP : ∀ n : ℕ, N ≤ n → f n = (P ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R)) :
    eventuallyStableFrom R T f ≤ N := by
  classical
  have hf : EventuallyIsQuasiPolynomialOfPeriod R T f := ⟨hT, N, P, hP⟩
  simpa [eventuallyStableFrom, hf] using Nat.find_min'
    (⟨N, hT, P, hP⟩ : ∃ N', ∃ hT' : 0 < T, ∃ Q : Fin T → R[X],
      ∀ n : ℕ, N' ≤ n → f n = (Q ⟨n % T, Nat.mod_lt n hT'⟩).eval (n : R)) ⟨hT, P, hP⟩

theorem eventuallyStableFrom_eq_zero_of_isQuasiPolynomialOfPeriod
    (hf : IsQuasiPolynomialOfPeriod R T f) : eventuallyStableFrom R T f = 0 :=
  let ⟨hT, P, hP⟩ := hf; Nat.eq_zero_of_le_zero (eventuallyStableFrom_le hT P fun n _ ↦ hP n)
end QuasiPolynomialDefs

section QuasiPolynomialAlg
variable {R : Type*} [CommSemiring R] {T : ℕ} {f g : ℕ → R}

theorem IsQuasiPolynomialOfPeriod.mul (hf : IsQuasiPolynomialOfPeriod R T f)
    (hg : IsQuasiPolynomialOfPeriod R T g) : IsQuasiPolynomialOfPeriod R T (fun n ↦ f n * g n) :=
  let ⟨hT, P, hP⟩ := hf; let ⟨_, Q, hQ⟩ := hg; ⟨hT, fun r ↦ P r * Q r, fun n ↦ by simp [hP n, hQ n]⟩

theorem EventuallyIsQuasiPolynomialOfPeriod.mul (hf : EventuallyIsQuasiPolynomialOfPeriod R T f)
    (hg : EventuallyIsQuasiPolynomialOfPeriod R T g) :
    EventuallyIsQuasiPolynomialOfPeriod R T (fun n ↦ f n * g n) :=
  let ⟨hT, N₁, P, hP⟩ := hf; let ⟨_, N₂, Q, hQ⟩ := hg
  ⟨hT, max N₁ N₂, fun r ↦ P r * Q r, fun n hn ↦ by
    simp [hP n (le_of_max_le_left hn), hQ n (le_of_max_le_right hn)]⟩

theorem IsQuasiPolynomialOfPeriod.smul (c : R) (hf : IsQuasiPolynomialOfPeriod R T f) :
    IsQuasiPolynomialOfPeriod R T (fun n ↦ c * f n) :=
  ((isQuasiPolynomialOfPeriod_const c).of_dvd (one_dvd T) hf.pos).mul hf

theorem EventuallyIsQuasiPolynomialOfPeriod.smul (c : R)
    (hf : EventuallyIsQuasiPolynomialOfPeriod R T f) :
    EventuallyIsQuasiPolynomialOfPeriod R T (fun n ↦ c * f n) :=
  ((isQuasiPolynomialOfPeriod_const c).eventually.of_dvd (one_dvd T) hf.pos).mul hf

theorem IsQuasiPolynomial.mul (hf : IsQuasiPolynomial R f) (hg : IsQuasiPolynomial R g) :
    IsQuasiPolynomial R (fun n ↦ f n * g n) :=
  let ⟨T₁, h₁⟩ := hf; let ⟨T₂, h₂⟩ := hg; have hp := Nat.mul_pos h₁.pos h₂.pos
  ⟨T₁ * T₂, (h₁.of_dvd (dvd_mul_right _ _) hp).mul (h₂.of_dvd (dvd_mul_left _ _) hp)⟩

theorem EventuallyIsQuasiPolynomial.mul (hf : EventuallyIsQuasiPolynomial R f)
    (hg : EventuallyIsQuasiPolynomial R g) : EventuallyIsQuasiPolynomial R (fun n ↦ f n * g n) :=
  let ⟨T₁, h₁⟩ := hf; let ⟨T₂, h₂⟩ := hg; have hp := Nat.mul_pos h₁.pos h₂.pos
  ⟨T₁ * T₂, (h₁.of_dvd (dvd_mul_right _ _) hp).mul (h₂.of_dvd (dvd_mul_left _ _) hp)⟩

theorem IsQuasiPolynomial.smul (c : R) (hf : IsQuasiPolynomial R f) :
    IsQuasiPolynomial R (fun n ↦ c * f n) := let ⟨T, hT⟩ := hf; ⟨T, hT.smul c⟩

theorem EventuallyIsQuasiPolynomial.smul (c : R) (hf : EventuallyIsQuasiPolynomial R f) :
    EventuallyIsQuasiPolynomial R (fun n ↦ c * f n) := let ⟨T, hT⟩ := hf; ⟨T, hT.smul c⟩

theorem IsQuasiPolynomialOfPeriod.shift (hf : IsQuasiPolynomialOfPeriod R T f) (k : ℕ) :
    IsQuasiPolynomialOfPeriod R T (fun n ↦ f (n + k)) :=
  let ⟨hT, P, hP⟩ := hf
  ⟨hT, fun r ↦ (P ⟨(r.val + k) % T, Nat.mod_lt _ hT⟩).comp (X + C (k : R)), fun n ↦ by
    dsimp only; rw [eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add, hP (n + k)]
    congr 2; exact Fin.ext (by simp [Nat.add_mod])⟩

theorem EventuallyIsQuasiPolynomialOfPeriod.shift (hf : EventuallyIsQuasiPolynomialOfPeriod R T f)
    (k : ℕ) : EventuallyIsQuasiPolynomialOfPeriod R T (fun n ↦ f (n + k)) :=
  let ⟨hT, N, P, hP⟩ := hf
  ⟨hT, N, fun r ↦ (P ⟨(r.val + k) % T, Nat.mod_lt _ hT⟩).comp (X + C (k : R)), fun n hn ↦ by
    dsimp only; rw [eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add, hP (n + k) (by omega)]
    congr 2; exact Fin.ext (by simp [Nat.add_mod])⟩

theorem IsQuasiPolynomial.shift (hf : IsQuasiPolynomial R f) (k : ℕ) :
    IsQuasiPolynomial R (fun n ↦ f (n + k)) := let ⟨T, hT⟩ := hf; ⟨T, hT.shift k⟩

theorem EventuallyIsQuasiPolynomial.shift (hf : EventuallyIsQuasiPolynomial R f) (k : ℕ) :
    EventuallyIsQuasiPolynomial R (fun n ↦ f (n + k)) := let ⟨T, hT⟩ := hf; ⟨T, hT.shift k⟩
end QuasiPolynomialAlg

section QuasiPolynomialRing
variable {R : Type*} [Ring R] {T : ℕ} {f g : ℕ → R}

theorem IsQuasiPolynomialOfPeriod.neg (hf : IsQuasiPolynomialOfPeriod R T f) :
    IsQuasiPolynomialOfPeriod R T (fun n ↦ -f n) :=
  let ⟨hT, P, hP⟩ := hf; ⟨hT, fun r ↦ -P r, fun n ↦ by simp [hP n]⟩

theorem EventuallyIsQuasiPolynomialOfPeriod.neg (hf : EventuallyIsQuasiPolynomialOfPeriod R T f) :
    EventuallyIsQuasiPolynomialOfPeriod R T (fun n ↦ -f n) :=
  let ⟨hT, N, P, hP⟩ := hf; ⟨hT, N, fun r ↦ -P r, fun n hn ↦ by simp [hP n hn]⟩

theorem IsQuasiPolynomialOfPeriod.sub (hf : IsQuasiPolynomialOfPeriod R T f)
    (hg : IsQuasiPolynomialOfPeriod R T g) : IsQuasiPolynomialOfPeriod R T (fun n ↦ f n - g n) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem EventuallyIsQuasiPolynomialOfPeriod.sub (hf : EventuallyIsQuasiPolynomialOfPeriod R T f)
    (hg : EventuallyIsQuasiPolynomialOfPeriod R T g) :
    EventuallyIsQuasiPolynomialOfPeriod R T (fun n ↦ f n - g n) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem IsQuasiPolynomial.neg (hf : IsQuasiPolynomial R f) :
    IsQuasiPolynomial R (fun n ↦ -f n) := let ⟨T, hT⟩ := hf; ⟨T, hT.neg⟩

theorem EventuallyIsQuasiPolynomial.neg (hf : EventuallyIsQuasiPolynomial R f) :
    EventuallyIsQuasiPolynomial R (fun n ↦ -f n) := let ⟨T, hT⟩ := hf; ⟨T, hT.neg⟩

theorem IsQuasiPolynomial.sub (hf : IsQuasiPolynomial R f) (hg : IsQuasiPolynomial R g) :
    IsQuasiPolynomial R (fun n ↦ f n - g n) := by simpa [sub_eq_add_neg] using hf.add hg.neg

theorem EventuallyIsQuasiPolynomial.sub (hf : EventuallyIsQuasiPolynomial R f)
    (hg : EventuallyIsQuasiPolynomial R g) : EventuallyIsQuasiPolynomial R (fun n ↦ f n - g n) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg
end QuasiPolynomialRing

/-! ### Constituent uniqueness, GCD period reduction, and arithmetic examples -/

section UniquenessAndGCD

private lemma eq_of_eval_eq_on_ap {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {a d : ℕ} (hd : 0 < d) {p q : R[X]}
    (h : ∀ k : ℕ, p.eval ((a + k * d : ℕ) : R) = q.eval ((a + k * d : ℕ) : R)) : p = q :=
  Polynomial.eq_of_infinite_eval_eq p q <|
    (Set.infinite_range_of_injective fun _ _ heq ↦
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel (Nat.cast_injective heq))).mono
      (by rintro _ ⟨k, rfl⟩; exact h k)

private lemma exists_crt_lift {T₁ T₂ i j N : ℕ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (hi : i < T₁) (hj : j < T₂) (hmod : i % Nat.gcd T₁ T₂ = j % Nat.gcd T₁ T₂) :
    ∃ n₀ : ℕ, N ≤ n₀ ∧ n₀ % T₁ = i ∧ n₀ % T₂ = j := by
  set g := Nat.gcd T₁ T₂; set a := Nat.gcdA T₁ T₂; set b := Nat.gcdB T₁ T₂
  obtain ⟨q, hq⟩ : (g : ℤ) ∣ (j : ℤ) - (i : ℤ) :=
    Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod)
  have hbez := Nat.gcd_eq_gcd_ab T₁ T₂
  set z : ℤ := (i : ℤ) + (T₁ : ℤ) * a * q; set m : ℕ := ((N : ℤ) - z).toNat
  have hM : (1 : ℤ) ≤ (T₁ * T₂ : ℤ) := by exact_mod_cast Nat.mul_pos hT₁ hT₂
  have hm : (N : ℤ) ≤ z + (m : ℤ) * (T₁ * T₂ : ℤ) := by
    have : (N : ℤ) - z ≤ (m : ℤ) := Int.self_le_toNat _; nlinarith [Int.natCast_nonneg m]
  set n₀ : ℕ := (z + (m : ℤ) * (T₁ * T₂ : ℤ)).toNat
  have hn₀ : (n₀ : ℤ) = z + (m : ℤ) * (T₁ * T₂ : ℤ) :=
    Int.toNat_of_nonneg (le_trans (Int.natCast_nonneg N) hm)
  refine ⟨n₀, Int.ofNat_le.mp (hn₀ ▸ hm), ?_, ?_⟩
  · have h1 : n₀ % T₁ = i % T₁ := Int.natCast_modEq_iff.mp <|
      Int.modEq_iff_dvd.mpr ⟨-(a * q + (m : ℤ) * (T₂ : ℤ)), by rw [hn₀]; ring⟩
    rwa [Nat.mod_eq_of_lt hi] at h1
  · have h1 : n₀ % T₂ = j % T₂ := Int.natCast_modEq_iff.mp <|
      Int.modEq_iff_dvd.mpr ⟨b * q - (m : ℤ) * (T₁ : ℤ), by
        have h' : (T₁ : ℤ) * a = (g : ℤ) - (T₂ : ℤ) * b := by linarith
        have : (T₁ : ℤ) * a * q = (j : ℤ) - (i : ℤ) - (T₂ : ℤ) * b * q := by rw [h', sub_mul, ← hq]
        rw [hn₀]; linarith⟩
    rwa [Nat.mod_eq_of_lt hj] at h1

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- Over a characteristic-zero integral domain, the constituent polynomials of an eventually
quasi-polynomial sequence of period `T` are uniquely determined. -/
theorem EventuallyIsQuasiPolynomialOfPeriod.unique_constituents {T N₁ N₂ : ℕ} {f : ℕ → R}
    (hT : 0 < T) (P Q : Fin T → R[X])
    (hP : ∀ n : ℕ, N₁ ≤ n → f n = (P ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R))
    (hQ : ∀ n : ℕ, N₂ ≤ n → f n = (Q ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R)) : P = Q := by
  funext r; set a := max N₁ N₂ * T + r.val
  refine eq_of_eval_eq_on_ap (a := a) (d := T) hT fun k ↦ ?_
  have hfin : (⟨(a + k * T) % T, Nat.mod_lt _ hT⟩ : Fin T) = r := Fin.ext <| by
    dsimp only; rw [show a + k * T = r.val + (max N₁ N₂ + k) * T by ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  have hle₁ := Nat.mul_le_mul (le_max_left N₁ N₂) hT
  have hle₂ := Nat.mul_le_mul (le_max_right N₁ N₂) hT
  have hp := hP (a + k * T) (by omega); have hq := hQ (a + k * T) (by omega)
  rw [hfin] at hp hq; exact hp.symm.trans hq

/-- Over a characteristic-zero integral domain, if a sequence is eventually quasi-polynomial of both
periods `T₁` and `T₂`, then it is eventually quasi-polynomial of period `Nat.gcd T₁ T₂`. -/
theorem EventuallyIsQuasiPolynomialOfPeriod.gcd {T₁ T₂ : ℕ} {f : ℕ → R}
    (h₁ : EventuallyIsQuasiPolynomialOfPeriod R T₁ f)
    (h₂ : EventuallyIsQuasiPolynomialOfPeriod R T₂ f) :
    EventuallyIsQuasiPolynomialOfPeriod R (Nat.gcd T₁ T₂) f := by
  obtain ⟨hT₁, N₁, P, hP⟩ := h₁; obtain ⟨hT₂, N₂, Q, hQ⟩ := h₂
  set g := Nat.gcd T₁ T₂; have hg : 0 < g := Nat.gcd_pos_of_pos_left T₂ hT₁
  have hpq : ∀ (i : Fin T₁) (j : Fin T₂), i.val % g = j.val % g → P i = Q j := fun i j hmod ↦ by
    obtain ⟨n₀, hn₀, hm₁, hm₂⟩ := exists_crt_lift hT₁ hT₂ i.isLt j.isLt (N := max N₁ N₂) hmod
    refine eq_of_eval_eq_on_ap (a := n₀) (d := T₁ * T₂) (Nat.mul_pos hT₁ hT₂) fun k ↦ ?_
    have hp := hP (n₀ + k * (T₁ * T₂)) ((le_max_left _ _).trans (hn₀.trans (Nat.le_add_right _ _)))
    have hq := hQ (n₀ + k * (T₁ * T₂)) ((le_max_right _ _).trans (hn₀.trans (Nat.le_add_right _ _)))
    rw [show (⟨(n₀ + k * (T₁ * T₂)) % T₁, Nat.mod_lt _ hT₁⟩ : Fin T₁) = i from Fin.ext <| by
      dsimp only; rw [show n₀ + k * (T₁ * T₂) = n₀ + (k * T₂) * T₁ by ring,
        Nat.add_mul_mod_self_right, hm₁]] at hp
    rw [show (⟨(n₀ + k * (T₁ * T₂)) % T₂, Nat.mod_lt _ hT₂⟩ : Fin T₂) = j from Fin.ext <| by
      dsimp only; rw [show n₀ + k * (T₁ * T₂) = n₀ + (k * T₁) * T₂ by ring,
        Nat.add_mul_mod_self_right, hm₂]] at hq
    exact hp.symm.trans hq
  refine ⟨hg, N₁, fun s ↦ P ⟨s.val, lt_of_lt_of_le s.isLt (Nat.gcd_le_left T₂ hT₁)⟩, fun n hn ↦ ?_⟩
  rw [hP n hn]; congr 1
  let r₁ : Fin T₁ := ⟨n % T₁, Nat.mod_lt n hT₁⟩
  let r₂ : Fin T₁ := ⟨n % g, lt_of_lt_of_le (Nat.mod_lt n hg) (Nat.gcd_le_left T₂ hT₁)⟩
  let j : Fin T₂ := ⟨r₁.val % T₂, Nat.mod_lt _ hT₂⟩
  have h1 : r₁.val % g = j.val % g := (Nat.mod_mod_of_dvd r₁.val (Nat.gcd_dvd_right T₁ T₂)).symm
  have h12 : r₁.val % g = r₂.val % g := by
    rw [Nat.mod_mod_of_dvd n (Nat.gcd_dvd_left T₁ T₂), Nat.mod_mod]
  exact (hpq r₁ j h1).trans (hpq r₂ j (h12.symm.trans h1)).symm

/-- Over a characteristic-zero integral domain, the minimal eventual quasi-period divides every
eventual quasi-period of `f`. -/
theorem minEventualQuasiPeriod_dvd_of_period {T : ℕ} {f : ℕ → R}
    (hf : EventuallyIsQuasiPolynomialOfPeriod R T f) : minEventualQuasiPeriod R f ∣ T := by
  have h₀ := minEventualQuasiPeriod_spec (R := R) ⟨T, hf⟩
  rw [← le_antisymm (Nat.gcd_le_left T h₀.pos) (minEventualQuasiPeriod_le_of_period (h₀.gcd hf))]
  exact Nat.gcd_dvd_right _ T

end UniquenessAndGCD

section ArithmeticExamples
variable {K : Type*} [Field K] [CharZero K]

private lemma natDiv_eq_eval_line {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ((n / d : ℕ) : K) = (C ((d : K)⁻¹) * (X - C ((n % d : ℕ) : K))).eval (n : K) := by
  have hdiv : (n : K) = (d : K) * ((n / d : ℕ) : K) + ((n % d : ℕ) : K) := by
    exact_mod_cast (Nat.div_add_mod n d).symm
  simp only [eval_mul, eval_C, eval_sub, eval_X, hdiv]
  field_simp [Nat.cast_ne_zero.mpr hd.ne']; ring

/-- For any positive integer `d`, `n ↦ ((n / d : ℕ) : K)` is a quasi-polynomial of period `d`
over any field `K` of characteristic zero. -/
theorem isQuasiPolynomialOfPeriod_natDiv {d : ℕ} (hd : 0 < d) :
    IsQuasiPolynomialOfPeriod K d (fun n : ℕ ↦ ((n / d : ℕ) : K)) :=
  ⟨hd, fun r ↦ C ((d : K)⁻¹) * (X - C (r.val : K)), fun n ↦ natDiv_eq_eval_line hd n⟩

/-- For any positive integer `d`, the minimal eventual quasi-period of `n ↦ ((n / d : ℕ) : K)`
over a field `K` of characteristic zero is `d`. -/
theorem minEventualQuasiPeriod_natDiv {d : ℕ} (hd : 0 < d) :
    minEventualQuasiPeriod K (fun n : ℕ ↦ ((n / d : ℕ) : K)) = d := by
  have hper := (isQuasiPolynomialOfPeriod_natDiv (K := K) hd).eventually
  set T₀ := minEventualQuasiPeriod K (fun n : ℕ ↦ ((n / d : ℕ) : K))
  have hdvd : T₀ ∣ d := minEventualQuasiPeriod_dvd_of_period hper
  have hT₀ : 0 < T₀ := minEventualQuasiPeriod_pos ⟨d, hper⟩
  by_contra hne
  obtain ⟨_, N, P, hP⟩ := minEventualQuasiPeriod_spec (R := K) ⟨d, hper⟩
  have heq := EventuallyIsQuasiPolynomialOfPeriod.unique_constituents (N₂ := 0) hd
    (fun r : Fin d ↦ P ⟨r.val % T₀, Nat.mod_lt _ hT₀⟩)
    (fun r : Fin d ↦ C ((d : K)⁻¹) * (X - C (r.val : K)))
    (fun n hn ↦ by simpa [Nat.mod_mod_of_dvd n hdvd] using hP n hn)
    (fun n _ ↦ natDiv_eq_eval_line hd n)
  have h0 := congrFun heq ⟨0, hd⟩
  have h1 := congrFun heq ⟨T₀, lt_of_le_of_ne (Nat.le_of_dvd hd hdvd) hne⟩
  dsimp only at h0 h1
  rw [show (⟨T₀ % T₀, Nat.mod_lt _ hT₀⟩ : Fin T₀) = ⟨0 % T₀, Nat.mod_lt _ hT₀⟩ from
    Fin.ext (by simp)] at h1
  have hval := congrArg (Polynomial.eval (0 : K)) (h0.symm.trans h1)
  simp only [eval_mul, eval_C, eval_sub, eval_X, Nat.cast_zero, sub_zero, zero_sub, mul_zero,
    zero_eq_mul, inv_eq_zero, Nat.cast_eq_zero, neg_eq_zero] at hval
  exact hval.elim hd.ne' hT₀.ne'

/-- For any fixed `r : ℕ`, `n ↦ ((n.choose r : ℕ) : K)` is a polynomial (quasi-polynomial of
period `1`) over any field `K` of characteristic zero. -/
theorem isQuasiPolynomialOfPeriod_choose (r : ℕ) :
    IsQuasiPolynomialOfPeriod K 1 (fun n : ℕ ↦ ((n.choose r : ℕ) : K)) := by
  rw [isQuasiPolynomialOfPeriod_one_iff]
  refine ⟨C ((r.factorial : K)⁻¹) * descPochhammer K r, fun n ↦ ?_⟩
  simp only [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)]

/-- `n ↦ ((n / 2 : ℕ) : ℚ)` is eventually quasi-polynomial of period `2`. -/
theorem eventuallyIsQuasiPolynomialOfPeriod_natDiv_two :
    EventuallyIsQuasiPolynomialOfPeriod ℚ 2 (fun n : ℕ ↦ ((n / 2 : ℕ) : ℚ)) :=
  (isQuasiPolynomialOfPeriod_natDiv (K := ℚ) (by norm_num)).eventually

/-- The minimal eventual quasi-period of `n ↦ ((n / 2 : ℕ) : ℚ)` equals `2`. -/
theorem minEventualQuasiPeriod_natDiv_two :
    minEventualQuasiPeriod ℚ (fun n : ℕ ↦ ((n / 2 : ℕ) : ℚ)) = 2 :=
  minEventualQuasiPeriod_natDiv (K := ℚ) (by norm_num)

end ArithmeticExamples

/-! ### Rational formal power series -/

namespace PowerSeries

section RationalRing
variable {R : Type*} [CommRing R]

private lemma exists_coeff_zero_ne_zero_of_isRational_aux {F : PowerSeries R} :
    ∀ d : ℕ, ∀ (P Q : R[X]), Q.natDegree ≤ d → Q ≠ 0 →
      (Q : PowerSeries R) * F = (P : PowerSeries R) →
      ∃ (P' Q' : R[X]), Q'.coeff 0 ≠ 0 ∧ (Q' : PowerSeries R) * F = (P' : PowerSeries R) := by
  intro d; induction d with
  | zero =>
    intro P Q hd hQ hQF; refine ⟨P, Q, fun h0 ↦ hQ ?_, hQF⟩
    ext n; rcases n with _ | n
    · simpa using h0
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  | succ d ih =>
    intro P Q hd hQ hQF; by_cases h0 : Q.coeff 0 = 0
    · have hX : Polynomial.X * Q.divX = Q := by simpa [h0] using Polynomial.X_mul_divX_add Q
      have hP0 : P.coeff 0 = 0 := by
        simpa [Polynomial.coeff_coe, PowerSeries.coeff_zero_eq_constantCoeff, h0] using
          (congrArg (PowerSeries.coeff 0) hQF).symm
      have hXP : Polynomial.X * P.divX = P := by simpa [hP0] using Polynomial.X_mul_divX_add P
      exact ih P.divX Q.divX (by rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega)
        (fun h ↦ hQ (by rw [← hX, h, mul_zero])) (PowerSeries.X_pow_mul_cancel (k := 1) <| by
          simpa [pow_one, ← mul_assoc, ← Polynomial.coe_X, ← Polynomial.coe_mul, hX, hXP] using hQF)
    · exact ⟨P, Q, h0, hQF⟩

/-- Over any commutative ring `R`, `F.IsRational` is equivalent to the existence of polynomials
`P, Q : R[X]` with `Q ≠ 0` and `(Q : PowerSeries R) * F = (P : PowerSeries R)`. -/
theorem isRational_iff_exists_ne_zero {F : PowerSeries R} :
    F.IsRational ↔ ∃ (P Q : R[X]), Q ≠ 0 ∧ (Q : PowerSeries R) * F = (P : PowerSeries R) :=
  isRational_def

private lemma exists_poly_of_eventually_coeff_eq_zero {F : PowerSeries R} {N : ℕ}
    (hF : ∀ n : ℕ, N ≤ n → coeff n F = 0) : ∃ P : R[X], F = (P : PowerSeries R) :=
  ⟨PowerSeries.trunc N F, PowerSeries.ext fun n ↦ by
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]; split_ifs with hlt
    · rfl
    · exact hF n (Nat.le_of_not_lt hlt)⟩

/-- Modifying finitely many coefficients preserves rationality of a formal power series over any
commutative ring. -/
theorem IsRational.congr_eventually {F G : PowerSeries R} {N : ℕ}
    (hFG : ∀ n : ℕ, N ≤ n → coeff n F = coeff n G) : F.IsRational ↔ G.IsRational := by
  suffices h : ∀ A B : PowerSeries R, (∀ n, N ≤ n → coeff n A = coeff n B) →
      A.IsRational → B.IsRational from ⟨h F G hFG, h G F fun n hn ↦ (hFG n hn).symm⟩
  intro A B hAB hA
  obtain ⟨P, Q, hQ, hQA⟩ := isRational_def.mp hA
  obtain ⟨D, hD⟩ := exists_poly_of_eventually_coeff_eq_zero (F := B - A) (N := N) fun n hn ↦ by
    simp [hAB n hn]
  exact isRational_def.mpr ⟨P + Q * D, Q, hQ, by
    rw [show B = A + (D : PowerSeries R) by rw [← hD]; ring,
      mul_add, hQA, Polynomial.coe_add, Polynomial.coe_mul]⟩

/-- The geometric formal power series `∑ a ^ n X ^ n` is rational over any nontrivial commutative
ring, with denominator `1 - a X` and numerator `1`. -/
theorem isRational_mk_geom [Nontrivial R] (a : R) :
    (PowerSeries.mk fun n : ℕ ↦ a ^ n).IsRational :=
  isRational_mk_pow a

/-- The series `∑ 2 ^ n X ^ n` over `ℚ` is rational. -/
theorem isRational_mk_two_pow : (PowerSeries.mk fun n : ℕ ↦ (2 ^ n : ℚ)).IsRational :=
  isRational_mk_geom (2 : ℚ)

/-- The generating series `∑ ⌊n / 2⌋ X ^ n` over `ℚ` satisfies
`(1 - X)(1 - X ^ 2) F(X) = X ^ 2`, and is therefore rational. -/
theorem isRational_mk_natDiv_two :
    (PowerSeries.mk fun n : ℕ ↦ ((n / 2 : ℕ) : ℚ)).IsRational := by
  refine isRational_def.mpr ⟨Polynomial.X ^ 2, (1 - Polynomial.X) * (1 - Polynomial.X ^ 2), ?_, ?_⟩
  · intro h
    have h0 := congrArg (Polynomial.eval (0 : ℚ)) h
    simp at h0
  set F : PowerSeries ℚ := PowerSeries.mk fun n : ℕ ↦ ((n / 2 : ℕ) : ℚ)
  rw [show (((1 - Polynomial.X) * (1 - Polynomial.X ^ 2) : ℚ[X]) : PowerSeries ℚ) * F =
      F - PowerSeries.X ^ 1 * F - PowerSeries.X ^ 2 * F + PowerSeries.X ^ 3 * F by
      push_cast; ring]
  ext n; simp only [map_add, map_sub, Polynomial.coe_pow, Polynomial.coe_X,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow_mul' F _ n, F, PowerSeries.coeff_mk]
  rcases n with _ | _ | _ | n
  · norm_num
  · norm_num
  · norm_num
  · simp only [show 1 ≤ n + 3 by omega, show 2 ≤ n + 3 by omega, show 3 ≤ n + 3 by omega,
      ↓reduceIte, show n + 3 ≠ 2 by omega]
    rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
      show n + 3 - 3 = n by omega, show (n + 3) / 2 = (n + 1) / 2 + 1 by omega,
      show (n + 2) / 2 = n / 2 + 1 by omega]; push_cast; ring
end RationalRing

/-! ### Forward direction (Stanley): eventual quasi-polynomials have rational generating series -/

section StanleyForward
variable {R : Type*} [CommRing R]

private lemma degree_sub_comp_X_sub_C_lt {p : R[X]} {c : R} {d : ℕ}
    (hp : p.degree < ((d + 1 : ℕ) : WithBot ℕ)) :
    (p - p.comp (Polynomial.X - Polynomial.C c)).degree < (d : WithBot ℕ) := by
  nontriviality R
  by_cases h0 : p = 0
  · subst h0; simp
  set q : R[X] := Polynomial.X - Polynomial.C c
  have hqm : q.Monic := Polynomial.monic_X_sub_C c
  have hqd : q.natDegree = 1 := Polynomial.natDegree_X_sub_C c
  have hnat : p.natDegree ≤ d := Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp <| by
    rwa [Polynomial.degree_eq_natDegree h0] at hp)
  by_cases hlt : p.natDegree < d
  · exact (Polynomial.degree_sub_le _ _).trans_lt <| max_lt
      (by rw [Polynomial.degree_eq_natDegree h0]; exact WithBot.coe_lt_coe.mpr hlt)
      (Polynomial.degree_le_natDegree.trans_lt <| WithBot.coe_lt_coe.mpr <|
        ((Polynomial.natDegree_comp_le (p := p) (q := q)).trans_eq (by rw [hqd, mul_one])).trans_lt
          hlt)
  · have hdeq : p.natDegree = d := by omega
    have hmul : p.leadingCoeff * q.leadingCoeff ^ p.natDegree ≠ 0 := by
      simpa [hqm.leadingCoeff] using Polynomial.leadingCoeff_ne_zero.mpr h0
    have hcd : (p.comp q).natDegree = d := by
      rw [Polynomial.natDegree_comp_eq_of_mul_ne_zero hmul, hqd, mul_one, hdeq]
    have hcomp_ne : p.comp q ≠ 0 := fun h ↦ hmul <| by
      simpa [h] using (Polynomial.coeff_comp_degree_mul_degree (p := p) (q := q) (by omega)).symm
    have hlc : p.leadingCoeff = (p.comp q).leadingCoeff := by
      symm; rw [Polynomial.leadingCoeff, hcd, show d = p.natDegree * q.natDegree by
        rw [hqd, mul_one, hdeq], Polynomial.coeff_comp_degree_mul_degree (by omega),
        hqm.leadingCoeff, one_pow, mul_one]
    have hdeg_eq : p.degree = (p.comp q).degree := by
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hcomp_ne, hdeq, hcd]
    simpa [Polynomial.degree_eq_natDegree h0, hdeq] using
      Polynomial.degree_sub_lt_left hdeg_eq h0 hlc

private lemma exists_mul_one_sub_X_pow_eq_polynomial_aux (T : ℕ) (hT : 0 < T) :
    ∀ d : ℕ, ∀ (F : PowerSeries R) (N : ℕ) (P : Fin T → R[X]),
      (∀ r : Fin T, (P r).degree < (d : WithBot ℕ)) →
      (∀ n : ℕ, N ≤ n → coeff n F = (P ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R)) →
      ∃ num : R[X],
        (((1 - Polynomial.X ^ T) ^ d : R[X]) : PowerSeries R) * F = (num : PowerSeries R) := by
  intro d; induction d with
  | zero =>
    intro F N P hdeg hF
    obtain ⟨num, hnum⟩ := exists_poly_of_eventually_coeff_eq_zero (F := F) (N := N) fun n hn ↦ by
      have hPr : P ⟨n % T, Nat.mod_lt n hT⟩ = 0 := by
        have h := hdeg ⟨n % T, Nat.mod_lt n hT⟩; by_contra hne
        rw [Polynomial.degree_eq_natDegree hne] at h
        exact absurd (WithBot.coe_lt_coe.mp h) (Nat.not_lt_zero _)
      rw [hF n hn, hPr, eval_zero]
    exact ⟨num, by simp [hnum]⟩
  | succ d ih =>
    intro F N P hdeg hF
    let G : PowerSeries R := (1 - PowerSeries.X ^ T) * F
    let Q : Fin T → R[X] := fun r ↦ P r - (P r).comp (Polynomial.X - Polynomial.C (T : R))
    have hG : ∀ n : ℕ, N + T ≤ n → coeff n G = (Q ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R) := by
      intro n hn; have hTn : T ≤ n := le_trans (Nat.le_add_left T N) hn
      rw [show coeff n G = coeff n F - coeff (n - T) F by
        simp [G, sub_mul, PowerSeries.coeff_X_pow_mul' F T n, hTn], hF n (by omega),
        hF (n - T) (by omega), show (⟨(n - T) % T, Nat.mod_lt _ hT⟩ : Fin T) =
          ⟨n % T, Nat.mod_lt n hT⟩ from Fin.ext (by
            dsimp only; conv_rhs => rw [← Nat.sub_add_cancel hTn, Nat.add_mod_right])]
      simp only [Q, eval_sub, eval_comp, eval_X, eval_C, Nat.cast_sub hTn]
    obtain ⟨num, hnum⟩ := ih G (N + T) Q (fun r ↦ degree_sub_comp_X_sub_C_lt (hdeg r)) hG
    exact ⟨num, by rw [pow_succ, Polynomial.coe_mul, mul_assoc]; simpa [G] using hnum⟩

/-- **Stanley's quantitative forward theorem**: if `f : ℕ → R` is eventually quasi-polynomial of
period `T` with constituent polynomials of degree strictly less than `d`, then
`(1 - X ^ T) ^ d * ∑ f n X ^ n` is a polynomial in `R[X]`. -/
theorem exists_mul_one_sub_X_pow_eq_polynomial {T d N : ℕ} {f : ℕ → R} (hT : 0 < T)
    (P : Fin T → R[X]) (hdeg : ∀ r : Fin T, (P r).degree < (d : WithBot ℕ))
    (hf : ∀ n : ℕ, N ≤ n → f n = (P ⟨n % T, Nat.mod_lt n hT⟩).eval (n : R)) :
    ∃ num : R[X],
      (((1 - Polynomial.X ^ T) ^ d : R[X]) : PowerSeries R) * PowerSeries.mk f =
        (num : PowerSeries R) :=
  exists_mul_one_sub_X_pow_eq_polynomial_aux T hT d (PowerSeries.mk f) N P hdeg
    fun n hn ↦ by simpa using hf n hn

/-- **Stanley's forward theorem**: over any nontrivial commutative ring `R`, the generating series
of any eventually quasi-polynomial sequence `f : ℕ → R` is rational. -/
theorem isRational_mk_of_eventuallyIsQuasiPolynomial [Nontrivial R] {f : ℕ → R}
    (hf : EventuallyIsQuasiPolynomial R f) : (PowerSeries.mk f).IsRational := by
  obtain ⟨T, hT, N, P, hP⟩ := hf
  set d := (Finset.univ : Finset (Fin T)).sup (fun r ↦ (P r).natDegree) + 1
  have hdeg : ∀ r : Fin T, (P r).degree < (d : WithBot ℕ) := fun r ↦
    Polynomial.degree_le_natDegree.trans_lt <| WithBot.coe_lt_coe.mpr <|
      Nat.lt_succ_of_le (Finset.le_sup (f := fun s : Fin T ↦ (P s).natDegree) (Finset.mem_univ r))
  obtain ⟨num, hnum⟩ := exists_mul_one_sub_X_pow_eq_polynomial hT P hdeg hP
  exact isRational_def.mpr ⟨num, (1 - Polynomial.X ^ T) ^ d, fun h ↦ by
    have h0 := congrArg (Polynomial.eval (0 : R)) h
    simp [zero_pow hT.ne'] at h0, hnum⟩
end StanleyForward

/-! ### Non-rational witness: factorial generating series -/

private lemma exists_rat_recurrence_of_isRational_mk {a : ℕ → ℚ}
    (h : (PowerSeries.mk a).IsRational) :
    ∃ (d N₀ : ℕ) (c : Fin d → ℚ),
      ∀ m : ℕ, a (m + d + N₀) = ∑ j : Fin d, c j * a (m + j.val + N₀) := by
  obtain ⟨P₀, Q₀, hQ₀, hQ₀F⟩ := isRational_def.mp h
  obtain ⟨P, Q, hQ0, hQF⟩ :=
    exists_coeff_zero_ne_zero_of_isRational_aux Q₀.natDegree P₀ Q₀ le_rfl hQ₀ hQ₀F
  set d := Q.natDegree; set N₀ := P.natDegree + 1
  refine ⟨d, N₀, fun j ↦ -(Q.coeff (d - j.val) / Q.coeff 0), fun m ↦ ?_⟩
  have hcoeff := congrArg (PowerSeries.coeff (m + d + N₀)) hQF
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < _),
    PowerSeries.coeff_mul] at hcoeff
  have hsum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (m + d + N₀),
      PowerSeries.coeff x.1 (Q : PowerSeries ℚ) * PowerSeries.coeff x.2 (PowerSeries.mk a) =
      ∑ i ∈ range (d + 1), Q.coeff i * a (m + d + N₀ - i) := by
    simp_rw [Polynomial.coeff_coe, PowerSeries.coeff_mk]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ Q.coeff i * a j)]
    refine (Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ m + d + N₀ + 1)) ?_).symm
    intro i _ hni; simp only [Finset.mem_range, not_lt] at hni
    simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : d < i)]
  rw [hsum, Finset.sum_range_succ', Nat.sub_zero, show ∑ k ∈ range d,
      Q.coeff (k + 1) * a (m + d + N₀ - (k + 1)) =
      ∑ j : Fin d, Q.coeff (d - j.val) * a (m + j.val + N₀) by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ by
      simp only [Fin.revPerm_apply, Fin.val_rev]; congr 2 <;> omega] at hcoeff
  have hdiv := congrArg (· / Q.coeff 0) (show Q.coeff 0 * a (m + d + N₀) =
    -∑ j : Fin d, Q.coeff (d - j.val) * a (m + j.val + N₀) by linarith)
  rw [mul_div_cancel_left₀ _ hQ0, neg_div, Finset.sum_div] at hdiv
  rw [hdiv, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The ordinary generating series `∑ n! X ^ n` over `ℚ` is not rational. -/
theorem not_isRational_mk_factorial :
    ¬ (PowerSeries.mk fun n : ℕ ↦ (n.factorial : ℚ)).IsRational := by
  intro hrat; obtain ⟨d, N₀, c, hrec⟩ := exists_rat_recurrence_of_isRational_mk hrat
  set B : ℚ := ∑ j : Fin d, |c j|; obtain ⟨m, hm⟩ := exists_nat_gt B; have h := hrec m
  cases d with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_eq_zero] at h
    exact Nat.factorial_ne_zero (m + N₀) h
  | succ d =>
    have hle : ((m + (d + 1) + N₀).factorial : ℚ) ≤ B * ((m + d + N₀).factorial : ℚ) :=
      calc ((m + (d + 1) + N₀).factorial : ℚ)
          = |∑ j : Fin (d + 1), c j * ((m + j.val + N₀).factorial : ℚ)| := by
            rw [← h, abs_of_nonneg (Nat.cast_nonneg _)]
        _ ≤ ∑ j : Fin (d + 1), |c j| * ((m + j.val + N₀).factorial : ℚ) :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq
              (Finset.sum_congr rfl fun _ _ ↦ by rw [abs_mul, Nat.abs_cast])
        _ ≤ ∑ j : Fin (d + 1), |c j| * ((m + d + N₀).factorial : ℚ) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (Nat.cast_le.mpr (Nat.factorial_le (by omega))) (abs_nonneg _)
        _ = B * ((m + d + N₀).factorial : ℚ) := (Finset.sum_mul _ _ _).symm
    rw [show m + (d + 1) + N₀ = (m + d + N₀) + 1 by omega, Nat.factorial_succ, Nat.cast_mul] at hle
    have hle' := le_of_mul_le_mul_right hle (Nat.cast_pos.mpr (Nat.factorial_pos (m + d + N₀)))
    linarith [lt_of_lt_of_le hm (Nat.cast_le.mpr (by omega : m ≤ m + d + N₀ + 1))]

end PowerSeries

/-! ### Shift endomorphism and Fatou's lemma -/

section ShiftAndFatou

private def shiftMap (R : Type*) [Semiring R] : Module.End R (ℕ → R) where
  toFun u n := u (n + 1); map_add' _ _ := rfl; map_smul' _ _ := rfl

private lemma shiftMap_pow_apply {R : Type*} [Semiring R] (k : ℕ) (u : ℕ → R) (n : ℕ) :
    ((shiftMap R ^ k) u) n = u (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact (ih (n + 1)).trans (by congr 1; omega)

private lemma aeval_shiftMap_apply {R : Type*} [CommSemiring R] (p : R[X]) (u : ℕ → R) (n : ℕ) :
    (aeval (shiftMap R) p u) n = ∑ j ∈ range (p.natDegree + 1), p.coeff j * u (n + j) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  simp only [map_mul, aeval_C, map_pow, aeval_X, LinearMap.sum_apply, Finset.sum_apply,
    mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
    Pi.smul_apply, smul_eq_mul, shiftMap_pow_apply]

private lemma map_aeval_shiftMap {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : R[X]) (u : ℕ → R) (n : ℕ) :
    φ ((aeval (shiftMap R) p u) n) = (aeval (shiftMap S) (p.map φ) (fun k ↦ φ (u k))) n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial k a =>
    simp only [map_monomial, aeval_monomial, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, one_apply_eq_self, Pi.smul_apply, smul_eq_mul, shiftMap_pow_apply,
      map_mul]

private lemma aeval_shiftMap_map_eq_zero {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) {p : R[X]} {u : ℕ → R} (h : aeval (shiftMap R) p u = 0) :
    aeval (shiftMap S) (p.map φ) (fun k ↦ φ (u k)) = 0 :=
  funext fun n ↦ by rw [← map_aeval_shiftMap, h, Pi.zero_apply, map_zero, Pi.zero_apply]

/-- **Fatou's lemma for rational generating series**: if `a : ℕ → ℤ` has a rational `ℚ`-valued
ordinary generating series `∑ (a n : ℚ) X ^ n`, then `a` eventually satisfies a **monic** linear
recurrence with integer coefficients. -/
theorem PowerSeries.exists_monic_int_recurrence_of_isRational_mk_intCast (a : ℕ → ℤ)
    (hrat : (PowerSeries.mk fun n : ℕ ↦ (a n : ℚ)).IsRational) :
    ∃ (q : ℤ[X]) (N : ℕ), q.Monic ∧
      ∀ n : ℕ, N ≤ n → ∑ j ∈ range (q.natDegree + 1), q.coeff j * a (n + j) = 0 := by
  obtain ⟨d, N₀, c, hrec⟩ := PowerSeries.exists_rat_recurrence_of_isRational_mk hrat
  let L : Submodule ℤ (ℕ → ℤ) :=
    { carrier := {v : ℕ → ℤ | ∀ m : ℕ, (v (m + d) : ℚ) = ∑ j : Fin d, c j * (v (m + j.val) : ℚ)}
      add_mem' := fun hu hv m ↦ by
        simp only [Pi.add_apply, Int.cast_add, hu m, hv m, mul_add, sum_add_distrib]
      zero_mem' := fun _ ↦ by simp
      smul_mem' := fun _ _ hv m ↦ by
        simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, hv m, mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring }
  let ev : L →ₗ[ℤ] (Fin d → ℤ) :=
    { toFun := fun v j ↦ v.1 j.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hev_inj : Function.Injective ev := fun u v huv ↦ Subtype.ext <| funext fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hlt : n < d
      · exact congrFun huv ⟨n, hlt⟩
      · set m := n - d; rw [show n = m + d by omega]; apply Int.cast_injective (α := ℚ)
        rw [u.2 m, v.2 m]
        exact sum_congr rfl fun _ _ ↦ by congr 1; exact congrArg Int.cast (ih _ (by omega))
  have _ : IsNoetherian ℤ L := isNoetherian_of_injective ev hev_inj
  let S : Module.End ℤ L :=
    { toFun := fun v ↦ ⟨fun n ↦ v.1 (n + 1), fun m ↦ by
        simpa only [show m + 1 + d = m + d + 1 by omega, add_assoc, add_comm 1] using v.2 (m + 1)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  obtain ⟨q, hq_monic, hq_zero⟩ : IsIntegral ℤ S := Algebra.IsIntegral.isIntegral S
  let bZ : ℕ → ℤ := fun n ↦ a (n + N₀)
  have hbZ : bZ ∈ L := fun m ↦ by simpa [bZ, add_assoc, add_comm, add_left_comm] using hrec m
  have hSpow : ∀ (k : ℕ) (v : L) (n : ℕ), ((S ^ k) v).1 n = v.1 (n + k) := fun k ↦ by
    induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro v n; rw [pow_succ', mul_apply_eq_comp]
      exact (ih v (n + 1)).trans (congrArg v.1 (by omega))
  refine ⟨q, N₀, hq_monic, fun n hn ↦ ?_⟩
  have hqeval : (Polynomial.aeval S q ⟨bZ, hbZ⟩).1 (n - N₀) = 0 := by
    rw [Polynomial.aeval_def, hq_zero]; rfl
  conv_lhs at hqeval => rw [q.as_sum_range_C_mul_X_pow]
  rw [map_sum, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply] at hqeval
  convert hqeval using 1; refine sum_congr rfl fun j _ ↦ ?_
  simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_apply_eq_comp,
    Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self, SetLike.val_smul,
    Pi.smul_apply, smul_eq_mul, hSpow, bZ, show n - N₀ + j + N₀ = n + j by omega]

end ShiftAndFatou

/-! ### Minimal rational annihilator, Kronecker step, and finite differences -/

section StanleyConverse

private lemma exists_min_monic_annihilator (b : ℕ → ℚ)
    (hex : ∃ q : ℚ[X], q.Monic ∧ aeval (shiftMap ℚ) q b = 0) :
    ∃ m : ℚ[X], m.Monic ∧ aeval (shiftMap ℚ) m b = 0 ∧
      ∀ f : ℚ[X], aeval (shiftMap ℚ) f b = 0 → m ∣ f := by
  classical
  have hdeg : ∃ d : ℕ, ∃ m : ℚ[X], m.Monic ∧ aeval (shiftMap ℚ) m b = 0 ∧ m.natDegree = d :=
    let ⟨q, hqm, hq0⟩ := hex; ⟨q.natDegree, q, hqm, hq0, rfl⟩
  obtain ⟨m, hm_monic, hm0, hm_deg⟩ := Nat.find_spec hdeg
  refine ⟨m, hm_monic, hm0, fun f hf ↦ ?_⟩
  rw [← modByMonic_eq_zero_iff_dvd hm_monic]; set r := f %ₘ m
  have hr0 : aeval (shiftMap ℚ) r b = 0 := by
    have hdiv := congrArg (aeval (shiftMap ℚ) · b) (modByMonic_add_div f m)
    simp only [map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp, hf] at hdiv
    have hmul : aeval (shiftMap ℚ) m (aeval (shiftMap ℚ) (f /ₘ m) b) = 0 := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp, hm0, map_zero]
    rwa [hmul, add_zero] at hdiv
  by_contra hr_ne
  have hlc : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hr_ne
  exact Nat.find_min hdeg
    ((natDegree_C_mul (inv_ne_zero hlc)).trans_lt
      ((natDegree_lt_natDegree hr_ne (degree_modByMonic_lt f hm_monic)).trans_eq hm_deg))
    ⟨C (r.leadingCoeff)⁻¹ * r,
      by rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc],
      by rw [map_mul, mul_apply_eq_comp, hr0, map_zero], rfl⟩

private lemma complex_annihilator_ne_zero_of_lt_deg (b : ℕ → ℚ) {m : ℚ[X]}
    (hmin : ∀ f : ℚ[X], aeval (shiftMap ℚ) f b = 0 → m ∣ f)
    {g : ℂ[X]} (hg_ne : g ≠ 0) (hg_lt : g.natDegree < m.natDegree) :
    aeval (shiftMap ℂ) g (fun n ↦ (b n : ℂ)) ≠ 0 := by
  intro hg0
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ (leadingCoeff_ne_zero.mpr hg_ne)
  let h : ℚ[X] := ∑ j ∈ range (g.natDegree + 1), C (φ (g.coeff j)) * X ^ j
  have hcoeff : ∀ k : ℕ, h.coeff k = if k ≤ g.natDegree then φ (g.coeff k) else 0 := fun k ↦ by
    rw [finsetSum_coeff]; simp only [coeff_C_mul_X_pow, sum_ite_eq, mem_range, Nat.lt_succ_iff]
  have hh_ne : h ≠ 0 := fun h0 ↦
    hφ (by simpa [hcoeff] using congrArg (fun p : ℚ[X] ↦ p.coeff g.natDegree) h0)
  have hh_deg : h.natDegree ≤ g.natDegree := natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
    rw [hcoeff, ite_eq_right (not_le_of_gt hj)]
  have hh0 : aeval (shiftMap ℚ) h b = 0 := funext fun n ↦ by
    rw [aeval_shiftMap_apply, Pi.zero_apply]
    have hgn := congrFun hg0 n; rw [aeval_shiftMap_apply, Pi.zero_apply] at hgn
    have hstep : ∑ j ∈ range (h.natDegree + 1), h.coeff j * b (n + j) =
        ∑ j ∈ range (g.natDegree + 1), φ (g.coeff j) * b (n + j) :=
      (sum_subset (range_mono (Nat.add_le_add_right hh_deg 1)) fun j _ hnj ↦ by
        simp only [mem_range, not_lt] at hnj
        rw [coeff_eq_zero_of_natDegree_lt hnj, zero_mul]).trans
        (sum_congr rfl fun j hj ↦ by
          rw [hcoeff, ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hj))])
    rw [hstep, show ∑ j ∈ range (g.natDegree + 1), φ (g.coeff j) * b (n + j) =
        φ (∑ j ∈ range (g.natDegree + 1), g.coeff j * (b (n + j) : ℂ)) from by
      rw [map_sum]; exact sum_congr rfl fun j _ ↦ by
        rw [mul_comm (g.coeff j) _, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm],
      hgn, map_zero]
  have := natDegree_le_of_dvd (hmin h hh0) hh_ne; omega

private lemma norm_le_one_of_poly_growth_pow {α c : ℂ} (hc : c ≠ 0) {C : ℝ} {k : ℕ}
    (hbound : ∀ n : ℕ, ‖α ^ n * c‖ ≤ C * ((n : ℝ) + 1) ^ k) : ‖α‖ ≤ 1 := by
  by_contra! hgt
  have hC : Filter.Tendsto (fun n : ℕ ↦ (C * ‖α‖) * (((n + 1 : ℕ) : ℝ) ^ k / ‖α‖ ^ (n + 1)))
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using ((tendsto_pow_const_div_const_pow_of_one_lt k hgt).comp
      (Filter.tendsto_add_atTop_nat 1)).const_mul (C * ‖α‖)
  obtain ⟨n, hn⟩ := (hC.eventually (gt_mem_nhds (norm_pos_iff.mpr hc))).exists
  have hb := hbound n; rw [norm_mul, norm_pow] at hb
  have hdiv := (le_div_iff₀' (pow_pos (by linarith : 0 < ‖α‖) n)).mpr hb
  have heq : (C * ‖α‖) * (((n + 1 : ℕ) : ℝ) ^ k / ‖α‖ ^ (n + 1)) =
      C * ((n : ℝ) + 1) ^ k / ‖α‖ ^ n := by
    have : ‖α‖ ≠ 0 := by linarith
    push_cast [pow_succ]; field_simp [this]
  rw [heq] at hn; linarith

private lemma exists_poly_antideriv {K : Type*} [Field K] [CharZero K] :
    ∀ d : ℕ, ∀ Q : K[X], Q.degree < (d : WithBot ℕ) → ∃ R : K[X], R.comp (X + 1) - R = Q := by
  intro d; induction d with
  | zero =>
    intro Q hQ; refine ⟨0, by simp [show Q = 0 from by
      by_contra hne; rw [degree_eq_natDegree hne] at hQ
      exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hQ)]⟩
  | succ d ih =>
    intro Q hQ; by_cases hlt : Q.degree < (d : WithBot ℕ)
    · exact ih Q hlt
    · have hne : Q ≠ 0 := fun h0 ↦ hlt (by simp [h0])
      have hdeg : Q.natDegree = d := by
        rw [degree_eq_natDegree hne] at hQ hlt
        exact le_antisymm (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hQ))
          (not_lt.mp fun h ↦ hlt (WithBot.coe_lt_coe.mpr h))
      set c := Q.coeff d
      have hpoch : (descPochhammer K (d + 1)).comp (X + 1) - descPochhammer K (d + 1) =
          C ((d + 1 : ℕ) : K) * descPochhammer K d := by
        conv_lhs =>
          arg 1; rw [descPochhammer_succ_left, mul_comp, X_comp, comp_assoc, sub_comp, X_comp,
            one_comp, add_sub_cancel_right, comp_X]
        rw [descPochhammer_succ_right, C_eq_natCast]; push_cast; ring
      let P₀ : K[X] := C (c / ((d + 1 : ℕ) : K)) * descPochhammer K (d + 1)
      have hP₀ : P₀.comp (X + 1) - P₀ = C c * descPochhammer K d := by
        rw [mul_comp, C_comp, ← mul_sub, hpoch, ← mul_assoc, ← C_mul,
          div_mul_cancel₀ c (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))]
      have hmon : (descPochhammer K d).Monic := monic_descPochhammer K d
      have hpd : (descPochhammer K d).natDegree = d := descPochhammer_natDegree K d
      have hc0 : c ≠ 0 := by change Q.coeff d ≠ 0; rw [← hdeg]; exact leadingCoeff_ne_zero.mpr hne
      have hcd : (C c * descPochhammer K d).degree = (d : WithBot ℕ) := by
        rw [degree_C_mul hc0, degree_eq_natDegree hmon.ne_zero, hpd]
      have hlc : Q.leadingCoeff = (C c * descPochhammer K d).leadingCoeff := by
        rw [leadingCoeff_mul, leadingCoeff_C, hmon.leadingCoeff, mul_one, leadingCoeff, hdeg]
      have hsub_deg : (Q - C c * descPochhammer K d).degree < (d : WithBot ℕ) := by
        have hlt' := degree_sub_lt_left (by rw [degree_eq_natDegree hne, hdeg, hcd]) hne hlc
        rwa [degree_eq_natDegree hne, hdeg] at hlt'
      obtain ⟨R', hR'⟩ := ih (Q - C c * descPochhammer K d) hsub_deg
      exact ⟨P₀ + R', by rw [add_comp, add_sub_add_comm, hP₀, hR']; ring⟩

private lemma exists_poly_of_iterated_diff_eq_zero {K : Type*} [Field K] [CharZero K] :
    ∀ e : ℕ, ∀ v : ℕ → K, ((shiftMap K - 1) ^ e) v = 0 →
      ∃ P : K[X], ∀ q : ℕ, v q = P.eval (q : K) := by
  intro e; induction e with
  | zero => intro v hv; exact ⟨0, fun q ↦ by simpa using congrFun hv q⟩
  | succ e ih =>
    intro v hv; let w : ℕ → K := (shiftMap K - 1) v
    obtain ⟨Q, hQ⟩ := ih w (by simpa [w, pow_succ, mul_apply_eq_comp] using hv)
    obtain ⟨R, hR⟩ := exists_poly_antideriv (Q.natDegree + 1) Q
      (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)))
    refine ⟨R + C (v 0 - R.eval 0), fun q ↦ ?_⟩
    induction q with
    | zero => simp
    | succ q ihq =>
      have hwq : v (q + 1) - v q = Q.eval (q : K) := by simpa [w, shiftMap] using hQ q
      have hRq : R.eval ((q + 1 : ℕ) : K) - R.eval (q : K) = Q.eval (q : K) := by
        simpa [eval_sub, eval_comp, eval_add, eval_X, eval_one, Nat.cast_add, Nat.cast_one] using
          congrArg (eval (q : K)) hR
      simp only [eval_add, eval_C] at ihq ⊢
      exact eq_of_sub_eq_zero (by linear_combination hwq - hRq + ihq)

private lemma shift_pow_sub_one_pow_subseq {K : Type*} [Field K] (T r : ℕ) :
    ∀ e : ℕ, ∀ u : ℕ → K, ∀ q : ℕ,
      (((shiftMap K ^ T - 1) ^ e) u) (r + q * T) =
        (((shiftMap K - 1) ^ e) (fun j ↦ u (r + j * T))) q := by
  intro e; induction e with
  | zero => intro _ _; simp
  | succ e ih =>
    intro u q; rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    simp only [LinearMap.sub_apply, Pi.sub_apply, one_apply_eq_self]
    change ((shiftMap K ^ T) (((shiftMap K ^ T - 1) ^ e) u)) (r + q * T) -
        (((shiftMap K ^ T - 1) ^ e) u) (r + q * T) =
      (((shiftMap K - 1) ^ e) (fun j ↦ u (r + j * T))) (q + 1) -
        (((shiftMap K - 1) ^ e) (fun j ↦ u (r + j * T))) q
    rw [shiftMap_pow_apply, show r + q * T + T = r + (q + 1) * T by ring, ih u (q + 1), ih u q]

private lemma complex_root_norm_le_one {a : ℕ → ℤ} {N₀ : ℕ} {C : ℝ} {k : ℕ}
    (hbound : ∀ n : ℕ, |(a n : ℝ)| ≤ C * ((n : ℝ) + 1) ^ k)
    {m : ℚ[X]} (hm_monic : m.Monic)
    (hm_ann : aeval (shiftMap ℚ) m (fun n ↦ (a (n + N₀) : ℚ)) = 0)
    (hm_min : ∀ f : ℚ[X], aeval (shiftMap ℚ) f (fun n ↦ (a (n + N₀) : ℚ)) = 0 → m ∣ f)
    {α : ℂ} (hα : aeval α m = 0) : ‖α‖ ≤ 1 := by
  set b : ℕ → ℚ := fun n ↦ (a (n + N₀) : ℚ); set mC : ℂ[X] := m.map (algebraMap ℚ ℂ)
  have hmC_ann : aeval (shiftMap ℂ) mC (fun n ↦ (b n : ℂ)) = 0 :=
    aeval_shiftMap_map_eq_zero (algebraMap ℚ ℂ) hm_ann
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr (show mC.IsRoot α by
    simpa [mC, IsRoot, aeval_def, eval_map] using hα)
  have hg_ne : g ≠ 0 := fun h0 ↦ (hm_monic.map (algebraMap ℚ ℂ)).ne_zero
    (by rw [show m.map (algebraMap ℚ ℂ) = mC from rfl, hg, h0, mul_zero])
  have hg_deg : g.natDegree < m.natDegree := by
    have := hm_monic.natDegree_map (algebraMap ℚ ℂ)
    rw [← this, show m.map (algebraMap ℚ ℂ) = mC from rfl, hg,
      natDegree_mul (X_sub_C_ne_zero α) hg_ne, natDegree_X_sub_C]; omega
  set c : ℕ → ℂ := aeval (shiftMap ℂ) g (fun n ↦ (b n : ℂ))
  have hc_ne : c ≠ 0 := complex_annihilator_ne_zero_of_lt_deg b hm_min hg_ne hg_deg
  have hstep : ∀ n : ℕ, c (n + 1) = α * c n := fun n ↦ by
    have h0 : (aeval (shiftMap ℂ) (X - Polynomial.C α) c) n = 0 := by
      have : aeval (shiftMap ℂ) (X - Polynomial.C α) c =
          aeval (shiftMap ℂ) mC (fun n ↦ (b n : ℂ)) := by
        simp only [c, hg, map_mul, mul_apply_eq_comp]
      rw [this, hmC_ann, Pi.zero_apply]
    simp only [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, shiftMap, LinearMap.coe_mk,
      AddHom.coe_mk, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self] at h0
    exact sub_eq_zero.mp h0
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, c n₀ ≠ 0 := by by_contra! h; exact hc_ne (funext h)
  have hpow : ∀ n : ℕ, c (n₀ + n) = α ^ n * c n₀ := fun n ↦ by
    induction n with | zero => simp | succ n ihn => rw [← add_assoc, hstep, ihn, pow_succ']; ring
  set B : ℝ := max C 0 * ((n₀ + g.natDegree + N₀ + 1 : ℕ) : ℝ) ^ k
  refine norm_le_one_of_poly_growth_pow hn₀ (C := (∑ j ∈ range (g.natDegree + 1), ‖g.coeff j‖) * B)
    (k := k) fun n ↦ ?_
  rw [← hpow n]; dsimp only [c]; rw [aeval_shiftMap_apply]
  refine (norm_sum_le _ _).trans ?_; rw [mul_assoc, sum_mul]
  refine sum_le_sum fun j hj ↦ ?_
  have hjle : j ≤ g.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [norm_mul]; refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [show ‖(b (n₀ + n + j) : ℂ)‖ = |(a (n₀ + n + j + N₀) : ℝ)| by simp [b]]
  have hbase : ((n₀ + n + j + N₀ : ℕ) : ℝ) + 1 ≤
      ((n₀ + g.natDegree + N₀ + 1 : ℕ) : ℝ) * ((n : ℝ) + 1) := by
    push_cast; have : (j : ℝ) ≤ (g.natDegree : ℝ) := Nat.cast_le.mpr hjle
    nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) n₀,
      Nat.cast_nonneg (α := ℝ) g.natDegree, Nat.cast_nonneg (α := ℝ) N₀]
  calc |(a (n₀ + n + j + N₀) : ℝ)| ≤ C * (((n₀ + n + j + N₀ : ℕ) : ℝ) + 1) ^ k := hbound _
    _ ≤ max C 0 * (((n₀ + n + j + N₀ : ℕ) : ℝ) + 1) ^ k :=
        mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
    _ ≤ max C 0 * (((n₀ + g.natDegree + N₀ + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase k) (le_max_right C 0)
    _ = B * ((n : ℝ) + 1) ^ k := by rw [mul_pow]; simp only [B]; ring

private lemma monic_dvd_X_mul_X_pow_sub_one_pow {p : ℂ[X]} (hp : p.Monic)
    (hroots : ∀ α ∈ p.roots, α = 0 ∨ IsOfFinOrder α) :
    ∃ T : ℕ, 0 < T ∧ p ∣ (X * (X ^ T - 1)) ^ p.roots.card := by
  classical
  set T : ℕ := ∏ α ∈ p.roots.toFinset, if α = 0 then 1 else orderOf α
  have hT_pos : 0 < T := prod_pos fun α hα ↦ by
    split_ifs with h0
    · exact zero_lt_one
    · exact ((hroots α (Multiset.mem_toFinset.mp hα)).resolve_left h0).orderOf_pos
  have hfac : ∀ α ∈ p.roots, (X - C α : ℂ[X]) ∣ X * (X ^ T - 1) := fun α hα ↦ by
    rcases hroots α hα with rfl | _
    · simp
    · by_cases h0 : α = 0
      · subst h0; simp
      · obtain ⟨_, ht⟩ : orderOf α ∣ T := by
          simpa [h0] using dvd_prod_of_mem (fun x ↦ if x = 0 then 1 else orderOf x)
            (Multiset.mem_toFinset.mpr hα)
        exact dvd_mul_of_dvd_right (dvd_iff_isRoot.mpr (by
          simp [ht, pow_mul, pow_orderOf_eq_one])) _
  refine ⟨T, hT_pos, ?_⟩
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hp]
  exact Multiset.induction_on p.roots (fun _ ↦ by simp) (fun a s ih hs ↦ by
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_dvd_mul (hs a (Multiset.mem_cons_self a s))
      (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))) hfac

/-- **Converse Stanley–Fatou–Kronecker theorem**: if an integer sequence `a : ℕ → ℤ` has polynomial
growth and a rational `ℚ`-valued ordinary generating series, then `n ↦ (a n : ℚ)` is eventually
quasi-polynomial. -/
theorem PowerSeries.eventuallyIsQuasiPolynomial_of_isRational_mk_intCast (a : ℕ → ℤ)
    (hgrowth : ∃ (C : ℝ) (k : ℕ), ∀ n : ℕ, |(a n : ℝ)| ≤ C * ((n : ℝ) + 1) ^ k)
    (hrat : (PowerSeries.mk fun n : ℕ ↦ (a n : ℚ)).IsRational) :
    EventuallyIsQuasiPolynomial ℚ (fun n : ℕ ↦ (a n : ℚ)) := by
  classical
  obtain ⟨q, N₀, hq_monic, hq_rec⟩ :=
    PowerSeries.exists_monic_int_recurrence_of_isRational_mk_intCast a hrat
  obtain ⟨C, k, hbound⟩ := hgrowth
  set b : ℕ → ℚ := fun n ↦ (a (n + N₀) : ℚ); set qQ : ℚ[X] := q.map (Int.castRingHom ℚ)
  have hqQ_ann : Polynomial.aeval (shiftMap ℚ) qQ b = 0 := funext fun n ↦ by
    rw [aeval_shiftMap_apply, Pi.zero_apply, hq_monic.natDegree_map _]
    have hcastQ := congrArg (Int.cast (R := ℚ)) (hq_rec (n + N₀) (Nat.le_add_left N₀ n))
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero] at hcastQ
    convert hcastQ using 1; exact sum_congr rfl fun _ _ ↦ by simp [qQ, b, add_comm, add_left_comm]
  obtain ⟨m, hm_monic, hm_ann, hm_min⟩ :=
    exists_min_monic_annihilator b ⟨qQ, hq_monic.map _, hqQ_ann⟩
  set mC : ℂ[X] := m.map (algebraMap ℚ ℂ); have hmC_monic : mC.Monic := hm_monic.map _
  have hroot_fin : ∀ α ∈ mC.roots, α = 0 ∨ IsOfFinOrder α := fun α hα ↦ by
    have hα_root : Polynomial.aeval α m = 0 := by
      simpa [mC, IsRoot, Polynomial.aeval_def, eval_map] using (mem_roots hmC_monic.ne_zero).mp hα
    have hint : IsIntegral ℤ α := ⟨q, hq_monic, by
      have hqα := aeval_eq_zero_of_dvd_aeval_eq_zero (hm_min qQ hqQ_ann) hα_root
      rw [Polynomial.aeval_def, eval₂_map] at hqα
      rwa [show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ from
        RingHom.ext_int _ _] at hqα⟩
    exact hint.eq_zero_or_isOfFinOrder_of_norm_rootSet_le_one fun γ hγ ↦
      complex_root_norm_le_one hbound hm_monic hm_ann hm_min
        (aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ α hα_root)
          (aeval_eq_zero_of_mem_rootSet hγ))
  obtain ⟨T, hT_pos, hmC_dvd⟩ := monic_dvd_X_mul_X_pow_sub_one_pow hmC_monic hroot_fin
  set e : ℕ := mC.roots.card
  have hQ_ann : Polynomial.aeval (shiftMap ℚ)
      (((Polynomial.X : ℚ[X]) ^ T - 1) ^ e * (Polynomial.X : ℚ[X]) ^ e) b = 0 :=
    funext fun n ↦ by
      apply (algebraMap ℚ ℂ).injective; rw [map_aeval_shiftMap, Pi.zero_apply, map_zero]
      rw [show (((Polynomial.X : ℚ[X]) ^ T - 1) ^ e * (Polynomial.X : ℚ[X]) ^ e).map
          (algebraMap ℚ ℂ) = (Polynomial.X * (Polynomial.X ^ T - 1) : ℂ[X]) ^ e by
        simp [mul_pow, mul_comm]]
      obtain ⟨w, hw⟩ := hmC_dvd
      have h0 : Polynomial.aeval (shiftMap ℂ) (mC * w) (fun i ↦ (algebraMap ℚ ℂ) (b i)) = 0 := by
        rw [mul_comm, map_mul, mul_apply_eq_comp,
          aeval_shiftMap_map_eq_zero (algebraMap ℚ ℂ) hm_ann, map_zero]
      rw [← hw] at h0; exact congrFun h0 n
  set u : ℕ → ℚ := fun n ↦ b (n + e)
  have hu_ann : ((shiftMap ℚ ^ T - 1) ^ e) u = 0 := by
    have hXe : (shiftMap ℚ ^ e) b = u := funext fun i ↦ shiftMap_pow_apply e b i
    simpa [map_mul, mul_apply_eq_comp, map_pow, map_sub, Polynomial.aeval_X, map_one, hXe]
      using hQ_ann
  have hpoly_res : ∀ r : Fin T, ∃ P : ℚ[X], ∀ q : ℕ, u (r.val + q * T) = P.eval (q : ℚ) := fun r ↦
    exists_poly_of_iterated_diff_eq_zero e (fun q ↦ u (r.val + q * T)) (funext fun q ↦ by
      rw [← shift_pow_sub_one_pow_subseq T r.val e u q, hu_ann, Pi.zero_apply, Pi.zero_apply])
  choose P_res hP_res using hpoly_res
  set N := N₀ + e
  let rOf : Fin T → Fin T := fun s ↦ ⟨(s.val + (T - N % T)) % T, Nat.mod_lt _ hT_pos⟩
  refine ⟨T, hT_pos, N, fun s ↦ (P_res (rOf s)).comp (Polynomial.C ((T : ℚ)⁻¹) *
    (Polynomial.X - Polynomial.C ((N + (rOf s).val : ℕ) : ℚ))), fun n hn ↦ ?_⟩
  set s : Fin T := ⟨n % T, Nat.mod_lt n hT_pos⟩
  have hr_eq : (n - N) % T = (rOf s).val := by
    have h1 : n % T = ((n - N) % T + N % T) % T := by rw [← Nat.add_mod, Nat.sub_add_cancel hn]
    dsimp only [rOf, s]; rw [h1, Nat.mod_add_mod, add_assoc,
      Nat.add_sub_of_le (Nat.mod_lt N hT_pos).le, Nat.add_mod_right, Nat.mod_mod]
  set qn := (n - N) / T
  have hnq : n = N + (rOf s).val + qn * T := by
    have hdiv : qn * T + (n - N) % T = n - N := by
      simpa [qn, mul_comm] using Nat.div_add_mod (n - N) T
    rw [hr_eq] at hdiv; omega
  have hL : (Polynomial.C ((T : ℚ)⁻¹) *
      (Polynomial.X - Polynomial.C ((N + (rOf s).val : ℕ) : ℚ))).eval (n : ℚ) = (qn : ℚ) := by
    have hcast : (n : ℚ) = ((N + (rOf s).val : ℕ) : ℚ) + (qn : ℚ) * (T : ℚ) := by exact_mod_cast hnq
    simp only [eval_mul, eval_C, eval_sub, eval_X, hcast]
    field_simp [Nat.cast_ne_zero.mpr hT_pos.ne']; ring
  rw [eval_comp, hL, ← hP_res (rOf s) qn]; simp only [u, b]; congr 2; omega

end StanleyConverse

/-! ### Polynomial growth bound, main biconditionals, and sharpness witnesses -/

section MainBiconditionals

/-- Every eventually quasi-polynomial rational sequence satisfies a polynomial growth bound. -/
theorem EventuallyIsQuasiPolynomial.exists_poly_bound {f : ℕ → ℚ}
    (hf : EventuallyIsQuasiPolynomial ℚ f) :
    ∃ (C : ℝ) (k : ℕ), ∀ n : ℕ, |(f n : ℝ)| ≤ C * ((n : ℝ) + 1) ^ k := by
  obtain ⟨T, hT, N, P, hP⟩ := hf
  set k : ℕ := univ.sup (fun r : Fin T ↦ (P r).natDegree)
  let cSum : Fin T → ℝ := fun r ↦ ∑ j ∈ range ((P r).natDegree + 1), |((P r).coeff j : ℝ)|
  set C₁ : ℝ := ∑ r : Fin T, cSum r; set C₂ : ℝ := ∑ i ∈ range N, |(f i : ℝ)|
  have hC₁ : 0 ≤ C₁ := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  have hC₂ : 0 ≤ C₂ := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨C₁ + C₂, k, fun n ↦ ?_⟩
  by_cases hlt : n < N
  · have hfn : |(f n : ℝ)| ≤ C₂ :=
      single_le_sum (fun i _ ↦ abs_nonneg (f i : ℝ)) (mem_range.mpr hlt)
    have hpow : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ k :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    calc |(f n : ℝ)| ≤ C₁ + C₂ := by linarith
      _ ≤ (C₁ + C₂) * ((n : ℝ) + 1) ^ k := by
        simpa using mul_le_mul_of_nonneg_left hpow (add_nonneg hC₁ hC₂)
  · set r : Fin T := ⟨n % T, Nat.mod_lt n hT⟩; rw [hP n (Nat.le_of_not_lt hlt)]
    rw [show (((P r).eval (n : ℚ) : ℚ) : ℝ) =
        ∑ j ∈ range ((P r).natDegree + 1), ((P r).coeff j : ℝ) * (n : ℝ) ^ j by
      rw [eval_eq_sum_range]; push_cast; rfl]
    calc |∑ j ∈ range ((P r).natDegree + 1), ((P r).coeff j : ℝ) * (n : ℝ) ^ j|
        ≤ ∑ j ∈ range ((P r).natDegree + 1), |((P r).coeff j : ℝ)| * ((n : ℝ) + 1) ^ k :=
          (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun j hj ↦ by
            rw [abs_mul, abs_pow, Nat.abs_cast]
            have hjk : j ≤ k := le_trans (Nat.lt_succ_iff.mp (mem_range.mp hj))
              (le_sup (f := fun s : Fin T ↦ (P s).natDegree) (mem_univ r))
            exact mul_le_mul_of_nonneg_left
              ((pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) j).trans
                (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hjk)) (abs_nonneg _)
      _ = cSum r * ((n : ℝ) + 1) ^ k := (sum_mul _ _ _).symm
      _ ≤ (C₁ + C₂) * ((n : ℝ) + 1) ^ k := mul_le_mul_of_nonneg_right (by
          have : cSum r ≤ C₁ := single_le_sum (f := cSum)
            (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ r)
          linarith) (by positivity)

/-- **Stanley–Fatou–Kronecker theorem (integer sequences)**: an integer sequence `a : ℕ → ℤ` of
polynomial growth has a rational ordinary generating series over `ℚ` if and only if
`n ↦ (a n : ℚ)` is eventually quasi-polynomial. -/
theorem PowerSeries.isRational_mk_intCast_iff_eventuallyIsQuasiPolynomial (a : ℕ → ℤ)
    (hgrowth : ∃ (C : ℝ) (k : ℕ), ∀ n : ℕ, |(a n : ℝ)| ≤ C * ((n : ℝ) + 1) ^ k) :
    (PowerSeries.mk fun n : ℕ ↦ (a n : ℚ)).IsRational ↔
      EventuallyIsQuasiPolynomial ℚ (fun n : ℕ ↦ (a n : ℚ)) :=
  ⟨PowerSeries.eventuallyIsQuasiPolynomial_of_isRational_mk_intCast a hgrowth,
   PowerSeries.isRational_mk_of_eventuallyIsQuasiPolynomial⟩

/-- **Stanley–Fatou–Kronecker theorem (natural-number sequences)**: a sequence `a : ℕ → ℕ` of
polynomial growth `a n ≤ C * (n + 1) ^ k` has a rational ordinary generating series over `ℚ` if
and only if `n ↦ (a n : ℚ)` is eventually quasi-polynomial. -/
theorem PowerSeries.isRational_mk_natCast_iff_eventuallyIsQuasiPolynomial (a : ℕ → ℕ)
    (hgrowth : ∃ (C : ℕ) (k : ℕ), ∀ n : ℕ, a n ≤ C * (n + 1) ^ k) :
    (PowerSeries.mk fun n : ℕ ↦ (a n : ℚ)).IsRational ↔
      EventuallyIsQuasiPolynomial ℚ (fun n : ℕ ↦ (a n : ℚ)) := by
  have hcast : (fun n : ℕ ↦ (a n : ℚ)) = (fun n : ℕ ↦ (((a n : ℤ) : ℚ))) := funext fun n ↦ by simp
  rw [hcast]
  refine PowerSeries.isRational_mk_intCast_iff_eventuallyIsQuasiPolynomial (fun n ↦ (a n : ℤ)) ?_
  obtain ⟨C, k, hC⟩ := hgrowth
  exact ⟨(C : ℝ), k, fun n ↦ by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hC n⟩

/-- **Sharpness witness**: the geometric sequence `n ↦ (2 ^ n : ℚ)` is not eventually
quasi-polynomial, showing that the polynomial-growth hypothesis in the Stanley–Fatou–Kronecker
characterization is essential (since `∑ 2 ^ n X ^ n` is rational). -/
theorem not_eventuallyIsQuasiPolynomial_two_pow :
    ¬ EventuallyIsQuasiPolynomial ℚ (fun n : ℕ ↦ (2 ^ n : ℚ)) := by
  intro hqp; obtain ⟨C, k, hbound⟩ := hqp.exists_poly_bound
  have hle : ‖(2 : ℂ)‖ ≤ 1 :=
    norm_le_one_of_poly_growth_pow (α := (2 : ℂ)) (c := 1) one_ne_zero (C := C) (k := k) fun n ↦ by
      simpa [Complex.norm_ofNat] using hbound n
  norm_num at hle

end MainBiconditionals
