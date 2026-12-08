/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
public import PaperLib.RingTheory.GeneralizedInverse.SpectralIdempotent

/-!
# Generalized Drazin Inverses in Complete Normed Rings and Banach Algebras

Foundational theory of generalized (Koliha--Drazin) inverses in seminormed, normed, and complete
normed rings (including unital Banach algebras): Koliha--Drazin inverses and spectral idempotents,
bridges to algebraic Drazin inverses and bounded linear operators, uniqueness, double-commutant
and biduality theorems, Koliha's unit-plus-spectral-idempotent characterization, Cline's product
formula, and the square characterization.

## Main declarations

* Definitions & API: `IsGDrazinInverseOf`, `IsGDrazinInvertible`, `gDrazinInverse`,
  `gDrazinSpectralIdempotent`, and their `_def`/`_iff` unfolding lemmas.
* Bridges: `IsDrazinInverseOf.isGDrazinInverseOf`, `IsDrazinInvertible.isGDrazinInvertible_banach`,
  `ContinuousLinearMap.isGeneralizedDrazinInvertible_iff_isGDrazinInvertible`.
* Uniqueness, bicommutant & spectral idempotent: `IsGDrazinInverseOf.commute_of_commute`,
  `IsGDrazinInverseOf.unique`, `IsGDrazinInverseOf.eq_gDrazinInverse`,
  `IsGDrazinInvertible.isGDrazinInverseOf_gDrazinInverse`,
  `IsGDrazinInvertible.commute_gDrazinInverse_of_commute`, `gDrazinInverse_gDrazinInverse`,
  `isIdempotentElem_gDrazinSpectralIdempotent`, `commute_gDrazinSpectralIdempotent`,
  `IsGDrazinInvertible.isUnit_add_gDrazinSpectralIdempotent`,
  `isGDrazinInvertible_of_isUnit_add`.
* Algebraic closure laws: `IsGDrazinInvertible.mul_swap`, `isGDrazinInvertible_mul_comm`,
  `gDrazinInverse_mul_swap`, `isGDrazinInvertible_of_sq`, `IsGDrazinInvertible.pow_two`,
  `isGDrazinInvertible_sq_iff`.
* Concrete witnesses on `ℂ` and bounded operators on `ℂ × ℂ` and `ℕ →ᵇ ℂ`.
-/

@[expose] public section

open Filter Topology

private lemma tendsto_const_rpow_inv_nat_ba {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ a ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  simpa [Function.comp_def] using
    ((Real.continuous_const_rpow ha.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
      tendsto_inv_atTop_nhds_zero_nat

section SeminormedRing

variable {A : Type*} [SeminormedRing A]

/-- An element $x \in A$ is a *generalized (Koliha--Drazin) inverse* of $a \in A$ if $a x = x a$,
$x a x = x$, and $a - a^2 x$ is quasinilpotent. -/
def IsGDrazinInverseOf (a x : A) : Prop :=
  Commute a x ∧ x * a * x = x ∧ IsQuasinilpotent (a - a ^ 2 * x)

/-- Definitional unfolding of `IsGDrazinInverseOf`. -/
theorem isGDrazinInverseOf_def {a x : A} :
    IsGDrazinInverseOf a x ↔ Commute a x ∧ x * a * x = x ∧ IsQuasinilpotent (a - a ^ 2 * x) :=
  Iff.rfl

/-- Definitional rewrite for `IsGDrazinInverseOf`. -/
@[grind =] theorem isGDrazinInverseOf_iff {a x : A} :
    IsGDrazinInverseOf a x ↔ Commute a x ∧ x * a * x = x ∧ IsQuasinilpotent (a - a ^ 2 * x) :=
  Iff.rfl

/-- Any generalized Drazin inverse $x$ of $a$ commutes with $a$. -/
theorem IsGDrazinInverseOf.commute {a x : A} (h : IsGDrazinInverseOf a x) : Commute a x := h.1

/-- Any generalized Drazin inverse $x$ of $a$ satisfies $x a x = x$. -/
theorem IsGDrazinInverseOf.mul_self {a x : A} (h : IsGDrazinInverseOf a x) : x * a * x = x := h.2.1

/-- For any generalized Drazin inverse $x$ of $a$, the defect $a - a^2 x$ is quasinilpotent. -/
theorem IsGDrazinInverseOf.isQuasinilpotent_sub_sq_mul {a x : A} (h : IsGDrazinInverseOf a x) :
    IsQuasinilpotent (a - a ^ 2 * x) := h.2.2

/-- An element $a \in A$ is *generalized Drazin invertible* if it admits a Koliha--Drazin
inverse. -/
def IsGDrazinInvertible (a : A) : Prop := ∃ x : A, IsGDrazinInverseOf a x

/-- Definitional unfolding of `IsGDrazinInvertible`. -/
theorem isGDrazinInvertible_def {a : A} :
    IsGDrazinInvertible a ↔ ∃ x : A, IsGDrazinInverseOf a x := Iff.rfl

/-- Definitional rewrite for `IsGDrazinInvertible`. -/
theorem isGDrazinInvertible_iff {a : A} :
    IsGDrazinInvertible a ↔ ∃ x : A, IsGDrazinInverseOf a x := Iff.rfl

/-- The *generalized Drazin inverse* $a^d$ of $a \in A$: a Koliha--Drazin inverse when $a$ is
generalized Drazin invertible (unique in any `[NormedRing A]`), and $0$ otherwise. -/
noncomputable def gDrazinInverse (a : A) : A := by
  classical exact if h : IsGDrazinInvertible a then Classical.choose h else 0

/-- Definitional unfolding of `gDrazinInverse`. -/
theorem gDrazinInverse_def (a : A) :
    gDrazinInverse a = by
      classical exact if h : IsGDrazinInvertible a then Classical.choose h else 0 := rfl

/-- The *generalized Drazin spectral idempotent* $a^\pi = 1 - a a^d$ of $a \in A$. -/
noncomputable def gDrazinSpectralIdempotent (a : A) : A := 1 - a * gDrazinInverse a

/-- Definitional unfolding of `gDrazinSpectralIdempotent`. -/
theorem gDrazinSpectralIdempotent_def (a : A) :
    gDrazinSpectralIdempotent a = 1 - a * gDrazinInverse a := rfl

/-- Every algebraic Drazin inverse is a generalized Drazin inverse. -/
theorem IsDrazinInverseOf.isGDrazinInverseOf {a x : A} {k : ℕ} (h : IsDrazinInverseOf a x k) :
    IsGDrazinInverseOf a x :=
  ⟨h.1, h.2.1, IsNilpotent.isQuasinilpotent ⟨k + 1,
    ((isDrazinInverseOf_iff_pow_sub_sq_mul_eq_zero (Nat.succ_pos k)).mp
      ⟨h.1, h.2.1, by
        rw [pow_succ', mul_assoc a (a ^ k) x, mul_assoc a (a ^ k * x) a, h.2.2]⟩).2.2⟩⟩

/-- Every algebraically Drazin-invertible element of a seminormed ring is generalized Drazin
invertible. -/
theorem IsDrazinInvertible.isGDrazinInvertible_banach {a : A} (ha : IsDrazinInvertible a) :
    IsGDrazinInvertible a :=
  let ⟨x, _, hx⟩ := ha; ⟨x, hx.isGDrazinInverseOf⟩

/-- Every nilpotent element is generalized Drazin invertible with inverse $0$. -/
theorem IsGDrazinInverseOf.zero_of_isNilpotent {a : A} (ha : IsNilpotent a) :
    IsGDrazinInverseOf a 0 :=
  ⟨Commute.zero_right a, by simp, by simpa using ha.isQuasinilpotent⟩

/-- Every quasinilpotent element has $0$ as a generalized Drazin inverse. -/
theorem IsQuasinilpotent.isGDrazinInverseOf_zero {a : A} (ha : IsQuasinilpotent a) :
    IsGDrazinInverseOf a 0 :=
  ⟨Commute.zero_right a, by simp, by simpa using ha⟩

/-- Every quasinilpotent element is generalized Drazin invertible. -/
theorem IsQuasinilpotent.isGDrazinInvertible {a : A} (ha : IsQuasinilpotent a) :
    IsGDrazinInvertible a :=
  ⟨0, ha.isGDrazinInverseOf_zero⟩

/-- $0$ is a generalized Drazin inverse of $0$. -/
theorem isGDrazinInverseOf_zero : IsGDrazinInverseOf (0 : A) 0 :=
  isQuasinilpotent_zero.isGDrazinInverseOf_zero

/-- $0$ is generalized Drazin invertible. -/
@[simp] theorem isGDrazinInvertible_zero : IsGDrazinInvertible (0 : A) :=
  ⟨0, isGDrazinInverseOf_zero⟩

/-- $1$ is its own generalized Drazin inverse. -/
theorem isGDrazinInverseOf_one : IsGDrazinInverseOf (1 : A) 1 :=
  ⟨Commute.one_right 1, by simp, by simp⟩

/-- $1$ is generalized Drazin invertible. -/
@[simp] theorem isGDrazinInvertible_one : IsGDrazinInvertible (1 : A) :=
  ⟨1, isGDrazinInverseOf_one⟩

/-- Every unit $u$ has $u^{-1}$ as a generalized Drazin inverse. -/
theorem Units.isGDrazinInverseOf_inv (u : Aˣ) : IsGDrazinInverseOf (u : A) (↑u⁻¹ : A) :=
  (Units.isDrazinInverseOf_inv u).isGDrazinInverseOf

/-- Every unit is generalized Drazin invertible. -/
theorem IsUnit.isGDrazinInvertible {a : A} (ha : IsUnit a) : IsGDrazinInvertible a :=
  let ⟨u, hu⟩ := ha; hu ▸ ⟨(↑u⁻¹ : A), u.isGDrazinInverseOf_inv⟩

/-- Every idempotent element is its own generalized Drazin inverse. -/
theorem IsIdempotentElem.isGDrazinInverseOf_self {p : A} (hp : IsIdempotentElem p) :
    IsGDrazinInverseOf p p :=
  hp.isDrazinInverseOf_self.isGDrazinInverseOf

/-- Every idempotent element is generalized Drazin invertible. -/
theorem IsIdempotentElem.isGDrazinInvertible {p : A} (hp : IsIdempotentElem p) :
    IsGDrazinInvertible p :=
  ⟨p, hp.isGDrazinInverseOf_self⟩

/-- For a generalized Drazin inverse $x$ of $a$, $1 - a x$ is idempotent. -/
theorem IsGDrazinInverseOf.isIdempotentElem_one_sub_mul {a x : A} (h : IsGDrazinInverseOf a x) :
    IsIdempotentElem (1 - a * x) :=
  (isIdempotentElem_mul_of_mul_self h.2.1).one_sub

/-- For a generalized Drazin inverse $x$ of $a$, $1 - a x$ commutes with $a$. -/
theorem IsGDrazinInverseOf.commute_one_sub_mul {a x : A} (h : IsGDrazinInverseOf a x) :
    Commute a (1 - a * x) :=
  (Commute.one_right a).sub_right ((Commute.refl a).mul_right h.1)

/-- For a generalized Drazin inverse $x$ of $a$, $a (1 - a x) = a - a^2 x$. -/
theorem IsGDrazinInverseOf.mul_one_sub_mul_eq {a x : A} (h : IsGDrazinInverseOf a x) :
    a * (1 - a * x) = a - a ^ 2 * x := by
  have _ := h
  rw [mul_sub, mul_one, sq, mul_assoc]

/-- For a generalized Drazin inverse $x$ of $a$, $(a - a^2 x)^n = a^n (1 - a x)$ for $n \ge 1$. -/
theorem IsGDrazinInverseOf.sub_sq_mul_pow_eq {a x : A} (h : IsGDrazinInverseOf a x) {n : ℕ}
    (hn : 1 ≤ n) : (a - a ^ 2 * x) ^ n = a ^ n * (1 - a * x) := by
  rw [← h.mul_one_sub_mul_eq, h.commute_one_sub_mul.mul_pow, ← Nat.sub_add_cancel hn,
    h.isIdempotentElem_one_sub_mul.pow_succ_eq]

/-- Any generalized Drazin inverse $x$ of $a$ is itself generalized Drazin invertible with inverse
$a^2 x$. -/
theorem IsGDrazinInverseOf.isGDrazinInverseOf_self {a x : A} (h : IsGDrazinInverseOf a x) :
    IsGDrazinInverseOf x (a ^ 2 * x) := by
  have hc : Commute x (a ^ 2 * x) :=
    (h.1.symm.pow_right 2).mul_right (Commute.refl x)
  have hxax : (a ^ 2 * x) * x * (a ^ 2 * x) = a ^ 2 * x := by
    calc a ^ 2 * x * x * (a ^ 2 * x)
        = a * ((a * x) * x) * (a * (a * x)) := by simp only [sq, mul_assoc]
      _ = a * ((x * a) * x) * (a * (x * a)) := by rw [h.1.eq]
      _ = a * x * (a * (x * a)) := by rw [h.2.1]
      _ = a * (x * a * x) * a := by simp only [mul_assoc]
      _ = a * x * a := by rw [h.2.1]
      _ = a * (a * x) := by rw [mul_assoc, ← h.1.eq]
      _ = a ^ 2 * x := by rw [← mul_assoc, ← sq]
  have hdef : x - x ^ 2 * (a ^ 2 * x) = 0 := by
    have h1 : x ^ 2 * (a ^ 2 * x) = x := by
      calc x ^ 2 * (a ^ 2 * x) = x * (x * (a * (a * x))) := by simp only [sq, mul_assoc]
        _ = x * (x * (a * (x * a))) := by rw [h.1.eq]
        _ = x * ((x * a * x) * a) := by simp only [mul_assoc]
        _ = x * (x * a) := by rw [h.2.1]
        _ = x * (a * x) := by rw [← h.1.eq]
        _ = x * a * x := by rw [← mul_assoc]
        _ = x := h.2.1
    rw [h1, sub_self]
  exact ⟨hc, hxax, hdef ▸ isQuasinilpotent_zero⟩

/-- For any generalized Drazin inverse $x$ of $a$, $x (1 - a x) = 0$. -/
theorem IsGDrazinInverseOf.mul_one_sub_mul_self {a x : A} (h : IsGDrazinInverseOf a x) :
    x * (1 - a * x) = 0 := by
  rw [mul_sub, mul_one, ← mul_assoc, h.2.1, sub_self]

/-- For any generalized Drazin inverse $x$ of $a$, $(1 - a x) x = 0$. -/
theorem IsGDrazinInverseOf.one_sub_mul_mul_self {a x : A} (h : IsGDrazinInverseOf a x) :
    (1 - a * x) * x = 0 := by
  rw [sub_mul, one_mul, h.1.eq, h.2.1, sub_self]

/-- If $d^2$ is quasinilpotent in a seminormed ring, then $d$ is quasinilpotent. -/
theorem isQuasinilpotent_of_sq {d : A} (hd : IsQuasinilpotent (d ^ 2)) : IsQuasinilpotent d := by
  refine isQuasinilpotent_iff_tendsto_norm_pow_rpow.mpr ?_
  have heven : Tendsto (fun k : ℕ ↦ ‖d ^ (2 * k)‖ ^ ((2 * k : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    have hsub := hd.tendsto_norm_pow_rpow
    have hsqrt : Tendsto (fun k : ℕ ↦ (‖(d ^ 2) ^ k‖ ^ (k : ℝ)⁻¹) ^ ((2 : ℝ)⁻¹)) atTop (𝓝 0) := by
      simpa [Function.comp_def, Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ ≠ 0)] using
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2⁻¹)).continuousAt.tendsto.comp hsub
    refine hsqrt.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with k _
    rw [← pow_mul, ← Real.rpow_mul (norm_nonneg _), Nat.cast_mul, Nat.cast_ofNat, mul_inv,
      mul_comm (2 : ℝ)⁻¹]
  have hodd : Tendsto (fun k : ℕ ↦ ‖d ^ (2 * k + 1)‖ ^ ((2 * k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero'
      (g := fun k : ℕ ↦ max ‖d‖ 1 ^ ((2 * k + 1 : ℕ) : ℝ)⁻¹ *
        (‖d ^ (2 * k)‖ ^ ((2 * k : ℕ) : ℝ)⁻¹) ^ (((2 * k : ℕ) : ℝ) *
          ((2 * k + 1 : ℕ) : ℝ)⁻¹))
      (.of_forall fun _ ↦ by positivity) ?_ ?_
    · filter_upwards [eventually_ne_atTop 0] with k _
      have hle : ‖d ^ (2 * k + 1)‖ ≤ ‖d‖ * ‖d ^ (2 * k)‖ := by
        rw [pow_succ']; exact norm_mul_le _ _
      calc ‖d ^ (2 * k + 1)‖ ^ ((2 * k + 1 : ℕ) : ℝ)⁻¹
          ≤ (‖d‖ * ‖d ^ (2 * k)‖) ^ ((2 * k + 1 : ℕ) : ℝ)⁻¹ := by gcongr
        _ = ‖d‖ ^ ((2 * k + 1 : ℕ) : ℝ)⁻¹ * ‖d ^ (2 * k)‖ ^ ((2 * k + 1 : ℕ) : ℝ)⁻¹ :=
            Real.mul_rpow (norm_nonneg _) (norm_nonneg _)
        _ ≤ max ‖d‖ 1 ^ ((2 * k + 1 : ℕ) : ℝ)⁻¹ *
              (‖d ^ (2 * k)‖ ^ ((2 * k : ℕ) : ℝ)⁻¹) ^ (((2 * k : ℕ) : ℝ) *
                ((2 * k + 1 : ℕ) : ℝ)⁻¹) := by
            rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel_left₀ (by positivity)]
            gcongr; exact le_max_left _ _
    · have h2k1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
        tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
      have h1 : Tendsto (fun k : ℕ ↦ max ‖d‖ 1 ^ ((2 * k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
        have hp : 0 < max ‖d‖ 1 := by positivity
        have hinv : Tendsto (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_nhds_zero_nat.comp h2k1
        simpa [Function.comp_def] using
          ((Real.continuous_const_rpow hp.ne').tendsto' 0 1 (Real.rpow_zero _)).comp hinv
      have h3 : Tendsto (fun k : ℕ ↦ ((2 * k : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)⁻¹)
          atTop (𝓝 1) := by
        have hlim : Tendsto (fun k : ℕ ↦ (2 * (k : ℝ)) / (2 * (k : ℝ) + 1)) atTop (𝓝 1) := by
          have : (fun k : ℕ ↦ (2 * (k : ℝ)) / (2 * (k : ℝ) + 1)) =ᶠ[atTop]
              (fun k : ℕ ↦ 1 - 1 / (2 * (k : ℝ) + 1)) := by
            filter_upwards [eventually_ne_atTop 0] with k _
            have hpos : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hpos]; ring
          rw [tendsto_congr' this]
          have hzero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
            tendsto_one_div_atTop_nhds_zero_nat.comp h2k1
          push_cast at hzero
          simpa using tendsto_const_nhds.sub hzero
        simpa [div_eq_mul_inv] using hlim
      have hpow : Tendsto (fun k : ℕ ↦
          (‖d ^ (2 * k)‖ ^ ((2 * k : ℕ) : ℝ)⁻¹) ^ (((2 * k : ℕ) : ℝ) *
            ((2 * k + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 ((0 : ℝ) ^ (1 : ℝ))) :=
        (ContinuousAt.tendsto (Real.continuousAt_rpow (p := (0, 1)) (Or.inr zero_lt_one))).comp
          (heven.prodMk_nhds h3)
      simpa using h1.mul hpow
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := heven ε hε
  obtain ⟨N₂, hN₂⟩ := hodd ε hε
  refine ⟨2 * max N₁ N₂, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]; exact hN₁ k (by omega)
  · exact hN₂ k (by omega)

/-- Helper: if $\|x^{m+1}\| \le C \|d^m\|$ eventually and $d$ is quasinilpotent, then $x$ is
quasinilpotent. -/
private lemma isQuasinilpotent_of_eventually_norm_pow_succ_le {x d : A} (hd : IsQuasinilpotent d)
    {C : ℝ} (hbound : ∀ᶠ m : ℕ in atTop, ‖x ^ (m + 1)‖ ≤ C * ‖d ^ m‖) :
    IsQuasinilpotent x := by
  have hC1 : 0 < max C 1 := by positivity
  have hm1 : Tendsto (fun m : ℕ ↦ m + 1) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩)
  have hsucc : Tendsto (fun m : ℕ ↦ ‖x ^ (m + 1)‖ ^ ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero'
      (g := fun m : ℕ ↦ (max C 1) ^ ((m + 1 : ℕ) : ℝ)⁻¹ *
        (‖d ^ m‖ ^ (m : ℝ)⁻¹) ^ ((m : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹))
      (.of_forall fun _ ↦ by positivity) ?_ ?_
    · filter_upwards [hbound, eventually_ne_atTop 0] with m hm hm0
      calc ‖x ^ (m + 1)‖ ^ ((m + 1 : ℕ) : ℝ)⁻¹
          ≤ (max C 1 * ‖d ^ m‖) ^ ((m + 1 : ℕ) : ℝ)⁻¹ := by
            gcongr
            exact hm.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg _))
        _ = (max C 1) ^ ((m + 1 : ℕ) : ℝ)⁻¹ *
              (‖d ^ m‖ ^ (m : ℝ)⁻¹) ^ ((m : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹) := by
            rw [Real.mul_rpow hC1.le (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
              inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm0)]
    · have h1 : Tendsto (fun m : ℕ ↦ (max C 1) ^ ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
        have hinv : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_nhds_zero_nat.comp hm1
        simpa [Function.comp_def] using
          ((Real.continuous_const_rpow hC1.ne').tendsto' 0 1 (Real.rpow_zero _)).comp hinv
      have h3 : Tendsto (fun m : ℕ ↦ (m : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
        have hlim : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
          have : (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1)) =ᶠ[atTop]
              (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 1)) := by
            filter_upwards [eventually_ne_atTop 0] with m _
            have hpos : (m : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hpos]; ring
          rw [tendsto_congr' this]
          have hzero : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
            tendsto_one_div_atTop_nhds_zero_nat.comp hm1
          push_cast at hzero
          simpa using tendsto_const_nhds.sub hzero
        simpa [div_eq_mul_inv] using hlim
      have hpow : Tendsto (fun m : ℕ ↦
          (‖d ^ m‖ ^ (m : ℝ)⁻¹) ^ ((m : ℝ) * ((m + 1 : ℕ) : ℝ)⁻¹))
          atTop (𝓝 ((0 : ℝ) ^ (1 : ℝ))) :=
        (ContinuousAt.tendsto (Real.continuousAt_rpow (p := (0, 1)) (Or.inr zero_lt_one))).comp
          (hd.tendsto_norm_pow_rpow.prodMk_nhds h3)
      simpa using h1.mul hpow
  refine isQuasinilpotent_iff_tendsto_norm_pow_rpow.mpr ?_
  rw [Metric.tendsto_atTop] at hsucc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hsucc ε hε
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  exact hN m (by omega)

/-- If $u, v$ are quasinilpotent in a seminormed ring and $v u = 0$, then $u + v$ is
quasinilpotent. -/
theorem isQuasinilpotent_add_of_mul_eq_zero {u v : A} (hu : IsQuasinilpotent u)
    (hv : IsQuasinilpotent v) (hvu : v * u = 0) : IsQuasinilpotent (u + v) := by
  have hexpand : ∀ n : ℕ, 1 ≤ n →
      (u + v) ^ n = ∑ k ∈ Finset.range (n + 1), u ^ k * v ^ (n - k) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      simp [Finset.sum_range_succ, add_comm]
    | succ m _ ih =>
      rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum]
      have hleft : ∑ k ∈ Finset.range (m + 1), u * (u ^ k * v ^ (m - k)) =
          ∑ k ∈ Finset.range (m + 1), u ^ (k + 1) * v ^ (m + 1 - (k + 1)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.succ_sub_succ, ← mul_assoc, ← pow_succ']
      have hright : ∑ k ∈ Finset.range (m + 1), v * (u ^ k * v ^ (m - k)) = v ^ (m + 1) := by
        rw [Finset.sum_range_succ']
        have hzero : ∑ k ∈ Finset.range m, v * (u ^ (k + 1) * v ^ (m - (k + 1))) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [pow_succ', ← mul_assoc v (u * u ^ k), ← mul_assoc v u, hvu, zero_mul, zero_mul]
        rw [hzero, zero_add, pow_zero, one_mul, Nat.sub_zero, ← pow_succ']
      rw [hleft, hright, Finset.sum_range_succ' (fun k ↦ u ^ k * v ^ (m + 1 - k)),
        pow_zero, one_mul, Nat.sub_zero, add_comm]
  refine isQuasinilpotent_iff_tendsto_norm_pow_rpow.mpr ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hu.tendsto_norm_pow_rpow δ hδ
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hv.tendsto_norm_pow_rpow δ hδ
  let M : ℕ := max N₁ N₂ + 1
  let C1 : ℝ := Finset.sup' (Finset.range (M + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
    (fun k ↦ ‖u ^ k‖ / δ ^ k) + 1
  let C2 : ℝ := Finset.sup' (Finset.range (M + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
    (fun k ↦ ‖v ^ k‖ / δ ^ k) + 1
  have hC1_ge1 : 1 ≤ C1 := by
    have h0 : 0 ≤ Finset.sup' (Finset.range (M + 1))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩ (fun j ↦ ‖u ^ j‖ / δ ^ j) :=
      le_trans (by positivity) (Finset.le_sup' (fun j ↦ ‖u ^ j‖ / δ ^ j)
        (Finset.mem_range.mpr (Nat.succ_pos M)))
    linarith
  have hC2_ge1 : 1 ≤ C2 := by
    have h0 : 0 ≤ Finset.sup' (Finset.range (M + 1))
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩ (fun j ↦ ‖v ^ j‖ / δ ^ j) :=
      le_trans (by positivity) (Finset.le_sup' (fun j ↦ ‖v ^ j‖ / δ ^ j)
        (Finset.mem_range.mpr (Nat.succ_pos M)))
    linarith
  have hu_bound : ∀ k : ℕ, ‖u ^ k‖ ≤ C1 * δ ^ k := by
    intro k
    by_cases hk : k ≤ M
    · have hmem : k ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      have hle := Finset.le_sup' (fun j ↦ ‖u ^ j‖ / δ ^ j) hmem
      exact (div_le_iff₀ (pow_pos hδ k)).mp (hle.trans (le_add_of_nonneg_right zero_le_one))
    · have hdist := hN₁ k (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      have huk : ‖u ^ k‖ ≤ δ ^ k := by
        have hr := Real.rpow_le_rpow (by positivity) hdist.le (Nat.cast_nonneg k)
        rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
          Real.rpow_one, Real.rpow_natCast] at hr
      calc ‖u ^ k‖ ≤ 1 * δ ^ k := by rw [one_mul]; exact huk
        _ ≤ C1 * δ ^ k := by gcongr
  have hv_bound : ∀ k : ℕ, ‖v ^ k‖ ≤ C2 * δ ^ k := by
    intro k
    by_cases hk : k ≤ M
    · have hmem : k ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      have hle := Finset.le_sup' (fun j ↦ ‖v ^ j‖ / δ ^ j) hmem
      exact (div_le_iff₀ (pow_pos hδ k)).mp (hle.trans (le_add_of_nonneg_right zero_le_one))
    · have hdist := hN₂ k (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      have hvk : ‖v ^ k‖ ≤ δ ^ k := by
        have hr := Real.rpow_le_rpow (by positivity) hdist.le (Nat.cast_nonneg k)
        rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
          Real.rpow_one, Real.rpow_natCast] at hr
      calc ‖v ^ k‖ ≤ 1 * δ ^ k := by rw [one_mul]; exact hvk
        _ ≤ C2 * δ ^ k := by gcongr
  have hC12 : 0 < C1 * C2 := by positivity
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp (tendsto_const_rpow_inv_nat_ba hC12)
    (1 : ℝ) zero_lt_one
  refine ⟨max N₃ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₃ 1).trans hn
  have hdist3 := hN₃ n ((le_max_left N₃ 1).trans hn)
  rw [Real.dist_eq, abs_lt] at hdist3
  have hC12_rpow : (C1 * C2) ^ (n : ℝ)⁻¹ < 2 := by linarith [hdist3.2]
  have hnorm_sum : ‖(u + v) ^ n‖ ≤ (C1 * C2) * (2 * δ) ^ n := by
    rw [hexpand n hn1]
    calc ‖∑ k ∈ Finset.range (n + 1), u ^ k * v ^ (n - k)‖
        ≤ ∑ k ∈ Finset.range (n + 1), ‖u ^ k * v ^ (n - k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), (C1 * C2) * δ ^ n := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          calc ‖u ^ k * v ^ (n - k)‖ ≤ ‖u ^ k‖ * ‖v ^ (n - k)‖ := norm_mul_le _ _
            _ ≤ (C1 * δ ^ k) * (C2 * δ ^ (n - k)) :=
                mul_le_mul (hu_bound k) (hv_bound (n - k)) (norm_nonneg _) (by positivity)
            _ = (C1 * C2) * (δ ^ k * δ ^ (n - k)) := by ring
            _ = (C1 * C2) * δ ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
      _ = ((n + 1 : ℕ) : ℝ) * ((C1 * C2) * δ ^ n) := by simp
      _ ≤ (2 : ℝ) ^ n * ((C1 * C2) * δ ^ n) := by
          have h2n : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
          have h2nr : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast h2n
          gcongr
      _ = (C1 * C2) * (2 * δ) ^ n := by rw [mul_pow]; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  calc ‖(u + v) ^ n‖ ^ (n : ℝ)⁻¹
      ≤ ((C1 * C2) * (2 * δ) ^ n) ^ (n : ℝ)⁻¹ := by gcongr
    _ = (C1 * C2) ^ (n : ℝ)⁻¹ * (2 * δ) := by
        rw [Real.mul_rpow hC12.le (by positivity), ← Real.rpow_natCast (2 * δ) n,
          ← Real.rpow_mul (by positivity), mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
          Real.rpow_one]
    _ < 2 * (2 * (ε / 4)) := by
        have hδe : 2 * δ ≤ 2 * (ε / 4) := by linarith [min_le_left (ε / 4) (1 / 2)]
        exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hC12_rpow hδe (by positivity) (by positivity)
    _ = ε := by ring

end SeminormedRing

section OperatorBridge

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Bridge between `ContinuousLinearMap.IsGeneralizedDrazinInvertible` and `IsGDrazinInvertible`. -/
theorem ContinuousLinearMap.isGeneralizedDrazinInvertible_iff_isGDrazinInvertible
    {T : X →L[𝕜] X} : T.IsGeneralizedDrazinInvertible ↔ IsGDrazinInvertible T :=
  T.isGeneralizedDrazinInvertible_iff_exists_kolihaInverse

end OperatorBridge

section CompleteNormedRing

variable {A : Type*} [NormedRing A]

/-- Norm bound on powers valid for all `n : ℕ` without assuming `NormOneClass A`. -/
private lemma norm_pow_le_const_mul (x : A) (n : ℕ) :
    ‖x ^ n‖ ≤ max ‖(1 : A)‖ 1 * ‖x‖ ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (norm_pow_le' x (Nat.pos_of_ne_zero hn)).trans
      (le_mul_of_one_le_left (pow_nonneg (norm_nonneg x) n) (le_max_right _ _))

/-- Helper: if $z$ is quasinilpotent and $\|w_n\| \le C R^n$, then $z^n w_n \to 0$. -/
private lemma tendsto_quasinilpotent_pow_mul_zero {z : A} (hz : IsQuasinilpotent z)
    (w : ℕ → A) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hw : ∀ n : ℕ, ‖w n‖ ≤ C * R ^ n) :
    Tendsto (fun n : ℕ ↦ z ^ n * w n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let ε : ℝ := (2 * (R + 1))⁻¹
  have hε_pos : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz.tendsto_norm_pow_rpow ε hε_pos
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa [inv_pow] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul C))
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hdist := hN n ((le_max_left N 1).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hzn : ‖z ^ n‖ ≤ ε ^ n := by
    have hrpow : (‖z ^ n‖ ^ (n : ℝ)⁻¹) ^ (n : ℝ) ≤ ε ^ (n : ℝ) :=
      Real.rpow_le_rpow (by positivity) hdist.le (Nat.cast_nonneg n)
    rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
      Real.rpow_one, Real.rpow_natCast] at hrpow
  calc ‖z ^ n * w n‖ ≤ ‖z ^ n‖ * ‖w n‖ := norm_mul_le _ _
    _ ≤ ε ^ n * (C * R ^ n) := mul_le_mul hzn (hw n) (norm_nonneg _) (by positivity)
    _ = C * (ε * R) ^ n := by rw [mul_pow]; ring
    _ ≤ C * (2 ^ n)⁻¹ := by
        rw [← inv_pow]; gcongr
        dsimp [ε]
        rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
        linarith

/-- Symmetric helper: $w_n z^n \to 0$ when $z$ is quasinilpotent and $\|w_n\| \le C R^n$. -/
private lemma tendsto_mul_quasinilpotent_pow_zero {z : A} (hz : IsQuasinilpotent z)
    (w : ℕ → A) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hw : ∀ n : ℕ, ‖w n‖ ≤ C * R ^ n) :
    Tendsto (fun n : ℕ ↦ w n * z ^ n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let ε : ℝ := (2 * (R + 1))⁻¹
  have hε_pos : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz.tendsto_norm_pow_rpow ε hε_pos
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa [inv_pow] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
      (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul C))
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hdist := hN n ((le_max_left N 1).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hzn : ‖z ^ n‖ ≤ ε ^ n := by
    have hrpow : (‖z ^ n‖ ^ (n : ℝ)⁻¹) ^ (n : ℝ) ≤ ε ^ (n : ℝ) :=
      Real.rpow_le_rpow (by positivity) hdist.le (Nat.cast_nonneg n)
    rwa [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
      Real.rpow_one, Real.rpow_natCast] at hrpow
  calc ‖w n * z ^ n‖ ≤ ‖w n‖ * ‖z ^ n‖ := norm_mul_le _ _
    _ ≤ (C * R ^ n) * ε ^ n := mul_le_mul (hw n) hzn (by positivity) (by positivity)
    _ = C * (R * ε) ^ n := by rw [mul_pow]; ring
    _ ≤ C * (2 ^ n)⁻¹ := by
        rw [← inv_pow]; gcongr
        dsimp [ε]
        rw [mul_comm R (2 * (R + 1))⁻¹, inv_mul_eq_div, div_le_iff₀ (by positivity)]
        linarith

/-- **Double-commutant theorem for generalized Drazin inverses**: if $x$ is a generalized Drazin
inverse of $a$ and $c$ commutes with $a$, then $c$ commutes with $x$. -/
theorem IsGDrazinInverseOf.commute_of_commute {a x c : A} (hx : IsGDrazinInverseOf a x)
    (hc : Commute a c) : Commute x c := by
  let p : A := a * x
  let q : A := 1 - a * x
  have hxp : x * p = x := by dsimp [p]; rw [← mul_assoc]; exact hx.2.1
  have hp_pow : ∀ n : ℕ, 1 ≤ n → a ^ n * x ^ n = p :=
    fun n hn ↦ pow_mul_pow_eq_mul_of_commute_of_mul_self hx.1 hx.2.1 hn
  have hqcp : q * c * p = 0 := by
    have hseq : ∀ n : ℕ, 1 ≤ n → q * c * p = (a - a ^ 2 * x) ^ n * (c * x ^ n) := by
      intro n hn
      calc q * c * p = q * c * (a ^ n * x ^ n) := by rw [hp_pow n hn]
        _ = q * (c * a ^ n) * x ^ n := by simp only [mul_assoc]
        _ = q * (a ^ n * c) * x ^ n := by rw [(hc.pow_left n).eq]
        _ = (a ^ n * q) * (c * x ^ n) := by
            have hq_pow : q * a ^ n = a ^ n * q := (hx.commute_one_sub_mul.pow_left n).symm.eq
            rw [← mul_assoc q (a ^ n), hq_pow, mul_assoc]
        _ = (a - a ^ 2 * x) ^ n * (c * x ^ n) := by rw [hx.sub_sq_mul_pow_eq hn]
    have ht := tendsto_quasinilpotent_pow_mul_zero hx.2.2 (fun n ↦ c * x ^ n)
      (mul_nonneg (norm_nonneg _) (le_trans zero_le_one (le_max_right _ _))) (norm_nonneg x)
      (fun n ↦ by
        calc ‖c * x ^ n‖ ≤ ‖c‖ * ‖x ^ n‖ := norm_mul_le _ _
          _ ≤ ‖c‖ * (max ‖(1 : A)‖ 1 * ‖x‖ ^ n) :=
              mul_le_mul_of_nonneg_left (norm_pow_le_const_mul x n) (norm_nonneg c)
          _ = (‖c‖ * max ‖(1 : A)‖ 1) * ‖x‖ ^ n := by ring)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop 1] with n hn; exact hseq n hn)) ht
  have hpcq : p * c * q = 0 := by
    have hseq : ∀ n : ℕ, 1 ≤ n → p * c * q = (x ^ n * c) * (a - a ^ 2 * x) ^ n := by
      intro n hn
      calc p * c * q = (a ^ n * x ^ n) * c * q := by rw [hp_pow n hn]
        _ = (x ^ n * a ^ n) * c * q := by rw [(hx.1.pow_pow n n).eq]
        _ = x ^ n * (a ^ n * c) * q := by simp only [mul_assoc]
        _ = x ^ n * (c * a ^ n) * q := by rw [(hc.pow_left n).eq]
        _ = (x ^ n * c) * (a ^ n * q) := by simp only [mul_assoc]
        _ = (x ^ n * c) * (a - a ^ 2 * x) ^ n := by rw [hx.sub_sq_mul_pow_eq hn]
    have ht := tendsto_mul_quasinilpotent_pow_zero hx.2.2 (fun n ↦ x ^ n * c)
      (mul_nonneg (norm_nonneg _) (le_trans zero_le_one (le_max_right _ _))) (norm_nonneg x)
      (fun n ↦ by
        calc ‖x ^ n * c‖ ≤ ‖x ^ n‖ * ‖c‖ := norm_mul_le _ _
          _ ≤ (max ‖(1 : A)‖ 1 * ‖x‖ ^ n) * ‖c‖ :=
              mul_le_mul_of_nonneg_right (norm_pow_le_const_mul x n) (norm_nonneg c)
          _ = (‖c‖ * max ‖(1 : A)‖ 1) * ‖x‖ ^ n := by ring)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      (by filter_upwards [eventually_ge_atTop 1] with n hn; exact hseq n hn)) ht
  have hcp : Commute p c := by
    have h1 : c * p = p * c * p := by
      have : (p + q) * c * p = p * c * p + q * c * p := by noncomm_ring
      have hpq : p + q = 1 := add_sub_cancel _ _
      rwa [hpq, one_mul, hqcp, add_zero] at this
    have h2 : p * c = p * c * p := by
      have : p * c * (p + q) = p * c * p + p * c * q := by noncomm_ring
      have hpq : p + q = 1 := add_sub_cancel _ _
      rwa [hpq, mul_one, hpcq, add_zero] at this
    exact h2.trans h1.symm
  calc x * c = (x * p) * c := by rw [hxp]
    _ = x * (p * c) := by rw [mul_assoc]
    _ = x * (c * p) := by rw [hcp.eq]
    _ = (x * c) * (a * x) := by dsimp [p]; rw [← mul_assoc]
    _ = x * (c * a) * x := by simp only [mul_assoc]
    _ = x * (a * c) * x := by rw [hc.eq]
    _ = (x * a) * c * x := by simp only [mul_assoc]
    _ = c * (x * a) * x := by
        have hxa : Commute (x * a) c := by rw [← hx.1.eq]; exact hcp
        rw [hxa.eq]
    _ = c * (x * a * x) := by simp only [mul_assoc]
    _ = c * x := by rw [hx.2.1]

/-- **Uniqueness of generalized Drazin inverses** in a normed ring. -/
theorem IsGDrazinInverseOf.unique {a x y : A} (hx : IsGDrazinInverseOf a x)
    (hy : IsGDrazinInverseOf a y) : x = y := by
  have hxy : Commute x y := (hy.commute_of_commute hx.1).symm
  have hx_mul_q : x * (1 - a * y) = 0 := by
    have hseq : ∀ m : ℕ, x * (1 - a * y) = x ^ (m + 2) * (a - a ^ 2 * y) ^ (m + 1) := by
      intro m
      have hpow : x = x ^ (m + 2) * a ^ (m + 1) := by
        conv_lhs => rw [eq_pow_mul_pow_succ_of_commute_of_mul_self hx.1 hx.2.1 (m + 1),
          (hx.1.pow_pow (m + 1) (m + 2)).eq]
      calc x * (1 - a * y) = (x ^ (m + 2) * a ^ (m + 1)) * (1 - a * y) := by
            conv_lhs => rw [hpow]
        _ = x ^ (m + 2) * (a ^ (m + 1) * (1 - a * y)) := by simp only [mul_assoc]
        _ = x ^ (m + 2) * (a - a ^ 2 * y) ^ (m + 1) := by
            rw [hy.sub_sq_mul_pow_eq (Nat.succ_pos m)]
    have ht := tendsto_mul_quasinilpotent_pow_zero hy.2.2 (fun m ↦ x ^ (m + 1))
      (mul_nonneg (norm_nonneg _) (le_trans zero_le_one (le_max_right _ _))) (norm_nonneg x)
      (fun m ↦ by
        calc ‖x ^ (m + 1)‖ = ‖x ^ m * x‖ := by rw [pow_succ]
          _ ≤ ‖x ^ m‖ * ‖x‖ := norm_mul_le _ _
          _ ≤ (max ‖(1 : A)‖ 1 * ‖x‖ ^ m) * ‖x‖ :=
              mul_le_mul_of_nonneg_right (norm_pow_le_const_mul x m) (norm_nonneg x)
          _ = (‖x‖ * max ‖(1 : A)‖ 1) * ‖x‖ ^ m := by ring)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall hseq))
      (ht.comp (tendsto_add_atTop_nat 1))
  have hxay : x = x * a * y := by
    have h1 : x - x * a * y = 0 := by
      have : x * (1 - a * y) = x - x * a * y := by noncomm_ring
      rwa [this] at hx_mul_q
    exact sub_eq_zero.mp h1
  have hy_mul_q : y * (1 - a * x) = 0 := by
    have hseq : ∀ m : ℕ, y * (1 - a * x) = y ^ (m + 2) * (a - a ^ 2 * x) ^ (m + 1) := by
      intro m
      have hpow : y = y ^ (m + 2) * a ^ (m + 1) := by
        conv_lhs => rw [eq_pow_mul_pow_succ_of_commute_of_mul_self hy.1 hy.2.1 (m + 1),
          (hy.1.pow_pow (m + 1) (m + 2)).eq]
      calc y * (1 - a * x) = (y ^ (m + 2) * a ^ (m + 1)) * (1 - a * x) := by
            conv_lhs => rw [hpow]
        _ = y ^ (m + 2) * (a ^ (m + 1) * (1 - a * x)) := by simp only [mul_assoc]
        _ = y ^ (m + 2) * (a - a ^ 2 * x) ^ (m + 1) := by
            rw [hx.sub_sq_mul_pow_eq (Nat.succ_pos m)]
    have ht := tendsto_mul_quasinilpotent_pow_zero hx.2.2 (fun m ↦ y ^ (m + 1))
      (mul_nonneg (norm_nonneg _) (le_trans zero_le_one (le_max_right _ _))) (norm_nonneg y)
      (fun m ↦ by
        calc ‖y ^ (m + 1)‖ = ‖y ^ m * y‖ := by rw [pow_succ]
          _ ≤ ‖y ^ m‖ * ‖y‖ := norm_mul_le _ _
          _ ≤ (max ‖(1 : A)‖ 1 * ‖y‖ ^ m) * ‖y‖ :=
              mul_le_mul_of_nonneg_right (norm_pow_le_const_mul y m) (norm_nonneg y)
          _ = (‖y‖ * max ‖(1 : A)‖ 1) * ‖y‖ ^ m := by ring)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall hseq))
      (ht.comp (tendsto_add_atTop_nat 1))
  have hyax : y = y * a * x := by
    have h1 : y - y * a * x = 0 := by
      have : y * (1 - a * x) = y - y * a * x := by noncomm_ring
      rwa [this] at hy_mul_q
    exact sub_eq_zero.mp h1
  calc x = x * a * y := hxay
    _ = y * (x * a) := (hxy.mul_left hy.1).eq
    _ = y * a * x := by rw [← hx.1.eq, mul_assoc]
    _ = y := hyax.symm

/-- Any generalized Drazin inverse $x$ of $a$ equals `gDrazinInverse a`. -/
theorem IsGDrazinInverseOf.eq_gDrazinInverse {a x : A} (h : IsGDrazinInverseOf a x) :
    x = gDrazinInverse a := by
  have ha : IsGDrazinInvertible a := ⟨x, h⟩
  dsimp [gDrazinInverse]
  split_ifs
  exact h.unique (Classical.choose_spec ha)

/-- If $a$ is generalized Drazin invertible, then `gDrazinInverse a` is its generalized Drazin
inverse. -/
theorem IsGDrazinInvertible.isGDrazinInverseOf_gDrazinInverse {a : A}
    (ha : IsGDrazinInvertible a) : IsGDrazinInverseOf a (gDrazinInverse a) := by
  dsimp [gDrazinInverse]
  split_ifs
  exact Classical.choose_spec ha

/-- If $a$ is generalized Drazin invertible and $y$ commutes with $a$, then `gDrazinInverse a`
commutes with $y$. -/
theorem IsGDrazinInvertible.commute_gDrazinInverse_of_commute {a y : A}
    (ha : IsGDrazinInvertible a) (hy : Commute a y) : Commute (gDrazinInverse a) y :=
  ha.isGDrazinInverseOf_gDrazinInverse.commute_of_commute hy

/-- If $a$ is not generalized Drazin invertible, then `gDrazinInverse a = 0`. -/
theorem gDrazinInverse_eq_zero_of_not_isGDrazinInvertible {a : A}
    (ha : ¬ IsGDrazinInvertible a) : gDrazinInverse a = 0 := by
  dsimp [gDrazinInverse]
  split_ifs
  rfl

@[simp] theorem gDrazinInverse_zero : gDrazinInverse (0 : A) = 0 :=
  isGDrazinInverseOf_zero.eq_gDrazinInverse.symm

@[simp] theorem gDrazinInverse_one : gDrazinInverse (1 : A) = 1 :=
  isGDrazinInverseOf_one.eq_gDrazinInverse.symm

theorem IsIdempotentElem.gDrazinInverse_eq_self {p : A} (hp : IsIdempotentElem p) :
    gDrazinInverse p = p :=
  hp.isGDrazinInverseOf_self.eq_gDrazinInverse.symm

theorem gDrazinInverse_of_isNilpotent {a : A} (ha : IsNilpotent a) : gDrazinInverse a = 0 :=
  (IsGDrazinInverseOf.zero_of_isNilpotent ha).eq_gDrazinInverse.symm

theorem IsQuasinilpotent.gDrazinInverse_eq_zero {a : A} (ha : IsQuasinilpotent a) :
    gDrazinInverse a = 0 :=
  ha.isGDrazinInverseOf_zero.eq_gDrazinInverse.symm

theorem gDrazinInverse_of_isUnit {a : A} (ha : IsUnit a) : gDrazinInverse a = (↑ha.unit⁻¹ : A) :=
  ha.unit.isGDrazinInverseOf_inv.eq_gDrazinInverse.symm

/-- `gDrazinInverse a` commutes with $a$. -/
theorem commute_gDrazinInverse (a : A) : Commute a (gDrazinInverse a) := by
  by_cases ha : IsGDrazinInvertible a
  · exact ha.isGDrazinInverseOf_gDrazinInverse.1
  · rw [gDrazinInverse_eq_zero_of_not_isGDrazinInvertible ha]; exact Commute.zero_right a

/-- `gDrazinInverse a * a * gDrazinInverse a = gDrazinInverse a`. -/
theorem gDrazinInverse_mul_self (a : A) :
    gDrazinInverse a * a * gDrazinInverse a = gDrazinInverse a := by
  by_cases ha : IsGDrazinInvertible a
  · exact ha.isGDrazinInverseOf_gDrazinInverse.2.1
  · rw [gDrazinInverse_eq_zero_of_not_isGDrazinInvertible ha]; simp

/-- Biduality: `(gDrazinInverse a)^d = a^2 * gDrazinInverse a`. -/
theorem gDrazinInverse_gDrazinInverse (a : A) :
    gDrazinInverse (gDrazinInverse a) = a ^ 2 * gDrazinInverse a := by
  by_cases ha : IsGDrazinInvertible a
  · exact ha.isGDrazinInverseOf_gDrazinInverse.isGDrazinInverseOf_self.eq_gDrazinInverse.symm
  · rw [gDrazinInverse_eq_zero_of_not_isGDrazinInvertible ha, gDrazinInverse_zero, mul_zero]

/-- If $a$ is algebraically Drazin invertible, `gDrazinInverse a = drazinInverse a`. -/
theorem IsDrazinInvertible.gDrazinInverse_eq_drazinInverse {a : A} (ha : IsDrazinInvertible a) :
    gDrazinInverse a = drazinInverse a :=
  ha.isDrazinInverseOf_drazinInverse.isGDrazinInverseOf.eq_gDrazinInverse.symm

/-- The generalized Drazin spectral idempotent $a^\pi = 1 - a a^d$ is idempotent. -/
theorem isIdempotentElem_gDrazinSpectralIdempotent (a : A) :
    IsIdempotentElem (gDrazinSpectralIdempotent a) := by
  rw [gDrazinSpectralIdempotent_def]
  exact (isIdempotentElem_mul_of_mul_self (gDrazinInverse_mul_self a)).one_sub

/-- $a^\pi$ commutes with $a$. -/
theorem commute_gDrazinSpectralIdempotent (a : A) :
    Commute a (gDrazinSpectralIdempotent a) := by
  rw [gDrazinSpectralIdempotent_def]
  exact (Commute.one_right a).sub_right ((Commute.refl a).mul_right (commute_gDrazinInverse a))

/-- If $y$ commutes with $a$, then $a^\pi$ commutes with $y$. -/
theorem commute_gDrazinSpectralIdempotent_of_commute {a y : A} (hy : Commute a y) :
    Commute (gDrazinSpectralIdempotent a) y := by
  by_cases ha : IsGDrazinInvertible a
  · rw [gDrazinSpectralIdempotent_def]
    exact (Commute.one_left y).sub_left (hy.mul_left (ha.commute_gDrazinInverse_of_commute hy))
  · rw [gDrazinSpectralIdempotent_def, gDrazinInverse_eq_zero_of_not_isGDrazinInvertible ha,
      mul_zero, sub_zero]
    exact Commute.one_left y

@[simp] theorem gDrazinSpectralIdempotent_mul_gDrazinInverse (a : A) :
    gDrazinSpectralIdempotent a * gDrazinInverse a = 0 := by
  rw [gDrazinSpectralIdempotent_def, sub_mul, one_mul, (commute_gDrazinInverse a).eq,
    gDrazinInverse_mul_self, sub_self]

@[simp] theorem gDrazinInverse_mul_gDrazinSpectralIdempotent (a : A) :
    gDrazinInverse a * gDrazinSpectralIdempotent a = 0 := by
  rw [gDrazinSpectralIdempotent_def, mul_sub, mul_one, ← mul_assoc,
    gDrazinInverse_mul_self, sub_self]

theorem gDrazinSpectralIdempotent_eq_one_of_not_isGDrazinInvertible {a : A}
    (ha : ¬ IsGDrazinInvertible a) : gDrazinSpectralIdempotent a = 1 := by
  rw [gDrazinSpectralIdempotent_def, gDrazinInverse_eq_zero_of_not_isGDrazinInvertible ha,
    mul_zero, sub_zero]

/-- For $a \in A^d$, $a a^\pi$ is quasinilpotent. -/
theorem IsGDrazinInvertible.isQuasinilpotent_mul_gDrazinSpectralIdempotent {a : A}
    (ha : IsGDrazinInvertible a) : IsQuasinilpotent (a * gDrazinSpectralIdempotent a) := by
  have h := ha.isGDrazinInverseOf_gDrazinInverse
  rw [gDrazinSpectralIdempotent_def, h.mul_one_sub_mul_eq]
  exact h.2.2

/-- **Koliha's unit-plus-spectral-idempotent criterion (forward direction)**: for $a \in A^d$,
$a + a^\pi$ is a unit in $A$. -/
theorem IsGDrazinInvertible.isUnit_add_gDrazinSpectralIdempotent [CompleteSpace A] {a : A}
    (ha : IsGDrazinInvertible a) : IsUnit (a + gDrazinSpectralIdempotent a) := by
  let p := gDrazinSpectralIdempotent a
  let x := gDrazinInverse a
  have hp : IsIdempotentElem p := isIdempotentElem_gDrazinSpectralIdempotent a
  have hcp : Commute a p := commute_gDrazinSpectralIdempotent a
  have hqn : IsQuasinilpotent (a * p) := ha.isQuasinilpotent_mul_gDrazinSpectralIdempotent
  have hu1 : IsUnit (1 + a * p) := by
    simpa [sub_neg_eq_add] using hqn.neg.isUnit_one_sub
  let w : A := (↑hu1.unit⁻¹ : A)
  have hw_mul : (1 + a * p) * w = 1 := hu1.unit.mul_inv
  have hmul_w : w * (1 + a * p) = 1 := hu1.unit.inv_mul
  have hw_comm_p : Commute w p := by
    have hcomm : (1 + a * p) * p = p * (1 + a * p) := by
      calc (1 + a * p) * p = p + a * p * p := by noncomm_ring
        _ = p + p * a * p := by rw [hcp.eq]
        _ = p * (1 + a * p) := by noncomm_ring
    calc w * p = w * (p * 1) := by rw [mul_one]
      _ = w * (p * ((1 + a * p) * w)) := by rw [hw_mul]
      _ = w * ((p * (1 + a * p)) * w) := by simp only [mul_assoc]
      _ = w * (((1 + a * p) * p) * w) := by rw [hcomm]
      _ = (w * (1 + a * p)) * (p * w) := by simp only [mul_assoc]
      _ = p * w := by rw [hmul_w, one_mul]
  refine ⟨⟨a + p, x + w * p, ?_, ?_⟩, rfl⟩
  · have hpp : p * p = p := hp.eq
    calc (a + p) * (x + w * p)
          = a * x + (a * (w * p) + p * x + p * (w * p)) := by noncomm_ring
        _ = a * x + (a * (w * p) + 0 + w * (p * p)) := by
            rw [gDrazinSpectralIdempotent_mul_gDrazinInverse, ← mul_assoc p w p,
              ← hw_comm_p.eq, mul_assoc w p p]
        _ = a * x + (a * (p * (w * p)) + w * p) := by
            rw [add_zero, ← mul_assoc p w p, ← hw_comm_p.eq, mul_assoc w p p, hpp]
        _ = a * x + ((1 + a * p) * w) * p := by noncomm_ring
        _ = a * x + p := by rw [hw_mul, one_mul]
        _ = 1 := add_sub_cancel _ _
  · have hpp : p * p = p := hp.eq
    calc (x + w * p) * (a + p)
          = x * a + (x * p + w * (p * a) + w * (p * p)) := by noncomm_ring
        _ = a * x + (0 + w * (a * p) + w * p) := by
            rw [(commute_gDrazinInverse a).eq, gDrazinInverse_mul_gDrazinSpectralIdempotent,
              ← hcp.eq, hpp]
        _ = a * x + (w * (a * (p * p)) + w * p) := by rw [zero_add, hpp]
        _ = a * x + (w * (1 + a * p)) * p := by noncomm_ring
        _ = a * x + p := by rw [hmul_w, one_mul]
        _ = 1 := add_sub_cancel _ _

/-- **Koliha's unit-plus-spectral-idempotent criterion (converse)**: if $p = p^2$ commutes with $a$,
$a p$ is quasinilpotent, and $a + p \in A^\times$, then $a \in A^d$. -/
theorem isGDrazinInvertible_of_isUnit_add {a p : A} (hp : IsIdempotentElem p)
    (hcp : Commute a p) (hqn : IsQuasinilpotent (a * p)) (hu : IsUnit (a + p)) :
    IsGDrazinInvertible a := by
  let u : A := (↑hu.unit⁻¹ : A)
  have hu_mul : (a + p) * u = 1 := hu.unit.mul_inv
  have hmul_u : u * (a + p) = 1 := hu.unit.inv_mul
  have hu_comm_a : Commute u a := by
    have hcomm : (a + p) * a = a * (a + p) := ((Commute.refl a).add_left hcp.symm).eq
    calc u * a = u * (a * 1) := by rw [mul_one]
      _ = u * (a * ((a + p) * u)) := by rw [hu_mul]
      _ = u * ((a * (a + p)) * u) := by simp only [mul_assoc]
      _ = u * (((a + p) * a) * u) := by rw [hcomm]
      _ = (u * (a + p)) * (a * u) := by simp only [mul_assoc]
      _ = a * u := by rw [hmul_u, one_mul]
  let x : A := u * (1 - p)
  have hax : a * x = 1 - p := by
    have h1 : (a + p) * (1 - p) = a * (1 - p) := by
      calc (a + p) * (1 - p) = a * (1 - p) + (p - p * p) := by noncomm_ring
        _ = a * (1 - p) := by rw [hp.eq, sub_self, add_zero]
    calc a * x = u * (a * (1 - p)) := by dsimp [x]; rw [← mul_assoc, ← hu_comm_a.eq, mul_assoc]
      _ = u * ((a + p) * (1 - p)) := by rw [h1]
      _ = (u * (a + p)) * (1 - p) := by rw [mul_assoc]
      _ = 1 - p := by rw [hmul_u, one_mul]
  refine ⟨x, hu_comm_a.symm.mul_right ((Commute.one_right a).sub_right hcp), ?_, ?_⟩
  · calc x * a * x = x * (a * x) := by rw [mul_assoc]
      _ = u * ((1 - p) * (1 - p)) := by dsimp [x]; rw [hax, mul_assoc]
      _ = u * (1 - p) := by rw [hp.one_sub.eq]
      _ = x := rfl
  · have hdef : a - a ^ 2 * x = a * p := by
      calc a - a ^ 2 * x = a - a * (a * x) := by rw [sq, mul_assoc]
        _ = a - a * (1 - p) := by rw [hax]
        _ = a * p := by noncomm_ring
    rwa [hdef]

/-- **Cline's witness transfer**: if $x$ is a generalized Drazin inverse of $a b$, then
$b x^2 a$ is a generalized Drazin inverse of $b a$. -/
theorem IsGDrazinInverseOf.mul_swap {a b x : A} (hx : IsGDrazinInverseOf (a * b) x) :
    IsGDrazinInverseOf (b * a) (b * x ^ 2 * a) := by
  let v := b * x ^ 2 * a
  have hcomm : Commute (b * a) v := by
    calc (b * a) * v = b * ((a * b) * x) * (x * a) := by
          dsimp [v]; simp only [sq, mul_assoc]
      _ = b * (x * (a * b)) * (x * a) := by rw [hx.1.eq]
      _ = b * x * ((a * b) * x) * a := by simp only [mul_assoc]
      _ = b * x * (x * (a * b)) * a := by rw [hx.1.eq]
      _ = v * (b * a) := by dsimp [v]; simp only [sq, mul_assoc]
  have hvmul : v * (b * a) * v = v := by
    calc v * (b * a) * v
        = b * x * ((x * (a * b)) * ((a * b) * x)) * x * a := by
          dsimp [v]; simp only [sq, mul_assoc]
      _ = b * x * ((x * (a * b)) * (x * (a * b))) * x * a := by rw [hx.1.eq]
      _ = b * x * ((x * (a * b) * x) * (a * b)) * x * a := by simp only [mul_assoc]
      _ = b * x * (x * (a * b)) * x * a := by rw [hx.2.1]
      _ = b * x * (x * (a * b) * x) * a := by simp only [mul_assoc]
      _ = v := by rw [hx.2.1]; dsimp [v]; simp only [sq, mul_assoc]
  have hdef : b * a - (b * a) ^ 2 * v = b * (1 - (a * b) * x) * a := by
    have h1 : (b * a) ^ 2 * v = b * ((a * b) * ((a * b) * x) * x) * a := by
      dsimp [v]; simp only [sq, mul_assoc]
    have h2 : (a * b) * ((a * b) * x) * x = (a * b) * (x * (a * b) * x) := by
      rw [hx.1.eq]; simp only [mul_assoc]
    rw [h1, h2, hx.2.1]
    noncomm_ring
  have hpow : ∀ m : ℕ, (b * a - (b * a) ^ 2 * v) ^ (m + 2) =
      b * (a * b - (a * b) ^ 2 * x) ^ (m + 1) * a := by
    intro m
    induction m with
    | zero =>
      rw [zero_add, pow_two, pow_one, hdef]
      have hxm : x * (a * b - (a * b) ^ 2 * x) = 0 := by
        calc x * (a * b - (a * b) ^ 2 * x)
            = x * (a * b) - x * ((a * b) * ((a * b) * x)) := by noncomm_ring
          _ = x * (a * b) - (x * (a * b) * x) * (a * b) := by
              rw [hx.1.eq]; simp only [mul_assoc]
          _ = 0 := by rw [hx.2.1, sub_self]
      have h1 : (1 - a * b * x) * (a * b - (a * b) ^ 2 * x) = a * b - (a * b) ^ 2 * x := by
        calc (1 - a * b * x) * (a * b - (a * b) ^ 2 * x)
            = (a * b - (a * b) ^ 2 * x) - a * b * (x * (a * b - (a * b) ^ 2 * x)) := by
              noncomm_ring
          _ = a * b - (a * b) ^ 2 * x := by
              rw [hxm, mul_zero, sub_zero]
      calc b * (1 - a * b * x) * a * (b * (1 - a * b * x) * a)
          = b * ((1 - a * b * x) * ((a * b) * (1 - a * b * x))) * a := by simp only [mul_assoc]
        _ = b * ((1 - a * b * x) * (a * b - (a * b) ^ 2 * x)) * a := by
            rw [hx.mul_one_sub_mul_eq]
        _ = b * (a * b - (a * b) ^ 2 * x) * a := by rw [h1]
    | succ m ih =>
      rw [pow_succ, ih, hdef]
      calc b * (a * b - (a * b) ^ 2 * x) ^ (m + 1) * a * (b * (1 - a * b * x) * a)
          = b * (a * b - (a * b) ^ 2 * x) ^ (m + 1) * ((a * b) * (1 - a * b * x)) * a := by
            simp only [mul_assoc]
        _ = b * (a * b - (a * b) ^ 2 * x) ^ (m + 1) * (a * b - (a * b) ^ 2 * x) * a := by
            rw [hx.mul_one_sub_mul_eq]
        _ = b * ((a * b - (a * b) ^ 2 * x) ^ (m + 1) * (a * b - (a * b) ^ 2 * x)) * a := by
            simp only [mul_assoc]
        _ = b * (a * b - (a * b) ^ 2 * x) ^ (m + 2) * a := by
            rw [← pow_succ]
  have hqn : IsQuasinilpotent (b * a - (b * a) ^ 2 * v) := by
    refine isQuasinilpotent_of_eventually_norm_pow_succ_le hx.2.2 (C := ‖b‖ * ‖a‖) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 1 m, show m + 1 + 1 = m + 2 by ring, hpow m]
    calc ‖b * (a * b - (a * b) ^ 2 * x) ^ (m + 1) * a‖
        ≤ ‖b‖ * ‖(a * b - (a * b) ^ 2 * x) ^ (m + 1)‖ * ‖a‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg a))
      _ = ‖b‖ * ‖a‖ * ‖(a * b - (a * b) ^ 2 * x) ^ (m + 1)‖ := by ring
  exact ⟨hcomm, hvmul, hqn⟩

/-- **Cline's formula**: if $a b \in A^d$, then $b a \in A^d$. -/
theorem IsGDrazinInvertible.mul_swap {a b : A} (hab : IsGDrazinInvertible (a * b)) :
    IsGDrazinInvertible (b * a) :=
  ⟨_, hab.isGDrazinInverseOf_gDrazinInverse.mul_swap⟩

/-- **Cline's equivalence**: $a b$ is generalized Drazin invertible iff $b a$ is. -/
theorem isGDrazinInvertible_mul_comm (a b : A) :
    IsGDrazinInvertible (a * b) ↔ IsGDrazinInvertible (b * a) :=
  ⟨IsGDrazinInvertible.mul_swap, IsGDrazinInvertible.mul_swap⟩

/-- **Cline's inverse formula**: if $a b \in A^d$, then $(b a)^d = b ((a b)^d)^2 a$. -/
theorem gDrazinInverse_mul_swap {a b : A} (hab : IsGDrazinInvertible (a * b)) :
    gDrazinInverse (b * a) = b * gDrazinInverse (a * b) ^ 2 * a :=
  hab.isGDrazinInverseOf_gDrazinInverse.mul_swap.eq_gDrazinInverse.symm

/-- **Square characterization (converse)**: if $a^2 \in A^d$, then $a \in A^d$. -/
theorem isGDrazinInvertible_of_sq {a : A} (ha2 : IsGDrazinInvertible (a ^ 2)) :
    IsGDrazinInvertible a := by
  let z := gDrazinInverse (a ^ 2)
  have hz := ha2.isGDrazinInverseOf_gDrazinInverse
  have haz : Commute a z := (hz.commute_of_commute (Commute.self_pow a 2).symm).symm
  let x := a * z
  have hcomm : Commute a x := (Commute.refl a).mul_right haz
  have hxax : x * a * x = x := by
    calc x * a * x = a * (z * (a * a) * z) := by dsimp [x]; simp only [mul_assoc]
      _ = a * (z * a ^ 2 * z) := by rw [← sq]
      _ = a * z := by rw [hz.2.1]
  have hsq : (a - a ^ 2 * x) ^ 2 = a ^ 2 - (a ^ 2) ^ 2 * z := by
    have h1 : a - a ^ 2 * x = a * (1 - a ^ 2 * z) := by
      dsimp [x]; simp only [sq, mul_assoc]; noncomm_ring
    have hcomm1 : Commute a (1 - a ^ 2 * z) :=
      (Commute.one_right a).sub_right ((Commute.self_pow a 2).mul_right haz)
    have hidem : IsIdempotentElem (1 - a ^ 2 * z) := hz.isIdempotentElem_one_sub_mul
    have hsq_idem : (1 - a ^ 2 * z) ^ 2 = 1 - a ^ 2 * z := by rw [sq]; exact hidem.eq
    rw [h1, hcomm1.mul_pow, hsq_idem, ← hz.mul_one_sub_mul_eq]
  exact ⟨x, hcomm, hxax, isQuasinilpotent_of_sq (hsq ▸ hz.2.2)⟩

/-- **Square characterization (forward)**: if $a \in A^d$, then $a^2 \in A^d$. -/
theorem IsGDrazinInvertible.pow_two {a : A} (ha : IsGDrazinInvertible a) :
    IsGDrazinInvertible (a ^ 2) := by
  let x := gDrazinInverse a
  have hx := ha.isGDrazinInverseOf_gDrazinInverse
  refine ⟨x ^ 2, hx.1.pow_pow 2 2, ?_, ?_⟩
  · calc x ^ 2 * a ^ 2 * x ^ 2
        = x * ((x * a) * (a * x)) * x := by simp only [sq, mul_assoc]
      _ = x * ((a * x) * (a * x)) * x := by rw [← hx.1.eq]
      _ = (x * a * x) * (a * x * x) := by simp only [mul_assoc]
      _ = x * (a * x * x) := by rw [hx.2.1]
      _ = (x * a * x) * x := by simp only [← mul_assoc]
      _ = x ^ 2 := by rw [hx.2.1, sq]
  · have hdef : a ^ 2 - (a ^ 2) ^ 2 * x ^ 2 = (a - a ^ 2 * x) ^ 2 := by
      have h1 : (a ^ 2) ^ 2 * x ^ 2 = a ^ 2 * (a ^ 2 * x ^ 2) := by simp only [sq, mul_assoc]
      have h2 : a ^ 2 * x ^ 2 = a * x :=
        pow_mul_pow_eq_mul_of_commute_of_mul_self hx.1 hx.2.1 (by norm_num)
      have h3 : (a - a ^ 2 * x) ^ 2 = a ^ 2 * (1 - a * x) := by
        rw [hx.sub_sq_mul_pow_eq (by norm_num)]
      rw [h1, h2, h3, mul_sub, mul_one]
    rw [hdef]
    exact hx.2.2.pow (by norm_num)

/-- $a^2$ is generalized Drazin invertible iff $a$ is generalized Drazin invertible. -/
theorem isGDrazinInvertible_sq_iff (a : A) :
    IsGDrazinInvertible (a ^ 2) ↔ IsGDrazinInvertible a :=
  ⟨isGDrazinInvertible_of_sq, IsGDrazinInvertible.pow_two⟩


end CompleteNormedRing

section Witnesses

/-- In $\mathbb{C}$, $0$ is generalized Drazin invertible with inverse $0$. -/
theorem isGDrazinInvertible_zero_complex : IsGDrazinInvertible (0 : ℂ) :=
  isGDrazinInvertible_zero

/-- In $\mathbb{C}$, $1$ is generalized Drazin invertible with inverse $1$. -/
theorem isGDrazinInvertible_one_complex : IsGDrazinInvertible (1 : ℂ) :=
  isGDrazinInvertible_one

/-- The complex shear operator on $\mathbb{C} \times \mathbb{C}$ is generalized Drazin invertible
with inverse $0$. -/
theorem isGDrazinInvertible_complexShear :
    IsGDrazinInvertible ContinuousLinearMap.complexShear :=
  ContinuousLinearMap.isGeneralizedDrazinInvertible_iff_isGDrazinInvertible.mp
    ContinuousLinearMap.isGeneralizedDrazinInvertible_complexShear

/-- The reciprocal diagonal operator on $\ell^\infty(\mathbb{N}, \mathbb{C})$ is not generalized
Drazin invertible. -/
theorem not_isGDrazinInvertible_reciprocalDiag :
    ¬ IsGDrazinInvertible ContinuousLinearMap.reciprocalDiag := by
  rw [← ContinuousLinearMap.isGeneralizedDrazinInvertible_iff_isGDrazinInvertible]
  exact ContinuousLinearMap.not_isGeneralizedDrazinInvertible_reciprocalDiag

end Witnesses

