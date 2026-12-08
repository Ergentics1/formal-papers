/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.FieldTheory.FunctionField.Place.Existence
public import TauCeti.FieldTheory.FunctionField.Place.Filtration
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber
public import TauCeti.GroupTheory.FiniteAbelian.Duality

/-!
# Ray Class Groups for Global Function Fields

This module develops foundational algebraic and counting results for ray class groups of global
function fields without exact-constant-field hypotheses:

1. Elementary complex root-of-unity and character identities (`complexHasEnoughRootsOfUnity`,
   `norm_char_eq_one`, `norm_one_sub_mul_ge`, `one_sub_pow_le_one_sub_pow`, `prod_char_one_sub`,
   `sum_char_eq_zero_of_ne_one`).
2. Large-degree Riemann–Roch over an arbitrary constant field (`exists_forall_dim_eq_degree_sub`).
3. Ray class groups `RayCl hF S m hm` for a finite set of places `S` and positive modulus `m`,
   finiteness of the degree-zero ray class group (`finite_ker_rayDeg`), and the exact constant
   count of effective divisors in large-degree ray classes when `S` is nonempty
   (`natCard_rayEffSet_eq`).
-/

open TauCeti.AlgebraicGeometry Filter Topology
open scoped BigOperators WithZero

namespace TauCeti.FunctionField

public section

/-! ### Elementary complex and finite abelian character lemmas -/

section ComplexChar

/-- The complex numbers have enough `n`-th roots of unity for every positive `n`. -/
theorem complexHasEnoughRootsOfUnity (n : ℕ) [NeZero n] :
    HasEnoughRootsOfUnity ℂ n :=
  HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity n).ge

/-- Every character of a finite commutative group into `ℂˣ` takes values of norm `1`. -/
theorem norm_char_eq_one {G : Type*} [CommGroup G] [Finite G] (χ : G →* ℂˣ) (g : G) :
    ‖((χ g : ℂˣ) : ℂ)‖ = 1 := by
  have _ : Fintype G := Fintype.ofFinite G
  have hpow : (((χ g : ℂˣ) : ℂ)) ^ Nat.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, Nat.card_eq_fintype_card, pow_card_eq_one,
      map_one, Units.val_one]
  have hnorm : ‖((χ g : ℂˣ) : ℂ)‖ ^ Nat.card G = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Nat.card G := Nat.card_pos
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hpos.ne').mp (hnorm.trans (one_pow _).symm)

/-- If `‖ζ‖ = 1` and `ζ ≠ 1`, then `‖1 - r * ζ‖` is uniformly bounded away from `0` for all
`r ≥ 0`. -/
theorem norm_one_sub_mul_ge {ζ : ℂ} (hnorm : ‖ζ‖ = 1) (hne : ζ ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 ≤ r → c ≤ ‖(1 : ℂ) - (r : ℂ) * ζ‖ := by
  have hsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq ζ
    rw [hnorm, one_pow, Complex.normSq_apply] at h
    nlinarith
  by_cases hre : ζ.re ≤ 0
  · refine ⟨1, zero_lt_one, fun r hr ↦ ?_⟩
    have h1 : (1 : ℝ) ≤ ((1 : ℂ) - (r : ℂ) * ζ).re := by
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      nlinarith
    exact h1.trans (Complex.re_le_norm _)
  · push Not at hre
    have him : ζ.im ≠ 0 := by
      intro h0
      have hre1 : ζ.re = 1 := by nlinarith
      exact hne (Complex.ext hre1 h0)
    refine ⟨|ζ.im|, abs_pos.mpr him, fun r _ ↦ ?_⟩
    have hnormsq : ‖(1 : ℂ) - (r : ℂ) * ζ‖ ^ 2 = (r - ζ.re) ^ 2 + ζ.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
        add_zero, zero_sub]
      calc (1 - r * ζ.re) * (1 - r * ζ.re) + -(r * ζ.im) * -(r * ζ.im)
          = 1 - 2 * r * ζ.re + r ^ 2 * (ζ.re ^ 2 + ζ.im ^ 2) := by ring
        _ = (r - ζ.re) ^ 2 + (1 - ζ.re ^ 2) := by rw [hsq]; ring
        _ = (r - ζ.re) ^ 2 + ζ.im ^ 2 := by linarith [hsq]
    have hle : |ζ.im| ^ 2 ≤ ‖(1 : ℂ) - (r : ℂ) * ζ‖ ^ 2 := by
      rw [hnormsq, sq_abs]
      nlinarith [sq_nonneg (r - ζ.re)]
    nlinarith [sq_nonneg (‖(1 : ℂ) - (r : ℂ) * ζ‖ - |ζ.im|), norm_nonneg ((1 : ℂ) - (r : ℂ) * ζ),
      abs_nonneg ζ.im]

/-- Elementary real inequality `(1 - x)^k ≤ 1 - x^k` for `0 ≤ x ≤ 1` and `1 ≤ k`. -/
theorem one_sub_pow_le_one_sub_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    (1 - x) ^ k ≤ 1 - x ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp
    · have hm : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have ihm := ih hm
      have hxpow : x ^ (m + 1) ≤ 1 := pow_le_one₀ hx0 hx1
      have h1 : (1 - x) ^ (m + 1 + 1) = (1 - x) * (1 - x) ^ (m + 1) := by ring
      have h2 : (1 - x) * (1 - x) ^ (m + 1) ≤ (1 - x) * (1 - x ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left ihm (by linarith)
      have h3 : (1 - x) * (1 - x ^ (m + 1)) ≤ 1 - x ^ (m + 1 + 1) := by
        have hxpow0 : 0 ≤ x ^ (m + 1) := pow_nonneg hx0 _
        have hxpow1 : x ^ (m + 1 + 1) = x * x ^ (m + 1) := pow_succ' x (m + 1)
        nlinarith
      linarith

/-- Factorization `∏_{i < d} (1 - ζ^i z) = 1 - z^d` for a primitive `d`-th root of unity `ζ`. -/
theorem prod_fin_one_sub_primitiveRoot {d : ℕ} (hd : 0 < d) (z : ℂ) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ d) :
    ∏ i : Fin d, ((1 : ℂ) - ζ ^ (i : ℕ) * z) = 1 - z ^ d := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [hd.ne']
  · open scoped _root_.Polynomial in
    have hp_monic : (_root_.Polynomial.X ^ d - 1 : ℂ[X]).Monic :=
      _root_.Polynomial.monic_X_pow_sub_C 1 hd.ne'
    have hq_monic :
        (∏ i : Fin d, (_root_.Polynomial.X - _root_.Polynomial.C (ζ ^ (i : ℕ))) : ℂ[X]).Monic :=
      _root_.Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ _root_.Polynomial.monic_X_sub_C _
    have hdeg_p : (_root_.Polynomial.X ^ d - 1 : ℂ[X]).natDegree = d := by
      rw [← _root_.Polynomial.C_1 (R := ℂ)]
      exact _root_.Polynomial.natDegree_X_pow_sub_C (R := ℂ) (n := d) (a := (1 : ℂ))
    have hdeg_q :
        (∏ i : Fin d, (_root_.Polynomial.X - _root_.Polynomial.C (ζ ^ (i : ℕ))) : ℂ[X]).natDegree =
          d := by
      rw [_root_.Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ _root_.Polynomial.monic_X_sub_C _]
      simp only [_root_.Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    have hdvd :
        (∏ i : Fin d, (_root_.Polynomial.X - _root_.Polynomial.C (ζ ^ (i : ℕ))) : ℂ[X]) ∣
          (_root_.Polynomial.X ^ d - 1 : ℂ[X]) := by
      refine Finset.prod_dvd_of_coprime ?_ fun i _ ↦ ?_
      · intro i _ j _ hij
        refine _root_.Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
        refine IsUnit.mk0 _ (sub_ne_zero.mpr fun heq ↦ hij (Fin.ext ?_))
        exact hζ.injOn_pow (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt) heq
      · rw [_root_.Polynomial.dvd_iff_isRoot, _root_.Polynomial.IsRoot.def,
          _root_.Polynomial.eval_sub, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_X,
          _root_.Polynomial.eval_one, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow,
          sub_self]
    have heq :
        (∏ i : Fin d, (_root_.Polynomial.X - _root_.Polynomial.C (ζ ^ (i : ℕ))) : ℂ[X]) =
          _root_.Polynomial.X ^ d - 1 :=
      (_root_.Polynomial.eq_of_monic_of_dvd_of_natDegree_le hq_monic hp_monic hdvd (by omega)).symm
    have heval := congrArg (_root_.Polynomial.eval z⁻¹) heq
    simp only [_root_.Polynomial.eval_prod, _root_.Polynomial.eval_sub, _root_.Polynomial.eval_X,
      _root_.Polynomial.eval_C, _root_.Polynomial.eval_pow, _root_.Polynomial.eval_one] at heval
    have hmul := congrArg (fun w : ℂ ↦ z ^ d * w) heval
    have hlhs : z ^ d * ∏ i : Fin d, (z⁻¹ - ζ ^ (i : ℕ)) =
        ∏ i : Fin d, ((1 : ℂ) - ζ ^ (i : ℕ) * z) := by
      have hzd : z ^ d = ∏ _i : Fin d, z := by simp
      rw [hzd, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      field_simp [hz]
    have hrhs : z ^ d * ((z⁻¹) ^ d - 1) = 1 - z ^ d := by
      rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hz, one_pow]
    rw [hlhs, hrhs] at hmul
    exact hmul

/-- Character product identity `∏_{χ : G →* ℂˣ} (1 - χ(g) z) = (1 - z^{ord(g)})^{|G|/ord(g)}`. -/
theorem prod_char_one_sub {G : Type*} [CommGroup G] [Fintype G] (g : G) (z : ℂ) :
    let _ : Fintype (G →* ℂˣ) := Fintype.ofFinite _
    ∏ χ : G →* ℂˣ, ((1 : ℂ) - ((χ g : ℂˣ) : ℂ) * z) =
      (1 - z ^ orderOf g) ^ (Fintype.card G / orderOf g) := by
  classical
  let _ : Fintype (G →* ℂˣ) := Fintype.ofFinite _
  dsimp only
  have hexp_pos : 0 < Monoid.exponent G := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have _ : NeZero (Monoid.exponent G) := ⟨hexp_pos.ne'⟩
  have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
    complexHasEnoughRootsOfUnity (Monoid.exponent G)
  let H : Subgroup G := Subgroup.zpowers g
  have hHcard : Nat.card H = orderOf g := Nat.card_zpowers g
  have hord_pos : 0 < orderOf g := orderOf_pos g
  have hindex : Nat.card (G ⧸ H) = Fintype.card G / orderOf g := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    rw [hHcard, Nat.card_eq_fintype_card] at hlag
    exact Nat.eq_div_of_mul_eq_left hord_pos.ne' hlag.symm
  have _ : Fintype (H →* ℂˣ) := Fintype.ofFinite _
  let res : (G →* ℂˣ) →* (H →* ℂˣ) := MonoidHom.domRestrictHom H ℂˣ
  have hsurj : Function.Surjective res := MonoidHom.domRestrict_surjective ℂ H
  have hker : Nat.card res.ker = Nat.card (G ⧸ H) := CommGroup.card_domRestrictHom_ker ℂ H
  have hsplit : ∏ χ : G →* ℂˣ, ((1 : ℂ) - ((χ g : ℂˣ) : ℂ) * z) =
      (∏ ψ : H →* ℂˣ, ((1 : ℂ) - ((ψ ⟨g, Subgroup.mem_zpowers g⟩ : ℂˣ) : ℂ) * z)) ^
        Nat.card (G ⧸ H) := by
    rw [← Finset.prod_pow, ← Fintype.prod_fiberwise res
      (fun χ : G →* ℂˣ ↦ (1 : ℂ) - ((χ g : ℂˣ) : ℂ) * z)]
    refine Finset.prod_congr rfl fun ψ _ ↦ ?_
    obtain ⟨χ₀, hχ₀⟩ := hsurj ψ
    let eFib : res.ker ≃ {χ : G →* ℂˣ // res χ = ψ} :=
      { toFun := fun k ↦ ⟨k.1 * χ₀, by rw [map_mul, MonoidHom.mem_ker.mp k.2, one_mul, hχ₀]⟩
        invFun := fun χ ↦ ⟨χ.1 * χ₀⁻¹, by simp [map_mul, χ.2, hχ₀]⟩
        left_inv := fun k ↦ Subtype.ext (by simp)
        right_inv := fun χ ↦ Subtype.ext (by simp) }
    have hconst : ∀ χ : {χ : G →* ℂˣ // res χ = ψ},
        ((1 : ℂ) - ((χ.1 g : ℂˣ) : ℂ) * z) =
          ((1 : ℂ) - ((ψ ⟨g, Subgroup.mem_zpowers g⟩ : ℂˣ) : ℂ) * z) := by
      intro χ
      have hg : χ.1 g = ψ ⟨g, Subgroup.mem_zpowers g⟩ :=
        congrArg (fun f : H →* ℂˣ ↦ f ⟨g, Subgroup.mem_zpowers g⟩) χ.2
      rw [hg]
    simp only [hconst, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.card_congr eFib, hker]
  rw [hsplit, hindex]
  congr 1
  set d := orderOf g
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / d)) d :=
    Complex.isPrimitiveRoot_exp d hord_pos.ne'
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hζu : IsUnit ζ := IsUnit.mk0 ζ (Complex.exp_ne_zero _)
  let ζu : ℂˣ := hζu.unit
  have hζu_pow : ζu ^ d = 1 := Units.ext (by simpa [ζu] using hζ.pow_eq_one)
  have hζ_mul (i : Fin d) (k : ℤ) : (ζu ^ (i : ℕ)) ^ ((d : ℤ) * k) = 1 := by
    rw [zpow_mul, zpow_natCast, ← pow_mul, mul_comm (i : ℕ) d, pow_mul, hζu_pow,
      one_pow, one_zpow]
  let expH (x : H) : ℤ := (Subgroup.mem_zpowers_iff.mp x.2).choose
  have hexpH (x : H) : g ^ expH x = x.1 := (Subgroup.mem_zpowers_iff.mp x.2).choose_spec
  let mkChar : Fin d → (H →* ℂˣ) := fun i ↦
    { toFun := fun x ↦ (ζu ^ (i : ℕ)) ^ expH x
      map_one' := by
        have hdvd : (d : ℤ) ∣ expH 1 := orderOf_dvd_iff_zpow_eq_one.mpr (hexpH 1)
        obtain ⟨k, hk⟩ := hdvd
        rw [hk, hζ_mul]
      map_mul' := fun x y ↦ by
        have hdvd : (d : ℤ) ∣ (expH (x * y) - (expH x + expH y)) := by
          rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, zpow_add, hexpH x, hexpH y, hexpH (x * y)]
          simp
        obtain ⟨k, hk⟩ := hdvd
        have hsum : expH (x * y) = expH x + expH y + (d : ℤ) * k := by omega
        rw [hsum, zpow_add, zpow_add, hζ_mul, mul_one] }
  have hmk_g (i : Fin d) : ((mkChar i ⟨g, Subgroup.mem_zpowers g⟩ : ℂˣ) : ℂ) = ζ ^ (i : ℕ) := by
    have hdvd : (d : ℤ) ∣ (expH ⟨g, Subgroup.mem_zpowers g⟩ - 1) := by
      rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, zpow_one, hexpH, mul_inv_cancel]
    obtain ⟨k, hk⟩ := hdvd
    have h1 : expH ⟨g, Subgroup.mem_zpowers g⟩ = 1 + (d : ℤ) * k := by omega
    change (((ζu ^ (i : ℕ)) ^ expH ⟨g, Subgroup.mem_zpowers g⟩ : ℂˣ) : ℂ) = ζ ^ (i : ℕ)
    rw [h1, zpow_add, zpow_one, hζ_mul, mul_one]
    simp [ζu]
  have hmk_inj : Function.Injective mkChar := by
    intro i j hij
    have hval := congrArg (fun ψ : H →* ℂˣ ↦ ((ψ ⟨g, Subgroup.mem_zpowers g⟩ : ℂˣ) : ℂ)) hij
    rw [hmk_g i, hmk_g j] at hval
    exact Fin.ext (hζ.injOn_pow (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt) hval)
  have hcard_dual : Fintype.card (H →* ℂˣ) = d := by
    have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent H) :=
      HasEnoughRootsOfUnity.of_dvd ℂ (Monoid.exponent_submonoid_dvd H.toSubmonoid)
    rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity H ℂ, hHcard]
  have hmk_bij : Function.Bijective mkChar :=
    (Fintype.bijective_iff_injective_and_card mkChar).mpr
      ⟨hmk_inj, by rw [Fintype.card_fin, hcard_dual]⟩
  rw [← Fintype.prod_equiv (Equiv.ofBijective mkChar hmk_bij)
    (fun i : Fin d ↦ (1 : ℂ) - ζ ^ (i : ℕ) * z)
    (fun ψ : H →* ℂˣ ↦ (1 : ℂ) - ((ψ ⟨g, Subgroup.mem_zpowers g⟩ : ℂˣ) : ℂ) * z)
    (fun i ↦ by rw [Equiv.ofBijective_apply, hmk_g i])]
  exact prod_fin_one_sub_primitiveRoot hord_pos z hζ

/-- Orthogonality: the sum of a nontrivial character over a finite commutative group vanishes. -/
theorem sum_char_eq_zero_of_ne_one {G : Type*} [CommGroup G] [Fintype G]
    (χ : G →* ℂˣ) (hχ : χ ≠ 1) :
    ∑ g : G, ((χ g : ℂˣ) : ℂ) = 0 := by
  have hex : ∃ a : G, ((χ a : ℂˣ) : ℂ) ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hχ (MonoidHom.ext fun g ↦ Units.ext (hall g))
  obtain ⟨a, ha⟩ := hex
  have hmul : ((χ a : ℂˣ) : ℂ) * ∑ g : G, ((χ g : ℂˣ) : ℂ) = ∑ g : G, ((χ g : ℂˣ) : ℂ) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun g ↦ ?_
    simp [map_mul]
  have hzero : (((χ a : ℂˣ) : ℂ) - 1) * ∑ g : G, ((χ g : ℂˣ) : ℂ) = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ha)

end ComplexChar

/-! ### Large-degree Riemann–Roch over an arbitrary constant field -/

section LargeDegreeRR

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- For every algebraic function field `F / k` (with no exact-constant-field assumption),
there exist integers `γ₀, d₀` such that `dim_k L(D) = deg D - γ₀` whenever `deg D ≥ d₀`. -/
theorem exists_forall_dim_eq_degree_sub (hF : IsFunctionField k F) :
    ∃ γ₀ d₀ : ℤ, ∀ D : Divisor k F, d₀ ≤ Divisor.degree D →
      (Divisor.dim D : ℤ) = Divisor.degree D - γ₀ := by
  let S : Set ℤ := Set.range fun D : Divisor k F ↦ Divisor.degree D - (Divisor.dim D : ℤ)
  have hne : S.Nonempty := ⟨_, 0, rfl⟩
  have hbdd : BddAbove S := Divisor.bddAbove_range_degree_sub_dim hF
  obtain ⟨γ₀, hγ₀mem, hγ₀max⟩ := Int.exists_greatest_of_bdd hbdd hne
  obtain ⟨A, hA⟩ := hγ₀mem
  dsimp only at hA
  refine ⟨γ₀, Divisor.degree A + γ₀ + 1, fun D hD ↦ ?_⟩
  have hle : Divisor.degree D - (Divisor.dim D : ℤ) ≤ γ₀ := hγ₀max _ ⟨D, rfl⟩
  have hle_sub : Divisor.degree (D - A) - (Divisor.dim (D - A) : ℤ) ≤ γ₀ :=
    hγ₀max _ ⟨D - A, rfl⟩
  have hdim_pos : 1 ≤ Divisor.dim (D - A) := by
    rw [Divisor.degree_sub] at hle_sub
    omega
  have hne_bot : riemannRochSpace (D - A) ≠ ⊥ :=
    (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF (D - A)).mp hdim_pos
  have hge := Divisor.dim_sub_degree_le_of_riemannRochSpace_ne_bot hF hne_bot
  omega

end LargeDegreeRR

/-! ### Ray class groups and exact effective divisor counting -/

section RayClassGroup

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Divisors of `F / k` supported away from a finite set of places `S`. -/
@[expose] def divAway (S : Finset (Place k F)) : AddSubgroup (Divisor k F) where
  carrier := {D : Divisor k F | ∀ P ∈ S, D.coeff P = 0}
  zero_mem' _ _ := rfl
  add_mem' {A B} hA hB P hP := by rw [WeilDivisor.coeff_add, hA P hP, hB P hP, add_zero]
  neg_mem' {A} hA P hP := by rw [WeilDivisor.coeff_neg, hA P hP, neg_zero]

/-- The modulus divisor `∑_{P ∈ S} m(P) · P`. -/
@[expose] noncomputable def rayModulus (S : Finset (Place k F)) (m : Place k F → ℕ) : Divisor k F :=
  ∑ P ∈ S, (m P : ℤ) • WeilDivisor.ofPoint P

theorem coeff_rayModulus [DecidableEq (Place k F)] (S : Finset (Place k F)) (m : Place k F → ℕ)
    (P : Place k F) :
    (rayModulus S m).coeff P = if P ∈ S then (m P : ℤ) else 0 := by
  induction S using Finset.induction_on with
  | empty => simp [rayModulus, WeilDivisor.coeff_zero]
  | insert Q s hQs ih =>
    rw [rayModulus, Finset.sum_insert hQs, WeilDivisor.coeff_add, WeilDivisor.coeff_zsmul]
    change (m Q : ℤ) * (WeilDivisor.ofPoint Q).coeff P + (rayModulus s m).coeff P = _
    rw [ih]
    by_cases hPQ : P = Q
    · subst hPQ
      simp only [WeilDivisor.coeff_ofPoint_self, hQs, ↓reduceIte, Finset.mem_insert_self,
        mul_one, add_zero]
    · rw [WeilDivisor.coeff_ofPoint_of_ne hPQ, mul_zero, zero_add]
      simp [Finset.mem_insert, hPQ]

theorem degree_rayModulus (S : Finset (Place k F)) (m : Place k F → ℕ) :
    Divisor.degree (rayModulus S m) = ∑ P ∈ S, (m P : ℤ) * (P.degree : ℤ) := by
  rw [rayModulus, map_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Divisor.degree_zsmul, Divisor.degree_ofPoint]

private theorem ord_eq_zero_of_sub_one_mem_filtration_one {P : Place k F} {x : F}
    (hx : x - 1 ∈ P.filtration 1) : P.ord x = 0 := by
  have hvlt : P.valuation (x - 1) < 1 := P.mem_filtration_one_iff.mp hx
  have hvx : P.valuation x = 1 := by
    have hadd : x = 1 + (x - 1) := by ring
    rw [hadd, P.valuation.map_one_add_of_lt hvlt]
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hvx
  have h := P.valuation_eq_exp_neg_ord hx0
  rw [hvx, ← WithZero.exp_zero] at h
  have h0 := WithZero.exp_injective h
  omega

private theorem mem_integers_of_sub_one_mem_filtration_one {P : Place k F} {x : F}
    (hx : x - 1 ∈ P.filtration 1) : x ∈ P.integers :=
  P.mem_integers_iff_ord_nonneg.mpr (by rw [ord_eq_zero_of_sub_one_mem_filtration_one hx])

private theorem inv_mem_integers_of_sub_one_mem_filtration_one {P : Place k F} {x : Fˣ}
    (hx : (x : F) - 1 ∈ P.filtration 1) : ((x⁻¹ : Fˣ) : F) ∈ P.integers := by
  refine P.mem_integers_iff_ord_nonneg.mpr ?_
  rw [Units.val_inv_eq_inv_val, P.ord_inv, ord_eq_zero_of_sub_one_mem_filtration_one hx, neg_zero]

/-- The subgroup of ray-principal divisors `(x)` with `x ≡ 1 (mod m(P))` for all `P ∈ S`. -/
@[expose] noncomputable def rayPrincipalSubgroup (hF : IsFunctionField k F)
    (S : Finset (Place k F)) (m : Place k F → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P) :
    AddSubgroup (divAway S) where
  carrier := {D : divAway S |
    ∃ x : Fˣ, (D : Divisor k F) = Divisor.principal hF x ∧
      ∀ P ∈ S, (x : F) - 1 ∈ P.filtration (m P)}
  zero_mem' := ⟨1, (Divisor.principal_one hF).symm, fun P _ ↦ by simp⟩
  add_mem' := by
    rintro D₁ D₂ ⟨x, hxD, hx⟩ ⟨y, hyD, hy⟩
    refine ⟨x * y, ?_, fun P hP ↦ ?_⟩
    · change (D₁ : Divisor k F) + D₂ = Divisor.principal hF (x * y)
      rw [hxD, hyD, Divisor.principal_mul]
    · have h1 : (x : F) - 1 ∈ P.filtration 1 :=
        P.filtration_antitone (by exact_mod_cast hm P hP) (hx P hP)
      have hy1 : (y : F) - 1 ∈ P.filtration 1 :=
        P.filtration_antitone (by exact_mod_cast hm P hP) (hy P hP)
      have hy0 : (y : F) ∈ P.filtration 0 :=
        P.mem_filtration_zero_iff.mpr (mem_integers_of_sub_one_mem_filtration_one hy1)
      have hmul : ((x : F) - 1) * (y : F) ∈ P.filtration (m P) := by
        simpa only [add_zero] using P.mul_mem_filtration (hx P hP) hy0
      have hident : ((x * y : Fˣ) : F) - 1 = ((x : F) - 1) * (y : F) + ((y : F) - 1) := by
        push_cast; ring
      rw [hident]
      exact (P.filtration (m P)).add_mem hmul (hy P hP)
  neg_mem' := by
    rintro D ⟨x, hxD, hx⟩
    refine ⟨x⁻¹, ?_, fun P hP ↦ ?_⟩
    · change -(D : Divisor k F) = Divisor.principal hF x⁻¹
      rw [hxD, Divisor.principal_inv]
    · have h1 : (x : F) - 1 ∈ P.filtration 1 :=
        P.filtration_antitone (by exact_mod_cast hm P hP) (hx P hP)
      have hinv0 : ((x⁻¹ : Fˣ) : F) ∈ P.filtration 0 :=
        P.mem_filtration_zero_iff.mpr (inv_mem_integers_of_sub_one_mem_filtration_one h1)
      have hmul : ((x⁻¹ : Fˣ) : F) * ((x : F) - 1) ∈ P.filtration (m P) := by
        simpa only [zero_add] using P.mul_mem_filtration hinv0 (hx P hP)
      have hident : ((x⁻¹ : Fˣ) : F) - 1 = -(((x⁻¹ : Fˣ) : F) * ((x : F) - 1)) := by
        rw [Units.val_inv_eq_inv_val]
        have hx0 : (x : F) ≠ 0 := x.ne_zero
        field_simp [hx0]
        ring
      rw [hident]
      exact (P.filtration (m P)).neg_mem hmul

/-- The ray class group `RayCl hF S m hm = Div_S(F) / P_{S, m}(F)`. -/
abbrev RayCl (hF : IsFunctionField k F) (S : Finset (Place k F))
    (m : Place k F → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P) : Type _ :=
  divAway S ⧸ rayPrincipalSubgroup hF S m hm

/-- The degree homomorphism `RayCl hF S m hm →+ ℤ`. -/
noncomputable def rayDeg (hF : IsFunctionField k F) (S : Finset (Place k F))
    (m : Place k F → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P) : RayCl hF S m hm →+ ℤ :=
  QuotientAddGroup.lift (rayPrincipalSubgroup hF S m hm)
    (Divisor.degree.comp (divAway S).subtype) (by
      rintro D ⟨x, hxD, _⟩
      change Divisor.degree (D : Divisor k F) = 0
      rw [hxD, Divisor.degree_principal])

@[simp]
theorem rayDeg_mk (hF : IsFunctionField k F) (S : Finset (Place k F))
    (m : Place k F → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P) (D : divAway S) :
    rayDeg hF S m hm (QuotientAddGroup.mk D) = Divisor.degree D.1 :=
  QuotientAddGroup.lift_mk _ _ D

/-- The prime divisor class of a place `P ∉ S` in `RayCl hF S m hm`. -/
@[expose] noncomputable def divAwayOfPoint (S : Finset (Place k F)) (P : Place k F) (hP : P ∉ S) :
    divAway S :=
  ⟨WeilDivisor.ofPoint P, fun _ hQ ↦
    WeilDivisor.coeff_ofPoint_of_ne fun h ↦ hP (h ▸ hQ)⟩

@[simp]
theorem coe_divAwayOfPoint (S : Finset (Place k F)) (P : Place k F) (hP : P ∉ S) :
    (divAwayOfPoint S P hP : Divisor k F) = WeilDivisor.ofPoint P := rfl

/-- The prime divisor class of a place `P ∉ S` in `Multiplicative (RayCl hF S m hm)`. -/
@[expose] noncomputable def rayPlaceClass (hF : IsFunctionField k F) (S : Finset (Place k F))
    (m : Place k F → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P) (P : Place k F) (hP : P ∉ S) :
    Multiplicative (RayCl hF S m hm) :=
  Multiplicative.ofAdd (QuotientAddGroup.mk (divAwayOfPoint S P hP))

/-- Over a finite constant field `k`, the degree-zero ray class group `ker(rayDeg)` is finite. -/
theorem finite_ker_rayDeg (hF : IsFunctionField k F) [Finite k] (S : Finset (Place k F))
    (m : Place k F → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P) :
    Finite (rayDeg hF S m hm).ker := by
  let toCl : RayCl hF S m hm →+ (Place.orderSystem hF).ClassGroup :=
    QuotientAddGroup.lift (rayPrincipalSubgroup hF S m hm)
      ((Place.orderSystem hF).divisorClass.comp (divAway S).subtype) (by
        rintro D ⟨x, hxD, _⟩
        change (Place.orderSystem hF).divisorClass (D : Divisor k F) = 0
        rw [hxD]
        exact (Divisor.divisorClass_eq_zero_iff hF).mpr ⟨x, rfl⟩)
  have hdeg_toCl (c : RayCl hF S m hm) : Divisor.degreeClass hF (toCl c) = rayDeg hF S m hm c := by
    induction c using QuotientAddGroup.induction_on with | H D =>
      exact Divisor.degreeClass_divisorClass hF D.1
  let f : (rayDeg hF S m hm).ker →+ (Divisor.degreeClass hF).ker :=
    (toCl.comp (rayDeg hF S m hm).ker.subtype).codRestrict _ fun c ↦ by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, hdeg_toCl]
      exact c.2
  have _ : Finite (Divisor.degreeClass hF).ker := Divisor.finite_ker_degreeClass hF
  have _ (P : S) : Finite (↥(P.1.filtration 0) ⧸
      (P.1.filtration (m P.1)).submoduleOf (P.1.filtration 0)) := by
    have _ : Module.Finite k P.1.ResidueField := P.1.finiteDimensional_residueField hF
    have _ : FiniteDimensional k
        (↥(P.1.filtration 0) ⧸ (P.1.filtration (m P.1)).submoduleOf (P.1.filtration 0)) :=
      Place.finiteDimensional_quotient_filtration P.1 0 (m P.1)
    exact Module.finite_of_finite k
  let Q := ∀ P : S, ↥(P.1.filtration 0) ⧸ (P.1.filtration (m P.1)).submoduleOf (P.1.filtration 0)
  have _ : Finite Q := inferInstance
  have hker_fin : Finite f.ker := by
    have hrep : ∀ c : f.ker, ∃ (x : Fˣ) (hx : ∀ P ∈ S, P.ord (x : F) = 0),
        QuotientAddGroup.mk ⟨Divisor.principal hF x, fun P hP ↦ by
          rw [Divisor.coeff_principal]; exact hx P hP⟩ = (c.1 : RayCl hF S m hm) := by
      rintro ⟨⟨c, hc0⟩, hfc⟩
      induction c using QuotientAddGroup.induction_on with | H D =>
        have hcl0 : (Place.orderSystem hF).divisorClass D.1 = 0 := congrArg Subtype.val hfc
        obtain ⟨x, hx⟩ := (Divisor.divisorClass_eq_zero_iff hF).mp hcl0
        have hord : ∀ P ∈ S, P.ord (x : F) = 0 := fun P hP ↦ by
          rw [← Divisor.coeff_principal hF x P, hx]
          exact D.2 P hP
        exact ⟨x, hord, congrArg QuotientAddGroup.mk (Subtype.ext hx)⟩
    let φ : f.ker → Q := fun c P ↦
      let x := Classical.choose (hrep c)
      Submodule.Quotient.mk ⟨(x : F), P.1.mem_filtration_zero_iff.mpr
        (P.1.mem_integers_iff_ord_nonneg.mpr
          (by rw [(Classical.choose_spec (hrep c)).choose P.1 P.2]))⟩
    refine Finite.of_injective φ fun c₁ c₂ hφ ↦ ?_
    set x₁ := Classical.choose (hrep c₁)
    set x₂ := Classical.choose (hrep c₂)
    have hspec₁ := Classical.choose_spec (hrep c₁)
    have hspec₂ := Classical.choose_spec (hrep c₂)
    have hord₁ : ∀ P ∈ S, P.ord (x₁ : F) = 0 := hspec₁.choose
    have hord₂ : ∀ P ∈ S, P.ord (x₂ : F) = 0 := hspec₂.choose
    have hmk₁ : QuotientAddGroup.mk ⟨Divisor.principal hF x₁, fun P hP ↦ by
        rw [Divisor.coeff_principal]; exact hord₁ P hP⟩ = (c₁.1 : RayCl hF S m hm) :=
      hspec₁.choose_spec
    have hmk₂ : QuotientAddGroup.mk ⟨Divisor.principal hF x₂, fun P hP ↦ by
        rw [Divisor.coeff_principal]; exact hord₂ P hP⟩ = (c₂.1 : RayCl hF S m hm) :=
      hspec₂.choose_spec
    have hdiff : ∀ P ∈ S, ((x₁⁻¹ * x₂ : Fˣ) : F) - 1 ∈ P.filtration (m P) := by
      intro P hP
      have hq := congrFun hφ ⟨P, hP⟩
      dsimp only [φ] at hq
      rw [Submodule.Quotient.eq] at hq
      have hsub : (x₂ : F) - (x₁ : F) ∈ P.filtration (m P) := by
        simpa [neg_sub] using (P.filtration (m P)).neg_mem hq
      have hinv1 : ((x₁⁻¹ : Fˣ) : F) ∈ P.filtration 0 :=
        P.mem_filtration_zero_iff.mpr (P.mem_integers_iff_ord_nonneg.mpr
          (by rw [Units.val_inv_eq_inv_val, P.ord_inv, hord₁ P hP, neg_zero]))
      have hmul : ((x₁⁻¹ : Fˣ) : F) * ((x₂ : F) - (x₁ : F)) ∈ P.filtration (m P) := by
        simpa only [zero_add] using P.mul_mem_filtration hinv1 hsub
      have hident : ((x₁⁻¹ * x₂ : Fˣ) : F) - 1 = ((x₁⁻¹ : Fˣ) : F) * ((x₂ : F) - (x₁ : F)) := by
        rw [Units.val_mul, Units.val_inv_eq_inv_val]
        have hx10 : (x₁ : F) ≠ 0 := x₁.ne_zero
        field_simp [hx10]
      rw [hident]
      exact hmul
    apply Subtype.ext
    apply Subtype.ext
    rw [← hmk₁, ← hmk₂, QuotientAddGroup.eq]
    refine ⟨x₁⁻¹ * x₂, ?_, hdiff⟩
    change -Divisor.principal hF x₁ + Divisor.principal hF x₂ = Divisor.principal hF (x₁⁻¹ * x₂)
    rw [Divisor.principal_mul, Divisor.principal_inv]
  have hquot_fin : Finite ((rayDeg hF S m hm).ker ⧸ f.ker) :=
    Finite.of_injective _ (QuotientAddGroup.kerLift_injective f)
  have _ : Finite f.ker := hker_fin
  have _ : Finite ((rayDeg hF S m hm).ker ⧸ f.ker) := hquot_fin
  let ψ : ((rayDeg hF S m hm).ker ⧸ f.ker) × f.ker → (rayDeg hF S m hm).ker :=
    fun p ↦ p.1.out + p.2.1
  refine Finite.of_surjective ψ fun a ↦ ?_
  let q : (rayDeg hF S m hm).ker ⧸ f.ker := QuotientAddGroup.mk a
  have hmem : a - q.out ∈ f.ker := by
    have hq : QuotientAddGroup.mk q.out = QuotientAddGroup.mk a := QuotientAddGroup.out_eq' q
    have h := QuotientAddGroup.eq.mp hq
    rwa [sub_eq_add_neg, add_comm]
  exact ⟨(q, ⟨a - q.out, hmem⟩), add_sub_cancel q.out a⟩

/-- The set of effective divisors supported away from `S` in a given ray class `c`. -/
@[expose] def rayEffSet (hF : IsFunctionField k F) (S : Finset (Place k F))
    (m : Place k F → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P) (c : RayCl hF S m hm) : Set (divAway S) :=
  {D : divAway S | 0 ≤ (D : Divisor k F) ∧ QuotientAddGroup.mk D = c}

/-- Exact cardinality of effective divisors in any large-degree ray class `c` when `S` is
nonempty and `m P ≥ 1` on `S`: `#(rayEffSet c) = |k| ^ (deg c - deg M - γ₀)`. -/
theorem natCard_rayEffSet_eq (hF : IsFunctionField k F) [Finite k] {S : Finset (Place k F)}
    (hS : S.Nonempty) (m : Place k F → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P) {γ₀ d₀ : ℤ}
    (hRR : ∀ D : Divisor k F, d₀ ≤ Divisor.degree D →
      (Divisor.dim D : ℤ) = Divisor.degree D - γ₀)
    {c : RayCl hF S m hm} (hc : d₀ + Divisor.degree (rayModulus S m) ≤ rayDeg hF S m hm c) :
    Nat.card (rayEffSet hF S m hm c) =
      Nat.card k ^ (rayDeg hF S m hm c - Divisor.degree (rayModulus S m) - γ₀).toNat := by
  classical
  obtain ⟨Dc, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hdeg_c : rayDeg hF S m hm (QuotientAddGroup.mk Dc) = Divisor.degree Dc.1 :=
    rayDeg_mk hF S m hm Dc
  rw [hdeg_c] at hc ⊢
  let M : Divisor k F := rayModulus S m
  have hM_nonneg : 0 ≤ M := by
    refine (WeilDivisor.nonneg_iff M).mpr fun P ↦ ?_
    rw [coeff_rayModulus]
    split_ifs <;> positivity
  have hdegM_nonneg : 0 ≤ Divisor.degree M := Divisor.degree_nonneg hM_nonneg
  have hdim_Dc : (Divisor.dim Dc.1 : ℤ) = Divisor.degree Dc.1 - γ₀ :=
    hRR Dc.1 (by linarith)
  have hdim_DcM : (Divisor.dim (Dc.1 - M) : ℤ) = Divisor.degree Dc.1 - Divisor.degree M - γ₀ := by
    have h := hRR (Dc.1 - M) (by rw [Divisor.degree_sub]; linarith)
    rwa [Divisor.degree_sub] at h
  let Q := ∀ P : S, ↥(P.1.filtration 0) ⧸ (P.1.filtration (m P.1)).submoduleOf (P.1.filtration 0)
  have hmem_filt0 (f : riemannRochSpace Dc.1) (P : S) : (f : F) ∈ P.1.filtration 0 := by
    have hf := (mem_riemannRochSpace_iff (D := Dc.1) (f := (f : F))).mp f.2 P.1
    rw [Dc.2 P.1 P.2] at hf
    simpa [Place.mem_filtration_iff] using hf
  let ev : riemannRochSpace Dc.1 →ₗ[k] Q :=
    { toFun := fun f P ↦ Submodule.Quotient.mk ⟨(f : F), hmem_filt0 f P⟩
      map_add' := fun x y ↦ funext fun P ↦ by
        change Submodule.Quotient.mk
          ((⟨(x : F), hmem_filt0 x P⟩ : P.1.filtration 0) + ⟨(y : F), hmem_filt0 y P⟩) = _
        rw [Submodule.Quotient.mk_add]
        rfl
      map_smul' := fun c x ↦ funext fun P ↦ by
        change Submodule.Quotient.mk
          (c • (⟨(x : F), hmem_filt0 x P⟩ : P.1.filtration 0)) = _
        rw [Submodule.Quotient.mk_smul]
        rfl }
  have hker_ev : LinearMap.ker ev =
      (riemannRochSpace (Dc.1 - M)).submoduleOf (riemannRochSpace Dc.1) := by
    ext f
    rw [LinearMap.mem_ker, Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype,
      mem_riemannRochSpace_iff]
    constructor
    · intro hfev P
      by_cases hPS : P ∈ S
      · have hq := congrFun hfev ⟨P, hPS⟩
        change Submodule.Quotient.mk
          (⟨(f : F), hmem_filt0 f ⟨P, hPS⟩⟩ : P.filtration 0) = 0 at hq
        rw [Submodule.Quotient.mk_eq_zero] at hq
        have hfm : (f : F) ∈ P.filtration (m P) := hq
        simp only [M, WeilDivisor.coeff_sub, Dc.2 P hPS, coeff_rayModulus, hPS, ↓reduceIte,
          zero_sub]
        exact P.mem_filtration_iff.mp hfm
      · simp only [M, WeilDivisor.coeff_sub, coeff_rayModulus, hPS, ↓reduceIte, sub_zero]
        exact mem_riemannRochSpace_iff.mp f.2 P
    · intro hf
      funext P
      change Submodule.Quotient.mk (⟨(f : F), hmem_filt0 f P⟩ : P.1.filtration 0) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      change (f : F) ∈ P.1.filtration (m P.1)
      have hP := hf P.1
      simp only [M, WeilDivisor.coeff_sub, Dc.2 P.1 P.2, coeff_rayModulus, P.2, ↓reduceIte,
        zero_sub] at hP
      exact P.1.mem_filtration_iff.mpr hP
  have _ : FiniteDimensional k (riemannRochSpace Dc.1) :=
    finiteDimensional_riemannRochSpace hF Dc.1
  have _ : FiniteDimensional k (riemannRochSpace (Dc.1 - M)) :=
    finiteDimensional_riemannRochSpace hF (Dc.1 - M)
  have _ (P : S) : Module.Finite k P.1.ResidueField := P.1.finiteDimensional_residueField hF
  have _ (P : S) : FiniteDimensional k
      (↥(P.1.filtration 0) ⧸ (P.1.filtration (m P.1)).submoduleOf (P.1.filtration 0)) :=
    Place.finiteDimensional_quotient_filtration P.1 0 (m P.1)
  have _ : FiniteDimensional k Q := inferInstance
  have hsub_le : riemannRochSpace (Dc.1 - M) ≤ riemannRochSpace Dc.1 :=
    riemannRochSpace_mono (sub_le_self Dc.1 hM_nonneg)
  have hker_finrank : Module.finrank k (LinearMap.ker ev) = Divisor.dim (Dc.1 - M) := by
    rw [hker_ev, Divisor.dim_def]
    exact (Submodule.submoduleOfEquivOfLe hsub_le).finrank_eq
  have hQ_finrank : (Module.finrank k Q : ℤ) = Divisor.degree M := by
    rw [Module.finrank_pi_fintype, Nat.cast_sum, degree_rayModulus, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    have hfr := Place.finrank_quotient_filtration_add P.1 0 (m P.1)
    rw [zero_add] at hfr
    rw [hfr, Nat.cast_mul]
  have hev_surj : Function.Surjective ev := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    have hrn := LinearMap.finrank_range_add_finrank_ker ev
    rw [hker_finrank] at hrn
    have hdim1 : Module.finrank k (riemannRochSpace Dc.1) = Divisor.dim Dc.1 :=
      (Divisor.dim_def Dc.1).symm
    omega
  let ones : Q := fun P ↦ Submodule.Quotient.mk ⟨1, P.1.mem_filtration_zero_iff.mpr (one_mem _)⟩
  obtain ⟨f₀, hf₀⟩ := hev_surj ones
  let fiber : Set (riemannRochSpace Dc.1) := {f | ev f = ones}
  have _ : Fintype k := Fintype.ofFinite k
  have _ : Finite (LinearMap.ker ev) := Module.finite_of_finite k
  have _ : Fintype (LinearMap.ker ev) := Fintype.ofFinite _
  have hfiber_card : Nat.card fiber =
      Nat.card k ^ (Divisor.degree Dc.1 - Divisor.degree M - γ₀).toNat := by
    let eKer : LinearMap.ker ev ≃ fiber :=
      { toFun := fun v ↦ ⟨f₀ + v.1, by
          change ev (f₀ + v.1) = ones
          rw [map_add, hf₀, LinearMap.mem_ker.mp v.2, add_zero]⟩
        invFun := fun f ↦ ⟨f.1 - f₀, by
          rw [LinearMap.mem_ker, map_sub, f.2, hf₀, sub_self]⟩
        left_inv := fun v ↦ Subtype.ext (add_sub_cancel_left f₀ v.1)
        right_inv := fun f ↦ Subtype.ext (add_sub_cancel f₀ f.1) }
    rw [← Nat.card_congr eKer, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := k),
      hker_finrank, ← Nat.card_eq_fintype_card]
    congr 1
    omega
  have hne_zero (f : fiber) : (f.1 : F) ≠ 0 := by
    obtain ⟨P, hPS⟩ := hS
    have hq := congrFun f.2 ⟨P, hPS⟩
    change Submodule.Quotient.mk (⟨(f.1 : F), hmem_filt0 f.1 ⟨P, hPS⟩⟩ : P.filtration 0) =
      Submodule.Quotient.mk ⟨1, P.mem_filtration_zero_iff.mpr (one_mem _)⟩ at hq
    rw [Submodule.Quotient.eq] at hq
    have hf1 : (f.1 : F) - 1 ∈ P.filtration 1 :=
      P.filtration_antitone (by exact_mod_cast hm P hPS) hq
    intro h0
    rw [h0, zero_sub] at hf1
    have hlt := P.mem_filtration_one_iff.mp hf1
    simp at hlt
  have hsub1 (f : fiber) (P : Place k F) (hPS : P ∈ S) : (f.1 : F) - 1 ∈ P.filtration (m P) := by
    have hq := congrFun f.2 ⟨P, hPS⟩
    change Submodule.Quotient.mk (⟨(f.1 : F), hmem_filt0 f.1 ⟨P, hPS⟩⟩ : P.filtration 0) =
      Submodule.Quotient.mk ⟨1, P.mem_filtration_zero_iff.mpr (one_mem _)⟩ at hq
    rw [Submodule.Quotient.eq] at hq
    exact hq
  let Φ : fiber → rayEffSet hF S m hm (QuotientAddGroup.mk Dc) := fun f ↦
    let u : Fˣ := Units.mk0 (f.1 : F) (hne_zero f)
    let D : divAway S := ⟨Divisor.principal hF u + Dc.1, fun P hPS ↦ by
      rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Dc.2 P hPS, add_zero]
      exact ord_eq_zero_of_sub_one_mem_filtration_one
        (P.filtration_antitone (by exact_mod_cast hm P hPS) (hsub1 f P hPS))⟩
    ⟨D, by
      refine ⟨(WeilDivisor.nonneg_iff _).mpr fun P ↦ ?_, ?_⟩
      · rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0]
        have hord := (mem_riemannRochSpace_iff_neg_le_ord (hne_zero f)).mp f.1.2 P
        omega
      · rw [QuotientAddGroup.eq]
        refine ⟨u⁻¹, ?_, fun P hPS ↦ ?_⟩
        · change -(Divisor.principal hF u + Dc.1) + Dc.1 = Divisor.principal hF u⁻¹
          rw [Divisor.principal_inv]
          abel
        · have h1 : (f.1 : F) - 1 ∈ P.filtration 1 :=
            P.filtration_antitone (by exact_mod_cast hm P hPS) (hsub1 f P hPS)
          have hinv0 : ((u⁻¹ : Fˣ) : F) ∈ P.filtration 0 :=
            P.mem_filtration_zero_iff.mpr (inv_mem_integers_of_sub_one_mem_filtration_one h1)
          have hmul : ((u⁻¹ : Fˣ) : F) * ((u : F) - 1) ∈ P.filtration (m P) := by
            simpa only [zero_add, u, Units.val_mk0] using
              P.mul_mem_filtration hinv0 (hsub1 f P hPS)
          have hident : ((u⁻¹ : Fˣ) : F) - 1 = -(((u⁻¹ : Fˣ) : F) * ((u : F) - 1)) := by
            rw [Units.val_inv_eq_inv_val]
            have hu0 : (u : F) ≠ 0 := u.ne_zero
            field_simp [hu0]
            ring
          rw [hident]
          exact (P.filtration (m P)).neg_mem hmul⟩
  have hΦ_inj : Function.Injective Φ := by
    intro f₁ f₂ hEq
    have hD : Divisor.principal hF (Units.mk0 (f₁.1 : F) (hne_zero f₁)) + Dc.1 =
        Divisor.principal hF (Units.mk0 (f₂.1 : F) (hne_zero f₂)) + Dc.1 :=
      congrArg (fun x ↦ (x.1 : Divisor k F)) hEq
    have hprin := add_right_cancel hD
    let g : F := (f₁.1 : F) / (f₂.1 : F)
    obtain ⟨P₀, hP₀S⟩ := hS
    have hg0 : g - 1 ∈ riemannRochSpace (-WeilDivisor.ofPoint P₀) := by
      rw [mem_riemannRochSpace_iff]
      intro P
      have hord_eq : P.ord (f₁.1 : F) = P.ord (f₂.1 : F) := by
        have h := congrArg (fun E : Divisor k F ↦ E.coeff P) hprin
        simpa [Divisor.coeff_principal] using h
      have hg_int : g ∈ P.filtration 0 := by
        refine P.mem_filtration_zero_iff.mpr (P.mem_integers_iff_ord_nonneg.mpr ?_)
        rw [P.ord_div (hne_zero f₁) (hne_zero f₂), hord_eq, sub_self]
      have hsub_int : g - 1 ∈ P.filtration 0 :=
        (P.filtration 0).sub_mem hg_int (P.mem_filtration_zero_iff.mpr (one_mem _))
      by_cases hPP₀ : P = P₀
      · subst hPP₀
        rw [WeilDivisor.coeff_neg, WeilDivisor.coeff_ofPoint_self]
        have hf1 : (f₁.1 : F) - 1 ∈ P.filtration 1 :=
          P.filtration_antitone (by exact_mod_cast hm P hP₀S) (hsub1 f₁ P hP₀S)
        have hf2 : (f₂.1 : F) - 1 ∈ P.filtration 1 :=
          P.filtration_antitone (by exact_mod_cast hm P hP₀S) (hsub1 f₂ P hP₀S)
        have hinv2 : ((Units.mk0 (f₂.1 : F) (hne_zero f₂))⁻¹ : Fˣ).val ∈ P.filtration 0 :=
          P.mem_filtration_zero_iff.mpr (inv_mem_integers_of_sub_one_mem_filtration_one hf2)
        have hdiff : (f₁.1 : F) - (f₂.1 : F) ∈ P.filtration 1 := by
          have : (f₁.1 : F) - (f₂.1 : F) = ((f₁.1 : F) - 1) - ((f₂.1 : F) - 1) := by ring
          rw [this]
          exact (P.filtration 1).sub_mem hf1 hf2
        have hmul : ((f₂.1 : F))⁻¹ * ((f₁.1 : F) - (f₂.1 : F)) ∈ P.filtration 1 := by
          simpa only [zero_add, Units.val_inv_eq_inv_val, Units.val_mk0] using
            P.mul_mem_filtration hinv2 hdiff
        have hident : g - 1 = ((f₂.1 : F))⁻¹ * ((f₁.1 : F) - (f₂.1 : F)) := by
          dsimp only [g]
          have hf20 := hne_zero f₂
          field_simp [hf20]
        rw [hident]
        exact P.mem_filtration_iff.mp hmul
      · rw [WeilDivisor.coeff_neg, WeilDivisor.coeff_ofPoint_of_ne hPP₀, neg_zero]
        exact P.mem_filtration_iff.mp hsub_int
    have hbot : riemannRochSpace (-WeilDivisor.ofPoint P₀) = ⊥ := by
      refine riemannRochSpace_eq_bot_of_degree_neg hF ?_
      rw [Divisor.degree_neg, Divisor.degree_ofPoint]
      have hpos := P₀.one_le_degree_of_isFunctionField hF
      omega
    rw [hbot, Submodule.mem_bot] at hg0
    have hdiv1 : (f₁.1 : F) / (f₂.1 : F) = 1 := sub_eq_zero.mp hg0
    exact Subtype.ext (Subtype.ext ((div_eq_one_iff_eq (hne_zero f₂)).mp hdiv1))
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨E, hEnonneg, hEclass⟩
    have hsub_mem : E - Dc ∈ rayPrincipalSubgroup hF S m hm := by
      have h := QuotientAddGroup.eq.mp hEclass.symm
      simpa [sub_eq_neg_add] using h
    obtain ⟨x, hxD, hx⟩ := hsub_mem
    have hEeq : (E : Divisor k F) = Divisor.principal hF x + Dc.1 := by
      have h : (E : Divisor k F) - Dc.1 = Divisor.principal hF x := hxD
      exact eq_add_of_sub_eq h
    have hx_mem : (x : F) ∈ riemannRochSpace Dc.1 := by
      rw [mem_riemannRochSpace_iff_neg_le_ord x.ne_zero]
      intro P
      have h0 := (WeilDivisor.nonneg_iff _).mp hEnonneg P
      rw [hEeq, WeilDivisor.coeff_add, Divisor.coeff_principal] at h0
      omega
    refine ⟨⟨⟨(x : F), hx_mem⟩, funext fun P ↦ ?_⟩, ?_⟩
    · change Submodule.Quotient.mk
        (⟨(x : F), hmem_filt0 ⟨(x : F), hx_mem⟩ P⟩ : P.1.filtration 0) =
        Submodule.Quotient.mk ⟨1, P.1.mem_filtration_zero_iff.mpr (one_mem _)⟩
      rw [Submodule.Quotient.eq]
      exact hx P.1 P.2
    · refine Subtype.ext (Subtype.ext ?_)
      change Divisor.principal hF (Units.mk0 (x : F) _) + Dc.1 = E.1
      rw [hEeq]
      congr 1
      exact congrArg (Divisor.principal hF) (Units.ext rfl)
  rw [← Nat.card_congr (Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩), hfiber_card]

end RayClassGroup

end

end TauCeti.FunctionField
