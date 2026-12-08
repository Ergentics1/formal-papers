module

public import PaperLib.FieldTheory.DifferentialGalois.ElementaryExtension
public import PaperLib.FieldTheory.RatFunc.Derivative
public import TauCeti.FieldTheory.RatFunc.Mobius

/-!
# Rational Function Differential Extensions, Riccati Equations, and Cross-Ratio Constants

This module develops three core differential-algebraic tools for one-variable rational function
fields:

1. **Magid's exponential-extension constant lemma
   (`Derivation.exists_deriv_eq_nsmul_mul_of_mem_constantSubfield_expRatFunc`)**: over a
   differential field `(E, D_E)`, if a transcendental extension `F = E(y)` with `D_F(y) = x y`
   (`x ∈ E`) contains a constant outside `E`, then `E` contains a nonzero element `z` satisfying
   `D_E(z) = n x z` for some positive integer `n > 0` (Magid 1994, Example 1.11).
2. **Riccati characterization of linear-fractional constants
   (`Derivation.eq_riccati_of_mobius_const`,
   `Derivation.ratFunc_eq_quadratic_of_aeval_eq_quadratic`)**: if `x` is transcendental over a
   differential field `(M, D_M)` and a non-degenerate Möbius transformation
   `(α x + β) / (γ x + δ)` (`α δ - β γ ≠ 0`) is a constant, then `x' = a₂ x² + a₁ x + a₀` with
   `a₀, a₁, a₂ ∈ M`; moreover, if `x' = f(x)` for a rational function `f ∈ K(X)` over a subfield
   `K ⊆ M`, then `a₀, a₁, a₂ ∈ K` and `f(X) = a₂ X² + a₁ X + a₀`.
3. **Cross-ratio constancy for Riccati equations
   (`Derivation.riccati_crossRatio_deriv_eq_zero`,
   `Derivation.mem_adjoin_of_riccati_crossRatio`)**: any four pairwise distinct solutions
   `x, x₁, x₂, x₃` of a Riccati equation `z' = a₂ z² + a₁ z + a₀` have constant cross-ratio
   `c = ((x - x₂)(x₃ - x₁)) / ((x - x₁)(x₃ - x₂))`, and `x ∈ K(x₁, x₂, x₃, c)`.

## Main declarations

* `Derivation.exists_deriv_eq_nsmul_mul_of_mem_constantSubfield_expRatFunc`
* `Derivation.eq_riccati_of_mobius_const`
* `Derivation.ratFunc_eq_quadratic_of_aeval_eq_quadratic`
* `Derivation.riccati_crossRatio_deriv_eq_zero`
* `Derivation.mem_adjoin_of_riccati_crossRatio`
-/

@[expose] public section

open scoped IntermediateField Polynomial

namespace Derivation

section MagidExponentialConstant

variable {k E F : Type*} [CommRing k] [Field E] [Field F]
  [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F]

private lemma expRatFuncDerivation_unique (D_E : Derivation k E E) (x : E)
    (D_R : Derivation k (RatFunc E) (RatFunc E))
    (hE : ∀ a : E, D_R (RatFunc.C a) = RatFunc.C (D_E a))
    (hX : D_R RatFunc.X = RatFunc.C x * RatFunc.X) :
    D_R = expRatFuncDerivation D_E x := by
  have hpoly : ∀ p : E[X], D_R (algebraMap E[X] (RatFunc E) p) =
      expRatFuncDerivation D_E x (algebraMap E[X] (RatFunc E) p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X]
      simp only [Derivation.leibniz, Derivation.leibniz_pow, hE, hX, expRatFuncDerivation_C,
        expRatFuncDerivation_X, RatFunc.algebraMap_eq_C]
  ext r
  conv_lhs => rw [← r.num_div_denom]
  conv_rhs => rw [← r.num_div_denom]
  simp only [Derivation.leibniz_div, hpoly, smul_eq_mul]

/-- **Magid's exponential-extension constant lemma** (Magid 1994, Example 1.11): over a
differential field `(E, D_E)`, if a simple transcendental extension `F = E(y)` with
`D_F(y) = algebraMap E F x * y` (`x ∈ E`) contains a `D_F`-constant `w ∉ E`, then there exist a
positive integer `n > 0` and a nonzero element `z ∈ E` such that `D_E(z) = n * x * z`. -/
theorem exists_deriv_eq_nsmul_mul_of_mem_constantSubfield_expRatFunc
    {D_E : Derivation k E E} {D_F : Derivation k F F}
    (hEF : ∀ a : E, D_F (algebraMap E F a) = algebraMap E F (D_E a))
    {x : E} {y : F} (hy : Transcendental E y) (hgen : E⟮y⟯ = ⊤)
    (hDy : D_F y = algebraMap E F x * y)
    {w : F} (hw_notMem : w ∉ Set.range (algebraMap E F)) (hw_const : D_F w = 0) :
    ∃ (n : ℕ) (z : E), 0 < n ∧ z ≠ 0 ∧ D_E z = (n : E) * x * z := by
  let e : RatFunc E ≃ₐ[E] F := (RatFunc.algEquivOfTranscendental y hy).trans
    ((IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv)
  have heX : e RatFunc.X = y := by
    simp [e, RatFunc.algEquivOfTranscendental_X]
  let ek : RatFunc E ≃ₐ[k] F := e.restrictScalars k
  let D_R : Derivation k (RatFunc E) (RatFunc E) :=
    PaperLib.DifferentialGalois.conjAlgEquiv ek.symm D_F
  have hD_R_C : ∀ a : E, D_R (RatFunc.C a) = RatFunc.C (D_E a) := fun a ↦ by
    apply e.injective
    have h1 : e (RatFunc.C a) = algebraMap E F a := by
      rw [← RatFunc.algebraMap_eq_C, e.commutes]
    change e (ek.symm (D_F (ek (RatFunc.C a)))) = _
    have h2 : ek (RatFunc.C a) = e (RatFunc.C a) := rfl
    have h3 : e (ek.symm (D_F (e (RatFunc.C a)))) = D_F (e (RatFunc.C a)) :=
      ek.apply_symm_apply _
    rw [h2, h3, h1, hEF, ← RatFunc.algebraMap_eq_C, e.commutes]
  have hD_R_X : D_R RatFunc.X = RatFunc.C x * RatFunc.X := by
    apply e.injective
    have h1 : ek RatFunc.X = y := heX
    have h2 : e (ek.symm (D_F y)) = D_F y := ek.apply_symm_apply _
    change e (ek.symm (D_F (ek RatFunc.X))) = _
    rw [h1, h2, hDy, map_mul, heX, ← RatFunc.algebraMap_eq_C, e.commutes]
  have hD_R_eq : D_R = expRatFuncDerivation D_E x :=
    expRatFuncDerivation_unique D_E x D_R hD_R_C hD_R_X
  let r : RatFunc E := e.symm w
  have hr_const : expRatFuncDerivation D_E x r = 0 := by
    rw [← hD_R_eq]
    change ek.symm (D_F (ek (e.symm w))) = 0
    have h1 : ek (e.symm w) = w := e.apply_symm_apply w
    rw [h1, hw_const, map_zero]
  have hr_ne_C : ∀ c : E, r ≠ RatFunc.C c := by
    intro c hc
    apply hw_notMem
    refine ⟨c, ?_⟩
    have h1 := congrArg e hc
    rw [e.apply_symm_apply, ← RatFunc.algebraMap_eq_C, e.commutes] at h1
    exact h1.symm
  let P : E[X] := r.num
  let Q : E[X] := r.denom
  have hQ0 : Q ≠ 0 := r.denom_ne_zero
  have hQ_monic : Q.Monic := RatFunc.monic_denom r
  have hPQ_cop : IsCoprime P Q := RatFunc.isCoprime_num_denom r
  have hden_ne : algebraMap E[X] (RatFunc E) Q ≠ 0 := RatFunc.algebraMap_ne_zero hQ0
  have hr_frac : expRatFuncDerivation D_E x
      (algebraMap E[X] (RatFunc E) P / algebraMap E[X] (RatFunc E) Q) = 0 := by
    simpa [P, Q, RatFunc.num_div_denom] using hr_const
  simp only [Derivation.leibniz_div, expRatFuncDerivation_algebraMap, smul_eq_mul,
    mul_eq_zero] at hr_frac
  have hnum_zero : algebraMap E[X] (RatFunc E) Q *
      algebraMap E[X] (RatFunc E) (expPolyDerivation D_E x P) -
      algebraMap E[X] (RatFunc E) P *
      algebraMap E[X] (RatFunc E) (expPolyDerivation D_E x Q) = 0 := by
    rcases hr_frac with h | h
    · exfalso
      exact pow_ne_zero 2 (inv_ne_zero hden_ne) h
    · exact h
  have hpoly_rel : expPolyDerivation D_E x P * Q = P * expPolyDerivation D_E x Q := by
    apply RatFunc.algebraMap_injective E
    rw [map_mul, map_mul]
    linear_combination hnum_zero
  have hQ_dvd : Q ∣ expPolyDerivation D_E x Q :=
    hPQ_cop.symm.dvd_of_dvd_mul_left
      ⟨expPolyDerivation D_E x P, hpoly_rel.symm.trans (mul_comm _ Q)⟩
  obtain ⟨S, hQS⟩ := hQ_dvd
  let q : ℕ := Q.natDegree
  have hdeg_DQ : (expPolyDerivation D_E x Q).natDegree ≤ q := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
    rw [coeff_expPolyDerivation, Polynomial.coeff_eq_zero_of_natDegree_lt hm, map_zero, mul_zero,
      add_zero]
  have hS_deg : S.natDegree = 0 := by
    by_cases hS0 : S = 0
    · simp [hS0]
    · have h1 := Polynomial.natDegree_mul hQ0 hS0
      rw [← hQS] at h1
      have h2 : q + S.natDegree ≤ q := h1 ▸ hdeg_DQ
      omega
  have hS_eq_C : S = Polynomial.C ((q : E) * x) := by
    have h1 := Polynomial.eq_C_of_natDegree_eq_zero hS_deg
    have hQq : Q.coeff q = 1 := hQ_monic.leadingCoeff
    have hcoeff_q : (expPolyDerivation D_E x Q).coeff q = (q : E) * x := by
      rw [coeff_expPolyDerivation, hQq, D_E.map_one_eq_zero, zero_add, mul_one]
    have hcoeff_q' : (Q * S).coeff q = S.coeff 0 := by
      rw [h1, mul_comm, Polynomial.coeff_C_mul, hQq, mul_one, Polynomial.coeff_C_zero]
    rw [← hQS, hcoeff_q] at hcoeff_q'
    rw [h1, ← hcoeff_q']
  have hDQ_eq : expPolyDerivation D_E x Q = Polynomial.C ((q : E) * x) * Q := by
    rw [hQS, hS_eq_C, mul_comm]
  have hDP_eq : expPolyDerivation D_E x P = Polynomial.C ((q : E) * x) * P := by
    apply mul_right_cancel₀ hQ0
    rw [hpoly_rel, hDQ_eq]
    ring
  have hP_coeff_ode : ∀ m : ℕ, D_E (P.coeff m) + (m : E) * x * P.coeff m =
      (q : E) * x * P.coeff m := fun m ↦ by
    have h := congrArg (fun p : E[X] ↦ p.coeff m) hDP_eq
    rw [coeff_expPolyDerivation, Polynomial.coeff_C_mul] at h
    exact h
  have hQ_coeff_ode : ∀ m : ℕ, D_E (Q.coeff m) + (m : E) * x * Q.coeff m =
      (q : E) * x * Q.coeff m := fun m ↦ by
    have h := congrArg (fun p : E[X] ↦ p.coeff m) hDQ_eq
    rw [coeff_expPolyDerivation, Polynomial.coeff_C_mul] at h
    exact h
  by_cases hQ_lower : ∃ j < q, Q.coeff j ≠ 0
  · obtain ⟨j, hjq, hj_ne⟩ := hQ_lower
    refine ⟨q - j, Q.coeff j, by omega, hj_ne, ?_⟩
    have h1 := hQ_coeff_ode j
    have hcast : ((q - j : ℕ) : E) = (q : E) - (j : E) := Nat.cast_sub hjq.le
    rw [hcast]
    linear_combination h1
  · push Not at hQ_lower
    have hQ_mon : Q = Polynomial.X ^ q := by
      ext m
      rw [Polynomial.coeff_X_pow]
      by_cases hmq : m = q
      · subst hmq
        simp only [↓reduceIte]
        exact hQ_monic.leadingCoeff
      · simp only [hmq, ↓reduceIte]
        by_cases hlt : m < q
        · exact hQ_lower m hlt
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hP_other : ∃ i : ℕ, i ≠ q ∧ P.coeff i ≠ 0 := by
      by_contra! hP_all
      let cq : E := P.coeff q
      have hP_mon : P = Polynomial.C cq * Polynomial.X ^ q := by
        ext m
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        by_cases hmq : m = q
        · subst hmq; simp [cq]
        · simp [hmq, hP_all m hmq]
      apply hr_ne_C cq
      rw [← r.num_div_denom]
      change algebraMap E[X] (RatFunc E) P / algebraMap E[X] (RatFunc E) Q = RatFunc.C cq
      rw [hP_mon, hQ_mon, map_mul, RatFunc.algebraMap_C]
      have hXq0 : algebraMap E[X] (RatFunc E) (Polynomial.X ^ q) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (pow_ne_zero q Polynomial.X_ne_zero)
      exact mul_div_cancel_right₀ _ hXq0
    obtain ⟨i, hiq, hi_ne⟩ := hP_other
    rcases lt_or_gt_of_ne hiq with hlt | hgt
    · refine ⟨q - i, P.coeff i, by omega, hi_ne, ?_⟩
      have h1 := hP_coeff_ode i
      have hcast : ((q - i : ℕ) : E) = (q : E) - (i : E) := Nat.cast_sub hlt.le
      rw [hcast]
      linear_combination h1
    · refine ⟨i - q, (P.coeff i)⁻¹, by omega, inv_ne_zero hi_ne, ?_⟩
      have h1 := hP_coeff_ode i
      have hcast : ((i - q : ℕ) : E) = (i : E) - (q : E) := Nat.cast_sub hgt.le
      rw [D_E.leibniz_inv, smul_eq_mul, hcast]
      have hode : D_E (P.coeff i) = ((q : E) - (i : E)) * x * P.coeff i := by
        linear_combination h1
      rw [hode]
      field_simp [hi_ne]
      ring

end MagidExponentialConstant

section RiccatiFromMobius

/-- **Riccati equation from a linear-fractional constant**: if `x : E` satisfies
`D_E ((α x + β) / (γ x + δ)) = 0` with `α, β, γ, δ ∈ M` and `α δ - β γ ≠ 0`, then
`D_E x = a₂ x² + a₁ x + a₀` for explicit coefficients `a₀, a₁, a₂ ∈ M`. -/
theorem eq_riccati_of_mobius_const
    {k M E : Type*} [CommRing k] [Field M] [Field E]
    [Algebra k M] [Algebra k E] [Algebra M E]
    {D_M : Derivation k M M} {D_E : Derivation k E E}
    (hME : ∀ a : M, D_E (algebraMap M E a) = algebraMap M E (D_M a))
    {x : E} {α β γ δ : M} (hdet : α * δ - β * γ ≠ 0)
    (hden : algebraMap M E γ * x + algebraMap M E δ ≠ 0)
    (hconst : D_E ((algebraMap M E α * x + algebraMap M E β) /
      (algebraMap M E γ * x + algebraMap M E δ)) = 0) :
    ∃ a₀ a₁ a₂ : M,
      D_E x = algebraMap M E a₂ * x ^ 2 + algebraMap M E a₁ * x + algebraMap M E a₀ := by
  let d := α * δ - β * γ
  refine ⟨(β * D_M δ - D_M β * δ) / d,
    (α * D_M δ + β * D_M γ - D_M α * δ - D_M β * γ) / d,
    (α * D_M γ - D_M α * γ) / d, ?_⟩
  simp only [Derivation.leibniz_div, smul_eq_mul, mul_eq_zero] at hconst
  have hnum : (algebraMap M E γ * x + algebraMap M E δ) *
      D_E (algebraMap M E α * x + algebraMap M E β) -
      (algebraMap M E α * x + algebraMap M E β) *
      D_E (algebraMap M E γ * x + algebraMap M E δ) = 0 := by
    rcases hconst with h | h
    · exfalso; exact pow_ne_zero 2 (inv_ne_zero hden) h
    · exact h
  simp only [map_add, Derivation.leibniz, hME, smul_eq_mul] at hnum
  have hdetE : algebraMap M E d ≠ 0 := (map_ne_zero _).mpr hdet
  have hcoeff : algebraMap M E d * D_E x =
      algebraMap M E (α * D_M γ - D_M α * γ) * x ^ 2 +
      algebraMap M E (α * D_M δ + β * D_M γ - D_M α * δ - D_M β * γ) * x +
      algebraMap M E (β * D_M δ - D_M β * δ) := by
    simp only [d, map_sub, map_add, map_mul]
    linear_combination hnum
  simp only [map_div₀]
  have hd_eq : algebraMap M E d = algebraMap M E (α * δ - β * γ) := rfl
  rw [← hd_eq]
  apply mul_left_cancel₀ hdetE
  calc
    algebraMap M E d * D_E x =
        algebraMap M E (α * D_M γ - D_M α * γ) * x ^ 2 +
        algebraMap M E (α * D_M δ + β * D_M γ - D_M α * δ - D_M β * γ) * x +
        algebraMap M E (β * D_M δ - D_M β * δ) := hcoeff
    _ = algebraMap M E d *
        (algebraMap M E (α * D_M γ - D_M α * γ) / algebraMap M E d * x ^ 2 +
          algebraMap M E (α * D_M δ + β * D_M γ - D_M α * δ - D_M β * γ) / algebraMap M E d * x +
          algebraMap M E (β * D_M δ - D_M β * δ) / algebraMap M E d) := by
      field_simp [hdetE]

/-- If `x : E` is transcendental over `M` and satisfies both `f(x) = a₂ x² + a₁ x + a₀` for a
rational function `f : RatFunc K` over a subfield `K ⊆ M` and `a₀, a₁, a₂ : M`, then
`a₀, a₁, a₂` descend to `K` and `f = C b₂ * X² + C b₁ * X + C b₀`. -/
theorem ratFunc_eq_quadratic_of_aeval_eq_quadratic
    {K M E : Type*} [Field K] [Field M] [Field E]
    [Algebra K M] [Algebra K E] [Algebra M E] [IsScalarTower K M E]
    {x : E} (hx : Transcendental M x) (f : RatFunc K) {a₀ a₁ a₂ : M}
    (hf : Polynomial.aeval x f.num / Polynomial.aeval x f.denom =
      algebraMap M E a₂ * x ^ 2 + algebraMap M E a₁ * x + algebraMap M E a₀) :
    ∃ b₀ b₁ b₂ : K,
      a₀ = algebraMap K M b₀ ∧ a₁ = algebraMap K M b₁ ∧ a₂ = algebraMap K M b₂ ∧
      f = RatFunc.C b₂ * RatFunc.X ^ 2 + RatFunc.C b₁ * RatFunc.X + RatFunc.C b₀ := by
  let eM : RatFunc M →ₐ[M] E :=
    (IntermediateField.val M⟮x⟯).comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom
  have heM_X : eM RatFunc.X = x := by
    simp [eM, RatFunc.algEquivOfTranscendental_X]
  let numM : M[X] := f.num.map (algebraMap K M)
  let denM : M[X] := f.denom.map (algebraMap K M)
  let fM : RatFunc M := algebraMap M[X] (RatFunc M) numM / algebraMap M[X] (RatFunc M) denM
  have heM_fM : eM fM = Polynomial.aeval x f.num / Polynomial.aeval x f.denom := by
    have hmap : ∀ (p : K[X]), eM (algebraMap M[X] (RatFunc M) (p.map (algebraMap K M))) =
        Polynomial.aeval x p := by
      intro p
      induction p using Polynomial.induction_on' with
      | add a b ha hb => simp [map_add, ha, hb]
      | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_C, Polynomial.map_X, map_mul, map_pow, RatFunc.algebraMap_C,
          RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C, map_mul, map_pow, eM.commutes, heM_X,
          ← IsScalarTower.algebraMap_apply K M E, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X]
    rw [show fM = algebraMap M[X] (RatFunc M) numM / algebraMap M[X] (RatFunc M) denM from rfl,
      map_div₀, hmap, hmap]
  let Q_M : M[X] := Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X +
    Polynomial.C a₀
  have hQM_eq : fM = algebraMap M[X] (RatFunc M) Q_M := by
    apply RingHom.injective eM.toRingHom
    change eM fM = eM (algebraMap M[X] (RatFunc M) Q_M)
    rw [heM_fM, hf]
    simp [Q_M, RatFunc.algebraMap_C, RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C,
      heM_X]
  have hdenM_monic : denM.Monic := (RatFunc.monic_denom f).map (algebraMap K M)
  have hdenM_ne : algebraMap M[X] (RatFunc M) denM ≠ 0 :=
    RatFunc.algebraMap_ne_zero hdenM_monic.ne_zero
  have hmul_eq : numM = Q_M * denM := by
    apply RatFunc.algebraMap_injective M
    rw [map_mul]
    exact (div_eq_iff hdenM_ne).mp hQM_eq
  have hcopM : IsCoprime numM denM := by
    simpa [numM, denM] using
      (RatFunc.isCoprime_num_denom f).map (Polynomial.mapRingHom (algebraMap K M))
  have hunit_denM : IsUnit denM := by
    have hdvd : denM ∣ numM := ⟨Q_M, by rw [hmul_eq, mul_comm]⟩
    exact isUnit_of_dvd_one (hcopM.symm.dvd_of_dvd_mul_left (by simpa using hdvd))
  have hdenM_one : denM = 1 :=
    Polynomial.eq_one_of_monic_natDegree_zero hdenM_monic
      (Polynomial.natDegree_eq_zero_of_isUnit hunit_denM)
  have hf_denom : f.denom = 1 := by
    apply Polynomial.map_injective (algebraMap K M) (algebraMap K M).injective
    simpa [denM] using hdenM_one
  have hf_num : f.num.map (algebraMap K M) = Q_M := by
    simpa [numM, hdenM_one] using hmul_eq
  have hb0 : a₀ = algebraMap K M (f.num.coeff 0) := by
    have h := congrArg (fun p : M[X] ↦ p.coeff 0) hf_num
    simpa [Q_M] using h.symm
  have hb1 : a₁ = algebraMap K M (f.num.coeff 1) := by
    have h := congrArg (fun p : M[X] ↦ p.coeff 1) hf_num
    simpa [Q_M] using h.symm
  have hb2 : a₂ = algebraMap K M (f.num.coeff 2) := by
    have h := congrArg (fun p : M[X] ↦ p.coeff 2) hf_num
    simpa [Q_M] using h.symm
  refine ⟨f.num.coeff 0, f.num.coeff 1, f.num.coeff 2, hb0, hb1, hb2, ?_⟩
  have hnum_K : f.num = Polynomial.C (f.num.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (f.num.coeff 1) * Polynomial.X + Polynomial.C (f.num.coeff 0) := by
    apply Polynomial.map_injective (algebraMap K M) (algebraMap K M).injective
    rw [hf_num]
    simp [Q_M, hb0, hb1, hb2]
  conv_lhs => rw [← f.num_div_denom, hf_denom, map_one, div_one, hnum_K]
  simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]

end RiccatiFromMobius

section RiccatiCrossRatio

private lemma riccati_sub_deriv {k E : Type*} [CommRing k] [Field E] [Algebra k E]
    (D_E : Derivation k E E) {A₀ A₁ A₂ u v : E}
    (hu : D_E u = A₂ * u ^ 2 + A₁ * u + A₀)
    (hv : D_E v = A₂ * v ^ 2 + A₁ * v + A₀) :
    D_E (u - v) = (u - v) * (A₂ * (u + v) + A₁) := by
  rw [map_sub, hu, hv]
  ring

/-- **Cross-ratio constancy for Riccati equations**: any four solutions `x, x₁, x₂, x₃` of the same
Riccati equation `z' = A₂ z² + A₁ z + A₀` with `x ≠ x₁` and `x₃ ≠ x₂` have constant cross-ratio
`((x - x₂)(x₃ - x₁)) / ((x - x₁)(x₃ - x₂))`. -/
theorem riccati_crossRatio_deriv_eq_zero {k E : Type*} [CommRing k] [Field E] [Algebra k E]
    (D_E : Derivation k E E) {A₀ A₁ A₂ x x₁ x₂ x₃ : E}
    (hx : D_E x = A₂ * x ^ 2 + A₁ * x + A₀)
    (hx₁ : D_E x₁ = A₂ * x₁ ^ 2 + A₁ * x₁ + A₀)
    (hx₂ : D_E x₂ = A₂ * x₂ ^ 2 + A₁ * x₂ + A₀)
    (hx₃ : D_E x₃ = A₂ * x₃ ^ 2 + A₁ * x₃ + A₀) :
    D_E (((x - x₂) * (x₃ - x₁)) / ((x - x₁) * (x₃ - x₂))) = 0 := by
  let N := (x - x₂) * (x₃ - x₁)
  let M := (x - x₁) * (x₃ - x₂)
  let S := A₂ * (x + x₁ + x₂ + x₃) + 2 * A₁
  have hDN : D_E N = N * S := by
    simp only [N, S, Derivation.leibniz, riccati_sub_deriv D_E hx hx₂,
      riccati_sub_deriv D_E hx₃ hx₁, smul_eq_mul]
    ring
  have hDM : D_E M = M * S := by
    simp only [M, S, Derivation.leibniz, riccati_sub_deriv D_E hx hx₁,
      riccati_sub_deriv D_E hx₃ hx₂, smul_eq_mul]
    ring
  change D_E (N / M) = 0
  simp only [Derivation.leibniz_div, hDN, hDM, smul_eq_mul]
  ring

/-- Recovering a fourth solution `x` rationally from three distinct solutions `x₁, x₂, x₃` and
their cross-ratio `c = ((x - x₂)(x₃ - x₁)) / ((x - x₁)(x₃ - x₂))`. -/
theorem mem_adjoin_of_riccati_crossRatio {E : Type*} [Field E] (K : Type*) [Field K] [Algebra K E]
    {x x₁ x₂ x₃ : E} (hx₁ : x ≠ x₁) (hx₁₂ : x₁ ≠ x₂) (hx₁₃ : x₁ ≠ x₃) (hx₂₃ : x₂ ≠ x₃) :
    x ∈ IntermediateField.adjoin K
      ({x₁, x₂, x₃, ((x - x₂) * (x₃ - x₁)) / ((x - x₁) * (x₃ - x₂))} : Set E) := by
  let c := ((x - x₂) * (x₃ - x₁)) / ((x - x₁) * (x₃ - x₂))
  let L := IntermediateField.adjoin K ({x₁, x₂, x₃, c} : Set E)
  have hden1 : x - x₁ ≠ 0 := sub_ne_zero.mpr hx₁
  have hden2 : x₃ - x₂ ≠ 0 := sub_ne_zero.mpr hx₂₃.symm
  have hden : (x - x₁) * (x₃ - x₂) ≠ 0 := mul_ne_zero hden1 hden2
  have hc_mul : c * ((x - x₁) * (x₃ - x₂)) = (x - x₂) * (x₃ - x₁) :=
    div_mul_cancel₀ _ hden
  have hlin : x * (c * (x₃ - x₂) - (x₃ - x₁)) = c * x₁ * (x₃ - x₂) - x₂ * (x₃ - x₁) := by
    linear_combination hc_mul
  have hcoeff_ne : c * (x₃ - x₂) - (x₃ - x₁) ≠ 0 := by
    intro h0
    have h1 : c * (x₃ - x₂) = x₃ - x₁ := sub_eq_zero.mp h0
    have h2 : (x - x₂) * (x₃ - x₁) = (x - x₁) * (x₃ - x₁) := by
      calc
        (x - x₂) * (x₃ - x₁) = c * ((x - x₁) * (x₃ - x₂)) := hc_mul.symm
        _ = (x - x₁) * (c * (x₃ - x₂)) := by ring
        _ = (x - x₁) * (x₃ - x₁) := by rw [h1]
    have h3 : x - x₂ = x - x₁ := mul_right_cancel₀ (sub_ne_zero.mpr hx₁₃.symm) h2
    exact hx₁₂ (by linear_combination h3)
  have hx_eq : x = (c * x₁ * (x₃ - x₂) - x₂ * (x₃ - x₁)) / (c * (x₃ - x₂) - (x₃ - x₁)) :=
    eq_div_of_mul_eq hcoeff_ne hlin
  have hx₁L : x₁ ∈ L := IntermediateField.subset_adjoin K _ (by simp)
  have hx₂L : x₂ ∈ L := IntermediateField.subset_adjoin K _ (by simp)
  have hx₃L : x₃ ∈ L := IntermediateField.subset_adjoin K _ (by simp)
  have hcL : c ∈ L := IntermediateField.subset_adjoin K _ (by simp)
  change x ∈ L
  rw [hx_eq]
  exact L.div_mem
    (L.sub_mem (L.mul_mem (L.mul_mem hcL hx₁L) (L.sub_mem hx₃L hx₂L))
      (L.mul_mem hx₂L (L.sub_mem hx₃L hx₁L)))
    (L.sub_mem (L.mul_mem hcL (L.sub_mem hx₃L hx₂L)) (L.sub_mem hx₃L hx₁L))

end RiccatiCrossRatio

end Derivation
