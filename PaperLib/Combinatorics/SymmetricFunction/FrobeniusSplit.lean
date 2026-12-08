module

public import PaperLib.Combinatorics.SymmetricFunction.BiAlphabet
public import PaperLib.Combinatorics.SymmetricFunction.StablePieri
public import PaperLib.Combinatorics.SymmetricFunction.UniversalCharacter
public import PaperLib.Combinatorics.Young.CorePartition
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# The $t$-Frobenius Splitting Operator $\varphi_t$ and its Polynomial Deformation $\varphi_t^q$

Over any commutative ring `R`, this module constructs the **$t$-Frobenius splitting endomorphism**
`frobeniusSplit R t` ($\varphi_t : \Lambda_R \to \Lambda_R$), the **single-variable polynomial
specialization** `evalSinglePoly R` ($\mathrm{ev}_q : \Lambda_R \to R[q]$, $h_k \mapsto q^k$), and
the **$q$-deformed $t$-Frobenius splitting homomorphism** `frobeniusSplitPoly R t`
($\varphi_t^q : \Lambda_R \to \Lambda_R[q]$).

We prove:
1. Uniqueness on $h_1, h_2, \dots$, multiplicativity $\varphi_s \circ \varphi_t = \varphi_{t s}$,
   plethystic tensor factorization $\varphi_t^q = (\varphi_t \otimes \mathrm{ev}_q) \circ
   \Delta_{X + Y}$, and the Euclidean-division formula for $\varphi_t^q(h_{a t + b})$ ($b < t$).
2. Explicit formulas for $\varphi_t(h_m)$, $\varphi_t(e_m)$ ($m \in \mathbb{Z}$, with sign
   $(-1)^{m(t-1)/t}$), and $\varphi_t(p_k) = t\, p_{k/t}$ ($t \mid k$) via the unsigned
   complete-homogeneous Newton identity, commutation $\omega \circ \varphi_t = \varphi_t \circ
   \omega$ for odd $t$, $\varphi_t \circ \omega = S \circ \varphi_t$ for even $t \ge 1$, and
   non-commutation of $\omega$ and $\varphi_2$ on $e_2$ whenever $(2 : R) \ne 0$.
3. Root-of-unity specialization in $n t$ and $n t + 1$ variables on `twistedVars` and
   `twistedVarsBlock`, both unconditionally under `(Polynomial.cyclotomic t S).IsRoot ζ` over any
   commutative $R$-algebra $S$ and under `[NoZeroDivisors S]` with `IsPrimitiveRoot ζ t`, together
   with a counterexample on $S = \mathbb{Z} \times \mathbb{Z}$ without `[NoZeroDivisors S]`.
4. Recovery of $\varphi_t(f)$ from $\varphi_t^q(f)$ at $q = 0$, the skew Schur coproduct
   `addXY_of_stableSkewSchur`, and the horizontal-strip skew and straight Schur expansions of
   $\varphi_t^q(s_{\lambda / \mu})$ and $\varphi_t^q(s_\lambda)$.

## Main declarations

- `TauCeti.SymmetricFunction.frobeniusSplit`, `TauCeti.SymmetricFunction.evalSinglePoly`,
  `TauCeti.SymmetricFunction.frobeniusSplitPoly`
- `TauCeti.SymmetricFunction.frobeniusSplitPoly_eq_comp_addXY`,
  `TauCeti.SymmetricFunction.frobeniusSplitPoly_eq_plethysmAdd`,
  `TauCeti.SymmetricFunction.frobeniusSplitPoly_of_stableHsymm_mul_add`
- `TauCeti.SymmetricFunction.frobeniusSplit_hsymmZ`,
  `TauCeti.SymmetricFunction.frobeniusSplit_of_stableEsymm`,
  `TauCeti.SymmetricFunction.frobeniusSplit_esymmZ`,
  `TauCeti.SymmetricFunction.omega_frobeniusSplit_of_odd`,
  `TauCeti.SymmetricFunction.frobeniusSplit_comp_omega_of_even`,
  `TauCeti.SymmetricFunction.omega_comp_frobeniusSplit_two_ne`,
  `TauCeti.SymmetricFunction.mul_of_stableHsymm_eq_sum_of_stablePsum`,
  `TauCeti.SymmetricFunction.frobeniusSplit_of_stablePsum`
- `CyclotomicTwist.twistedVars`, `CyclotomicTwist.twistedVarsBlock`,
  `Polynomial.prod_one_sub_pow_mul_X_eq_of_isRoot_cyclotomic`,
  `TauCeti.SymmetricFunction.aeval_twistedVars_specialization_of_isRoot_cyclotomic`,
  `TauCeti.SymmetricFunction.aeval_twistedVars_specialization`,
  `TauCeti.SymmetricFunction.aeval_snoc_twistedVars_specialization_of_isRoot_cyclotomic`,
  `TauCeti.SymmetricFunction.aeval_snoc_twistedVars_specialization`,
  `TauCeti.SymmetricFunction.exists_isPrimitiveRoot_aeval_twistedVars_ne`
- `TauCeti.SymmetricFunction.eval_zero_frobeniusSplitPoly`,
  `TauCeti.SymmetricFunction.addXY_of_stableSkewSchur`,
  `TauCeti.SymmetricFunction.frobeniusSplitPoly_of_stableSkewSchur`,
  `TauCeti.SymmetricFunction.frobeniusSplitPoly_of_stableSchur_shapePartition`,
  `TauCeti.SymmetricFunction.frobeniusSplitPoly_of_stableSchur`
-/

public section

namespace TauCeti.SymmetricFunction

open TauCeti DirectSum Finset MvPolynomial TensorProduct
open scoped YoungDiagram
open YoungDiagram (ofPartition card_ofPartition)

private theorem sum_nbij_ne_zero {α β M : Type*} [AddCommMonoid M] {s : Finset α} {u : Finset β}
    {f : α → M} {g : β → M} (i : α → β) (hi : ∀ a ∈ s, i a ∈ u)
    (hinj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, i a₁ = i a₂ → a₁ = a₂)
    (hsurj : ∀ b ∈ u, g b ≠ 0 → ∃ a ∈ s, i a = b) (hfg : ∀ a ∈ s, f a = g (i a)) :
    ∑ a ∈ s, f a = ∑ b ∈ u, g b := by
  classical
  rw [(Finset.sum_congr rfl hfg).trans (Finset.sum_image hinj).symm]
  refine Finset.sum_subset (Finset.image_subset_iff.mpr hi) fun b hb hnot ↦ ?_
  by_contra hne; obtain ⟨a, ha, rfl⟩ := hsurj b hb hne
  exact hnot (Finset.mem_image_of_mem i ha)

/-! ### 1. The $t$-Frobenius splitting $\varphi_t$, $\mathrm{ev}_q$, and $\varphi_t^q$ -/

section FrobeniusSplitDefs
variable (R : Type*) [CommRing R]

/-- **The $t$-Frobenius splitting endomorphism** $\varphi_t : \Lambda_R \to \Lambda_R$, sending
$h_{r + 1}$ to $h_{(r + 1) / t}$ when $t \mid r + 1$ and to $0$ otherwise. -/
noncomputable def frobeniusSplit (t : ℕ) : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  (MvPolynomial.aeval fun r : ℕ ↦
    if t ∣ r + 1 then DirectSum.of _ ((r + 1) / t) (stableHsymm R ((r + 1) / t)) else 0).comp
    (hsymmAlgEquiv R).symm.toAlgHom

/-- Definitional expansion of `frobeniusSplit`. -/
theorem frobeniusSplit_def (t : ℕ) :
    frobeniusSplit R t = (MvPolynomial.aeval fun r : ℕ ↦
      if t ∣ r + 1 then DirectSum.of _ ((r + 1) / t) (stableHsymm R ((r + 1) / t)) else 0).comp
      (hsymmAlgEquiv R).symm.toAlgHom := (rfl)

/-- **Single-variable polynomial specialization** $\mathrm{ev}_q : \Lambda_R \to R[q]$, sending
$h_k \mapsto q^k$ for every $k \ge 0$. -/
noncomputable def evalSinglePoly : SymmetricFunction R →ₐ[R] Polynomial R :=
  (MvPolynomial.aeval fun _ : Fin 1 ↦ (Polynomial.X : Polynomial R)).comp (specialization R 1)

/-- Definitional expansion of `evalSinglePoly`. -/
theorem evalSinglePoly_def :
    evalSinglePoly R =
      (MvPolynomial.aeval fun _ : Fin 1 ↦ (Polynomial.X : Polynomial R)).comp
        (specialization R 1) := (rfl)

/-- **The $q$-deformed $t$-Frobenius splitting homomorphism**
$\varphi_t^q : \Lambda_R \to \Lambda_R[q]$, sending $h_{r + 1}$ to
$\sum_{k = 0}^{r + 1} \varphi_t(h_{r + 1 - k})\, q^k$. -/
noncomputable def frobeniusSplitPoly (t : ℕ) :
    SymmetricFunction R →ₐ[R] Polynomial (SymmetricFunction R) :=
  (MvPolynomial.aeval fun r : ℕ ↦
    ∑ k ∈ Finset.range (r + 2),
      Polynomial.C (frobeniusSplit R t (hsymmZ R ((r + 1 - k : ℕ) : ℤ))) *
        Polynomial.X ^ k).comp (hsymmAlgEquiv R).symm.toAlgHom

/-- Definitional expansion of `frobeniusSplitPoly`. -/
theorem frobeniusSplitPoly_def (t : ℕ) :
    frobeniusSplitPoly R t = (MvPolynomial.aeval fun r : ℕ ↦
      ∑ k ∈ Finset.range (r + 2),
        Polynomial.C (frobeniusSplit R t (hsymmZ R ((r + 1 - k : ℕ) : ℤ))) *
          Polynomial.X ^ k).comp (hsymmAlgEquiv R).symm.toAlgHom := (rfl)

variable {R}

/-- Action of `frobeniusSplit` on $h_r$ ($r \in \mathbb{N}$): sends $h_r$ to $h_{r / t}$ if
$t \mid r$ and $0$ otherwise. -/
@[simp, grind =] theorem frobeniusSplit_of_stableHsymm (t r : ℕ) :
    frobeniusSplit R t (DirectSum.of _ r (stableHsymm R r)) =
      if t ∣ r then DirectSum.of _ (r / t) (stableHsymm R (r / t)) else 0 := by
  rcases r with _ | r
  · rw [stableHsymm_zero, of_stableSymmetricOne, map_one, ite_eq_left (dvd_zero t), Nat.zero_div,
      stableHsymm_zero, of_stableSymmetricOne]
  · rw [frobeniusSplit_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      hsymmAlgEquiv_symm_of_stableHsymm, MvPolynomial.aeval_X]

/-- Uniqueness characterization of `frobeniusSplit` on the free generators $h_{r + 1}$. -/
theorem algHom_eq_frobeniusSplit_iff {t : ℕ}
    {φ : SymmetricFunction R →ₐ[R] SymmetricFunction R} :
    φ = frobeniusSplit R t ↔
      ∀ r : ℕ, φ (DirectSum.of _ (r + 1) (stableHsymm R (r + 1))) =
        if t ∣ r + 1 then DirectSum.of _ ((r + 1) / t) (stableHsymm R ((r + 1) / t)) else 0 :=
  ⟨fun h r ↦ by rw [h, frobeniusSplit_of_stableHsymm],
   fun h ↦ algHom_ext_hsymm fun r ↦ (h r).trans (frobeniusSplit_of_stableHsymm t (r + 1)).symm⟩

/-- At $t = 1$, `frobeniusSplit R 1` is the identity $R$-algebra endomorphism of $\Lambda_R$. -/
@[simp, grind =] theorem frobeniusSplit_one :
    frobeniusSplit R 1 = AlgHom.id R (SymmetricFunction R) :=
  algHom_ext_hsymm fun r ↦ by
    rw [frobeniusSplit_of_stableHsymm, ite_eq_left (one_dvd _), Nat.div_one, AlgHom.id_apply]

/-- Multiplicativity of Frobenius splitting under composition:
$\varphi_s \circ \varphi_t = \varphi_{t s}$. -/
theorem frobeniusSplit_comp_frobeniusSplit (s t : ℕ) :
    (frobeniusSplit R s).comp (frobeniusSplit R t) = frobeniusSplit R (t * s) :=
  algHom_ext_hsymm fun r ↦ by
    rw [AlgHom.comp_apply, frobeniusSplit_of_stableHsymm, frobeniusSplit_of_stableHsymm]
    by_cases ht : t ∣ r + 1
    · obtain ⟨q, hq⟩ := ht
      have ht0 : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq
      have hdiv1 : (r + 1) / t = q := by rw [hq, Nat.mul_div_right q ht0]
      have hdiv2 : (r + 1) / (t * s) = q / s := by rw [← Nat.div_div_eq_div_mul, hdiv1]
      rw [ite_eq_left ⟨q, hq⟩, frobeniusSplit_of_stableHsymm, hdiv1, hdiv2]
      exact if_congr ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [hq, hk, mul_assoc]⟩,
        fun ⟨k, hk⟩ ↦ ⟨k, Nat.eq_of_mul_eq_mul_left ht0 (by rw [← hq, hk, mul_assoc])⟩⟩ rfl rfl
    · rw [ite_eq_right ht, map_zero, ite_eq_right fun h ↦ ht ((dvd_mul_right t s).trans h)]

/-- Pointwise composition: $\varphi_s(\varphi_t(f)) = \varphi_{t s}(f)$. -/
@[simp, grind =] theorem frobeniusSplit_frobeniusSplit (s t : ℕ) (f : SymmetricFunction R) :
    frobeniusSplit R s (frobeniusSplit R t f) = frobeniusSplit R (t * s) f :=
  DFunLike.congr_fun (frobeniusSplit_comp_frobeniusSplit s t) f

/-- Single-variable specialization on $h_k$: $\mathrm{ev}_q(h_k) = q^k$ ($k \in \mathbb{N}$). -/
@[simp, grind =] theorem evalSinglePoly_of_stableHsymm (k : ℕ) :
    evalSinglePoly R (DirectSum.of _ k (stableHsymm R k)) = Polynomial.X ^ k := by
  rw [evalSinglePoly_def, AlgHom.comp_apply, specialization_of, coe_stableSymmetricProj_stableHsymm]
  have h := congrArg (PowerSeries.coeff k)
    (mk_aeval_hsymm_eq_prod_mk_pow (R := R) fun _ : Fin 1 ↦ (Polynomial.X : Polynomial R))
  simpa only [PowerSeries.coeff_mk, Fin.prod_univ_one] using h

/-- Single-variable specialization on integer-indexed $h_m$. -/
theorem evalSinglePoly_hsymmZ (m : ℤ) :
    evalSinglePoly R (hsymmZ R m) = if 0 ≤ m then Polynomial.X ^ m.toNat else 0 := by
  by_cases hm : 0 ≤ m
  · rw [hsymmZ_of_nonneg hm, evalSinglePoly_of_stableHsymm, ite_eq_left hm]
  · rw [hsymmZ_of_neg (not_le.mp hm), map_zero, ite_eq_right hm]

/-- Uniqueness characterization of `evalSinglePoly` on $h_{k + 1}$. -/
theorem algHom_eq_evalSinglePoly_iff {φ : SymmetricFunction R →ₐ[R] Polynomial R} :
    φ = evalSinglePoly R ↔
      ∀ k : ℕ, φ (DirectSum.of _ (k + 1) (stableHsymm R (k + 1))) = Polynomial.X ^ (k + 1) :=
  ⟨fun h k ↦ by rw [h, evalSinglePoly_of_stableHsymm],
   fun h ↦ algHom_ext_hsymm fun k ↦ (h k).trans (evalSinglePoly_of_stableHsymm (k + 1)).symm⟩

/-- Single-variable specialization on $e_k$: $1$ at $0$, $q$ at $1$, and $0$ for $k \ge 2$. -/
@[simp, grind =] theorem evalSinglePoly_of_stableEsymm (k : ℕ) :
    evalSinglePoly R (DirectSum.of _ k (stableEsymm R k)) =
      if k = 0 then 1 else if k = 1 then Polynomial.X else 0 := by
  have hH : seriesH (evalSinglePoly R) = PowerSeries.mk fun n ↦ (Polynomial.X : Polynomial R) ^ n :=
    PowerSeries.ext fun n ↦ by
      rw [coeff_seriesH, evalSinglePoly_of_stableHsymm, PowerSeries.coeff_mk]
  have hrec : seriesNegE (evalSinglePoly R) =
      1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X := calc
    seriesNegE (evalSinglePoly R) = seriesNegE (evalSinglePoly R) *
        (seriesH (evalSinglePoly R) *
          (1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X)) := by
      rw [hH, powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one, mul_one]
    _ = (seriesNegE (evalSinglePoly R) * seriesH (evalSinglePoly R)) *
        (1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X) := (mul_assoc _ _ _).symm
    _ = 1 - PowerSeries.C (Polynomial.X : Polynomial R) * PowerSeries.X := by
      rw [seriesNegE_mul_seriesH, one_mul]
  have hc := congrArg (PowerSeries.coeff k) hrec
  rw [coeff_seriesNegE, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X] at hc
  rcases k with _ | _ | k
  · simp
  · simpa [neg_eq_iff_eq_neg] using congrArg Neg.neg hc
  · have hzero : (-1 : Polynomial R) ^ (k + 2) *
        evalSinglePoly R (DirectSum.of _ (k + 2) (stableEsymm R (k + 2))) = 0 := by simpa using hc
    have hmul := congrArg ((-1 : Polynomial R) ^ (k + 2) * ·) hzero
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, mul_zero] at hmul
    simpa using hmul

/-- Single-variable specialization on power sums $p_k$ ($k \ne 0$): $\mathrm{ev}_q(p_k) = q^k$. -/
@[simp, grind =] theorem evalSinglePoly_of_stablePsum {k : ℕ} (hk : k ≠ 0) :
    evalSinglePoly R (DirectSum.of _ k (stablePsum R hk)) = Polynomial.X ^ k := by
  rw [evalSinglePoly_def, AlgHom.comp_apply, specialization_of, coe_stableSymmetricProj_stablePsum,
    MvPolynomial.psum, Fin.sum_univ_one, map_pow, MvPolynomial.aeval_X]

/-- Action of `frobeniusSplitPoly` on $h_r$ ($r \in \mathbb{N}$):
$\varphi_t^q(h_r) = \sum_{k = 0}^r \varphi_t(h_{r - k})\, q^k$. -/
@[simp, grind =] theorem frobeniusSplitPoly_of_stableHsymm (t r : ℕ) :
    frobeniusSplitPoly R t (DirectSum.of _ r (stableHsymm R r)) =
      ∑ k ∈ Finset.range (r + 1),
        Polynomial.C (frobeniusSplit R t (hsymmZ R ((r - k : ℕ) : ℤ))) * Polynomial.X ^ k := by
  rcases r with _ | r
  · rw [stableHsymm_zero, of_stableSymmetricOne, map_one, Finset.range_one, Finset.sum_singleton,
      Nat.sub_zero, Nat.cast_zero, hsymmZ_zero, map_one, map_one, pow_zero, mul_one]
  · rw [frobeniusSplitPoly_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      hsymmAlgEquiv_symm_of_stableHsymm, MvPolynomial.aeval_X]

/-- Uniqueness characterization of `frobeniusSplitPoly` on $h_{r + 1}$. -/
theorem algHom_eq_frobeniusSplitPoly_iff {t : ℕ}
    {Φ : SymmetricFunction R →ₐ[R] Polynomial (SymmetricFunction R)} :
    Φ = frobeniusSplitPoly R t ↔
      ∀ r : ℕ, Φ (DirectSum.of _ (r + 1) (stableHsymm R (r + 1))) =
        ∑ k ∈ Finset.range (r + 2),
          Polynomial.C (frobeniusSplit R t (hsymmZ R ((r + 1 - k : ℕ) : ℤ))) * Polynomial.X ^ k :=
  ⟨fun h r ↦ by rw [h, frobeniusSplitPoly_of_stableHsymm],
   fun h ↦ algHom_ext_hsymm fun r ↦ (h r).trans (frobeniusSplitPoly_of_stableHsymm t (r + 1)).symm⟩

/-- **Tensor-coproduct factorization of $\varphi_t^q$**: `frobeniusSplitPoly R t` equals
$(\varphi_t \otimes \mathrm{ev}_q) \circ \Delta_{X + Y}$. -/
theorem frobeniusSplitPoly_eq_comp_addXY (t : ℕ) :
    frobeniusSplitPoly R t =
      (Algebra.TensorProduct.productMap
        (Polynomial.CAlgHom.comp (frobeniusSplit R t))
        ((Polynomial.mapAlgHom (Algebra.ofId R (SymmetricFunction R))).comp
          (evalSinglePoly R))).comp (addXY R) := by
  symm; refine algHom_eq_frobeniusSplitPoly_iff.mpr fun r ↦ ?_
  rw [AlgHom.comp_apply, addXY_of_stableHsymm, map_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hflip := (Finset.sum_range_reflect
    (fun k ↦ Polynomial.C (frobeniusSplit R t (DirectSum.of _ k (stableHsymm R k))) *
      Polynomial.X ^ (r + 1 - k)) (r + 2)).symm
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (hflip.trans ?_)
  · rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply, Polynomial.CAlgHom_apply,
      AlgHom.comp_apply, evalSinglePoly_of_stableHsymm, map_pow]
    simp
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_range.mp hk
    have h1 : r + 2 - 1 - k = r + 1 - k := by omega
    rw [h1, Nat.sub_sub_self (by omega), hsymmZ_natCast]

/-- **Plethystic-addition form of $\varphi_t^q$**. -/
theorem frobeniusSplitPoly_eq_plethysmAdd (t : ℕ) :
    frobeniusSplitPoly R t =
      plethysmAdd (Polynomial.CAlgHom.comp (frobeniusSplit R t))
        ((Polynomial.mapAlgHom (Algebra.ofId R (SymmetricFunction R))).comp
          (evalSinglePoly R)) := by
  rw [frobeniusSplitPoly_eq_comp_addXY, addXY_def, plethysmAdd_def]

/-- **Euclidean-division formula for $\varphi_t^q(h_{a t + b})$**: for $t \ge 1$ and $b < t$,
$\varphi_t^q(h_{a t + b}) = q^b \sum_{k = 0}^a h_{a - k}\, q^{k t}$. -/
theorem frobeniusSplitPoly_of_stableHsymm_mul_add {t : ℕ} (ht : 1 ≤ t) (a : ℕ) {b : ℕ}
    (hb : b < t) :
    frobeniusSplitPoly R t (DirectSum.of _ (a * t + b) (stableHsymm R (a * t + b))) =
      Polynomial.X ^ b *
        ∑ k ∈ Finset.range (a + 1),
          Polynomial.C (hsymmZ R ((a - k : ℕ) : ℤ)) * Polynomial.X ^ (k * t) := by
  rw [frobeniusSplitPoly_of_stableHsymm, Finset.mul_sum]; symm
  refine sum_nbij_ne_zero (fun k ↦ b + k * t) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk ⊢
    have hle : k * t ≤ a * t := Nat.mul_le_mul_right t (by omega)
    omega
  · intro k₁ _ k₂ _ heq; exact Nat.eq_of_mul_eq_mul_right ht (Nat.add_left_cancel heq)
  · intro m hm hne; rw [Finset.mem_range] at hm
    have hdvd : t ∣ a * t + b - m := by
      by_contra hnd
      exact hne (by rw [hsymmZ_natCast, frobeniusSplit_of_stableHsymm, ite_eq_right hnd, map_zero,
        zero_mul])
    obtain ⟨d, hd⟩ := hdvd
    have hda : d ≤ a := by
      by_contra hgt
      have hge : a * t + t ≤ d * t := by
        simpa [add_mul] using Nat.mul_le_mul_right t (by omega : a + 1 ≤ d)
      have : d * t = t * d := mul_comm d t
      omega
    refine ⟨a - d, Finset.mem_range.mpr (by omega), ?_⟩
    have hmul : (a - d) * t + t * d = a * t := by
      rw [mul_comm t d, ← add_mul, Nat.sub_add_cancel hda]
    have hsum : t * d + m = a * t + b := by omega
    omega
  · intro k hk; rw [Finset.mem_range] at hk
    have hsub : a * t + b - (b + k * t) = (a - k) * t := by
      have hmul : (a - k) * t + k * t = a * t := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      omega
    rw [hsub, hsymmZ_natCast, hsymmZ_natCast, frobeniusSplit_of_stableHsymm,
      ite_eq_left (dvd_mul_left t (a - k)), Nat.mul_div_left _ ht, pow_add,
      mul_left_comm (Polynomial.X ^ b)]

end FrobeniusSplitDefs

/-! ### 2. Action of $\varphi_t$ on $h_m$, $e_m$, and $p_k$, and commutation with $\omega$ -/

section ActionOnBases
variable {R : Type*} [CommRing R]

/-- **Action of $\varphi_t$ on integer-indexed $h_m$** ($t \ge 1$, $m \in \mathbb{Z}$). -/
theorem frobeniusSplit_hsymmZ {t : ℕ} (ht : 1 ≤ t) (m : ℤ) :
    frobeniusSplit R t (hsymmZ R m) =
      if (t : ℤ) ∣ m then hsymmZ R (m / (t : ℤ)) else 0 := by
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm
    rw [hsymmZ_natCast, frobeniusSplit_of_stableHsymm]
    by_cases hd : t ∣ m
    · rw [ite_eq_left hd, ite_eq_left (Int.natCast_dvd_natCast.mpr hd), ← Int.natCast_ediv,
        hsymmZ_natCast]
    · rw [ite_eq_right hd, ite_eq_right (mt Int.natCast_dvd_natCast.mp hd)]
  · have hlt : m < 0 := not_le.mp hm
    rw [hsymmZ_of_neg hlt, map_zero]
    split_ifs with hdvd
    · obtain ⟨q, rfl⟩ := hdvd
      have hq : q < 0 := by
        by_contra hq0
        have : 0 ≤ (t : ℤ) * q := mul_nonneg (by omega) (not_lt.mp hq0)
        omega
      rw [Int.mul_ediv_cancel_left q (by omega), hsymmZ_of_neg hq]
    · rfl

/-- **Action of $\varphi_t$ on $e_r$ ($r \in \mathbb{N}$)**: for $t \ge 1$,
$\varphi_t(e_r) = (-1)^{r(t - 1) / t}\, e_{r / t}$ if $t \mid r$ and $0$ otherwise. -/
@[simp, grind =] theorem frobeniusSplit_of_stableEsymm {t : ℕ} (ht : 1 ≤ t) (r : ℕ) :
    frobeniusSplit R t (DirectSum.of _ r (stableEsymm R r)) =
      if t ∣ r then
        (-1 : R) ^ (r * (t - 1) / t) • DirectSum.of _ (r / t) (stableEsymm R (r / t))
      else 0 := by
  let P : PowerSeries (SymmetricFunction R) :=
    PowerSeries.mk fun n ↦
      if t ∣ n then
        (-1 : SymmetricFunction R) ^ (n / t) * DirectSum.of _ (n / t) (stableEsymm R (n / t))
      else 0
  have hHP : seriesH (frobeniusSplit R t) * P = 1 :=
    PowerSeries.ext fun n ↦ by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
      by_cases hn : t ∣ n
      · obtain ⟨m, rfl⟩ := hn
        have hzero : (if t * m = 0 then (1 : SymmetricFunction R) else 0) =
            if m = 0 then 1 else 0 := by simp [show t ≠ 0 by omega]
        rw [hzero, ← sum_range_of_stableHsymm_mul_neg_one_pow_mul_of_stableEsymm R m]; symm
        refine sum_nbij_ne_zero (M := SymmetricFunction R) (fun a : ℕ ↦ (t * a, t * (m - a)))
          ?_ ?_ ?_ ?_
        · intro a ha; rw [Finset.mem_range] at ha
          exact Finset.mem_antidiagonal.mpr (by rw [← mul_add, Nat.add_sub_of_le (by omega)])
        · intro a₁ _ a₂ _ h; exact Nat.eq_of_mul_eq_mul_left ht (Prod.mk.inj h).1
        · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
          have hd₁ : t ∣ p.1 := by
            by_contra hnd; exact hne (by simp [P, frobeniusSplit_of_stableHsymm, hnd])
          obtain ⟨a, ha⟩ := hd₁
          have ham : a ≤ m := by
            by_contra hgt
            have : t * m + t ≤ t * a := by
              simpa [mul_add] using Nat.mul_le_mul_left t (by omega : m + 1 ≤ a)
            omega
          refine ⟨a, Finset.mem_range.mpr (by omega), Prod.ext ha.symm ?_⟩
          have : t * (m - a) + t * a = t * m := by rw [← mul_add, Nat.sub_add_cancel ham]
          omega
        · intro a _
          have hda : t * a / t = a := Nat.mul_div_right a ht
          have hdm : t * (m - a) / t = m - a := Nat.mul_div_right (m - a) ht
          rw [coeff_seriesH, frobeniusSplit_of_stableHsymm, ite_eq_left (dvd_mul_right t a), hda]
          dsimp only [P]
          rw [PowerSeries.coeff_mk, ite_eq_left (dvd_mul_right t (m - a)), hdm]
      · rw [ite_eq_right fun (h0 : n = 0) ↦ hn (h0 ▸ dvd_zero t)]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [Finset.mem_antidiagonal] at hp
        simp only [coeff_seriesH, P, PowerSeries.coeff_mk, frobeniusSplit_of_stableHsymm]
        by_cases h1 : t ∣ p.1
        · rw [ite_eq_right fun h2 ↦ hn (hp ▸ dvd_add h1 h2), mul_zero]
        · rw [ite_eq_right h1, zero_mul]
  have hEq : seriesNegE (frobeniusSplit R t) = P := calc
    seriesNegE (frobeniusSplit R t) =
        seriesNegE (frobeniusSplit R t) * (seriesH (frobeniusSplit R t) * P) := by
      rw [hHP, mul_one]
    _ = (seriesNegE (frobeniusSplit R t) * seriesH (frobeniusSplit R t)) * P :=
      (mul_assoc _ _ _).symm
    _ = P := by rw [seriesNegE_mul_seriesH, one_mul]
  have hc := congrArg (fun F ↦ (-1 : SymmetricFunction R) ^ r * PowerSeries.coeff r F) hEq
  rw [coeff_seriesNegE, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul, PowerSeries.coeff_mk] at hc
  rw [hc]
  by_cases hr : t ∣ r
  · obtain ⟨q, rfl⟩ := hr
    rw [ite_eq_left (dvd_mul_right t q), ite_eq_left (dvd_mul_right t q), Nat.mul_div_right q ht,
      ← mul_assoc, ← pow_add, Algebra.smul_def, map_pow, map_neg, map_one]
    have hexp : t * q * (t - 1) / t = q * (t - 1) := by
      rw [mul_assoc t q (t - 1), Nat.mul_div_right _ ht]
    have hpar : (-1 : SymmetricFunction R) ^ (t * q + q) = (-1) ^ (q * (t - 1)) := by
      have hsum : t * q + q = q * (t - 1) + 2 * q := by
        have ht1 : t = t - 1 + 1 := (Nat.sub_add_cancel ht).symm
        calc
          t * q + q = (t - 1 + 1) * q + q := by nth_rw 1 [ht1]
          _ = q * (t - 1) + 2 * q := by ring
      have h2q : (-1 : SymmetricFunction R) ^ (2 * q) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
      rw [hsum, pow_add, h2q, mul_one]
    rw [hexp, hpar]
  · rw [ite_eq_right hr, ite_eq_right hr, mul_zero]

/-- **Action of $\varphi_t$ on integer-indexed $e_m$** ($t \ge 1$, $m \in \mathbb{Z}$). -/
theorem frobeniusSplit_esymmZ {t : ℕ} (ht : 1 ≤ t) (m : ℤ) :
    frobeniusSplit R t (esymmZ R m) =
      if (t : ℤ) ∣ m then
        (-1 : R) ^ (m.toNat * (t - 1) / t) • esymmZ R (m / (t : ℤ))
      else 0 := by
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm
    rw [esymmZ_natCast, frobeniusSplit_of_stableEsymm ht]
    by_cases hd : t ∣ m
    · rw [ite_eq_left hd, ite_eq_left (Int.natCast_dvd_natCast.mpr hd), Int.toNat_natCast,
        ← Int.natCast_ediv, esymmZ_natCast]
    · rw [ite_eq_right hd, ite_eq_right (mt Int.natCast_dvd_natCast.mp hd)]
  · have hlt : m < 0 := not_le.mp hm
    rw [esymmZ_of_neg hlt, map_zero]
    split_ifs with hdvd
    · obtain ⟨q, rfl⟩ := hdvd
      have hq : q < 0 := by
        by_contra hq0
        have : 0 ≤ (t : ℤ) * q := mul_nonneg (by omega) (not_lt.mp hq0)
        omega
      rw [Int.mul_ediv_cancel_left q (by omega), esymmZ_of_neg hq, smul_zero]
    · rfl

/-- **Commutation of $\omega$ and $\varphi_t$ for odd $t$**. -/
theorem omega_frobeniusSplit_of_odd {t : ℕ} (ht : Odd t) :
    (omega R).toAlgHom.comp (frobeniusSplit R t) =
      (frobeniusSplit R t).comp (omega R).toAlgHom := by
  obtain ⟨k, rfl⟩ := ht
  refine algHom_ext_hsymm fun r ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, frobeniusSplit_of_stableHsymm,
    omega_of_stableHsymm, frobeniusSplit_of_stableEsymm (by omega)]
  by_cases hdvd : 2 * k + 1 ∣ r + 1
  · obtain ⟨q, hq⟩ := hdvd
    have hdiv : (r + 1) * (2 * k + 1 - 1) / (2 * k + 1) = 2 * (q * k) := by
      rw [hq, Nat.add_sub_cancel, show (2 * k + 1) * q * (2 * k) = (2 * k + 1) * (2 * (q * k)) by
        ring, Nat.mul_div_right _ (by omega)]
    rw [ite_eq_left ⟨q, hq⟩, ite_eq_left ⟨q, hq⟩, omega_of_stableHsymm, hdiv, pow_mul,
      neg_one_sq, one_pow, one_smul]
  · rw [ite_eq_right hdvd, ite_eq_right hdvd, map_zero]

/-- Pointwise commutation $\omega(\varphi_t(f)) = \varphi_t(\omega(f))$ for odd $t$. -/
theorem omega_frobeniusSplit {t : ℕ} (ht : Odd t) (f : SymmetricFunction R) :
    omega R (frobeniusSplit R t f) = frobeniusSplit R t (omega R f) :=
  DFunLike.congr_fun (omega_frobeniusSplit_of_odd ht) f

/-- **Twisted intertwining for even $t \ge 1$**: $\varphi_t \circ \omega = S \circ \varphi_t$,
where $S$ (`antipodeAlgEquiv R`) is the Hopf antipode. -/
theorem frobeniusSplit_comp_omega_of_even {t : ℕ} (ht : 1 ≤ t) (heven : Even t) :
    (frobeniusSplit R t).comp (omega R).toAlgHom =
      (antipodeAlgEquiv R).toAlgHom.comp (frobeniusSplit R t) := by
  obtain ⟨k, rfl⟩ := heven
  refine algHom_ext_hsymm fun r ↦ ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom,
    omega_of_stableHsymm, frobeniusSplit_of_stableEsymm ht, frobeniusSplit_of_stableHsymm]
  by_cases hdvd : (k + k) ∣ r + 1
  · obtain ⟨q, hq⟩ := hdvd
    have hdiv : (r + 1) / (k + k) = q := by rw [hq, Nat.mul_div_right q ht]
    have hexp : (r + 1) * (k + k - 1) / (k + k) = q + 2 * (q * (k - 1)) := by
      have h1 : k + k - 1 = 1 + 2 * (k - 1) := by omega
      rw [hq, h1, show (k + k) * q * (1 + 2 * (k - 1)) = (k + k) * (q + 2 * (q * (k - 1))) by ring,
        Nat.mul_div_right _ ht]
    have h2q : (-1 : R) ^ (2 * (q * (k - 1))) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [ite_eq_left ⟨q, hq⟩, ite_eq_left ⟨q, hq⟩, hdiv, ← antipode_eq_antipodeAlgEquiv,
      antipode_of_stableHsymm, hexp, pow_add, h2q, mul_one, Algebra.smul_def, map_pow, map_neg,
      map_one]
  · rw [ite_eq_right hdvd, ite_eq_right hdvd, map_zero]

private theorem of_stableHsymm_congr {a b : ℕ} (h : a = b) :
    DirectSum.of (fun n ↦ stableSymmetricSubmodule R n) a (stableHsymm R a) =
      DirectSum.of _ b (stableHsymm R b) := by subst h; rfl

private theorem of_stableEsymm_congr {a b : ℕ} (h : a = b) :
    DirectSum.of (fun n ↦ stableSymmetricSubmodule R n) a (stableEsymm R a) =
      DirectSum.of _ b (stableEsymm R b) := by subst h; rfl

/-- **Sharpness at $t = 2$ on $e_2$**: whenever $(2 : R) \ne 0$, $\omega(\varphi_2(e_2)) \ne
\varphi_2(\omega(e_2))$. -/
theorem omega_frobeniusSplit_two_of_stableEsymm_two_ne (h2 : (2 : R) ≠ 0) :
    omega R (frobeniusSplit R 2 (DirectSum.of _ 2 (stableEsymm R 2))) ≠
      frobeniusSplit R 2 (omega R (DirectSum.of _ 2 (stableEsymm R 2))) := by
  have h12 : 1 ≤ 2 := Nat.le_succ 1
  have h21 : 2 * (2 - 1) / 2 = 1 := by omega
  have h22 : 2 / 2 = 1 := Nat.div_self Nat.zero_lt_two
  have hlhs : omega R (frobeniusSplit R 2 (DirectSum.of _ 2 (stableEsymm R 2))) =
      DirectSum.of _ 1 ((-1 : R) • stableHsymm R 1) := by
    rw [frobeniusSplit_of_stableEsymm h12, ite_eq_left (dvd_refl 2), h21,
      of_stableEsymm_congr h22, pow_one, ← DirectSum.of_smul, omega_of, LinearEquiv.map_smul,
      stableOmega_stableEsymm]
  have hrhs : frobeniusSplit R 2 (omega R (DirectSum.of _ 2 (stableEsymm R 2))) =
      DirectSum.of _ 1 (stableHsymm R 1) := by
    rw [omega_of_stableEsymm, frobeniusSplit_of_stableHsymm, ite_eq_left (dvd_refl 2),
      of_stableHsymm_congr h22]
  rw [hlhs, hrhs]; intro heq
  have hdeg := congrArg (fun x : SymmetricFunction R ↦ x 1) heq
  rw [DirectSum.of_eq_same, DirectSum.of_eq_same] at hdeg
  have hproj := congrArg (fun g ↦ MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : R))
    (stableSymmetricProj R 1 1 g : MvPolynomial (Fin 1) R)) hdeg
  have hval : MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : R)) (MvPolynomial.hsymm (Fin 1) R 1) =
      1 := by
    have hs := congrArg (PowerSeries.coeff 1)
      (mk_aeval_hsymm_eq_prod_mk_pow (R := R) fun _ : Fin 1 ↦ (1 : R))
    simpa only [PowerSeries.coeff_mk, Fin.prod_univ_one, one_pow] using hs
  simp only [Submodule.coe_smul, map_smul, coe_stableSymmetricProj_stableHsymm, hval,
    smul_eq_mul, mul_one] at hproj
  exact h2 (by simpa [one_add_one_eq_two] using (congrArg (· + (1 : R)) hproj).symm)

/-- **Non-commutation of $\omega$ and $\varphi_2$**: whenever $(2 : R) \ne 0$, $\omega \circ
\varphi_2 \ne \varphi_2 \circ \omega$. -/
theorem omega_comp_frobeniusSplit_two_ne (h2 : (2 : R) ≠ 0) :
    (omega R).toAlgHom.comp (frobeniusSplit R 2) ≠
      (frobeniusSplit R 2).comp (omega R).toAlgHom := by
  intro h
  have hx := DFunLike.congr_fun h (DirectSum.of _ 2 (stableEsymm R 2))
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at hx
  exact omega_frobeniusSplit_two_of_stableEsymm_two_ne h2 hx

/-- **Unsigned complete-homogeneous Newton identity in $\Lambda_R$**: for every $k \ge 1$,
$k\, h_k = \sum_{j = 0}^{k - 1} h_{k - 1 - j}\, p_{j + 1}$. -/
theorem mul_of_stableHsymm_eq_sum_of_stablePsum {k : ℕ} (hk : 1 ≤ k) :
    (k : SymmetricFunction R) * DirectSum.of _ k (stableHsymm R k) =
      ∑ j ∈ Finset.range k,
        DirectSum.of _ (k - 1 - j) (stableHsymm R (k - 1 - j)) *
          DirectSum.of _ (j + 1) (stablePsum R (Nat.succ_ne_zero j)) := by
  rcases k with _ | m; · omega
  rw [Nat.add_sub_cancel]
  have he : ((m + 1 : ℕ) : SymmetricFunction R) *
      DirectSum.of _ (m + 1) (stableEsymm R (m + 1)) =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : SymmetricFunction R) ^ j * DirectSum.of _ (m - j) (stableEsymm R (m - j)) *
          DirectSum.of _ (j + 1) (stablePsum R (Nat.succ_ne_zero j)) := by
    refine ext_specialization fun d ↦ ?_
    rw [map_mul, map_natCast, specialization_of, coe_stableSymmetricProj_stableEsymm,
      MvPolynomial.mul_esymm_eq_sum (Fin d) R (m + 1), map_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun p _ ↦ p.2 - 1) ?_ ?_ ?_ ?_
    · intro p hp; obtain ⟨ha, hlt⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_antidiagonal] at ha; exact Finset.mem_range.mpr (by omega)
    · intro p₁ hp₁ p₂ hp₂ hj
      obtain ⟨ha₁, hlt₁⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨ha₂, hlt₂⟩ := Finset.mem_filter.mp hp₂
      rw [Finset.mem_antidiagonal] at ha₁ ha₂; ext <;> omega
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨(m - j, j + 1), Finset.mem_filter.mpr
        ⟨Finset.mem_antidiagonal.mpr (by omega), by omega⟩, by omega⟩
    · intro p hp; obtain ⟨ha, hlt⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_antidiagonal] at ha
      have hp2 : p.2 - 1 + 1 = p.2 := by omega
      have hp1 : m - (p.2 - 1) = p.1 := by omega
      have hsign : (-1 : MvPolynomial (Fin d) R) ^ (m + 1 + 1) * (-1) ^ p.1 = (-1) ^ (p.2 - 1) := by
        rw [← pow_add, show m + 1 + 1 + p.1 = (p.2 - 1) + 2 * (p.1 + 1) by omega,
          pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      simp only [map_mul, map_pow, map_neg, map_one, specialization_of,
        coe_stableSymmetricProj_stableEsymm, coe_stableSymmetricProj_stablePsum, hp1, hp2]
      rw [← mul_assoc, ← mul_assoc, hsign]
  have hω := congrArg (omega R) he
  rw [map_mul, map_natCast, omega_of_stableEsymm, map_sum] at hω
  refine hω.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [map_mul, map_mul, map_pow, map_neg, map_one, omega_of_stableEsymm, omega_of_stablePsum]
  calc
    (-1 : SymmetricFunction R) ^ j * DirectSum.of _ (m - j) (stableHsymm R (m - j)) *
        ((-1) ^ (j + 1 + 1) * DirectSum.of _ (j + 1) (stablePsum R (Nat.succ_ne_zero j))) =
      (-1 : SymmetricFunction R) ^ (2 * (j + 1)) *
        (DirectSum.of _ (m - j) (stableHsymm R (m - j)) *
          DirectSum.of _ (j + 1) (stablePsum R (Nat.succ_ne_zero j))) := by
      rw [show 2 * (j + 1) = j + (j + 1 + 1) by omega, pow_add]; ring
    _ = DirectSum.of _ (m - j) (stableHsymm R (m - j)) *
          DirectSum.of _ (j + 1) (stablePsum R (Nat.succ_ne_zero j)) := by
      rw [pow_mul, neg_one_sq, one_pow, one_mul]

private theorem frobeniusSplit_of_stablePsum_succ {t : ℕ} (ht : 1 ≤ t) (m : ℕ) :
    frobeniusSplit R t (DirectSum.of _ (m + 1) (stablePsum R (Nat.succ_ne_zero m))) =
      if h : t ∣ m + 1 then
        (t : R) • DirectSum.of _ ((m + 1) / t)
          (stablePsum R (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos m) h) ht)))
      else 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hnewt := congrArg (frobeniusSplit R t)
      (mul_of_stableHsymm_eq_sum_of_stablePsum (R := R) (Nat.le_add_left 1 m))
    rw [map_mul, map_natCast, frobeniusSplit_of_stableHsymm, Finset.sum_range_succ,
      Nat.add_sub_cancel, Nat.sub_self, stableHsymm_zero, of_stableSymmetricOne, one_mul,
      map_add, map_sum] at hnewt
    by_cases hdvd : t ∣ m + 1
    · rw [dite_eq_left hdvd]; rw [ite_eq_left hdvd] at hnewt
      obtain ⟨q, hq⟩ := hdvd
      rcases q with _ | r; · simp at hq
      have hdiv : (m + 1) / t = r + 1 := by rw [hq, Nat.mul_div_right _ ht]
      have hlhs : ((m + 1 : ℕ) : SymmetricFunction R) *
          DirectSum.of _ ((m + 1) / t) (stableHsymm R ((m + 1) / t)) =
          (t : R) • (((r + 1 : ℕ) : SymmetricFunction R) *
            DirectSum.of _ (r + 1) (stableHsymm R (r + 1))) := by
        rw [hdiv, hq, Algebra.smul_def, map_natCast, Nat.cast_mul, mul_assoc]
      have hsum : (∑ j ∈ Finset.range m,
            frobeniusSplit R t (DirectSum.of _ (m - j) (stableHsymm R (m - j)) *
              DirectSum.of _ (j + 1) (stablePsum R (Nat.succ_ne_zero j)))) =
          (t : R) • ∑ i ∈ Finset.range r,
            DirectSum.of _ (r - i) (stableHsymm R (r - i)) *
              DirectSum.of _ (i + 1) (stablePsum R (Nat.succ_ne_zero i)) := by
        rw [Finset.smul_sum]; symm
        refine sum_nbij_ne_zero (M := SymmetricFunction R) (fun i ↦ t * (i + 1) - 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi ⊢
          have hlt : t * (i + 1) < m + 1 := by
            rw [hq]; exact Nat.mul_lt_mul_of_pos_left (by omega) ht
          have hp : 1 ≤ t * (i + 1) := Nat.mul_pos ht (Nat.succ_pos i)
          omega
        · intro i₁ _ i₂ _ heq
          have hp₁ : 1 ≤ t * (i₁ + 1) := Nat.mul_pos ht (Nat.succ_pos i₁)
          have hp₂ : 1 ≤ t * (i₂ + 1) := Nat.mul_pos ht (Nat.succ_pos i₂)
          have := Nat.eq_of_mul_eq_mul_left ht (show t * (i₁ + 1) = t * (i₂ + 1) by omega)
          omega
        · intro j hj hne; rw [Finset.mem_range] at hj
          have hdj : t ∣ j + 1 := by
            by_contra hnd; exact hne (by rw [map_mul, ih j hj, dite_eq_right hnd, mul_zero])
          obtain ⟨c, hc⟩ := hdj
          rcases c with _ | c'; · simp at hc
          have hcr : c' < r := by
            by_contra hgt
            have : t * (r + 1) ≤ t * (c' + 1) := Nat.mul_le_mul_left t (by omega)
            omega
          exact ⟨c', Finset.mem_range.mpr hcr, by rw [← hc]; omega⟩
        · intro i hi; rw [Finset.mem_range] at hi
          have hpos : 1 ≤ t * (i + 1) := Nat.mul_pos ht (Nat.succ_pos i)
          have hj1 : t * (i + 1) - 1 + 1 = t * (i + 1) := by omega
          have hmj : m - (t * (i + 1) - 1) = t * (r - i) := by
            have : t * (r - i) + t * (i + 1) = t * (r + 1) := by
              rw [← mul_add, show r - i + (i + 1) = r + 1 by omega]
            omega
          have hlt_m : t * (i + 1) - 1 < m := by
            have hlt : t * (i + 1) < m + 1 := by
              rw [hq]; exact Nat.mul_lt_mul_of_pos_left (by omega) ht
            omega
          rw [map_mul, ih (t * (i + 1) - 1) hlt_m, hmj, frobeniusSplit_of_stableHsymm,
            ite_eq_left (dvd_mul_right t (r - i)), Nat.mul_div_right (r - i) ht]
          have hd_i : t ∣ t * (i + 1) - 1 + 1 := by rw [hj1]; exact dvd_mul_right t (i + 1)
          rw [dite_eq_left hd_i, mul_smul_comm]; congr 2
          have hdiv_i : (t * (i + 1) - 1 + 1) / t = i + 1 := by
            rw [hj1, Nat.mul_div_right (i + 1) ht]
          exact ext_specialization fun d ↦ by
            simp only [specialization_of, coe_stableSymmetricProj_stablePsum, hdiv_i]
      have hnewt_r0 := mul_of_stableHsymm_eq_sum_of_stablePsum (R := R) (Nat.le_add_left 1 r)
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, stableHsymm_zero,
        of_stableSymmetricOne, one_mul] at hnewt_r0
      have hnewt_r := congrArg ((t : R) • ·) hnewt_r0
      rw [smul_add] at hnewt_r
      rw [hlhs, hsum, hnewt_r] at hnewt
      refine (add_left_cancel hnewt.symm).trans (congrArg ((t : R) • ·) ?_)
      exact ext_specialization fun d ↦ by
        simp only [specialization_of, coe_stableSymmetricProj_stablePsum, hdiv]
    · rw [dite_eq_right hdvd]; rw [ite_eq_right hdvd, mul_zero] at hnewt
      have hsum0 : (∑ j ∈ Finset.range m,
          frobeniusSplit R t (DirectSum.of _ (m - j) (stableHsymm R (m - j)) *
            DirectSum.of _ (j + 1) (stablePsum R (Nat.succ_ne_zero j)))) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [map_mul, frobeniusSplit_of_stableHsymm, ih j (Finset.mem_range.mp hj)]
          by_cases h1 : t ∣ m - j
          · have h2 : ¬ t ∣ j + 1 := fun h2 ↦ hdvd (by
              have := Finset.mem_range.mp hj
              exact (show (m - j) + (j + 1) = m + 1 by omega) ▸ dvd_add h1 h2)
            rw [dite_eq_right h2, mul_zero]
          · rw [ite_eq_right h1, zero_mul]
      rw [hsum0, zero_add] at hnewt; exact hnewt.symm

/-- **Action of $\varphi_t$ on power sums $p_k$**: for $t \ge 1$ and $k \ne 0$,
$\varphi_t(p_k) = t\, p_{k / t}$ if $t \mid k$ and $0$ otherwise. -/
theorem frobeniusSplit_of_stablePsum {t k : ℕ} (ht : 1 ≤ t) (hk : k ≠ 0) :
    frobeniusSplit R t (DirectSum.of _ k (stablePsum R hk)) =
      if h : t ∣ k then
        (t : R) • DirectSum.of _ (k / t)
          (stablePsum R (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) h) ht)))
      else 0 := by
  rcases k with _ | m; · exact absurd rfl hk
  exact frobeniusSplit_of_stablePsum_succ ht m

/-- Explicit divisible branch of `frobeniusSplit_of_stablePsum`. -/
theorem frobeniusSplit_of_stablePsum_of_dvd {t k : ℕ} (ht : 1 ≤ t) (hk : k ≠ 0) (hdvd : t ∣ k) :
    frobeniusSplit R t (DirectSum.of _ k (stablePsum R hk)) =
      (t : R) • DirectSum.of _ (k / t) (stablePsum R
        (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hdvd) ht))) := by
  rw [frobeniusSplit_of_stablePsum ht hk, dite_eq_left hdvd]

/-- Explicit indivisible branch of `frobeniusSplit_of_stablePsum`. -/
theorem frobeniusSplit_of_stablePsum_of_not_dvd {t k : ℕ} (ht : 1 ≤ t) (hk : k ≠ 0)
    (hndvd : ¬ t ∣ k) :
    frobeniusSplit R t (DirectSum.of _ k (stablePsum R hk)) = 0 := by
  rw [frobeniusSplit_of_stablePsum ht hk, dite_eq_right hndvd]

end ActionOnBases

end TauCeti.SymmetricFunction

/-! ### 3. Root-of-unity specialization in $n t$ and $n t + 1$ variables -/

namespace CyclotomicTwist

/-- **Interleaved root-of-unity twisted variables** $(\zeta^a x_i)_{0 \le i < n,\, 0 \le a < t}$
indexed by `Fin (n * t)` via `finProdFinEquiv : Fin n × Fin t ≃ Fin (n * t)`. -/
def twistedVars {S : Type*} [CommSemiring S] (t : ℕ) (ζ : S) {n : ℕ} (x : Fin n → S) :
    Fin (n * t) → S :=
  fun k ↦ ζ ^ ((finProdFinEquiv.symm k).2 : ℕ) * x (finProdFinEquiv.symm k).1

/-- Definitional expansion of `twistedVars`. -/
theorem twistedVars_def {S : Type*} [CommSemiring S] (t : ℕ) (ζ : S) {n : ℕ} (x : Fin n → S)
    (k : Fin (n * t)) :
    twistedVars t ζ x k = ζ ^ ((finProdFinEquiv.symm k).2 : ℕ) * x (finProdFinEquiv.symm k).1 :=
  (rfl)

/-- Coordinate evaluation of `twistedVars` via `finProdFinEquiv`. -/
@[simp, grind =] theorem twistedVars_finProdFinEquiv {S : Type*} [CommSemiring S] (t : ℕ) (ζ : S)
    {n : ℕ} (x : Fin n → S) (i : Fin n) (a : Fin t) :
    twistedVars t ζ x (finProdFinEquiv (i, a)) = ζ ^ (a : ℕ) * x i := by
  rw [twistedVars_def, Equiv.symm_apply_apply]

/-- **Block-ordered root-of-unity twisted variables** $(X, \zeta X, \dots, \zeta^{t-1} X)$ indexed
by `Fin (t * n)` via `finProdFinEquiv : Fin t × Fin n ≃ Fin (t * n)`. -/
def twistedVarsBlock {S : Type*} [CommSemiring S] (t : ℕ) (ζ : S) {n : ℕ} (x : Fin n → S) :
    Fin (t * n) → S :=
  fun k ↦ ζ ^ ((finProdFinEquiv.symm k).1 : ℕ) * x (finProdFinEquiv.symm k).2

/-- Definitional expansion of `twistedVarsBlock`. -/
theorem twistedVarsBlock_def {S : Type*} [CommSemiring S] (t : ℕ) (ζ : S) {n : ℕ} (x : Fin n → S)
    (k : Fin (t * n)) :
    twistedVarsBlock t ζ x k =
      ζ ^ ((finProdFinEquiv.symm k).1 : ℕ) * x (finProdFinEquiv.symm k).2 := (rfl)

/-- Coordinate evaluation of `twistedVarsBlock` via `finProdFinEquiv`. -/
@[simp, grind =] theorem twistedVarsBlock_finProdFinEquiv {S : Type*} [CommSemiring S] (t : ℕ)
    (ζ : S) {n : ℕ} (x : Fin n → S) (a : Fin t) (i : Fin n) :
    twistedVarsBlock t ζ x (finProdFinEquiv (a, i)) = ζ ^ (a : ℕ) * x i := by
  rw [twistedVarsBlock_def, Equiv.symm_apply_apply]

end CyclotomicTwist

private theorem prod_sub_pow_mul_of_isPrimitiveRoot {D : Type*} [CommRing D] [IsDomain D] {t : ℕ}
    (ht : 0 < t) {ζ : D} (hζ : IsPrimitiveRoot ζ t) (x y : D) :
    ∏ a : Fin t, (x - ζ ^ (a : ℕ) * y) = x ^ t - y ^ t := by
  have : NeZero t := ⟨ht.ne'⟩
  rw [hζ.pow_sub_pow_eq_prod_sub_mul x y ht]
  refine Finset.prod_nbij (fun a : Fin t ↦ ζ ^ (a : ℕ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro a _
    exact (Polynomial.mem_nthRootsFinset ht 1).mpr
      (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
  · intro a _ b _ hab; exact Fin.ext (hζ.pow_inj a.isLt b.isLt hab)
  · intro η hη
    obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset ht 1).mp hη)
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩

/-- **Universal cyclotomic linear-factor product**: in any commutative ring $S$, if $t \ge 1$ and
$\zeta \in S$ is a root of $\Phi_t(X)$, then $\prod_{a = 0}^{t - 1} (1 - \zeta^a X) = 1 - X^t$ in
$S[X]$. -/
theorem Polynomial.prod_one_sub_pow_mul_X_eq_of_isRoot_cyclotomic {S : Type*} [CommRing S] {t : ℕ}
    (ht : 1 ≤ t) {ζ : S} (hζ : (Polynomial.cyclotomic t S).IsRoot ζ) :
    (∏ a : Fin t, (1 - Polynomial.C (ζ ^ (a : ℕ)) * Polynomial.X : Polynomial S)) =
      1 - Polynomial.X ^ t := by
  have hz₀ := Complex.isPrimitiveRoot_exp t (by omega)
  set z₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / t)
  have hzC : IsPrimitiveRoot (Polynomial.C z₀ : Polynomial ℂ) t :=
    hz₀.map_of_injective Polynomial.C_injective
  have hC := prod_sub_pow_mul_of_isPrimitiveRoot ht hzC 1 Polynomial.X
  rw [one_pow] at hC
  let P : Polynomial (Polynomial ℤ) :=
    (∏ a : Fin t, (1 - Polynomial.C (Polynomial.X ^ (a : ℕ)) * Polynomial.X)) -
      (1 - Polynomial.X ^ t)
  have hmapC : Polynomial.map (Polynomial.aeval z₀).toRingHom P = 0 := by
    simp only [P, Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_one, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [← hC]
    refine sub_eq_zero.mpr (Finset.prod_congr rfl fun a _ ↦ ?_)
    rw [map_pow, Polynomial.aeval_X, map_pow]
  have hdvd : ∀ r : ℕ, Polynomial.cyclotomic t ℤ ∣ P.coeff r := fun r ↦ by
    rw [Polynomial.cyclotomic_eq_minpoly hz₀ ht]
    refine minpoly.isIntegrallyClosed_dvd (hz₀.isIntegral ht) ?_
    simpa [Polynomial.coeff_map] using congrArg (fun Q : Polynomial ℂ ↦ Q.coeff r) hmapC
  have haevalS : Polynomial.aeval ζ (Polynomial.cyclotomic t ℤ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hζ.eq_zero
  have hmapS : Polynomial.map (Polynomial.aeval ζ).toRingHom P = 0 := by
    ext r; obtain ⟨q, hq⟩ := hdvd r; simp [Polynomial.coeff_map, hq, haevalS]
  simp only [P, Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe] at hmapS
  refine (Finset.prod_congr rfl fun a _ ↦ ?_).trans (sub_eq_zero.mp hmapS)
  simp only [map_pow, Polynomial.aeval_X]

namespace TauCeti.SymmetricFunction

open TauCeti DirectSum Finset MvPolynomial TensorProduct CyclotomicTwist
open scoped YoungDiagram
open YoungDiagram (ofPartition card_ofPartition)
open Polynomial (prod_one_sub_pow_mul_X_eq_of_isRoot_cyclotomic)

section RootOfUnitySpecialization

section SymmetryEquiv
variable {R S : Type*} [CommRing R] [CommSemiring S] [Algebra R S]

private theorem isSymmetric_specialization (d : ℕ) (f : SymmetricFunction R) :
    (specialization R d f).IsSymmetric := by
  induction f using DirectSum.induction_on with
  | zero => rw [map_zero]; exact fun _ ↦ map_zero _
  | of m g =>
    rw [specialization_of]
    exact (mem_symmetricHomogeneousSubmodule.mp (stableSymmetricProj R m d g).2).1
  | add _ _ h₁ h₂ => rw [map_add]; exact h₁.add h₂

private theorem rename_equiv_specialization {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂)
    (f : SymmetricFunction R) :
    MvPolynomial.rename e (specialization R d₁ f) = specialization R d₂ f := by
  have hd : d₁ = d₂ := by simpa using Fintype.card_eq.mpr ⟨e⟩
  subst hd; exact isSymmetric_specialization d₁ f e

private theorem aeval_comp_equiv_specialization {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) (v : Fin d₂ → S)
    (f : SymmetricFunction R) :
    MvPolynomial.aeval (v ∘ e) (specialization R d₁ f) =
      MvPolynomial.aeval v (specialization R d₂ f) := by
  rw [← MvPolynomial.aeval_rename, rename_equiv_specialization]

/-- Permutation invariance between block-ordered `twistedVarsBlock` on `Fin (t * n)` and
interleaved `twistedVars` on `Fin (n * t)`. -/
@[simp, grind =] theorem aeval_twistedVarsBlock_specialization (t : ℕ) (ζ : S) {n : ℕ}
    (x : Fin n → S) (f : SymmetricFunction R) :
    MvPolynomial.aeval (twistedVarsBlock t ζ x) (specialization R (t * n) f) =
      MvPolynomial.aeval (twistedVars t ζ x) (specialization R (n * t) f) := by
  let e : Fin (t * n) ≃ Fin (n * t) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin t) (Fin n)).trans finProdFinEquiv)
  have hcomp : twistedVarsBlock t ζ x = twistedVars t ζ x ∘ e :=
    funext fun k ↦ by simp [e, twistedVarsBlock_def, twistedVars_def]
  rw [hcomp, aeval_comp_equiv_specialization]
end SymmetryEquiv

private noncomputable def stretchSeries {S : Type*} [CommRing S] {t : ℕ} (ht : 1 ≤ t) :
    PowerSeries S →+* PowerSeries S where
  toFun F := PowerSeries.mk fun m ↦ if t ∣ m then PowerSeries.coeff (m / t) F else 0
  map_one' := by
    ext m; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hm : m = 0
    · subst hm; simp
    · rw [ite_eq_right hm]
      split_ifs with hd hdiv
      · obtain ⟨q, rfl⟩ := hd; rw [Nat.mul_div_right q ht] at hdiv
        exact absurd (by simp [hdiv]) hm
      · rfl
      · rfl
  map_mul' F G := by
    ext m; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    by_cases hm : t ∣ m
    · obtain ⟨q, rfl⟩ := hm
      rw [ite_eq_left (dvd_mul_right t q), Nat.mul_div_right q ht]
      refine sum_nbij_ne_zero (fun p : ℕ × ℕ ↦ (t * p.1, t * p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_antidiagonal.mpr (by rw [← mul_add, Finset.mem_antidiagonal.mp hp])
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left ht (Prod.mk.inj h).1)
          (Nat.eq_of_mul_eq_mul_left ht (Prod.mk.inj h).2)
      · intro p hp hne; rw [Finset.mem_antidiagonal] at hp
        have h1 : t ∣ p.1 := by by_contra hn1; exact hne (by rw [ite_eq_right hn1, zero_mul])
        have h2 : t ∣ p.2 := by by_contra hn2; exact hne (by rw [ite_eq_right hn2, mul_zero])
        obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
        refine ⟨(a, b), Finset.mem_antidiagonal.mpr ?_, Prod.ext ha.symm hb.symm⟩
        exact Nat.eq_of_mul_eq_mul_left ht (by rw [mul_add, ← ha, ← hb, hp])
      · intro p _
        rw [ite_eq_left (dvd_mul_right t p.1), ite_eq_left (dvd_mul_right t p.2),
          Nat.mul_div_right p.1 ht, Nat.mul_div_right p.2 ht]
    · rw [ite_eq_right hm]; symm
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : t ∣ p.1
      · rw [ite_eq_right fun h2 ↦ hm (hp ▸ dvd_add h1 h2), mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  map_zero' := by ext m; simp [PowerSeries.coeff_mk]
  map_add' F G := by ext m; simp only [PowerSeries.coeff_mk, map_add]; split_ifs <;> simp

private theorem stretchSeries_C {S : Type*} [CommRing S] {t : ℕ} (ht : 1 ≤ t) (a : S) :
    stretchSeries ht (PowerSeries.C a) = PowerSeries.C a := by
  ext m
  simp only [stretchSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_C]
  by_cases hm : m = 0
  · subst hm; simp
  · rw [ite_eq_right hm]
    split_ifs with hd hdiv
    · obtain ⟨q, rfl⟩ := hd; rw [Nat.mul_div_right q ht] at hdiv
      exact absurd (by simp [hdiv]) hm
    · rfl
    · rfl

private theorem stretchSeries_X {S : Type*} [CommRing S] {t : ℕ} (ht : 1 ≤ t) :
    stretchSeries ht (PowerSeries.X : PowerSeries S) = PowerSeries.X ^ t := by
  ext m
  simp only [stretchSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk,
    PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  by_cases hm : m = t
  · subst hm; simp [Nat.div_self ht]
  · rw [ite_eq_right hm]
    split_ifs with hd hdiv
    · obtain ⟨q, rfl⟩ := hd; rw [Nat.mul_div_right q ht] at hdiv
      exact absurd (by simp [hdiv]) hm
    · rfl
    · rfl

section SpecializationTheorems
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- **Root-of-unity specialization in $n t$ variables (cyclotomic form)**: over any commutative
$R$-algebra $S$, if $t \ge 1$ and $\Phi_t(\zeta) = 0$, then
$\pi_{n t}(f)(\zeta^a x_i) = \pi_n(\varphi_t(f))(x_0^t, \dots, x_{n-1}^t)$. -/
theorem aeval_twistedVars_specialization_of_isRoot_cyclotomic {t : ℕ} (ht : 1 ≤ t) {ζ : S}
    (hζ : (Polynomial.cyclotomic t S).IsRoot ζ) {n : ℕ} (x : Fin n → S) (f : SymmetricFunction R) :
    MvPolynomial.aeval (twistedVars t ζ x) (specialization R (n * t) f) =
      MvPolynomial.aeval (fun i : Fin n ↦ x i ^ t)
        (specialization R n (frobeniusSplit R t f)) := by
  have hsingle (c : S) :
      (∏ a : Fin t, PowerSeries.mk fun m ↦ (ζ ^ (a : ℕ) * c) ^ m) =
        stretchSeries ht (PowerSeries.mk fun k ↦ (c ^ t) ^ k) := by
    let Q : PowerSeries S := 1 - PowerSeries.C (c ^ t) * PowerSeries.X ^ t
    have hprodQ : (∏ a : Fin t, (1 - PowerSeries.C (ζ ^ (a : ℕ) * c) * PowerSeries.X)) = Q := by
      have hev := congrArg
        (Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C c * PowerSeries.X))
        (prod_one_sub_pow_mul_X_eq_of_isRoot_cyclotomic ht hζ)
      simp only [map_prod, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_sub, Polynomial.eval₂_one,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X] at hev
      refine (Finset.prod_congr rfl fun a _ ↦ ?_).trans (hev.trans ?_)
      · rw [map_mul, mul_assoc]
      · rw [mul_pow, ← map_pow]
    have hG : (∏ a : Fin t, PowerSeries.mk fun m ↦ (ζ ^ (a : ℕ) * c) ^ m) * Q = 1 := by
      rw [← hprodQ, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun a _ ↦
        powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (ζ ^ (a : ℕ) * c)
    have hstretchQ : stretchSeries ht (1 - PowerSeries.C (c ^ t) * PowerSeries.X) = Q := by
      rw [map_sub, map_one, map_mul, stretchSeries_C, stretchSeries_X]
    have hQH : Q * stretchSeries ht (PowerSeries.mk fun k ↦ (c ^ t) ^ k) = 1 := by
      rw [mul_comm, ← hstretchQ, ← map_mul, powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one, map_one]
    calc
      (∏ a : Fin t, PowerSeries.mk fun m ↦ (ζ ^ (a : ℕ) * c) ^ m) =
          (∏ a : Fin t, PowerSeries.mk fun m ↦ (ζ ^ (a : ℕ) * c) ^ m) *
            (Q * stretchSeries ht (PowerSeries.mk fun k ↦ (c ^ t) ^ k)) := by rw [hQH, mul_one]
      _ = ((∏ a : Fin t, PowerSeries.mk fun m ↦ (ζ ^ (a : ℕ) * c) ^ m) * Q) *
            stretchSeries ht (PowerSeries.mk fun k ↦ (c ^ t) ^ k) := (mul_assoc _ _ _).symm
      _ = stretchSeries ht (PowerSeries.mk fun k ↦ (c ^ t) ^ k) := by rw [hG, one_mul]
  have hser : PowerSeries.mk
      (fun r ↦ MvPolynomial.aeval (twistedVars t ζ x) (MvPolynomial.hsymm (Fin (n * t)) R r)) =
      stretchSeries ht (PowerSeries.mk fun k ↦
        MvPolynomial.aeval (fun i : Fin n ↦ x i ^ t) (MvPolynomial.hsymm (Fin n) R k)) := by
    rw [mk_aeval_hsymm_eq_prod_mk_pow, mk_aeval_hsymm_eq_prod_mk_pow, map_prod,
      ← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simpa only [twistedVars_finProdFinEquiv] using hsingle (x i)
  let φ₁ : SymmetricFunction R →ₐ[R] S :=
    (MvPolynomial.aeval (twistedVars t ζ x)).comp (specialization R (n * t))
  let φ₂ : SymmetricFunction R →ₐ[R] S :=
    ((MvPolynomial.aeval fun i : Fin n ↦ x i ^ t).comp (specialization R n)).comp
      (frobeniusSplit R t)
  refine DFunLike.congr_fun (algHom_ext_hsymm (f := φ₁) (g := φ₂) fun r ↦ ?_) f
  have hr := congrArg (PowerSeries.coeff (r + 1)) hser
  simp only [PowerSeries.coeff_mk, stretchSeries, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    at hr
  simp only [φ₁, φ₂, AlgHom.comp_apply, specialization_of, coe_stableSymmetricProj_stableHsymm,
    frobeniusSplit_of_stableHsymm]
  rw [hr]
  split_ifs with hdvd
  · rw [specialization_of, coe_stableSymmetricProj_stableHsymm]
  · rw [map_zero, map_zero]

/-- **Root-of-unity specialization in $n t$ variables**: when `[NoZeroDivisors S]`, $t \ge 1$, and
`hζ : IsPrimitiveRoot ζ t`, $\pi_{n t}(f)(\zeta^a x_i) = \pi_n(\varphi_t(f))(x_0^t, \dots,
x_{n-1}^t)$. -/
theorem aeval_twistedVars_specialization [NoZeroDivisors S] {t : ℕ} (ht : 1 ≤ t) {ζ : S}
    (hζ : IsPrimitiveRoot ζ t) {n : ℕ} (x : Fin n → S) (f : SymmetricFunction R) :
    MvPolynomial.aeval (twistedVars t ζ x) (specialization R (n * t) f) =
      MvPolynomial.aeval (fun i : Fin n ↦ x i ^ t)
        (specialization R n (frobeniusSplit R t f)) := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  · let : IsDomain S := NoZeroDivisors.to_isDomain S
    exact aeval_twistedVars_specialization_of_isRoot_cyclotomic ht (hζ.isRoot_cyclotomic ht) x f

/-- **Root-of-unity specialization in $n t + 1$ variables with an extra variable $y$ (cyclotomic
form)** over any commutative $R$-algebra $S$. -/
theorem aeval_snoc_twistedVars_specialization_of_isRoot_cyclotomic {t : ℕ} (ht : 1 ≤ t) {ζ : S}
    (hζ : (Polynomial.cyclotomic t S).IsRoot ζ) {n : ℕ} (x : Fin n → S) (y : S)
    (f : SymmetricFunction R) :
    MvPolynomial.aeval (Fin.snoc (twistedVars t ζ x) y) (specialization R (n * t + 1) f) =
      Polynomial.eval₂
        ((MvPolynomial.aeval (fun i : Fin n ↦ x i ^ t)).toRingHom.comp
          (specialization R n).toRingHom)
        y (frobeniusSplitPoly R t f) := by
  have hsnoc : Sum.elim (twistedVars t ζ x) (fun _ : Fin 1 ↦ y) ∘
      (finSumFinEquiv (m := n * t) (n := 1)).symm = Fin.snoc (twistedVars t ζ x) y := by
    funext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · have hlast : (finSumFinEquiv (m := n * t) (n := 1)).symm (Fin.last (n * t)) = Sum.inr 0 := by
        rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_right]
        exact Fin.ext (Nat.add_zero (n * t)).symm
      rw [Function.comp_apply, hlast, Sum.elim_inr, Fin.snoc_last]
    · have hcast : (finSumFinEquiv (m := n * t) (n := 1)).symm i.castSucc = Sum.inl i := by
        rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_left]; rfl
      rw [Function.comp_apply, hcast, Sum.elim_inl, Fin.snoc_castSucc]
  rw [← hsnoc, ← MvPolynomial.aeval_rename, ← splitSpecialization_comul,
    frobeniusSplitPoly_eq_comp_addXY, AlgHom.comp_apply, addXY_def, Bialgebra.comulAlgHom_apply]
  let evSym : SymmetricFunction R →ₐ[R] S :=
    (MvPolynomial.aeval (fun i : Fin n ↦ x i ^ t)).comp (specialization R n)
  let evPoly : Polynomial (SymmetricFunction R) →ₐ[R] S :=
    { Polynomial.eval₂RingHom evSym.toRingHom y with
      commutes' := fun r ↦ by simp [Polynomial.eval₂_eq_eval_map, Polynomial.map_C] }
  have hevPoly (P : Polynomial (SymmetricFunction R)) :
      Polynomial.eval₂
        ((MvPolynomial.aeval (fun i : Fin n ↦ x i ^ t)).toRingHom.comp
          (specialization R n).toRingHom) y P = evPoly P := rfl
  let lhsHom : BiSym R →ₐ[R] S :=
    (MvPolynomial.aeval (Sum.elim (twistedVars t ζ x) (fun _ : Fin 1 ↦ y))).comp
      (splitSpecialization R (n * t) 1)
  let rhsHom : BiSym R →ₐ[R] S :=
    evPoly.comp (Algebra.TensorProduct.productMap
      (Polynomial.CAlgHom.comp (frobeniusSplit R t))
      ((Polynomial.mapAlgHom (Algebra.ofId R (SymmetricFunction R))).comp (evalSinglePoly R)))
  rw [hevPoly]
  change lhsHom (Coalgebra.comul (R := R) f) = rhsHom (Coalgebra.comul (R := R) f)
  refine DFunLike.congr_fun (Algebra.TensorProduct.ext (f := lhsHom) (g := rhsHom)
    (AlgHom.ext fun a ↦ ?_) (AlgHom.ext fun b ↦ ?_)) (Coalgebra.comul (R := R) f)
  · simp only [lhsHom, rhsHom, AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      splitSpecialization_tmul, map_one, mul_one, MvPolynomial.aeval_rename, Sum.elim_comp_inl,
      aeval_twistedVars_specialization_of_isRoot_cyclotomic ht hζ,
      Algebra.TensorProduct.productMap_apply_tmul, Polynomial.CAlgHom_apply, ← hevPoly,
      Polynomial.eval₂_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  · simp only [lhsHom, rhsHom, AlgHom.restrictScalars_apply, AlgHom.comp_apply,
      Algebra.TensorProduct.includeRight_apply, splitSpecialization_tmul, map_one, one_mul,
      MvPolynomial.aeval_rename, Sum.elim_comp_inr, Algebra.TensorProduct.productMap_apply_tmul,
      Polynomial.coe_mapAlgHom]
    change MvPolynomial.aeval (fun _ : Fin 1 ↦ y) (specialization R 1 b) =
      Polynomial.eval₂ evSym.toRingHom y
        (Polynomial.map (algebraMap R (SymmetricFunction R)) (evalSinglePoly R b))
    rw [Polynomial.eval₂_map, show evSym.toRingHom.comp (algebraMap R (SymmetricFunction R)) =
      algebraMap R S by ext r; simp [evSym], ← Polynomial.aeval_def]
    let evX : MvPolynomial (Fin 1) R →ₐ[R] Polynomial R :=
      MvPolynomial.aeval fun _ : Fin 1 ↦ (Polynomial.X : Polynomial R)
    let evY : MvPolynomial (Fin 1) R →ₐ[R] S := MvPolynomial.aeval fun _ : Fin 1 ↦ y
    have hhom : (Polynomial.aeval (R := R) y).comp evX = evY :=
      MvPolynomial.algHom_ext fun _ ↦ by simp [evX, evY]
    simpa [evalSinglePoly_def, evX, evY] using (DFunLike.congr_fun hhom (specialization R 1 b)).symm

/-- **Root-of-unity specialization in $n t + 1$ variables with an extra variable $y$**: under
`[NoZeroDivisors S]`, $t \ge 1$, and `hζ : IsPrimitiveRoot ζ t`. -/
theorem aeval_snoc_twistedVars_specialization [NoZeroDivisors S] {t : ℕ} (ht : 1 ≤ t) {ζ : S}
    (hζ : IsPrimitiveRoot ζ t) {n : ℕ} (x : Fin n → S) (y : S) (f : SymmetricFunction R) :
    MvPolynomial.aeval (Fin.snoc (twistedVars t ζ x) y) (specialization R (n * t + 1) f) =
      Polynomial.eval₂
        ((MvPolynomial.aeval (fun i : Fin n ↦ x i ^ t)).toRingHom.comp
          (specialization R n).toRingHom)
        y (frobeniusSplitPoly R t f) := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  · let : IsDomain S := NoZeroDivisors.to_isDomain S
    exact aeval_snoc_twistedVars_specialization_of_isRoot_cyclotomic ht
      (hζ.isRoot_cyclotomic ht) x y f
end SpecializationTheorems

/-- **Sharpness of `[NoZeroDivisors S]` under `IsPrimitiveRoot`**: in $S = \mathbb{Z} \times
\mathbb{Z}$, $\zeta = (1, -1)$ satisfies `IsPrimitiveRoot ζ 2`, yet on $h_1 \in
\Lambda_{\mathbb{Z}}$ with $n = 1$ and $x_0 = (1, 1)$ the $2$-variable specialization evaluates to
$(2, 0) \ne (0, 0)$. -/
theorem exists_isPrimitiveRoot_aeval_twistedVars_ne :
    ∃ (ζ : ℤ × ℤ), IsPrimitiveRoot ζ 2 ∧
      let x : Fin 1 → ℤ × ℤ := fun _ ↦ (1, 1)
      let f : SymmetricFunction ℤ := DirectSum.of _ 1 (stableHsymm ℤ 1)
      MvPolynomial.aeval (twistedVars 2 ζ x) (specialization ℤ (1 * 2) f) ≠
        MvPolynomial.aeval (fun i : Fin 1 ↦ x i ^ 2)
          (specialization ℤ 1 (frobeniusSplit ℤ 2 f)) := by
  refine ⟨(1, -1),
    IsPrimitiveRoot.mk_of_lt (1, -1) (by decide) (by ext <;> simp) fun l hl1 hl2 ↦ ?_, ?_⟩
  · have hl : l = 1 := by omega
    subst hl; intro h; have h2 := congrArg Prod.snd h; norm_num at h2
  · intro x f heq
    have hrhs : MvPolynomial.aeval (fun i : Fin 1 ↦ x i ^ 2)
        (specialization ℤ 1 (frobeniusSplit ℤ 2 f)) = 0 := by
      simp [f, frobeniusSplit_of_stableHsymm]
    have hf_psum : f = DirectSum.of _ 1 (stablePsum ℤ one_ne_zero) := by
      have h1 := mul_of_stableHsymm_eq_sum_of_stablePsum (R := ℤ) (le_rfl : 1 ≤ 1)
      simpa [f, stableHsymm_zero, of_stableSymmetricOne] using h1
    have hspec : specialization ℤ (1 * 2) f = MvPolynomial.X 0 + MvPolynomial.X 1 := by
      rw [hf_psum, specialization_of, coe_stableSymmetricProj_stablePsum, MvPolynomial.psum]
      change ∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) ℤ) ^ 1 = _
      rw [Fin.sum_univ_two, pow_one, pow_one]
    have hlhs : (MvPolynomial.aeval (twistedVars 2 (1, -1) x) (specialization ℤ (1 * 2) f)).1 =
        2 := by
      rw [hspec, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      simp [twistedVars_def, finProdFinEquiv, x]
    rw [hrhs] at heq
    have : (2 : ℤ) = 0 := hlhs.symm.trans (congrArg Prod.fst heq)
    omega
end RootOfUnitySpecialization

/-! ### 4. Recovery at $q = 0$ and horizontal-strip skew Schur expansion -/

section SkewSchurExpansion

private theorem skewSchurPoly_one (R : Type*) [CommSemiring R] (mu ν : YoungDiagram) :
    skewSchurPoly 1 R mu ν =
      if ν.InterlacedBy mu then MvPolynomial.X 0 ^ (ν.card - mu.card) else 0 := by
  by_cases h : ν.InterlacedBy mu
  · rw [ite_eq_left h, skewSchurPoly_eq_sum]
    let T₀ : BoundedSkewSSYT 1 mu ν :=
      ⟨{ entry := fun _ _ ↦ 0, le := h.le, row_weak' := fun _ _ _ ↦ le_rfl,
         col_strict' := fun hi h₁ h₂ ↦ absurd (h.mem_of_lt hi h₂) h₁,
         zeros_inner' := fun _ ↦ rfl, zeros' := fun _ ↦ rfl },
       fun _ _ _ ↦ Nat.zero_lt_one⟩
    have huniq : ∀ T : BoundedSkewSSYT 1 mu ν, T = T₀ := fun T ↦
      Subtype.ext (SkewSemistandardYoungTableau.ext fun i j ↦ by
        by_cases hc : (i, j) ∈ ν.cells \ mu.cells
        · exact Nat.lt_one_iff.mp (T.entry_lt hc)
        · exact T.1.zeros_of_notMem_sdiff hc)
    rw [Finset.sum_eq_single T₀ (fun T _ hne ↦ absurd (huniq T) hne)
      (fun hnot ↦ absurd (Finset.mem_univ T₀) hnot)]
    have hw : T₀.weight = Finsupp.single 0 (ν.card - mu.card) :=
      Finsupp.ext fun i ↦ by
        rw [Fin.eq_zero i, Finsupp.single_eq_same]
        have hsum := T₀.sum_weight; rwa [Fin.sum_univ_one] at hsum
    rw [hw, MvPolynomial.X_pow_eq_monomial]
  · rw [ite_eq_right h, skewSchurPoly_eq_sum]
    have hempty : IsEmpty (BoundedSkewSSYT 1 mu ν) := ⟨fun T ↦ h <|
      YoungDiagram.interlacedBy_iff.mpr fun i ↦
        ⟨by
          by_contra hlt; push Not at hlt
          have hmem_ν : (i + 1, mu.rowLen i) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
          have hmem_top : (i, mu.rowLen i) ∈ ν := ν.up_left_mem (Nat.le_succ i) le_rfl hmem_ν
          have hnot_top : (i, mu.rowLen i) ∉ mu := fun hm ↦
            lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp hm)
          have hnot_bot : (i + 1, mu.rowLen i) ∉ mu := fun hm ↦
            not_lt_of_ge (mu.rowLen_anti i (i + 1) (Nat.le_succ i))
              (YoungDiagram.mem_iff_lt_rowLen.mp hm)
          have he₀ : T.1 i (mu.rowLen i) = 0 := Nat.lt_one_iff.mp
            (T.entry_lt (Finset.mem_sdiff.mpr
              ⟨(YoungDiagram.mem_cells _).mpr hmem_top, mt (YoungDiagram.mem_cells _).mp hnot_top⟩))
          have he₁ : T.1 (i + 1) (mu.rowLen i) = 0 := Nat.lt_one_iff.mp
            (T.entry_lt (Finset.mem_sdiff.mpr
              ⟨(YoungDiagram.mem_cells _).mpr hmem_ν, mt (YoungDiagram.mem_cells _).mp hnot_bot⟩))
          have hstrict := T.1.col_strict (Nat.lt_succ_self i) hnot_top hmem_ν
          rw [he₀, he₁] at hstrict; exact Nat.lt_irrefl 0 hstrict,
        YoungDiagram.rowLen_le_of_le T.1.le i⟩⟩
    simp

variable {R : Type*} [CommRing R]

/-- **Single-variable specialization of a skew Schur function**: $\mathrm{ev}_q(s_{\nu / \mu})$
equals $q^{|\nu| - |\mu|}$ when `ν.InterlacedBy mu` and $0$ otherwise. -/
@[simp, grind =] theorem evalSinglePoly_of_stableSkewSchur (mu ν : YoungDiagram) :
    evalSinglePoly R (DirectSum.of _ (ν.card - mu.card) (stableSkewSchur R mu ν)) =
      if ν.InterlacedBy mu then Polynomial.X ^ (ν.card - mu.card) else 0 := by
  rw [evalSinglePoly_def, AlgHom.comp_apply, specialization_of_stableSkewSchur, skewSchurPoly_one]
  split_ifs <;> simp

/-- Single-variable specialization of a straight Schur function $s_\lambda$. -/
theorem evalSinglePoly_of_stableSchur_shapePartition (lam : YoungDiagram) :
    evalSinglePoly R (DirectSum.of _ lam.card (stableSchur R (shapePartition lam))) =
      if lam.colLen 0 ≤ 1 then Polynomial.X ^ lam.card else 0 := by
  have hcard_bot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
  rw [← of_stableSkewSchur_bot, evalSinglePoly_of_stableSkewSchur, hcard_bot, Nat.sub_zero]
  refine if_congr ⟨fun h ↦ ?_, fun h ↦ YoungDiagram.interlacedBy_iff.mpr fun i ↦ ?_⟩ rfl rfl
  · by_contra hgt
    have hmem : (1, 0) ∈ lam := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    have h0 : lam.rowLen 1 = 0 :=
      Nat.le_zero.mp (by simpa using (YoungDiagram.interlacedBy_iff.mp h 0).1)
    exact absurd (YoungDiagram.mem_iff_lt_rowLen.mp hmem) (by simp [h0])
  · rw [YoungDiagram.rowLen_bot, YoungDiagram.rowLen_eq_zero_of_colLen_le (h.trans (by omega))]
    exact ⟨le_rfl, Nat.zero_le _⟩

/-- **Evaluating $\varphi_t^q(f)$ at $q = 0$ recovers $\varphi_t(f)$**. -/
@[simp, grind =] theorem eval_zero_frobeniusSplitPoly (t : ℕ) (f : SymmetricFunction R) :
    (frobeniusSplitPoly R t f).eval 0 = frobeniusSplit R t f := by
  let ev₀ : Polynomial (SymmetricFunction R) →ₐ[R] SymmetricFunction R :=
    { Polynomial.evalRingHom 0 with
      commutes' := fun r ↦ by
        change Polynomial.eval 0 (algebraMap R (Polynomial (SymmetricFunction R)) r) = _
        rw [Polynomial.algebraMap_apply, Polynomial.eval_C] }
  have hev (p : Polynomial (SymmetricFunction R)) : ev₀ p = p.eval 0 := rfl
  rw [← hev]
  refine DFunLike.congr_fun (algHom_ext_hsymm (f := ev₀.comp (frobeniusSplitPoly R t))
    (g := frobeniusSplit R t) fun r ↦ ?_) f
  rw [AlgHom.comp_apply, frobeniusSplitPoly_of_stableHsymm, map_sum, Finset.sum_eq_single 0]
  · rw [hev, Nat.sub_zero, hsymmZ_natCast, pow_zero, mul_one, Polynomial.eval_C]
  · intro k _ hk0
    rw [hev, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, zero_pow hk0, mul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

private theorem hallInner_of_stableSchur_part_cast {a b : ℕ} (hab : a = b)
    (p : a.Partition) (q : b.Partition) (hpq : ofPartition p ≠ ofPartition q) :
    hallInner R (DirectSum.of _ a (stableSchur R p)) (DirectSum.of _ b (stableSchur R q)) = 0 := by
  subst hab
  rw [hallInner_of_same, stableHallInner_stableSchur, ite_eq_right fun h ↦ hpq (congrArg _ h)]

private theorem hallInner_of_stableSchur_shapePartition (mu ν : YoungDiagram) :
    hallInner R (DirectSum.of _ mu.card (stableSchur R (shapePartition mu)))
      (DirectSum.of _ ν.card (stableSchur R (shapePartition ν))) =
        if mu = ν then 1 else 0 := by
  by_cases h : mu = ν
  · subst h; rw [hallInner_of_same, stableHallInner_stableSchur, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right h]
    by_cases hc : mu.card = ν.card
    · exact hallInner_of_stableSchur_part_cast hc _ _
        (by simpa [ofPartition_shapePartition] using h)
    · exact hallInner_of_ne hc _ _

/-- **Bi-alphabet coproduct of a skew Schur function**: for any Young diagrams `mu` and `lam`,
$\Delta_{X + Y}(s_{\lambda / \mu}) = \sum_{\mu \subseteq \nu \subseteq \lambda} s_{\lambda / \nu}
\otimes s_{\nu / \mu}$. -/
theorem addXY_of_stableSkewSchur (mu lam : YoungDiagram) :
    addXY R (DirectSum.of _ (lam.card - mu.card) (stableSkewSchur R mu lam)) =
      ∑ ν ∈ lam.subdiagrams.filter (mu ≤ ·),
        (DirectSum.of _ (lam.card - ν.card) (stableSkewSchur R ν lam) : SymmetricFunction R) ⊗ₜ[R]
          DirectSum.of _ (ν.card - mu.card) (stableSkewSchur R mu ν) := by
  let F : ℕ → Type _ := fun n ↦ stableSymmetricSubmodule R n
  have hcomul : Coalgebra.comul (R := R) (A := SymmetricFunction R)
      (DirectSum.of F (lam.card - mu.card) (stableSkewSchur R mu lam)) =
      ∑ ν ∈ lam.subdiagrams.filter (mu ≤ ·),
        (DirectSum.of F (ν.card - mu.card) (stableSkewSchur R mu ν) : SymmetricFunction R) ⊗ₜ[R]
          DirectSum.of F (lam.card - ν.card) (stableSkewSchur R ν lam) := by
    by_cases hle : mu ≤ lam
    · let A := SymmetricFunction R
      let s (κ : YoungDiagram) : A := DirectSum.of F κ.card (stableSchur R (shapePartition κ))
      let fl : A →ₗ[R] R := hallInner R (s mu)
      let proj : A ⊗[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] A :=
        (TensorProduct.lid R (A ⊗[R] A)).toLinearMap.comp (fl.rTensor (A ⊗[R] A))
      have hproj (x : A) (u : A ⊗[R] A) : proj (x ⊗ₜ[R] u) = fl x • u := by simp [proj]
      have hpick {outer : YoungDiagram} (ho : mu ≤ outer) (g : YoungDiagram → A ⊗[R] A) :
          ∑ κ ∈ outer.subdiagrams, (if mu = κ then (1 : R) else 0) • g κ = g mu := by
        rw [Finset.sum_eq_single mu (fun κ _ hne ↦ by rw [ite_eq_right hne.symm, zero_smul])
          (fun hnot ↦ absurd (YoungDiagram.mem_subdiagrams.mpr ho) hnot), ite_eq_left rfl, one_smul]
      have hcoassoc := congrArg proj (Coalgebra.coassoc_apply (R := R) (s lam))
      have hlhs : proj (Coalgebra.comul.lTensor A (Coalgebra.comul (R := R) (s lam))) =
          Coalgebra.comul (R := R)
            (DirectSum.of F (lam.card - mu.card) (stableSkewSchur R mu lam)) := by
        rw [comul_of_stableSchur_shapePartition, map_sum, map_sum]
        refine (Finset.sum_congr rfl fun κ _ ↦ ?_).trans
          (hpick hle fun κ ↦
            Coalgebra.comul (R := R)
              (DirectSum.of F (lam.card - κ.card) (stableSkewSchur R κ lam)))
        rw [LinearMap.lTensor_tmul, hproj]
        exact congrArg (· • _) (hallInner_of_stableSchur_shapePartition mu κ)
      have hrhs : proj (TensorProduct.assoc R A A A
            (Coalgebra.comul.rTensor A (Coalgebra.comul (R := R) (s lam)))) =
          ∑ ν ∈ lam.subdiagrams.filter (mu ≤ ·),
            (DirectSum.of F (ν.card - mu.card) (stableSkewSchur R mu ν) : A) ⊗ₜ[R]
              DirectSum.of F (lam.card - ν.card) (stableSkewSchur R ν lam) := by
        rw [comul_of_stableSchur_shapePartition, map_sum, map_sum, map_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [LinearMap.rTensor_tmul, comul_of_stableSchur_shapePartition, TensorProduct.sum_tmul,
          map_sum, map_sum]
        have hinner (κ : YoungDiagram) :
            proj (TensorProduct.assoc R A A A ((s κ ⊗ₜ[R]
              (DirectSum.of F (ν.card - κ.card) (stableSkewSchur R κ ν) : A)) ⊗ₜ[R]
              DirectSum.of F (lam.card - ν.card) (stableSkewSchur R ν lam))) =
              (if mu = κ then (1 : R) else 0) •
                ((DirectSum.of F (ν.card - κ.card) (stableSkewSchur R κ ν) : A) ⊗ₜ[R]
                  DirectSum.of F (lam.card - ν.card) (stableSkewSchur R ν lam)) := by
          rw [TensorProduct.assoc_tmul, hproj]
          exact congrArg (· • _) (hallInner_of_stableSchur_shapePartition mu κ)
        rw [Finset.sum_congr rfl fun κ _ ↦ hinner κ]
        by_cases hμν : mu ≤ ν
        · rw [ite_eq_left hμν, hpick hμν]
        · rw [ite_eq_right hμν]
          refine Finset.sum_eq_zero fun κ hκ ↦ ?_
          rw [ite_eq_right fun (heq : mu = κ) ↦ hμν (heq ▸ YoungDiagram.mem_subdiagrams.mp hκ),
            zero_smul]
      exact hlhs.symm.trans (hcoassoc.symm.trans hrhs)
    · have hempty : lam.subdiagrams.filter (mu ≤ ·) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun ν hν hμν ↦
          hle (hμν.trans (YoungDiagram.mem_subdiagrams.mp hν))
      rw [of_stableSkewSchur_eq_zero_of_not_le hle, map_zero, hempty, Finset.sum_empty]
  have hswap := congrArg (TensorProduct.comm R (SymmetricFunction R) (SymmetricFunction R)) hcomul
  rw [Coalgebra.comm_comul, map_sum] at hswap
  rw [addXY_def, Bialgebra.comulAlgHom_apply, hswap]
  exact Finset.sum_congr rfl fun _ _ ↦
    TensorProduct.comm_tmul R (SymmetricFunction R) (SymmetricFunction R) _ _

/-- **Horizontal-strip skew Schur expansion of $\varphi_t^q(s_{\lambda / \mu})$**. -/
theorem frobeniusSplitPoly_of_stableSkewSchur (t : ℕ) (mu lam : YoungDiagram) :
    frobeniusSplitPoly R t (DirectSum.of _ (lam.card - mu.card) (stableSkewSchur R mu lam)) =
      ∑ ν ∈ lam.subdiagrams.filter (fun ν ↦ mu ≤ ν ∧ ν.InterlacedBy mu),
        Polynomial.C
          (frobeniusSplit R t (DirectSum.of _ (lam.card - ν.card) (stableSkewSchur R ν lam))) *
          Polynomial.X ^ (ν.card - mu.card) := by
  rw [frobeniusSplitPoly_eq_comp_addXY, AlgHom.comp_apply, addXY_of_stableSkewSchur, map_sum]
  conv_rhs => rw [← Finset.filter_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply, Polynomial.CAlgHom_apply,
    AlgHom.comp_apply, evalSinglePoly_of_stableSkewSchur]
  split_ifs with hint
  · rw [map_pow]; simp
  · rw [map_zero, mul_zero]

/-- Simplified filter form of `frobeniusSplitPoly_of_stableSkewSchur`. -/
theorem frobeniusSplitPoly_of_stableSkewSchur_interlacedBy (t : ℕ) (mu lam : YoungDiagram) :
    frobeniusSplitPoly R t (DirectSum.of _ (lam.card - mu.card) (stableSkewSchur R mu lam)) =
      ∑ ν ∈ lam.subdiagrams.filter (·.InterlacedBy mu),
        Polynomial.C
          (frobeniusSplit R t (DirectSum.of _ (lam.card - ν.card) (stableSkewSchur R ν lam))) *
          Polynomial.X ^ (ν.card - mu.card) := by
  rw [frobeniusSplitPoly_of_stableSkewSchur]
  exact Finset.sum_congr
    (Finset.filter_congr fun ν _ ↦ ⟨And.right, fun h ↦ ⟨h.le, h⟩⟩) fun _ _ ↦ rfl

/-- **Straight-shape horizontal-strip expansion of $\varphi_t^q(s_\lambda)$** (diagram form). -/
theorem frobeniusSplitPoly_of_stableSchur_shapePartition (t : ℕ) (lam : YoungDiagram) :
    frobeniusSplitPoly R t (DirectSum.of _ lam.card (stableSchur R (shapePartition lam))) =
      ∑ k ∈ Finset.range (lam.rowLen 0 + 1),
        Polynomial.C (frobeniusSplit R t
          (DirectSum.of _ (lam.card - (YoungDiagram.horizontal k).card)
            (stableSkewSchur R (YoungDiagram.horizontal k) lam))) *
          Polynomial.X ^ k := by
  rw [← of_stableSkewSchur_bot, frobeniusSplitPoly_of_stableSkewSchur]; symm
  refine Finset.sum_bij (fun k _ ↦ YoungDiagram.horizontal k) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_range] at hk
    refine Finset.mem_filter.mpr ⟨YoungDiagram.mem_subdiagrams.mpr fun ⟨i, j⟩ hc ↦ ?_,
      bot_le, YoungDiagram.interlacedBy_iff.mpr fun i ↦ ?_⟩
    · obtain ⟨rfl, hj⟩ := YoungDiagram.mem_horizontal.mp hc
      exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    · rw [YoungDiagram.rowLen_horizontal_succ, YoungDiagram.rowLen_bot]
      exact ⟨le_rfl, Nat.zero_le _⟩
  · intro k₁ _ k₂ _ heq
    simpa [YoungDiagram.card_horizontal] using congrArg YoungDiagram.card heq
  · intro ν hν; obtain ⟨hνlam, -, hint⟩ := Finset.mem_filter.mp hν
    have hle : ν.rowLen 0 ≤ lam.rowLen 0 :=
      YoungDiagram.rowLen_le_of_le (YoungDiagram.mem_subdiagrams.mp hνlam) 0
    refine ⟨ν.rowLen 0, Finset.mem_range.mpr (by omega),
      YoungDiagram.rowLen_injective (funext fun i ↦ ?_)⟩
    rcases i with _ | i
    · exact YoungDiagram.rowLen_horizontal_zero _
    · rw [YoungDiagram.rowLen_horizontal_succ]
      exact (Nat.le_zero.mp (by simpa using (YoungDiagram.interlacedBy_iff.mp hint i).1)).symm
  · intro k _; congr 1
    have hcard_bot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
    rw [YoungDiagram.card_horizontal, hcard_bot, Nat.sub_zero]

/-- **Straight-shape horizontal-strip expansion of $\varphi_t^q(s_\lambda)$** (partition form). -/
theorem frobeniusSplitPoly_of_stableSchur (t : ℕ) {n : ℕ} (lam : n.Partition) :
    frobeniusSplitPoly R t (DirectSum.of _ n (stableSchur R lam)) =
      ∑ k ∈ Finset.range ((ofPartition lam).rowLen 0 + 1),
        Polynomial.C (frobeniusSplit R t
          (DirectSum.of _ ((ofPartition lam).card - (YoungDiagram.horizontal k).card)
            (stableSkewSchur R (YoungDiagram.horizontal k) (ofPartition lam)))) *
          Polynomial.X ^ k := by
  have hof : DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) n (stableSchur R lam) =
      DirectSum.of _ (ofPartition lam).card (stableSchur R (shapePartition (ofPartition lam))) :=
    ext_specialization fun _ ↦ by simp [schurPoly_eq_rename]
  rw [hof, frobeniusSplitPoly_of_stableSchur_shapePartition]

end SkewSchurExpansion

end TauCeti.SymmetricFunction
