module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Log
public import PaperLib.RingTheory.PowerSeries.DieudonneDwork
public import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

import Mathlib.Algebra.BigOperators.Field
import TauCeti.RingTheory.PowerSeries.Geometric
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Plethystic Exponentials, Plethystic Logarithms, and Macdonald--MacMahon Generating Series

This module develops Adams-twisted plethystic divisor and Möbius transforms, plethystic
exponentials and logarithms on univariate formal power series over commutative
$\mathbb{Q}$-algebras, their mutual inversion and exponential group isomorphism, single-monomial
and infinite Euler product expansions in the coefficientwise topology, and the Macdonald
symmetric-power, MacMahon plane-partition, and degree-zero
Maulik--Nekrasov--Okounkov--Pandharipande partition generating series.

## Main declarations
- `PowerSeries.plethysticDivisorTransform`, `PowerSeries.plethysticMoebiusTransform`,
  `PowerSeries.divisorTransform`, `PowerSeries.moebiusTransform`: $\psi$-twisted and ordinary
  plethystic divisor and Möbius transforms on $A\llbracket X \rrbracket$.
- `PowerSeries.plethysticExpWith`, `PowerSeries.plethysticLogWith`, `PowerSeries.plethysticExp`,
  `PowerSeries.plethysticLog`, `PowerSeries.plethysticExpUnitsWith`,
  `PowerSeries.plethysticExpUnits`: plethystic exponentials, logarithms, and unit liftings.
- `PowerSeries.plethysticDivisorLinearEquiv`, `PowerSeries.divisorLinearEquiv`,
  `PowerSeries.plethysticExpMulEquivWith`, `PowerSeries.plethysticExpMulEquiv`: Möbius inversion
  and group isomorphism between $(A\llbracket X \rrbracket_+, +)$ and
  $(1 + A\llbracket X \rrbracket_+, \cdot)$.
- `PowerSeries.oneSubXPowUnit`, `PowerSeries.plethysticExp_zsmul_X_pow`,
  `PowerSeries.hasProd_plethysticExp_euler_product`,
  `PowerSeries.plethysticExp_eq_tprod_euler_product`: single-monomial units and Euler products.
- `PowerSeries.macMahonSeries`, `PowerSeries.macMahonUnit`, `PowerSeries.plethysticExp_zsmul_X`,
  `PowerSeries.plethysticExp_mk_natCast_eq_macMahonSeries`,
  `PowerSeries.coeff_logOf_macMahonSeries`,
  `PowerSeries.rescale_neg_one_plethysticExp_zsmul_mk_natCast`: Macdonald, MacMahon, and MNOP
  generating series.
- `PowerSeries.exists_nontrivial_plethysticExp_ne_one`,
  `PowerSeries.exists_nontrivial_adamsFamily`, `PowerSeries.plethysticExp_X_ne_exp`,
  `PowerSeries.macMahonSeries_ne_plethysticExp_X`,
  `PowerSeries.rescale_neg_one_macMahonSeries_ne_self`: non-vacuity and separation witnesses over
  nontrivial commutative $\mathbb{Q}$-algebras.
-/

@[expose] public section

namespace PowerSeries
open scoped PowerSeries

/-! ### Adams-twisted plethystic divisor and Möbius transforms, exponentials, and logarithms -/
section TransformsAndDefs
variable {A : Type*} [CommRing A] [Algebra ℚ A]
/-- The $\psi$-twisted plethystic divisor transform $\mathcal{F}_\psi \colon
A\llbracket X \rrbracket \to A\llbracket X \rrbracket$ sending $f$ to the series with zero constant
term and $n$-th coefficient $\sum_{d \mid n} \frac{1}{d}\,\psi_d([X^{n/d}] f)$ ($n \ge 1$). -/
noncomputable def plethysticDivisorTransform (ψ : ℕ → A →+ A) : A⟦X⟧ →ₗ[ℚ] A⟦X⟧ where
  toFun f := mk fun n ↦ if n = 0 then 0 else
    ∑ d ∈ n.divisors, algebraMap ℚ A (1 / (d : ℚ)) * ψ d (coeff (n / d) f)
  map_add' f g := by
    ext n; simp only [coeff_mk, map_add]; split_ifs <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' q f := by
    ext n; simp only [coeff_mk, RingHom.id_apply, coeff_smul]; split_ifs
    · simp
    · rw [Algebra.smul_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [map_rat_smul (ψ d), Algebra.smul_def]; ring

/-- Explicit series formula for `plethysticDivisorTransform`. -/
theorem plethysticDivisorTransform_def (ψ : ℕ → A →+ A) (f : A⟦X⟧) :
    plethysticDivisorTransform ψ f = mk fun n ↦ if n = 0 then 0 else
      ∑ d ∈ n.divisors, algebraMap ℚ A (1 / (d : ℚ)) * ψ d (coeff (n / d) f) := rfl

/-- The $n$-th coefficient of `plethysticDivisorTransform ψ f`. -/
@[simp, grind =] theorem coeff_plethysticDivisorTransform (ψ : ℕ → A →+ A) (f : A⟦X⟧) (n : ℕ) :
    coeff n (plethysticDivisorTransform ψ f) = if n = 0 then 0 else
      ∑ d ∈ n.divisors, algebraMap ℚ A (1 / (d : ℚ)) * ψ d (coeff (n / d) f) := by
  rw [plethysticDivisorTransform_def, coeff_mk]

/-- The constant coefficient of `plethysticDivisorTransform ψ f` vanishes. -/
@[simp, grind =] theorem constantCoeff_plethysticDivisorTransform (ψ : ℕ → A →+ A) (f : A⟦X⟧) :
    constantCoeff (plethysticDivisorTransform ψ f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_plethysticDivisorTransform, ite_eq_left rfl]

/-- Projecting out the constant term leaves `plethysticDivisorTransform` unchanged. -/
theorem plethysticDivisorTransform_sub_C_constantCoeff (ψ : ℕ → A →+ A) (f : A⟦X⟧) :
    plethysticDivisorTransform ψ (f - C (constantCoeff f)) = plethysticDivisorTransform ψ f := by
  ext n; rw [coeff_plethysticDivisorTransform, coeff_plethysticDivisorTransform]
  split_ifs with hn
  · rfl
  · refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hnd : n / d ≠ 0 := fun h0 ↦
      hn (by rw [← Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd), h0, zero_mul])
    rw [map_sub, coeff_C_of_ne_zero hnd, sub_zero]

/-- The $\psi$-twisted Möbius plethystic inverse transform $\mathcal{M}_\psi \colon
A\llbracket X \rrbracket \to A\llbracket X \rrbracket$ sending $h$ to the series with zero constant
term and $n$-th coefficient $\sum_{d \mid n} \frac{\mu(d)}{d}\,\psi_d([X^{n/d}] h)$ ($n \ge 1$). -/
noncomputable def plethysticMoebiusTransform (ψ : ℕ → A →+ A) : A⟦X⟧ →ₗ[ℚ] A⟦X⟧ where
  toFun h := mk fun n ↦ if n = 0 then 0 else
    ∑ d ∈ n.divisors,
      algebraMap ℚ A ((ArithmeticFunction.moebius d : ℚ) / (d : ℚ)) * ψ d (coeff (n / d) h)
  map_add' f g := by
    ext n; simp only [coeff_mk, map_add]; split_ifs <;> simp [mul_add, Finset.sum_add_distrib]
  map_smul' q f := by
    ext n; simp only [coeff_mk, RingHom.id_apply, coeff_smul]; split_ifs
    · simp
    · rw [Algebra.smul_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [map_rat_smul (ψ d), Algebra.smul_def]; ring

/-- Explicit series formula for `plethysticMoebiusTransform`. -/
theorem plethysticMoebiusTransform_def (ψ : ℕ → A →+ A) (h : A⟦X⟧) :
    plethysticMoebiusTransform ψ h = mk fun n ↦ if n = 0 then 0 else
      ∑ d ∈ n.divisors,
        algebraMap ℚ A ((ArithmeticFunction.moebius d : ℚ) / (d : ℚ)) * ψ d (coeff (n / d) h) := rfl

/-- The $n$-th coefficient of `plethysticMoebiusTransform ψ h`. -/
@[simp, grind =] theorem coeff_plethysticMoebiusTransform (ψ : ℕ → A →+ A) (h : A⟦X⟧) (n : ℕ) :
    coeff n (plethysticMoebiusTransform ψ h) = if n = 0 then 0 else
      ∑ d ∈ n.divisors,
        algebraMap ℚ A ((ArithmeticFunction.moebius d : ℚ) / (d : ℚ)) * ψ d (coeff (n / d) h) := by
  rw [plethysticMoebiusTransform_def, coeff_mk]

/-- The constant coefficient of `plethysticMoebiusTransform ψ h` vanishes. -/
@[simp, grind =] theorem constantCoeff_plethysticMoebiusTransform (ψ : ℕ → A →+ A) (h : A⟦X⟧) :
    constantCoeff (plethysticMoebiusTransform ψ h) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_plethysticMoebiusTransform, ite_eq_left rfl]

/-- The ordinary plethystic divisor transform $\mathcal{F}$ ($\psi_k = \mathrm{id}_A$). -/
noncomputable def divisorTransform : A⟦X⟧ →ₗ[ℚ] A⟦X⟧ :=
  plethysticDivisorTransform (fun _ ↦ AddMonoidHom.id A)

/-- Definition of `divisorTransform` via `plethysticDivisorTransform` with identity maps. -/
theorem divisorTransform_def (f : A⟦X⟧) :
    divisorTransform f = plethysticDivisorTransform (fun _ ↦ AddMonoidHom.id A) f := rfl

/-- The $n$-th coefficient of the ordinary plethystic divisor transform `divisorTransform f`. -/
@[simp, grind =] theorem coeff_divisorTransform (f : A⟦X⟧) (n : ℕ) :
    coeff n (divisorTransform f) = if n = 0 then 0 else
      ∑ d ∈ n.divisors, algebraMap ℚ A (1 / (d : ℚ)) * coeff (n / d) f := by
  simp [divisorTransform]

/-- The constant coefficient of `divisorTransform f` vanishes. -/
@[simp, grind =] theorem constantCoeff_divisorTransform (f : A⟦X⟧) :
    constantCoeff (divisorTransform f) = 0 := constantCoeff_plethysticDivisorTransform _ f

/-- The ordinary Möbius plethystic inverse transform $\mathcal{M}$ ($\psi_k = \mathrm{id}_A$). -/
noncomputable def moebiusTransform : A⟦X⟧ →ₗ[ℚ] A⟦X⟧ :=
  plethysticMoebiusTransform (fun _ ↦ AddMonoidHom.id A)

/-- Definition of `moebiusTransform` via `plethysticMoebiusTransform` with identity maps. -/
theorem moebiusTransform_def (h : A⟦X⟧) :
    moebiusTransform h = plethysticMoebiusTransform (fun _ ↦ AddMonoidHom.id A) h := rfl

/-- The $n$-th coefficient of the ordinary Möbius inverse transform `moebiusTransform h`. -/
@[simp, grind =] theorem coeff_moebiusTransform (h : A⟦X⟧) (n : ℕ) :
    coeff n (moebiusTransform h) = if n = 0 then 0 else
      ∑ d ∈ n.divisors,
        algebraMap ℚ A ((ArithmeticFunction.moebius d : ℚ) / (d : ℚ)) * coeff (n / d) h := by
  simp [moebiusTransform]

/-- The constant coefficient of `moebiusTransform h` vanishes. -/
@[simp, grind =] theorem constantCoeff_moebiusTransform (h : A⟦X⟧) :
    constantCoeff (moebiusTransform h) = 0 := constantCoeff_plethysticMoebiusTransform _ h

/-- The $\psi$-twisted plethystic exponential $\mathrm{PExp}_\psi(f) :=
\exp_A(\mathcal{F}_\psi(f)) \in 1 + A\llbracket X \rrbracket_+$. -/
noncomputable def plethysticExpWith (ψ : ℕ → A →+ A) (f : A⟦X⟧) : A⟦X⟧ :=
  (exp A).subst (plethysticDivisorTransform ψ f)

/-- Definition of `plethysticExpWith` via substitution into `exp`. -/
theorem plethysticExpWith_def (ψ : ℕ → A →+ A) (f : A⟦X⟧) :
    plethysticExpWith ψ f = (exp A).subst (plethysticDivisorTransform ψ f) := rfl

/-- The constant coefficient of `plethysticExpWith ψ f` equals `1`. -/
@[simp, grind =] theorem constantCoeff_plethysticExpWith (ψ : ℕ → A →+ A) (f : A⟦X⟧) :
    constantCoeff (plethysticExpWith ψ f) = 1 :=
  constantCoeff_subst_exp (constantCoeff_plethysticDivisorTransform ψ f)

/-- Projecting out the constant term leaves `plethysticExpWith` unchanged. -/
theorem plethysticExpWith_sub_C_constantCoeff (ψ : ℕ → A →+ A) (f : A⟦X⟧) :
    plethysticExpWith ψ (f - C (constantCoeff f)) = plethysticExpWith ψ f := by
  rw [plethysticExpWith, plethysticDivisorTransform_sub_C_constantCoeff, plethysticExpWith]

/-- The $\psi$-twisted plethystic logarithm $\mathrm{PLog}_\psi(g) :=
\mathcal{M}_\psi(\log_A(1 + (g - 1))) \in A\llbracket X \rrbracket_+$. -/
noncomputable def plethysticLogWith (ψ : ℕ → A →+ A) (g : A⟦X⟧) : A⟦X⟧ :=
  plethysticMoebiusTransform ψ (logOf g)

/-- Definition of `plethysticLogWith` via `plethysticMoebiusTransform` and `logOf`. -/
theorem plethysticLogWith_def (ψ : ℕ → A →+ A) (g : A⟦X⟧) :
    plethysticLogWith ψ g = plethysticMoebiusTransform ψ (logOf g) := rfl

/-- The constant coefficient of `plethysticLogWith ψ g` vanishes. -/
@[simp, grind =] theorem constantCoeff_plethysticLogWith (ψ : ℕ → A →+ A) (g : A⟦X⟧) :
    constantCoeff (plethysticLogWith ψ g) = 0 :=
  constantCoeff_plethysticMoebiusTransform ψ (logOf g)

/-- The ordinary plethystic exponential $\mathrm{PExp}(f) := \exp_A(\mathcal{F}(f))$. -/
noncomputable def plethysticExp (f : A⟦X⟧) : A⟦X⟧ :=
  plethysticExpWith (fun _ ↦ AddMonoidHom.id A) f

/-- Definition of `plethysticExp` via `divisorTransform` and `exp`. -/
theorem plethysticExp_def (f : A⟦X⟧) : plethysticExp f = (exp A).subst (divisorTransform f) := rfl

/-- The constant coefficient of `plethysticExp f` equals `1`. -/
@[simp, grind =] theorem constantCoeff_plethysticExp (f : A⟦X⟧) :
    constantCoeff (plethysticExp f) = 1 := constantCoeff_plethysticExpWith _ f

/-- The ordinary plethystic logarithm $\mathrm{PLog}(g) := \mathcal{M}(\log_A(1 + (g - 1)))$. -/
noncomputable def plethysticLog (g : A⟦X⟧) : A⟦X⟧ :=
  plethysticLogWith (fun _ ↦ AddMonoidHom.id A) g

/-- Definition of `plethysticLog` via `moebiusTransform` and `logOf`. -/
theorem plethysticLog_def (g : A⟦X⟧) : plethysticLog g = moebiusTransform (logOf g) := rfl

/-- The constant coefficient of `plethysticLog g` vanishes. -/
@[simp, grind =] theorem constantCoeff_plethysticLog (g : A⟦X⟧) :
    constantCoeff (plethysticLog g) = 0 := constantCoeff_plethysticLogWith _ g
end TransformsAndDefs

/-! ### Möbius inversion of the plethystic divisor transform and exponential group isomorphism -/
section Isomorphism
private lemma sum_divisors_moebius_rat (c : ℕ) :
    (∑ a ∈ c.divisors, (ArithmeticFunction.moebius a : ℚ)) = if c = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ ↦ (f c : ℚ))
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply, Int.cast_sum] at h
  simpa using h
section MoebiusInversion
variable {A : Type*} [CommRing A] [Algebra ℚ A]
private lemma expand_divisor_double_sum_reindex
    (ψ : ℕ → A →+ A) (hψ_mul : ∀ {j k : ℕ}, 1 ≤ j → 1 ≤ k → (ψ j).comp (ψ k) = ψ (j * k))
    (w₁ w₂ : ℕ → ℚ) (f : A⟦X⟧) {n : ℕ} (hn : n ≠ 0) : (∑ d ∈ n.divisors,
      algebraMap ℚ A (w₁ d) * ψ d (coeff (n / d) (mk fun m ↦ if m = 0 then 0 else
        ∑ e ∈ m.divisors, algebraMap ℚ A (w₂ e) * ψ e (coeff (m / e) f)))) =
    ∑ c ∈ n.divisors, (∑ a ∈ c.divisors, algebraMap ℚ A (w₁ a * w₂ (c / a))) *
      ψ c (coeff (n / c) f) := by
  have hexp :
      (∑ d ∈ n.divisors,
        algebraMap ℚ A (w₁ d) * ψ d (coeff (n / d) (mk fun m ↦ if m = 0 then 0 else
          ∑ e ∈ m.divisors, algebraMap ℚ A (w₂ e) * ψ e (coeff (m / e) f)))) =
      ∑ p ∈ n.divisors.sigma (fun d ↦ (n / d).divisors),
        algebraMap ℚ A (w₁ p.1 * w₂ p.2) * ψ (p.1 * p.2) (coeff (n / (p.1 * p.2)) f) := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hnd0 : n / d ≠ 0 := fun h0 ↦
      hn (by rw [← Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd), h0, zero_mul])
    simp only [coeff_mk, ite_eq_right hnd0, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hpsi_smul : ψ d (algebraMap ℚ A (w₂ e) * ψ e (coeff (n / d / e) f)) =
        algebraMap ℚ A (w₂ e) * ψ d (ψ e (coeff (n / d / e) f)) := by
      simpa [Algebra.smul_def] using map_rat_smul (ψ d) (w₂ e) (ψ e (coeff (n / d / e) f))
    have hcomp : ψ d (ψ e (coeff (n / d / e) f)) = ψ (d * e) (coeff (n / (d * e)) f) := by
      have hc := DFunLike.congr_fun
        (hψ_mul (Nat.pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors he)) (coeff (n / d / e) f)
      simpa [Nat.div_div_eq_div_mul] using hc
    rw [hpsi_smul, hcomp, ← mul_assoc, ← map_mul]
  rw [hexp]
  have hbij :
      (∑ p ∈ n.divisors.sigma (fun d ↦ (n / d).divisors),
        algebraMap ℚ A (w₁ p.1 * w₂ p.2) * ψ (p.1 * p.2) (coeff (n / (p.1 * p.2)) f)) =
      ∑ p ∈ n.divisors.sigma (fun c ↦ c.divisors),
        algebraMap ℚ A (w₁ p.2 * w₂ (p.1 / p.2)) * ψ p.1 (coeff (n / p.1) f) := by
    refine Finset.sum_nbij' (fun p ↦ ⟨p.1 * p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1 / q.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d, e⟩ hp; simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hdn, _⟩, ⟨hed, hend0⟩⟩ := hp
      exact ⟨⟨Nat.mul_dvd_of_dvd_div hdn hed, hn⟩, ⟨dvd_mul_right d e,
        mul_ne_zero (fun h ↦ hend0 (by simp [h]))
          (Nat.pos_of_dvd_of_pos hed (Nat.pos_of_ne_zero hend0)).ne'⟩⟩
    · rintro ⟨c, a⟩ hq; simp only [Finset.mem_sigma, Nat.mem_divisors] at hq ⊢
      obtain ⟨⟨hcn, _⟩, ⟨hac, hc0⟩⟩ := hq
      have ha0 : 0 < a := Nat.pos_of_dvd_of_pos hac (Nat.pos_of_ne_zero hc0)
      obtain ⟨k, rfl⟩ := hac; obtain ⟨m, rfl⟩ := hcn
      rw [Nat.mul_div_cancel_left _ ha0, mul_assoc, Nat.mul_div_cancel_left _ ha0]
      rw [mul_assoc] at hn
      exact ⟨⟨dvd_mul_right a (k * m), hn⟩, ⟨dvd_mul_right k m, right_ne_zero_of_mul hn⟩⟩
    · rintro ⟨d, e⟩ hp; simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hp.1.1 (Nat.pos_of_ne_zero hn)
      ext <;> simp [Nat.mul_div_cancel_left _ hd0]
    · rintro ⟨c, a⟩ hq; simp only [Finset.mem_sigma, Nat.mem_divisors] at hq
      ext <;> simp [Nat.mul_div_cancel' hq.2.1]
    · rintro ⟨d, e⟩ hp; simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hp.1.1 (Nat.pos_of_ne_zero hn)
      dsimp only; rw [Nat.mul_div_cancel_left _ hd0]
  rw [hbij, Finset.sum_sigma]
  exact Finset.sum_congr rfl fun c _ ↦ by dsimp only; exact (Finset.sum_mul ..).symm

/-- **Möbius inversion of the plethystic divisor transform (left inverse)**: if $\psi_1 =
\mathrm{id}_A$ and $\psi_j \circ \psi_k = \psi_{jk}$ for all $j, k \ge 1$, then
$\mathcal{M}_\psi(\mathcal{F}_\psi(f)) = f$ for every $f \in A\llbracket X \rrbracket_+$. -/
theorem plethysticMoebiusTransform_plethysticDivisorTransform (ψ : ℕ → A →+ A)
    (hψ1 : ψ 1 = AddMonoidHom.id A)
    (hψ_mul : ∀ {j k : ℕ}, 1 ≤ j → 1 ≤ k → (ψ j).comp (ψ k) = ψ (j * k))
    {f : A⟦X⟧} (hf : constantCoeff f = 0) :
    plethysticMoebiusTransform ψ (plethysticDivisorTransform ψ f) = f := by
  ext n; rcases eq_or_ne n 0 with rfl | hn
  · simpa [coeff_zero_eq_constantCoeff_apply] using hf.symm
  rw [coeff_plethysticMoebiusTransform, ite_eq_right hn, plethysticDivisorTransform_def,
    expand_divisor_double_sum_reindex ψ hψ_mul _ _ f hn]
  have hcollapse : ∀ c ∈ n.divisors,
      (∑ a ∈ c.divisors, algebraMap ℚ A
        (((ArithmeticFunction.moebius a : ℚ) / (a : ℚ)) * (1 / ((c / a : ℕ) : ℚ)))) *
        ψ c (coeff (n / c) f) = if c = 1 then coeff n f else 0 := fun c _ ↦ by
    have hinner : ∀ a ∈ c.divisors,
        ((ArithmeticFunction.moebius a : ℚ) / (a : ℚ)) * (1 / ((c / a : ℕ) : ℚ)) =
          (ArithmeticFunction.moebius a : ℚ) / (c : ℚ) := fun a ha ↦ by
      have hc_eq : (c : ℚ) = (a : ℚ) * ((c / a : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)).symm
      rw [hc_eq]; ring
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [hinner a ha], ← map_sum, ← Finset.sum_div,
      sum_divisors_moebius_rat]
    split_ifs with hc1 <;> simp [hc1, hψ1]
  rw [Finset.sum_congr rfl hcollapse, Finset.sum_ite_eq' n.divisors 1]
  simp [Nat.one_mem_divisors.mpr hn]

/-- **Möbius inversion of the plethystic divisor transform (right inverse)**: if $\psi_1 =
\mathrm{id}_A$ and $\psi_j \circ \psi_k = \psi_{jk}$ for all $j, k \ge 1$, then
$\mathcal{F}_\psi(\mathcal{M}_\psi(h)) = h$ for every $h \in A\llbracket X \rrbracket_+$. -/
theorem plethysticDivisorTransform_plethysticMoebiusTransform
    (ψ : ℕ → A →+ A) (hψ1 : ψ 1 = AddMonoidHom.id A)
    (hψ_mul : ∀ {j k : ℕ}, 1 ≤ j → 1 ≤ k → (ψ j).comp (ψ k) = ψ (j * k))
    {h : A⟦X⟧} (hh : constantCoeff h = 0) :
    plethysticDivisorTransform ψ (plethysticMoebiusTransform ψ h) = h := by
  ext n; rcases eq_or_ne n 0 with rfl | hn
  · simpa [coeff_zero_eq_constantCoeff_apply] using hh.symm
  rw [coeff_plethysticDivisorTransform, ite_eq_right hn, plethysticMoebiusTransform_def,
    expand_divisor_double_sum_reindex ψ hψ_mul _ _ h hn]
  have hcollapse : ∀ c ∈ n.divisors,
      (∑ a ∈ c.divisors, algebraMap ℚ A
        ((1 / (a : ℚ)) * ((ArithmeticFunction.moebius (c / a) : ℚ) / ((c / a : ℕ) : ℚ)))) *
        ψ c (coeff (n / c) h) = if c = 1 then coeff n h else 0 := fun c _ ↦ by
    have hinner : ∀ a ∈ c.divisors,
        (1 / (a : ℚ)) * ((ArithmeticFunction.moebius (c / a) : ℚ) / ((c / a : ℕ) : ℚ)) =
          (ArithmeticFunction.moebius (c / a) : ℚ) / (c : ℚ) := fun a ha ↦ by
      have hc_eq : (c : ℚ) = (a : ℚ) * ((c / a : ℕ) : ℚ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)).symm
      rw [hc_eq]; ring
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [hinner a ha], ← map_sum, ← Finset.sum_div,
      Nat.sum_div_divisors c (fun b ↦ (ArithmeticFunction.moebius b : ℚ)),
      sum_divisors_moebius_rat]
    split_ifs with hc1 <;> simp [hc1, hψ1]
  rw [Finset.sum_congr rfl hcollapse, Finset.sum_ite_eq' n.divisors 1]
  simp [Nat.one_mem_divisors.mpr hn]

/-- Ordinary Möbius inversion (left inverse): $\mathcal{M}(\mathcal{F}(f)) = f$ for
$f \in A\llbracket X \rrbracket_+$. -/
@[simp] theorem moebiusTransform_divisorTransform {f : A⟦X⟧} (hf : constantCoeff f = 0) :
    moebiusTransform (divisorTransform f) = f :=
  plethysticMoebiusTransform_plethysticDivisorTransform _ rfl (fun _ _ ↦ rfl) hf

/-- Ordinary Möbius inversion (right inverse): $\mathcal{F}(\mathcal{M}(h)) = h$ for
$h \in A\llbracket X \rrbracket_+$. -/
@[simp] theorem divisorTransform_moebiusTransform {h : A⟦X⟧} (hh : constantCoeff h = 0) :
    divisorTransform (moebiusTransform h) = h :=
  plethysticDivisorTransform_plethysticMoebiusTransform _ rfl (fun _ _ ↦ rfl) hh

/-- Bundled $\mathbb{Q}$-linear automorphism of
$A\llbracket X \rrbracket_+ = \ker(\mathrm{coeff}_0)$ given by $\mathcal{F}_\psi$ and
$\mathcal{M}_\psi$. -/
noncomputable def plethysticDivisorLinearEquiv
    (ψ : ℕ → A →+ A) (hψ1 : ψ 1 = AddMonoidHom.id A)
    (hψ_mul : ∀ {j k : ℕ}, 1 ≤ j → 1 ≤ k → (ψ j).comp (ψ k) = ψ (j * k)) :
    LinearMap.ker (coeff (R := A) 0) ≃ₗ[ℚ] LinearMap.ker (coeff (R := A) 0) where
  toFun f := ⟨plethysticDivisorTransform ψ f.1, by
    rw [LinearMap.mem_ker, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_plethysticDivisorTransform]⟩
  map_add' f g := Subtype.ext (map_add (plethysticDivisorTransform ψ) f.1 g.1)
  map_smul' q f := Subtype.ext (map_smul (plethysticDivisorTransform ψ) q f.1)
  invFun h := ⟨plethysticMoebiusTransform ψ h.1, by
    rw [LinearMap.mem_ker, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_plethysticMoebiusTransform]⟩
  left_inv f := Subtype.ext <| plethysticMoebiusTransform_plethysticDivisorTransform ψ hψ1 hψ_mul
    (coeff_zero_eq_constantCoeff_apply f.1 ▸ LinearMap.mem_ker.mp f.2)
  right_inv h := Subtype.ext <| plethysticDivisorTransform_plethysticMoebiusTransform ψ hψ1 hψ_mul
    (coeff_zero_eq_constantCoeff_apply h.1 ▸ LinearMap.mem_ker.mp h.2)

/-- Underlying series of `plethysticDivisorLinearEquiv ψ hψ1 hψ_mul f`. -/
@[simp, grind =] theorem coe_plethysticDivisorLinearEquiv_apply
    (ψ : ℕ → A →+ A) (hψ1 : ψ 1 = AddMonoidHom.id A)
    (hψ_mul : ∀ {j k : ℕ}, 1 ≤ j → 1 ≤ k → (ψ j).comp (ψ k) = ψ (j * k))
    (f : LinearMap.ker (coeff (R := A) 0)) :
    (plethysticDivisorLinearEquiv ψ hψ1 hψ_mul f : A⟦X⟧) = plethysticDivisorTransform ψ f.1 := rfl

/-- Underlying series of `(plethysticDivisorLinearEquiv ψ hψ1 hψ_mul).symm h`. -/
@[simp, grind =] theorem coe_plethysticDivisorLinearEquiv_symm_apply
    (ψ : ℕ → A →+ A) (hψ1 : ψ 1 = AddMonoidHom.id A)
    (hψ_mul : ∀ {j k : ℕ}, 1 ≤ j → 1 ≤ k → (ψ j).comp (ψ k) = ψ (j * k))
    (h : LinearMap.ker (coeff (R := A) 0)) :
    ((plethysticDivisorLinearEquiv ψ hψ1 hψ_mul).symm h : A⟦X⟧) =
      plethysticMoebiusTransform ψ h.1 := rfl

/-- Bundled $\mathbb{Q}$-linear automorphism of
$A\llbracket X \rrbracket_+ = \ker(\mathrm{coeff}_0)$ given by $\mathcal{F}$ and $\mathcal{M}$. -/
noncomputable def divisorLinearEquiv :
    LinearMap.ker (coeff (R := A) 0) ≃ₗ[ℚ] LinearMap.ker (coeff (R := A) 0) :=
  plethysticDivisorLinearEquiv (fun _ ↦ AddMonoidHom.id A) rfl (fun _ _ ↦ rfl)

/-- Underlying series of `divisorLinearEquiv f`. -/
@[simp, grind =] theorem coe_divisorLinearEquiv_apply (f : LinearMap.ker (coeff (R := A) 0)) :
    (divisorLinearEquiv f : A⟦X⟧) = divisorTransform f.1 := rfl

/-- Underlying series of `divisorLinearEquiv.symm h`. -/
@[simp, grind =] theorem coe_divisorLinearEquiv_symm_apply (h : LinearMap.ker (coeff (R := A) 0)) :
    (divisorLinearEquiv.symm h : A⟦X⟧) = moebiusTransform h.1 := rfl
end MoebiusInversion
section ExpGroupIso
variable {A : Type*} [CommRing A] [Algebra ℚ A]
/-- Substituting `0` into the formal exponential series `exp A` gives `1`. -/
@[simp] theorem subst_exp_zero : (exp A).subst (0 : A⟦X⟧) = 1 := by
  rw [subst_zero_eq_C_constantCoeff, constantCoeff_exp]; simp

/-- **Plethystic logarithm of plethystic exponential**: under $\psi_1 = \mathrm{id}_A$ and
$\psi_j \circ \psi_k = \psi_{jk}$, $\mathrm{PLog}_\psi(\mathrm{PExp}_\psi(f)) = f$ for all
$f \in A\llbracket X \rrbracket_+$. -/
theorem plethysticLogWith_plethysticExpWith
    (ψ : ℕ → A →+ A) (hψ1 : ψ 1 = AddMonoidHom.id A)
    (hψ_mul : ∀ {j k : ℕ}, 1 ≤ j → 1 ≤ k → (ψ j).comp (ψ k) = ψ (j * k))
    {f : A⟦X⟧} (hf : constantCoeff f = 0) :
    plethysticLogWith ψ (plethysticExpWith ψ f) = f := by
  rw [plethysticLogWith, plethysticExpWith,
    logOf_subst_exp (constantCoeff_plethysticDivisorTransform ψ f)]
  exact plethysticMoebiusTransform_plethysticDivisorTransform ψ hψ1 hψ_mul hf

/-- **Plethystic exponential of plethystic logarithm**: under $\psi_1 = \mathrm{id}_A$ and
$\psi_j \circ \psi_k = \psi_{jk}$, $\mathrm{PExp}_\psi(\mathrm{PLog}_\psi(g)) = g$ for all
$g \in 1 + A\llbracket X \rrbracket_+$. -/
theorem plethysticExpWith_plethysticLogWith
    (ψ : ℕ → A →+ A) (hψ1 : ψ 1 = AddMonoidHom.id A)
    (hψ_mul : ∀ {j k : ℕ}, 1 ≤ j → 1 ≤ k → (ψ j).comp (ψ k) = ψ (j * k))
    {g : A⟦X⟧} (hg : constantCoeff g = 1) :
    plethysticExpWith ψ (plethysticLogWith ψ g) = g := by
  rw [plethysticExpWith, plethysticLogWith,
    plethysticDivisorTransform_plethysticMoebiusTransform ψ hψ1 hψ_mul (constantCoeff_logOf hg),
    subst_exp_logOf hg]

/-- **Exponential addition law for $\mathrm{PExp}_\psi$**: $\mathrm{PExp}_\psi(f_1 + f_2) =
\mathrm{PExp}_\psi(f_1) \cdot \mathrm{PExp}_\psi(f_2)$. -/
theorem plethysticExpWith_add (ψ : ℕ → A →+ A) (f₁ f₂ : A⟦X⟧) :
    plethysticExpWith ψ (f₁ + f₂) = plethysticExpWith ψ f₁ * plethysticExpWith ψ f₂ := by
  rw [plethysticExpWith, map_add,
    subst_exp_add (constantCoeff_plethysticDivisorTransform ψ f₁)
      (constantCoeff_plethysticDivisorTransform ψ f₂),
    ← plethysticExpWith, ← plethysticExpWith]

/-- **Logarithmic multiplication law for $\mathrm{PLog}_\psi$** on principal units. -/
theorem plethysticLogWith_mul (ψ : ℕ → A →+ A) {g₁ g₂ : A⟦X⟧}
    (hg₁ : constantCoeff g₁ = 1) (hg₂ : constantCoeff g₂ = 1) :
    plethysticLogWith ψ (g₁ * g₂) = plethysticLogWith ψ g₁ + plethysticLogWith ψ g₂ := by
  rw [plethysticLogWith, logOf_mul hg₁ hg₂, map_add, ← plethysticLogWith, ← plethysticLogWith]

/-- **Plethystic exponential at zero**: $\mathrm{PExp}_\psi(0) = 1$. -/
@[simp, grind =] theorem plethysticExpWith_zero (ψ : ℕ → A →+ A) :
    plethysticExpWith ψ (0 : A⟦X⟧) = 1 := by rw [plethysticExpWith, map_zero, subst_exp_zero]

/-- **Plethystic logarithm at one**: $\mathrm{PLog}_\psi(1) = 0$. -/
@[simp, grind =] theorem plethysticLogWith_one (ψ : ℕ → A →+ A) :
    plethysticLogWith ψ (1 : A⟦X⟧) = 0 := by rw [plethysticLogWith, logOf_one, map_zero]

/-- Product of `plethysticExpWith ψ f` with `plethysticExpWith ψ (-f)` equals `1`. -/
theorem plethysticExpWith_mul_neg (ψ : ℕ → A →+ A) (f : A⟦X⟧) :
    plethysticExpWith ψ f * plethysticExpWith ψ (-f) = 1 := by
  rw [← plethysticExpWith_add, add_neg_cancel, plethysticExpWith_zero]

/-- Unit-valued $\psi$-twisted plethystic exponential $\mathrm{PExp}_\psi \colon
A\llbracket X \rrbracket \to A\llbracket X \rrbracket^\times$. -/
noncomputable def plethysticExpUnitsWith (ψ : ℕ → A →+ A) :
    Multiplicative A⟦X⟧ →* A⟦X⟧ˣ where
  toFun f :=
    { val := plethysticExpWith ψ f.toAdd
      inv := plethysticExpWith ψ (-f.toAdd)
      val_inv := plethysticExpWith_mul_neg ψ f.toAdd
      inv_val := by rw [mul_comm]; exact plethysticExpWith_mul_neg ψ f.toAdd }
  map_one' := Units.ext (plethysticExpWith_zero ψ)
  map_mul' f₁ f₂ := Units.ext (plethysticExpWith_add ψ f₁.toAdd f₂.toAdd)

/-- Underlying formal power series of `plethysticExpUnitsWith ψ (Multiplicative.ofAdd f)`. -/
@[simp, grind =] theorem val_plethysticExpUnitsWith (ψ : ℕ → A →+ A) (f : A⟦X⟧) :
    ((plethysticExpUnitsWith ψ (Multiplicative.ofAdd f) : A⟦X⟧ˣ) : A⟦X⟧) =
      plethysticExpWith ψ f := rfl

/-- Underlying series of `(plethysticExpUnitsWith ψ (Multiplicative.ofAdd f))⁻¹`. -/
@[simp, grind =] theorem val_inv_plethysticExpUnitsWith (ψ : ℕ → A →+ A) (f : A⟦X⟧) :
    (((plethysticExpUnitsWith ψ (Multiplicative.ofAdd f))⁻¹ : A⟦X⟧ˣ) : A⟦X⟧) =
      plethysticExpWith ψ (-f) := rfl

/-- **Inversion law for $\mathrm{PExp}_\psi$** in $A\llbracket X \rrbracket^\times$. -/
theorem plethysticExpWith_neg (ψ : ℕ → A →+ A) (f : A⟦X⟧) :
    plethysticExpWith ψ (-f) =
      (((plethysticExpUnitsWith ψ (Multiplicative.ofAdd f))⁻¹ : A⟦X⟧ˣ) : A⟦X⟧) := rfl

/-- Integer scalar multiples in `plethysticExpWith` correspond to integer unit powers. -/
theorem plethysticExpWith_zsmul (ψ : ℕ → A →+ A) (c : ℤ) (f : A⟦X⟧) :
    plethysticExpWith ψ (c • f) =
      (((plethysticExpUnitsWith ψ (Multiplicative.ofAdd f)) ^ c : A⟦X⟧ˣ) : A⟦X⟧) := by
  have h := map_zpow (plethysticExpUnitsWith ψ) (Multiplicative.ofAdd f) c
  rw [← ofAdd_zsmul] at h; exact congrArg Units.val h

/-- Unit-valued ordinary plethystic exponential $\mathrm{PExp} \colon A\llbracket X \rrbracket \to
A\llbracket X \rrbracket^\times$. -/
noncomputable def plethysticExpUnits : Multiplicative A⟦X⟧ →* A⟦X⟧ˣ :=
  plethysticExpUnitsWith (fun _ ↦ AddMonoidHom.id A)

/-- Underlying formal power series of `plethysticExpUnits (Multiplicative.ofAdd f)`. -/
@[simp, grind =] theorem val_plethysticExpUnits (f : A⟦X⟧) :
    ((plethysticExpUnits (Multiplicative.ofAdd f) : A⟦X⟧ˣ) : A⟦X⟧) = plethysticExp f := rfl

/-- Underlying series of `(plethysticExpUnits (Multiplicative.ofAdd f))⁻¹`. -/
@[simp, grind =] theorem val_inv_plethysticExpUnits (f : A⟦X⟧) :
    (((plethysticExpUnits (Multiplicative.ofAdd f))⁻¹ : A⟦X⟧ˣ) : A⟦X⟧) = plethysticExp (-f) := rfl

/-- Ordinary left inverse law: $\mathrm{PLog}(\mathrm{PExp}(f)) = f$ for
$f \in A\llbracket X \rrbracket_+$. -/
@[simp] theorem plethysticLog_plethysticExp {f : A⟦X⟧} (hf : constantCoeff f = 0) :
    plethysticLog (plethysticExp f) = f :=
  plethysticLogWith_plethysticExpWith _ rfl (fun _ _ ↦ rfl) hf

/-- Ordinary right inverse law: $\mathrm{PExp}(\mathrm{PLog}(g)) = g$ for
$g \in 1 + A\llbracket X \rrbracket_+$. -/
@[simp] theorem plethysticExp_plethysticLog {g : A⟦X⟧} (hg : constantCoeff g = 1) :
    plethysticExp (plethysticLog g) = g :=
  plethysticExpWith_plethysticLogWith _ rfl (fun _ _ ↦ rfl) hg

/-- Exponential addition law for the ordinary plethystic exponential `plethysticExp`. -/
theorem plethysticExp_add (f₁ f₂ : A⟦X⟧) :
    plethysticExp (f₁ + f₂) = plethysticExp f₁ * plethysticExp f₂ := plethysticExpWith_add _ f₁ f₂

/-- Logarithmic multiplication law for the ordinary plethystic logarithm `plethysticLog`. -/
theorem plethysticLog_mul {g₁ g₂ : A⟦X⟧}
    (hg₁ : constantCoeff g₁ = 1) (hg₂ : constantCoeff g₂ = 1) :
    plethysticLog (g₁ * g₂) = plethysticLog g₁ + plethysticLog g₂ :=
  plethysticLogWith_mul _ hg₁ hg₂

/-- Ordinary plethystic exponential at zero: $\mathrm{PExp}(0) = 1$. -/
@[simp, grind =] theorem plethysticExp_zero : plethysticExp (0 : A⟦X⟧) = 1 :=
  plethysticExpWith_zero _

/-- Ordinary plethystic logarithm at one: $\mathrm{PLog}(1) = 0$. -/
@[simp, grind =] theorem plethysticLog_one : plethysticLog (1 : A⟦X⟧) = 0 :=
  plethysticLogWith_one _

/-- Inversion law for the ordinary plethystic exponential `plethysticExp`. -/
theorem plethysticExp_neg (f : A⟦X⟧) :
    plethysticExp (-f) = (((plethysticExpUnits (Multiplicative.ofAdd f))⁻¹ : A⟦X⟧ˣ) : A⟦X⟧) := rfl

/-- Integer scalar multiples in `plethysticExp` correspond to integer powers in `A⟦X⟧ˣ`. -/
theorem plethysticExp_zsmul (c : ℤ) (f : A⟦X⟧) :
    plethysticExp (c • f) =
      (((plethysticExpUnits (Multiplicative.ofAdd f)) ^ c : A⟦X⟧ˣ) : A⟦X⟧) :=
  plethysticExpWith_zsmul _ c f

/-- **Bundled plethystic group isomorphism**: for compatible $\psi$, $\mathrm{PExp}_\psi$ and
$\mathrm{PLog}_\psi$ induce mutually inverse group isomorphisms between
$(A\llbracket X \rrbracket_+, +)$ and $(1 + A\llbracket X \rrbracket_+, \cdot)$. -/
noncomputable def plethysticExpMulEquivWith
    (ψ : ℕ → A →+ A) (hψ1 : ψ 1 = AddMonoidHom.id A)
    (hψ_mul : ∀ {j k : ℕ}, 1 ≤ j → 1 ≤ k → (ψ j).comp (ψ k) = ψ (j * k)) :
    Multiplicative (LinearMap.ker (coeff (R := A) 0)) ≃*
      MonoidHom.ker (Units.map (constantCoeff (R := A) : A⟦X⟧ →* A)) where
  toFun f := ⟨plethysticExpUnitsWith ψ (Multiplicative.ofAdd f.toAdd.1), by
    rw [MonoidHom.mem_ker]; ext; exact constantCoeff_plethysticExpWith ψ f.toAdd.1⟩
  invFun g := Multiplicative.ofAdd ⟨plethysticLogWith ψ (g.1 : A⟦X⟧), by
    rw [LinearMap.mem_ker, coeff_zero_eq_constantCoeff_apply]
    exact constantCoeff_plethysticLogWith ψ (g.1 : A⟦X⟧)⟩
  left_inv f := Multiplicative.toAdd.injective <| Subtype.ext <|
    plethysticLogWith_plethysticExpWith ψ hψ1 hψ_mul
      (coeff_zero_eq_constantCoeff_apply f.toAdd.1 ▸ LinearMap.mem_ker.mp f.toAdd.2)
  right_inv g := Subtype.ext <| Units.ext <|
    plethysticExpWith_plethysticLogWith ψ hψ1 hψ_mul (congrArg Units.val (MonoidHom.mem_ker.mp g.2))
  map_mul' f₁ f₂ := Subtype.ext <| Units.ext <| plethysticExpWith_add ψ f₁.toAdd.1 f₂.toAdd.1

/-- Underlying formal power series of `plethysticExpMulEquivWith ψ hψ1 hψ_mul f`. -/
@[simp, grind =] theorem coe_plethysticExpMulEquivWith_apply
    (ψ : ℕ → A →+ A) (hψ1 : ψ 1 = AddMonoidHom.id A)
    (hψ_mul : ∀ {j k : ℕ}, 1 ≤ j → 1 ≤ k → (ψ j).comp (ψ k) = ψ (j * k))
    (f : Multiplicative (LinearMap.ker (coeff (R := A) 0))) :
    (((plethysticExpMulEquivWith ψ hψ1 hψ_mul f).1 : A⟦X⟧ˣ) : A⟦X⟧) =
      plethysticExpWith ψ f.toAdd.1 := rfl

/-- Underlying formal power series of `(plethysticExpMulEquivWith ψ hψ1 hψ_mul).symm g`. -/
@[simp, grind =] theorem coe_plethysticExpMulEquivWith_symm_apply
    (ψ : ℕ → A →+ A) (hψ1 : ψ 1 = AddMonoidHom.id A)
    (hψ_mul : ∀ {j k : ℕ}, 1 ≤ j → 1 ≤ k → (ψ j).comp (ψ k) = ψ (j * k))
    (g : MonoidHom.ker (Units.map (constantCoeff (R := A) : A⟦X⟧ →* A))) :
    ((plethysticExpMulEquivWith ψ hψ1 hψ_mul).symm g).toAdd.1 =
      plethysticLogWith ψ (g.1 : A⟦X⟧) := rfl

/-- Bundled ordinary plethystic group isomorphism between $(A\llbracket X \rrbracket_+, +)$ and
$(1 + A\llbracket X \rrbracket_+, \cdot)$. -/
noncomputable def plethysticExpMulEquiv :
    Multiplicative (LinearMap.ker (coeff (R := A) 0)) ≃*
      MonoidHom.ker (Units.map (constantCoeff (R := A) : A⟦X⟧ →* A)) :=
  plethysticExpMulEquivWith (fun _ ↦ AddMonoidHom.id A) rfl (fun _ _ ↦ rfl)

/-- Underlying formal power series of `plethysticExpMulEquiv f`. -/
@[simp, grind =] theorem coe_plethysticExpMulEquiv_apply
    (f : Multiplicative (LinearMap.ker (coeff (R := A) 0))) :
    (((plethysticExpMulEquiv f).1 : A⟦X⟧ˣ) : A⟦X⟧) = plethysticExp f.toAdd.1 := rfl

/-- Underlying formal power series of `plethysticExpMulEquiv.symm g`. -/
@[simp, grind =] theorem coe_plethysticExpMulEquiv_symm_apply
    (g : MonoidHom.ker (Units.map (constantCoeff (R := A) : A⟦X⟧ →* A))) :
    (plethysticExpMulEquiv.symm g).toAdd.1 = plethysticLog (g.1 : A⟦X⟧) := rfl

/-- Expansion $X \mapsto X^k$ ($k \ge 1$) commutes with $\mathcal{F}_\psi$. -/
theorem plethysticDivisorTransform_expand (ψ : ℕ → A →+ A) (k : ℕ) (hk : k ≠ 0) (f : A⟦X⟧) :
    plethysticDivisorTransform ψ (expand k hk f) =
      expand k hk (plethysticDivisorTransform ψ f) := by
  ext n; rcases eq_or_ne n 0 with rfl | hn
  · simp
  by_cases hkn : k ∣ n
  · obtain ⟨m, rfl⟩ := hkn
    have hm0 : m ≠ 0 := right_ne_zero_of_mul hn
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    simp only [coeff_plethysticDivisorTransform, coeff_expand, hn, ite_false, dvd_mul_right,
      ite_true, Nat.mul_div_cancel_left m hk_pos, hm0]
    have hcond : ∀ d ∈ (k * m).divisors, (k ∣ (k * m) / d ↔ d ∣ m) := fun d hd ↦ by
      have hd_dvd : d ∣ k * m := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      refine ⟨fun ⟨q, hq⟩ ↦ ⟨q, Nat.mul_left_cancel hk_pos ?_⟩, fun ⟨q, hq⟩ ↦ ⟨q, ?_⟩⟩
      · calc k * m = k * m / d * d := (Nat.div_mul_cancel hd_dvd).symm
          _ = k * (d * q) := by rw [hq]; ring
      · subst hq; rw [← mul_assoc, mul_comm k d, mul_assoc, Nat.mul_div_cancel_left _ hd_pos]
    rw [← Finset.sum_subset (Nat.divisors_subset_of_dvd hn (dvd_mul_left m k))]
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_m : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hd_km : d ∈ (k * m).divisors :=
        Nat.mem_divisors.mpr ⟨hd_m.trans (dvd_mul_left m k), hn⟩
      rw [ite_eq_left ((hcond d hd_km).mpr hd_m)]; congr 2; obtain ⟨q, rfl⟩ := hd_m
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      rw [← mul_assoc, mul_comm k d, mul_assoc, Nat.mul_div_cancel_left _ hd_pos,
        Nat.mul_div_cancel_left _ hk_pos, Nat.mul_div_cancel_left _ hd_pos]
    · intro d hd hd_not
      have hnot_m : ¬ d ∣ m := fun hm ↦ hd_not (Nat.mem_divisors.mpr ⟨hm, hm0⟩)
      rw [ite_eq_right ((hcond d hd).not.mpr hnot_m), map_zero, mul_zero]
  · simp only [coeff_plethysticDivisorTransform, coeff_expand, hn, hkn, ite_false]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hnot : ¬ k ∣ n / d := fun ⟨q, hq⟩ ↦
      hkn ⟨q * d, by rw [← Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd), hq, mul_assoc]⟩
    rw [ite_eq_right hnot, map_zero, mul_zero]

/-- Expansion `X ↦ X ^ k` commutes with `divisorTransform`. -/
theorem divisorTransform_expand (k : ℕ) (hk : k ≠ 0) (f : A⟦X⟧) :
    divisorTransform (expand k hk f) = expand k hk (divisorTransform f) :=
  plethysticDivisorTransform_expand _ k hk f

/-- Expansion $X \mapsto X^k$ ($k \ge 1$) commutes with $\mathrm{PExp}$. -/
theorem plethysticExp_expand (k : ℕ) (hk : k ≠ 0) (f : A⟦X⟧) :
    plethysticExp (expand k hk f) = expand k hk (plethysticExp f) := by
  have hsub : HasSubst (divisorTransform f) :=
    .of_constantCoeff_zero' (constantCoeff_divisorTransform f)
  rw [plethysticExp_def, divisorTransform_expand, expand_apply,
    ← subst_comp_subst_apply hsub (.X_pow hk), ← expand_apply, ← plethysticExp_def]
end ExpGroupIso
end Isomorphism

/-! ### Single-monomial factors and convergent Euler product expansions -/
section OneSubXPowUnit
/-- The explicit principal unit $1 - X^m \in R\llbracket X \rrbracket^\times$ ($m \ge 1$) with
inverse $\mathrm{expand}_m(\sum_{k \ge 0} X^k)$. -/
noncomputable def oneSubXPowUnit (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) : R⟦X⟧ˣ where
  val := 1 - X ^ m
  inv := expand m hm (mk 1)
  val_inv := by rw [mul_comm]; exact expand_mk_one_mul_one_sub_X_pow m hm
  inv_val := expand_mk_one_mul_one_sub_X_pow m hm

/-- Underlying formal power series of `oneSubXPowUnit R m hm`. -/
theorem oneSubXPowUnit_def (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    (oneSubXPowUnit R m hm : R⟦X⟧) = 1 - X ^ m := rfl
section OneSubXPowUnitAPI
variable {R S : Type*} [CommRing R] [CommRing S]
/-- Coercion of `oneSubXPowUnit R m hm` to `R⟦X⟧` equals `1 - X ^ m`. -/
@[simp, grind =] theorem val_oneSubXPowUnit (m : ℕ) (hm : m ≠ 0) :
    ((oneSubXPowUnit R m hm : R⟦X⟧ˣ) : R⟦X⟧) = 1 - X ^ m := rfl

/-- Coercion of `(oneSubXPowUnit R m hm)⁻¹` to `R⟦X⟧` equals `expand m hm (mk 1)`. -/
@[simp, grind =] theorem val_inv_oneSubXPowUnit (m : ℕ) (hm : m ≠ 0) :
    (((oneSubXPowUnit R m hm)⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) = expand m hm (mk 1) := rfl

/-- Base change along a ring homomorphism `φ : R →+* S` preserves `oneSubXPowUnit`. -/
@[simp] theorem map_oneSubXPowUnit (φ : R →+* S) (m : ℕ) (hm : m ≠ 0) :
    Units.map (map φ : R⟦X⟧ →* S⟦X⟧) (oneSubXPowUnit R m hm) = oneSubXPowUnit S m hm := by
  ext; simp

/-- Integer powers of `(1 - X ^ m)⁻¹` arise by applying `expand m` to powers of `(1 - X)⁻¹`. -/
theorem expand_oneSubXPowUnit_inv_zpow (m : ℕ) (hm : m ≠ 0) (c : ℤ) :
    (((oneSubXPowUnit R m hm)⁻¹ ^ c : R⟦X⟧ˣ) : R⟦X⟧) =
      expand m hm (((oneSubXPowUnit R 1 one_ne_zero)⁻¹ ^ c : R⟦X⟧ˣ) : R⟦X⟧) := by
  let φ : R⟦X⟧ˣ →* R⟦X⟧ˣ := Units.map (expand (R := R) m hm).toMonoidHom
  have hφ : φ (oneSubXPowUnit R 1 one_ne_zero) = oneSubXPowUnit R m hm := by ext; simp [φ]
  have hpow := (map_zpow φ (oneSubXPowUnit R 1 one_ne_zero)⁻¹ c).symm
  rw [map_inv, hφ] at hpow; exact congrArg Units.val hpow

/-- Every integer power of `oneSubXPowUnit R m hm` has constant coefficient `1`. -/
@[simp] theorem constantCoeff_oneSubXPowUnit_zpow (m : ℕ) (hm : m ≠ 0) (c : ℤ) :
    constantCoeff (((oneSubXPowUnit R m hm) ^ c : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
  let cc : R⟦X⟧ˣ →* Rˣ := Units.map (constantCoeff (R := R) : R⟦X⟧ →* R)
  have h1 : cc (oneSubXPowUnit R m hm) = 1 := by ext; simp [cc, hm]
  have hc := map_zpow cc (oneSubXPowUnit R m hm) c
  rw [h1, one_zpow] at hc; exact congrArg Units.val hc

/-- Every integer power of `(1 - X ^ m)⁻¹` has constant coefficient `1`. -/
theorem constantCoeff_oneSubXPowUnit_inv_zpow (m : ℕ) (hm : m ≠ 0) (c : ℤ) :
    constantCoeff (((oneSubXPowUnit R m hm)⁻¹ ^ c : R⟦X⟧ˣ) : R⟦X⟧) = 1 := by
  rw [inv_zpow', constantCoeff_oneSubXPowUnit_zpow]

/-- Every integer power of `(1 - X ^ m)⁻¹` is congruent to `1` modulo `X ^ m`. -/
theorem X_pow_dvd_oneSubXPowUnit_inv_zpow_sub_one (m : ℕ) (hm : m ≠ 0) (c : ℤ) :
    X ^ m ∣ (((oneSubXPowUnit R m hm)⁻¹ ^ c : R⟦X⟧ˣ) : R⟦X⟧) - 1 := by
  rw [expand_oneSubXPowUnit_inv_zpow]
  have h := X_pow_dvd_expand_sub_C_constantCoeff m hm
    (((oneSubXPowUnit R 1 one_ne_zero)⁻¹ ^ c : R⟦X⟧ˣ) : R⟦X⟧)
  rwa [constantCoeff_oneSubXPowUnit_inv_zpow, map_one] at h
end OneSubXPowUnitAPI
end OneSubXPowUnit
section EulerProduct
variable {A : Type*} [CommRing A] [Algebra ℚ A]
private lemma divisorTransform_neg_X :
    divisorTransform (-(X : A⟦X⟧)) = logOf (1 - X : A⟦X⟧) := by
  have hlog : logOf (1 - X : A⟦X⟧) = mk fun n ↦ (n : ℚ)⁻¹ • (-1 : A) := by
    simpa [map_one, one_mul, one_pow] using logOf_one_sub_C_mul_X (1 : A)
  rw [hlog]; ext n; rw [coeff_divisorTransform, coeff_mk]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [hn, ite_false]; rw [Finset.sum_eq_single n]
  · simp [Nat.div_self (Nat.pos_of_ne_zero hn), Algebra.smul_def, one_div]
  · intro d hd hdn
    have hne1 : n / d ≠ 1 := fun h1 ↦ hdn <| by
      have hmul := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd); rwa [h1, one_mul] at hmul
    simp [coeff_X, hne1]
  · exact fun hn_not ↦ absurd (Nat.mem_divisors_self n hn) hn_not

/-- **Single-monomial negative plethystic exponential**: $\mathrm{PExp}(-X^m) = 1 - X^m$
($m \ge 1$). -/
theorem plethysticExp_neg_X_pow {m : ℕ} (hm : m ≠ 0) :
    plethysticExp (-(X ^ m : A⟦X⟧)) = 1 - X ^ m := by
  have hm1 : plethysticExp (-(X : A⟦X⟧)) = 1 - X := by
    rw [plethysticExp_def, divisorTransform_neg_X, subst_exp_logOf (by simp)]
  have hexp : (-(X ^ m : A⟦X⟧)) = expand m hm (-(X : A⟦X⟧)) := by simp
  rw [hexp, plethysticExp_expand, hm1]; simp

/-- **Single-monomial positive plethystic exponential**: $\mathrm{PExp}(X^m) \cdot (1 - X^m) = 1$
($m \ge 1$). -/
theorem plethysticExp_X_pow_mul_one_sub_X_pow {m : ℕ} (hm : m ≠ 0) :
    plethysticExp (X ^ m : A⟦X⟧) * (1 - X ^ m) = 1 := by
  rw [← plethysticExp_neg_X_pow hm, ← plethysticExp_add, add_neg_cancel, plethysticExp_zero]

/-- Unit-level evaluation: `plethysticExpUnits` maps `X ^ m` ($m \ge 1$) to `(1 - X ^ m)⁻¹`. -/
@[simp] theorem plethysticExpUnits_X_pow {m : ℕ} (hm : m ≠ 0) :
    plethysticExpUnits (Multiplicative.ofAdd (X ^ m : A⟦X⟧)) = (oneSubXPowUnit A m hm)⁻¹ := by
  apply Units.ext
  have h : plethysticExp (X ^ m : A⟦X⟧) * (oneSubXPowUnit A m hm : A⟦X⟧) = 1 :=
    plethysticExp_X_pow_mul_one_sub_X_pow (A := A) hm
  calc ((plethysticExpUnits (Multiplicative.ofAdd (X ^ m : A⟦X⟧)) : A⟦X⟧ˣ) : A⟦X⟧)
      = plethysticExp (X ^ m : A⟦X⟧) *
          ((oneSubXPowUnit A m hm : A⟦X⟧) * (((oneSubXPowUnit A m hm)⁻¹ : A⟦X⟧ˣ) : A⟦X⟧)) := by
        rw [Units.mul_inv, mul_one]; rfl
    _ = (((oneSubXPowUnit A m hm)⁻¹ : A⟦X⟧ˣ) : A⟦X⟧) := by rw [← mul_assoc, h, one_mul]

/-- **Single-monomial integer-weighted plethystic exponential**: for $c \in \mathbb{Z}$ and
$m \ge 1$, $\mathrm{PExp}(c \cdot X^m) = ((1 - X^m)^{-1})^c$ in
$A\llbracket X \rrbracket^\times$. -/
theorem plethysticExp_zsmul_X_pow {m : ℕ} (hm : m ≠ 0) (c : ℤ) :
    plethysticExp (c • (X ^ m : A⟦X⟧)) =
      (((oneSubXPowUnit A m hm)⁻¹ ^ c : A⟦X⟧ˣ) : A⟦X⟧) := by
  rw [plethysticExp_zsmul, plethysticExpUnits_X_pow hm]

private lemma X_pow_dvd_plethysticDivisorTransform (ψ : ℕ → A →+ A) {N : ℕ} {f : A⟦X⟧}
    (hf : X ^ N ∣ f) : X ^ N ∣ plethysticDivisorTransform ψ f := by
  rw [X_pow_dvd_iff] at hf ⊢; intro n hn; rw [coeff_plethysticDivisorTransform]; split_ifs
  · rfl
  · exact Finset.sum_eq_zero fun d _ ↦ by
      rw [hf (n / d) (lt_of_le_of_lt (Nat.div_le_self n d) hn), map_zero, mul_zero]

private lemma coeff_plethysticExp_eq_coeff_prod (c : ℕ → ℤ) (n : ℕ) :
    coeff n (plethysticExp (mk fun k ↦ if k = 0 then 0 else (c k : A))) =
      coeff n (∏ m ∈ Finset.range n,
        (((oneSubXPowUnit A (m + 1) (Nat.succ_ne_zero m))⁻¹ ^ c (m + 1) : A⟦X⟧ˣ) : A⟦X⟧)) := by
  let f : A⟦X⟧ := mk fun k ↦ if k = 0 then 0 else (c k : A)
  let fn : A⟦X⟧ := ∑ m ∈ Finset.range n, c (m + 1) • (X ^ (m + 1) : A⟦X⟧)
  have hdvd_diff : X ^ (n + 1) ∣ f - fn := by
    rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, coeff_mk]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [fn]
    simp only [hk0, ite_false, fn, map_sum, map_zsmul, coeff_X_pow]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0; rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hjm; rw [ite_eq_right (fun h ↦ hjm (Nat.succ.inj h).symm), smul_zero]
    · exact fun hm_not ↦ absurd (Finset.mem_range.mpr (Nat.succ_lt_succ_iff.mp hk)) hm_not
  have hdvd_div : X ^ (n + 1) ∣ divisorTransform f - divisorTransform fn := by
    rw [← map_sub]; exact X_pow_dvd_plethysticDivisorTransform _ hdvd_diff
  have hdvd_exp : X ^ (n + 1) ∣ plethysticExp f - plethysticExp fn :=
    X_pow_dvd_subst_sub_subst (constantCoeff_divisorTransform f) hdvd_div (exp A)
  have hcoeff_eq : coeff n (plethysticExp f) = coeff n (plethysticExp fn) :=
    sub_eq_zero.mp (by simpa only [map_sub] using X_pow_dvd_iff.mp hdvd_exp n (Nat.lt_succ_self n))
  have hfn_prod : plethysticExp fn = ∏ m ∈ Finset.range n,
      (((oneSubXPowUnit A (m + 1) (Nat.succ_ne_zero m))⁻¹ ^ c (m + 1) : A⟦X⟧ˣ) : A⟦X⟧) := by
    let φ : Multiplicative A⟦X⟧ →* A⟦X⟧ := (Units.coeHom A⟦X⟧).comp plethysticExpUnits
    have hmap := map_prod φ (fun m ↦ Multiplicative.ofAdd (c (m + 1) • (X ^ (m + 1) : A⟦X⟧)))
      (Finset.range n)
    change plethysticExp (Multiplicative.toAdd (∏ m ∈ Finset.range n,
      Multiplicative.ofAdd (c (m + 1) • (X ^ (m + 1) : A⟦X⟧)))) =
      ∏ m ∈ Finset.range n, plethysticExp (c (m + 1) • (X ^ (m + 1) : A⟦X⟧)) at hmap
    rw [toAdd_prod] at hmap
    exact hmap.trans
      (Finset.prod_congr rfl fun m _ ↦ plethysticExp_zsmul_X_pow (Nat.succ_ne_zero m) (c (m + 1)))
  rw [hcoeff_eq, hfn_prod]

open scoped PowerSeries.WithPiTopology in
/-- **Convergent Euler product expansion of $\mathrm{PExp}$ (`HasProd` form)** in the
coefficientwise topology `PowerSeries.WithPiTopology` for any integer sequence $(c_m)_{m \ge 1}$. -/
theorem hasProd_plethysticExp_euler_product [TopologicalSpace A] (c : ℕ → ℤ) :
    HasProd (fun m : ℕ ↦ (((oneSubXPowUnit A (m + 1) m.succ_ne_zero)⁻¹ ^ c (m + 1) : A⟦X⟧ˣ) : A⟦X⟧))
      (plethysticExp (mk fun n ↦ if n = 0 then 0 else (c n : A))) := by
  have hprod := WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun m : ℕ ↦
      (((oneSubXPowUnit A (m + 1) (Nat.succ_ne_zero m))⁻¹ ^ c (m + 1) : A⟦X⟧ˣ) : A⟦X⟧))
    Finset.range fun n m hm ↦ by
      have hle : n + 1 ≤ m + 1 := by rw [Finset.mem_range] at hm; omega
      exact (pow_dvd_pow (X : A⟦X⟧) hle).trans
        (X_pow_dvd_oneSubXPowUnit_inv_zpow_sub_one (m + 1) (Nat.succ_ne_zero m) (c (m + 1)))
  have heq : (mk fun n ↦ coeff n (∏ m ∈ Finset.range n,
      (((oneSubXPowUnit A (m + 1) (Nat.succ_ne_zero m))⁻¹ ^ c (m + 1) : A⟦X⟧ˣ) : A⟦X⟧))) =
      plethysticExp (mk fun n ↦ if n = 0 then 0 else (c n : A)) := by
    ext n; rw [coeff_mk, coeff_plethysticExp_eq_coeff_prod]
  rwa [heq] at hprod

open scoped PowerSeries.WithPiTopology in
/-- **Convergent Euler product expansion of $\mathrm{PExp}$ (`tprod` form)** over any Hausdorff
topological $\mathbb{Q}$-algebra $A$ (including `[DiscreteTopology A]`). -/
theorem plethysticExp_eq_tprod_euler_product [TopologicalSpace A] [T2Space A] (c : ℕ → ℤ) :
    plethysticExp (mk fun n ↦ if n = 0 then 0 else (c n : A)) =
      ∏' m : ℕ, (((oneSubXPowUnit A (m + 1) m.succ_ne_zero)⁻¹ ^ c (m + 1) : A⟦X⟧ˣ) : A⟦X⟧) :=
  (hasProd_plethysticExp_euler_product c).tprod_eq.symm
end EulerProduct

/-! ### Macdonald symmetric-power series, MacMahon series, and degree-zero MNOP series -/
section MacMahonGeneral
/-- **Formal MacMahon generating series** $M_R(X) := \prod_{m = 1}^\infty ((1 - X^m)^{-1})^m \in
R\llbracket X \rrbracket$ over any commutative ring $R$, defined algebraically via the degree-$n$
finite product cutoff $[X^n] \prod_{m = 0}^{n - 1} ((1 - X^{m+1})^{-1})^{m+1}$. -/
noncomputable def macMahonSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  mk fun n ↦ coeff n (∏ m ∈ Finset.range n,
    (((oneSubXPowUnit R (m + 1) (Nat.succ_ne_zero m))⁻¹ ^ (m + 1) : R⟦X⟧ˣ) : R⟦X⟧))

/-- Explicit finite-cutoff series formula for `macMahonSeries`. -/
theorem macMahonSeries_def (R : Type*) [CommRing R] :
    macMahonSeries R = mk fun n ↦ coeff n (∏ m ∈ Finset.range n,
      (((oneSubXPowUnit R (m + 1) (Nat.succ_ne_zero m))⁻¹ ^ (m + 1) : R⟦X⟧ˣ) : R⟦X⟧)) := rfl

/-- The constant coefficient of `macMahonSeries R` equals `1`. -/
@[simp, grind =] theorem constantCoeff_macMahonSeries (R : Type*) [CommRing R] :
    constantCoeff (macMahonSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, macMahonSeries, coeff_mk, Finset.prod_range_zero,
    coeff_zero_eq_constantCoeff_apply, map_one]

/-- The zeroth coefficient of `macMahonSeries R` equals `1`. -/
theorem coeff_zero_macMahonSeries (R : Type*) [CommRing R] :
    coeff 0 (macMahonSeries R) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_macMahonSeries]

/-- The formal MacMahon series `macMahonSeries R` is a unit in `R⟦X⟧`. -/
theorem isUnit_macMahonSeries (R : Type*) [CommRing R] : IsUnit (macMahonSeries R) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_macMahonSeries]; exact isUnit_one)

/-- The formal MacMahon series $M_R(X)$ as a principal unit in $R\llbracket X \rrbracket^\times$. -/
noncomputable def macMahonUnit (R : Type*) [CommRing R] : R⟦X⟧ˣ :=
  (isUnit_macMahonSeries R).unit

/-- Coercion of `macMahonUnit R` to `R⟦X⟧` equals `macMahonSeries R`. -/
@[simp, grind =] theorem val_macMahonUnit (R : Type*) [CommRing R] :
    ((macMahonUnit R : R⟦X⟧ˣ) : R⟦X⟧) = macMahonSeries R :=
  IsUnit.unit_spec (isUnit_macMahonSeries R)
section MacMahonGeneralAPI
variable {R S : Type*} [CommRing R] [CommRing S]
/-- Finite-cutoff stability for `macMahonSeries` for every $N \ge n$. -/
theorem coeff_macMahonSeries_eq_coeff_prod {n N : ℕ} (hn : n ≤ N) :
    coeff n (macMahonSeries R) = coeff n (∏ m ∈ Finset.range N,
      (((oneSubXPowUnit R (m + 1) (Nat.succ_ne_zero m))⁻¹ ^ (m + 1) : R⟦X⟧ˣ) : R⟦X⟧)) := by
  rw [macMahonSeries, coeff_mk]; symm
  refine coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one (Finset.range_mono hn) fun m hm ↦ ?_
  have hle : n + 1 ≤ m + 1 := by
    have hnot : m ∉ Finset.range n := (Finset.mem_sdiff.mp hm).2
    rw [Finset.mem_range] at hnot; omega
  have hdvd := X_pow_dvd_oneSubXPowUnit_inv_zpow_sub_one (R := R) (m + 1) (Nat.succ_ne_zero m)
    ((m + 1 : ℕ) : ℤ)
  rw [zpow_natCast] at hdvd; exact (pow_dvd_pow (X : R⟦X⟧) hle).trans hdvd

open scoped PowerSeries.WithPiTopology in
/-- Coefficientwise product convergence $\prod_{m = 1}^\infty ((1 - X^m)^{-1})^m = M_R(X)$. -/
theorem hasProd_macMahonSeries [TopologicalSpace R] :
    HasProd (fun m : ℕ ↦ (((oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ (m + 1) : R⟦X⟧ˣ) : R⟦X⟧))
      (macMahonSeries R) := by
  refine WithPiTopology.hasProd_of_X_pow_dvd_sub_one Finset.range fun n m hm ↦ ?_
  have hle : n + 1 ≤ m + 1 := by rw [Finset.mem_range] at hm; omega
  have hdvd := X_pow_dvd_oneSubXPowUnit_inv_zpow_sub_one (R := R) (m + 1) (Nat.succ_ne_zero m)
    ((m + 1 : ℕ) : ℤ)
  rw [zpow_natCast] at hdvd; exact (pow_dvd_pow (X : R⟦X⟧) hle).trans hdvd

open scoped PowerSeries.WithPiTopology in
/-- Topological infinite-product formula for `macMahonSeries R` over any `T2Space R`. -/
theorem macMahonSeries_eq_tprod [TopologicalSpace R] [T2Space R] :
    macMahonSeries R = ∏' m : ℕ,
      (((oneSubXPowUnit R (m + 1) (Nat.succ_ne_zero m))⁻¹ ^ (m + 1) : R⟦X⟧ˣ) : R⟦X⟧) :=
  hasProd_macMahonSeries.tprod_eq.symm

/-- Base change along a ring homomorphism `φ : R →+* S` preserves `macMahonSeries`. -/
@[simp] theorem map_macMahonSeries (φ : R →+* S) :
    map φ (macMahonSeries R) = macMahonSeries S := by
  ext n; rw [coeff_map, macMahonSeries, coeff_mk, macMahonSeries, coeff_mk, ← coeff_map, map_prod]
  congr 1; refine Finset.prod_congr rfl fun m _ ↦ ?_
  let uMap : R⟦X⟧ˣ →* S⟦X⟧ˣ := Units.map (map φ : R⟦X⟧ →* S⟦X⟧)
  have hu : uMap ((oneSubXPowUnit R (m + 1) (Nat.succ_ne_zero m))⁻¹ ^ (m + 1)) =
      (oneSubXPowUnit S (m + 1) (Nat.succ_ne_zero m))⁻¹ ^ (m + 1) := by
    rw [map_pow, map_inv, map_oneSubXPowUnit]
  exact congrArg Units.val hu

/-- Base change along a ring homomorphism `φ : R →+* S` preserves `macMahonUnit`. -/
@[simp] theorem map_macMahonUnit (φ : R →+* S) :
    Units.map (map φ : R⟦X⟧ →* S⟦X⟧) (macMahonUnit R) = macMahonUnit S := by
  ext; simp [map_macMahonSeries]

private lemma oneSubXPowUnit_inv_pow_val (m : ℕ) (hm : m ≠ 0) (d : ℕ) :
    (((oneSubXPowUnit R m hm)⁻¹ ^ (d + 1) : R⟦X⟧ˣ) : R⟦X⟧) =
      expand m hm (mk fun k ↦ (Nat.choose (d + k) d : R)) := by
  rw [Units.val_pow_eq_pow_val, val_inv_oneSubXPowUnit, ← map_pow, mk_one_pow_eq_mk_choose_add]
end MacMahonGeneralAPI
/-- The degree-$1$ coefficient of `macMahonSeries R` equals `1`. -/
@[simp] theorem coeff_one_macMahonSeries (R : Type*) [CommRing R] :
    coeff 1 (macMahonSeries R) = 1 := by
  rw [macMahonSeries, coeff_mk, Finset.prod_range_one, oneSubXPowUnit_inv_pow_val]; simp

/-- The degree-$2$ coefficient of `macMahonSeries R` equals `3`. -/
@[simp] theorem coeff_two_macMahonSeries (R : Type*) [CommRing R] :
    coeff 2 (macMahonSeries R) = 3 := by
  rw [macMahonSeries, coeff_mk, Finset.prod_range_succ, Finset.prod_range_one,
    oneSubXPowUnit_inv_pow_val, oneSubXPowUnit_inv_pow_val,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_expand, coeff_mk]
  norm_num

/-- The degree-$3$ coefficient of `macMahonSeries R` equals `6`. -/
@[simp] theorem coeff_three_macMahonSeries (R : Type*) [CommRing R] :
    coeff 3 (macMahonSeries R) = 6 := by
  rw [macMahonSeries, coeff_mk, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one, oneSubXPowUnit_inv_pow_val, oneSubXPowUnit_inv_pow_val,
    oneSubXPowUnit_inv_pow_val, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_expand, coeff_mk]
  norm_num
end MacMahonGeneral
section MacdonaldAndMNOP
/-- Over any commutative ring $R$ and $\chi \in \mathbb{Z}$, $((1 - X)^{-1})^\chi$ equals the
signed binomial series $\mathcal{S}_{-1}((1 + X)^{-\chi})$. -/
theorem oneSubXPowUnit_one_inv_zpow_eq_rescale_binomialSeries
    {R : Type*} [CommRing R] (χ : ℤ) :
    (((oneSubXPowUnit R 1 one_ne_zero)⁻¹ ^ χ : R⟦X⟧ˣ) : R⟦X⟧) =
      rescale (-1 : R) (binomialSeries R (-χ)) := by
  cases χ with
  | ofNat d =>
    have hd : (oneSubXPowUnit R 1 one_ne_zero)⁻¹ ^ d = invOneSubPow R d := by
      rw [invOneSubPow_eq_inv_one_sub_pow]; congr 2; ext; simp
    simp only [Int.ofNat_eq_natCast, zpow_natCast, hd]
    rw [← rescale_neg_one_invOneSubPow (A := R) d, rescale_rescale]; simp
  | negSucc d =>
    simp only [zpow_negSucc, inv_pow, inv_inv]
    have hval : (((oneSubXPowUnit R 1 one_ne_zero) ^ (d + 1) : R⟦X⟧ˣ) : R⟦X⟧) =
        (1 - X : R⟦X⟧) ^ (d + 1) := by rw [Units.val_pow_eq_pow_val]; simp
    rw [hval, show -Int.negSucc d = ((d + 1 : ℕ) : ℤ) by omega, binomialSeries_nat,
      ← coe_rescaleAlgHom, map_pow]
    congr 1; simp [coe_rescaleAlgHom, sub_eq_add_neg]

/-- Rational single-particle identity $(\sum_{m \ge 1} m X^m) \cdot (1 - X)^2 = X$. -/
theorem mk_natCast_mul_one_sub_X_sq (R : Type*) [CommRing R] :
    mk (fun m ↦ (m : R)) * (1 - X) ^ 2 = X := by
  have hshift : (mk fun m ↦ (m : R)) = X * mk fun n ↦ (n + 1 : R) := by ext (_ | n) <;> simp
  rw [hshift, ← mk_one_sq, mul_assoc, ← mul_pow, mk_one_mul_one_sub_eq_one, one_pow, mul_one]
section MacdonaldAndMNOPQAgebra
variable {A : Type*} [CommRing A] [Algebra ℚ A]
/-- **Macdonald's symmetric-power formula**: for every integer $\chi \in \mathbb{Z}$,
$\mathrm{PExp}(\chi \cdot X) = ((1 - X)^{-1})^\chi = \mathcal{S}_{-1}((1 + X)^{-\chi})$. -/
theorem plethysticExp_zsmul_X (χ : ℤ) :
    plethysticExp (χ • (X : A⟦X⟧)) =
      (((oneSubXPowUnit A 1 one_ne_zero)⁻¹ ^ χ : A⟦X⟧ˣ) : A⟦X⟧) ∧
    (((oneSubXPowUnit A 1 one_ne_zero)⁻¹ ^ χ : A⟦X⟧ˣ) : A⟦X⟧) =
      rescale (-1 : A) (binomialSeries A (-χ)) :=
  ⟨by simpa using plethysticExp_zsmul_X_pow (A := A) one_ne_zero χ,
    oneSubXPowUnit_one_inv_zpow_eq_rescale_binomialSeries χ⟩

/-- **Coefficient form of Macdonald's symmetric-power formula**: $[X^n]\mathrm{PExp}(\chi \cdot X)
= (-1)^n \binom{-\chi}{n} = \binom{\chi + n - 1}{n}$ in $A$. -/
theorem coeff_plethysticExp_zsmul_X (χ : ℤ) (n : ℕ) :
    coeff n (plethysticExp (χ • (X : A⟦X⟧))) =
      (-1 : A) ^ n * (Ring.choose (-χ) n • (1 : A)) ∧
    (-1 : A) ^ n * (Ring.choose (-χ) n • (1 : A)) =
      Ring.choose (χ + (n : ℤ) - 1) n • (1 : A) := by
  refine ⟨by rw [(plethysticExp_zsmul_X χ).1, (plethysticExp_zsmul_X χ).2, coeff_rescale,
    binomialSeries_coeff], ?_⟩
  have h : (-1 : ℤ) ^ n * Ring.choose (-χ) n = Ring.choose (χ + (n : ℤ) - 1) n := by
    rw [Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.cast_id, ← mul_assoc]
    have hpow : (-1 : ℤ) ^ n * ((Int.negOnePow n : ℤˣ) : ℤ) = 1 := by
      simp [Int.negOnePow_def, ← pow_add, ← two_mul, pow_mul]
    rw [hpow, one_mul]
  calc (-1 : A) ^ n * (Ring.choose (-χ) n • (1 : A))
      = (((-1 : ℤ) ^ n * Ring.choose (-χ) n : ℤ) : A) := by
        rw [zsmul_eq_mul, mul_one]; push_cast; rfl
    _ = Ring.choose (χ + (n : ℤ) - 1) n • (1 : A) := by rw [h, zsmul_eq_mul, mul_one]

/-- Positive-integer specialization of Macdonald's symmetric-power coefficients ($d \ge 1$). -/
theorem coeff_plethysticExp_natCast_smul_X {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    coeff n (plethysticExp ((d : ℤ) • (X : A⟦X⟧))) = (Nat.choose (d + n - 1) n : A) := by
  rw [(coeff_plethysticExp_zsmul_X (A := A) (d : ℤ) n).1,
    (coeff_plethysticExp_zsmul_X (A := A) (d : ℤ) n).2]
  have hcast : ((d : ℤ) + (n : ℤ) - 1) = ((d + n - 1 : ℕ) : ℤ) := by omega
  rw [hcast, Ring.choose_natCast, zsmul_eq_mul, mul_one, Int.cast_natCast]

/-- **Plethystic form of the MacMahon series**: $\mathrm{PExp}(\sum_{m \ge 1} m X^m) = M_A(X)$. -/
theorem plethysticExp_mk_natCast_eq_macMahonSeries :
    plethysticExp (mk fun m ↦ (m : A)) = macMahonSeries A := by
  have hmk : (mk fun m ↦ (m : A)) = mk fun n ↦ if n = 0 then 0 else (((n : ℤ) : A)) := by
    ext n; rw [coeff_mk, coeff_mk]; split_ifs with hn <;> simp [hn]
  ext n; rw [hmk, coeff_plethysticExp_eq_coeff_prod (fun k ↦ (k : ℤ)) n, macMahonSeries, coeff_mk]
  simp_rw [zpow_natCast]

/-- Unit-level MacMahon identity: `plethysticExpUnits` maps $\sum_{m \ge 1} m X^m$ to
`macMahonUnit A`. -/
@[simp] theorem plethysticExpUnits_mk_natCast :
    plethysticExpUnits (Multiplicative.ofAdd (mk fun m ↦ (m : A))) = macMahonUnit A := by
  ext; simp [plethysticExp_mk_natCast_eq_macMahonSeries]

/-- **Logarithm coefficients of the MacMahon series**: $[X^n]\log_A(M_A(X)) =
\frac{1}{n} \sum_{d \mid n} d^2$ for $n \ge 1$. -/
theorem coeff_logOf_macMahonSeries {n : ℕ} (hn : n ≠ 0) :
    coeff n (logOf (macMahonSeries A)) =
      algebraMap ℚ A (((∑ d ∈ n.divisors, d ^ 2 : ℕ) : ℚ) / (n : ℚ)) := by
  rw [← plethysticExp_mk_natCast_eq_macMahonSeries, plethysticExp_def,
    logOf_subst_exp (constantCoeff_divisorTransform _), coeff_divisorTransform, ite_eq_right hn]
  have hsum :
      (∑ d ∈ n.divisors, algebraMap ℚ A (1 / (d : ℚ)) * coeff (n / d) (mk fun m ↦ (m : A))) =
      algebraMap ℚ A (∑ d ∈ n.divisors, (1 / (d : ℚ)) * ((n / d : ℕ) : ℚ)) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [coeff_mk, map_mul, map_natCast]
  rw [hsum]; congr 1
  have hbij : (∑ d ∈ n.divisors, (1 / (d : ℚ)) * ((n / d : ℕ) : ℚ)) =
      ∑ c ∈ n.divisors, ((c ^ 2 : ℕ) : ℚ) / (n : ℚ) := by
    rw [← Nat.sum_div_divisors n (fun c ↦ ((c ^ 2 : ℕ) : ℚ) / (n : ℚ))]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hn_eq : (n : ℚ) = ((n / d : ℕ) : ℚ) * (d : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hd_dvd).symm
    push_cast; rw [hn_eq]; field_simp
  rw [hbij, ← Finset.sum_div, Nat.cast_sum]

/-- **Degree-zero Maulik--Nekrasov--Okounkov--Pandharipande partition series**:
$\mathcal{S}_{-1}(\mathrm{PExp}(\chi \sum_{m \ge 1} m X^m)) = M_A(-X)^\chi$
($\chi \in \mathbb{Z}$). -/
theorem rescale_neg_one_plethysticExp_zsmul_mk_natCast (χ : ℤ) :
    rescale (-1 : A) (plethysticExp (χ • mk fun m ↦ (m : A))) =
      (((Units.map (rescaleAlgHom (-1 : A)).toMonoidHom (macMahonUnit A)) ^ χ : A⟦X⟧ˣ) : A⟦X⟧) := by
  rw [plethysticExp_zsmul, plethysticExpUnits_mk_natCast, ← coe_rescaleAlgHom]
  let φ : A⟦X⟧ˣ →* A⟦X⟧ˣ := Units.map (rescaleAlgHom (-1 : A)).toMonoidHom
  exact (congrArg Units.val (map_zpow φ (macMahonUnit A) χ).symm).symm

/-- At $\chi = 1$, $[X^n]\mathcal{S}_{-1}(\mathrm{PExp}(\sum_{m \ge 1} m X^m)) =
(-1)^n [X^n] M_A(X)$. -/
theorem coeff_rescale_neg_one_plethysticExp_mk_natCast (n : ℕ) :
    coeff n (rescale (-1 : A) (plethysticExp (mk fun m ↦ (m : A)))) =
      (-1 : A) ^ n * coeff n (macMahonSeries A) := by
  rw [plethysticExp_mk_natCast_eq_macMahonSeries, coeff_rescale]
end MacdonaldAndMNOPQAgebra
end MacdonaldAndMNOP

/-! ### Non-vacuity and separation witnesses -/
section SeparationWitnesses
/-- Positive witness over any nontrivial commutative $\mathbb{Q}$-algebra: there exists a nonzero
zero-constant-term series $f$ whose plethystic exponential is a nontrivial principal unit with
$\mathrm{PLog}(\mathrm{PExp}(f)) = f$. -/
theorem exists_nontrivial_plethysticExp_ne_one
    (A : Type*) [CommRing A] [Algebra ℚ A] [Nontrivial A] :
    ∃ f : A⟦X⟧, f ≠ 0 ∧ constantCoeff f = 0 ∧
      plethysticExp f ≠ 1 ∧ plethysticLog (plethysticExp f) = f := by
  refine ⟨X, X_ne_zero, constantCoeff_X, fun h1 ↦ ?_, plethysticLog_plethysticExp constantCoeff_X⟩
  have hcoeff := congrArg (coeff 1) h1
  have hp : coeff 1 (plethysticExp (X : A⟦X⟧)) = 1 := by
    simpa using coeff_plethysticExp_natCast_smul_X (A := A) (le_rfl : 1 ≤ 1) 1
  rw [hp, coeff_one, ite_eq_right one_ne_zero] at hcoeff
  exact one_ne_zero hcoeff

/-- Positive witness of a nontrivial multiplicative Adams family on $A\llbracket X \rrbracket$: the
power-substitution endomorphisms $f(X) \mapsto f(X^k)$ ($k \ge 1$, extended by $0$ at $k = 0$)
satisfy $\psi_1 = \mathrm{id}$, $\psi_j \circ \psi_k = \psi_{j k}$ for $j, k \ge 1$, and
$\psi_2 \neq \mathrm{id}$ over any nontrivial commutative ring $A$. -/
theorem exists_nontrivial_adamsFamily (A : Type*) [CommRing A] [Nontrivial A] :
    ∃ ψ : ℕ → A⟦X⟧ →+ A⟦X⟧,
      ψ 1 = AddMonoidHom.id A⟦X⟧ ∧
      (∀ {j k : ℕ}, j ≠ 0 → k ≠ 0 → (ψ j).comp (ψ k) = ψ (j * k)) ∧
      ψ 2 ≠ AddMonoidHom.id A⟦X⟧ := by
  let ψ : ℕ → A⟦X⟧ →+ A⟦X⟧ := fun k ↦
    if hk : k = 0 then 0 else (expand (R := A) k hk).toAddMonoidHom
  refine ⟨ψ, ?_, ?_, ?_⟩
  · exact AddMonoidHom.ext fun f ↦ by
      simp only [ψ, one_ne_zero, ↓reduceDIte, AddMonoidHom.id_apply]
      exact AlgHom.congr_fun (expand_one (R := A)) f
  · intro j k hj hk
    exact AddMonoidHom.ext fun f ↦ by
      have hjk : j * k ≠ 0 := mul_ne_zero hj hk
      simp only [ψ, hj, hk, hjk, ↓reduceDIte, AddMonoidHom.comp_apply]
      exact (expand_mul j hj k hk f).symm
  · intro h2
    have hx := DFunLike.congr_fun h2 (X : A⟦X⟧)
    simp only [ψ, OfNat.ofNat_ne_zero, ↓reduceDIte, AddMonoidHom.id_apply] at hx
    change expand (R := A) 2 (OfNat.ofNat_ne_zero 2) (X : A⟦X⟧) = X at hx
    rw [expand_X] at hx
    have hcoeff := congrArg (coeff 1) hx
    rw [coeff_X_pow, ite_eq_right (by decide), coeff_X, ite_eq_left rfl] at hcoeff
    exact zero_ne_one hcoeff

/-- Separation witness over a nontrivial $\mathbb{Q}$-algebra: $\mathrm{PExp}(X) \neq \exp_A(X)$. -/
theorem plethysticExp_X_ne_exp (A : Type*) [CommRing A] [Algebra ℚ A] [Nontrivial A] :
    plethysticExp (X : A⟦X⟧) ≠ exp A := fun h ↦ by
  have h2 := congrArg (coeff 2) h
  have hp : coeff 2 (plethysticExp (X : A⟦X⟧)) = 1 := by
    simpa using coeff_plethysticExp_natCast_smul_X (A := A) (le_rfl : 1 ≤ 1) 2
  rw [hp, coeff_exp] at h2
  have h12 : (1 : ℚ) = 1 / 2 := (RingHom.injective (algebraMap ℚ A))
    (by rw [map_one]; simpa [Nat.factorial_two] using h2)
  norm_num at h12

/-- Separation witness over any nontrivial $\mathbb{Q}$-algebra: $M_A(X) \neq \mathrm{PExp}(X)$. -/
theorem macMahonSeries_ne_plethysticExp_X (A : Type*) [CommRing A] [Algebra ℚ A] [Nontrivial A] :
    macMahonSeries A ≠ plethysticExp (X : A⟦X⟧) := fun h ↦ by
  have h2 := congrArg (coeff 2) h
  have hp : coeff 2 (plethysticExp (X : A⟦X⟧)) = 1 := by
    simpa using coeff_plethysticExp_natCast_smul_X (A := A) (le_rfl : 1 ≤ 1) 2
  rw [coeff_two_macMahonSeries, hp] at h2
  have h31 : (3 : ℚ) = 1 := (RingHom.injective (algebraMap ℚ A))
    (by rw [map_ofNat, map_one]; exact h2)
  norm_num at h31

/-- Separation witness over any nontrivial $\mathbb{Q}$-algebra: $M_A(-X) \neq M_A(X)$. -/
theorem rescale_neg_one_macMahonSeries_ne_self
    (A : Type*) [CommRing A] [Algebra ℚ A] [Nontrivial A] :
    rescale (-1 : A) (macMahonSeries A) ≠ macMahonSeries A := fun h ↦ by
  have h1 := congrArg (coeff 1) h
  rw [coeff_rescale, coeff_one_macMahonSeries] at h1
  have hneg : (-1 : ℚ) = 1 := (RingHom.injective (algebraMap ℚ A))
    (by rw [map_neg, map_one]; simpa using h1)
  norm_num at hneg
end SeparationWitnesses
end PowerSeries
end
