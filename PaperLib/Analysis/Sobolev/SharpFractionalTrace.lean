module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Sharp Fractional Sobolev, GJMS, and Moser–Trudinger–Onofri Inequalities

Foundational constants, fractional GJMS spectral multipliers, spherical harmonic decompositions,
extremal families, and canonical (under standard Lean axioms) predicate formulations for the sharp
inequalities of
Beckner (1993) on `Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` and Lieb (1983) on
`EuclideanSpace ℝ (Fin n)`, together with their classical order-$1$ and order-$2$ reductions.

## Main declarations

* `toSphere_real_univ_eq_roundSphereVolume`, `roundSphereVolume_zero`..`roundSphereVolume_three`.
* `gjmsEigenvalue`, `gjmsEigenvalue_def`, `gjmsEigenvalue_pos`, `gjmsEigenvalue_zero`,
  `gjmsEigenvalue_critical_zero`, `gjmsEigenvalue_critical_succ`, `gjmsEigenvalue_half`,
  `gjmsEigenvalue_one`, `gjmsEigenvalue_three_halves`, `gjmsEigenvalue_nat_add_half`.
* `becknerSobolevConst`, `becknerSobolevConst_pos`, `becknerSobolevConst_half`,
  `becknerSobolevConst_one`, `becknerOnofriConst`, `becknerOnofriConst_pos`,
  `becknerOnofriConst_one`, `becknerOnofriConst_two`, `becknerOnofriConst_three`.
* `IsSphericalHarmonic`, `isSphericalHarmonic_const`, `isSphericalHarmonic_coord`,
  `not_isSphericalHarmonic_const_one`, `HasSphericalHarmonicExpansion`, `gjmsQuadraticForm`,
  `sphereMean`, `HasDistributionalFourier`, `distributionalFourier`, `fractionalLaplacianEnergy`.
* `becknerSphereSobolevExtremal`, `IsBecknerSphereSobolevExtremal`,
  `becknerSphereOnofriExtremal`, `IsBecknerSphereOnofriExtremal`,
  `liebEuclideanSobolevExtremal`, `IsLiebEuclideanSobolevExtremal`,
  `isBecknerSphereSobolevExtremal_const`, `not_isBecknerSphereSobolevExtremal_coord`,
  `isBecknerSphereOnofriExtremal_const`, `not_isBecknerSphereOnofriExtremal_sq_coord`,
  `not_isLiebEuclideanSobolevExtremal_const_ne_zero`,
  `continuous_liebEuclideanSobolevExtremal`, `integrable_rpow_liebEuclideanSobolevExtremal`,
  `exists_hasDistributionalFourier_liebEuclideanSobolevExtremal`,
  `fractionalLaplacianEnergy_liebEuclideanSobolevExtremal_pos`.
* `BecknerSphereSobolev`, `BecknerSphereOnofri`, `LiebEuclideanSobolev`,
  `becknerSphereOnofri_scaled`, `becknerSphereSobolev_one`, `becknerSphereSobolev_half`,
  `becknerSphereOnofri_two`, `becknerSphereOnofri_one`, `liebEuclideanSobolev_one`,
  `becknerSphereSobolev_const_eq`, `becknerSphereOnofri_const_eq`.
-/

public section

noncomputable section

namespace TauCeti.Sobolev

open Filter Finset MeasureTheory Metric Set
open scoped ContDiff FourierTransform Nat RealInnerProductSpace SchwartzMap

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "𝕊[" n "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
local notation "σ[" n "]" =>
  MeasureTheory.Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))

/-! ### 1. Unit-Sphere Surface Area (`TauCeti.roundSphereVolume`) -/

/-- Total surface measure of $\mathbb{S}^n$ under `volume.toSphere` equals
`TauCeti.roundSphereVolume n`. -/
theorem toSphere_real_univ_eq_roundSphereVolume (n : ℕ) :
    σ[n].real Set.univ = TauCeti.roundSphereVolume n := by
  rw [Measure.real_def, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    Nat.cast_add, Nat.cast_one, ← TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos n).le]

/-- Surface area of $\mathbb{S}^0 = \{-1, 1\} \subset \mathbb{R}^1$: $\omega_0 = 2$. -/
@[simp, grind =]
theorem roundSphereVolume_zero : TauCeti.roundSphereVolume 0 = 2 := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have hpi : Real.pi ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  norm_num [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]; field_simp [hpi]

/-- Surface area of the unit circle $\mathbb{S}^1 \subset \mathbb{R}^2$: $\omega_1 = 2\pi$. -/
@[simp, grind =]
theorem roundSphereVolume_one : TauCeti.roundSphereVolume 1 = 2 * Real.pi := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]; norm_num [Real.Gamma_one]

/-- Surface area of the unit $2$-sphere $\mathbb{S}^2 \subset \mathbb{R}^3$: $\omega_2 = 4\pi$. -/
@[simp, grind =]
theorem roundSphereVolume_two : TauCeti.roundSphereVolume 2 = 4 * Real.pi := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have h32 : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hpi : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [show (((2 : ℕ) : ℝ) + 1) / 2 = (3 : ℝ) / 2 by norm_num, h32, hpi]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]; ring

/-- Surface area of the unit $3$-sphere $\mathbb{S}^3 \subset \mathbb{R}^4$: $\omega_3 = 2\pi^2$. -/
@[simp, grind =]
theorem roundSphereVolume_three : TauCeti.roundSphereVolume 3 = 2 * Real.pi ^ 2 := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]; norm_num [Real.Gamma_two]

/-! ### 2. Fractional GJMS Spectral Multipliers -/

/-- Fractional GJMS spectral multiplier $\Gamma(l + n/2 + \gamma) / \Gamma(l + n/2 - \gamma)$. -/
def gjmsEigenvalue (n : ℕ) (γ : ℝ) (l : ℕ) : ℝ :=
  Real.Gamma ((l : ℝ) + (n : ℝ) / 2 + γ) / Real.Gamma ((l : ℝ) + (n : ℝ) / 2 - γ)

/-- Explicit formula for `gjmsEigenvalue`. -/
theorem gjmsEigenvalue_def (n : ℕ) (γ : ℝ) (l : ℕ) :
    gjmsEigenvalue n γ l =
      Real.Gamma ((l : ℝ) + (n : ℝ) / 2 + γ) /
        Real.Gamma ((l : ℝ) + (n : ℝ) / 2 - γ) := by
  rfl

/-- Positivity of the fractional GJMS multiplier whenever both Gamma arguments are positive. -/
theorem gjmsEigenvalue_pos {n l : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hsub : 0 < (l : ℝ) + (n : ℝ) / 2 - γ) : 0 < gjmsEigenvalue n γ l := by
  rw [gjmsEigenvalue_def]
  exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hsub)

/-- Evaluation of the GJMS multiplier at degree $l = 0$ (constant functions). -/
@[simp, grind =]
theorem gjmsEigenvalue_zero (n : ℕ) (γ : ℝ) :
    gjmsEigenvalue n γ 0 = Real.Gamma ((n : ℝ) / 2 + γ) / Real.Gamma ((n : ℝ) / 2 - γ) := by
  simp [gjmsEigenvalue_def]

/-- At the critical order $\gamma = n/2$, the $l = 0$ GJMS multiplier vanishes. -/
@[grind =]
theorem gjmsEigenvalue_critical_zero (n : ℕ) : gjmsEigenvalue n ((n : ℝ) / 2) 0 = 0 := by
  simp [gjmsEigenvalue_def, Real.Gamma_zero]

/-- At the critical order $\gamma = n/2$, $\lambda_{n, n/2}(l + 1) = (l + n)! / l!$. -/
theorem gjmsEigenvalue_critical_succ (n l : ℕ) :
    gjmsEigenvalue n ((n : ℝ) / 2) (l + 1) =
      (Nat.factorial (l + n) : ℝ) / (Nat.factorial l : ℝ) := by
  rw [gjmsEigenvalue_def]
  have h1 : ((l + 1 : ℕ) : ℝ) + (n : ℝ) / 2 + (n : ℝ) / 2 = ((l + n : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have h2 : ((l + 1 : ℕ) : ℝ) + (n : ℝ) / 2 - (n : ℝ) / 2 = (l : ℝ) + 1 := by
    push_cast; ring
  rw [h1, h2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]

/-- Order-$1$ ($\gamma = 1/2$) GJMS multiplier on $\mathbb{S}^n$ ($n \ge 1$). -/
theorem gjmsEigenvalue_half {n : ℕ} (l : ℕ) (hn : 1 ≤ n) :
    gjmsEigenvalue n (1 / 2) l = (l : ℝ) + ((n : ℝ) - 1) / 2 := by
  rw [gjmsEigenvalue_def]
  have hbase : 0 ≤ (l : ℝ) + ((n : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α := ℝ) l]
  rcases eq_or_lt_of_le hbase with h0 | hpos
  · rw [show (l : ℝ) + (n : ℝ) / 2 - 1 / 2 = 0 by linarith, Real.Gamma_zero, div_zero, ← h0]
  · have harg : (l : ℝ) + (n : ℝ) / 2 + 1 / 2 = ((l : ℝ) + (n : ℝ) / 2 - 1 / 2) + 1 := by
      ring
    have hGne : Real.Gamma ((l : ℝ) + (n : ℝ) / 2 - 1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    rw [harg, Real.Gamma_add_one (by linarith), mul_div_cancel_right₀ _ hGne]; ring

/-- Order-$2$ ($\gamma = 1$, conformal Laplacian) GJMS multiplier on $\mathbb{S}^n$ ($n \ge 2$). -/
theorem gjmsEigenvalue_one {n : ℕ} (l : ℕ) (hn : 2 ≤ n) :
    gjmsEigenvalue n 1 l =
      (l : ℝ) * ((l : ℝ) + (n : ℝ) - 1) + (n : ℝ) * ((n : ℝ) - 2) / 4 := by
  rw [gjmsEigenvalue_def]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hbase : 0 ≤ (l : ℝ) + (n : ℝ) / 2 - 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
  rcases eq_or_lt_of_le hbase with h0 | hpos
  · have hl0 : l = 0 := by
      exact_mod_cast (show (l : ℝ) = 0 by linarith [Nat.cast_nonneg (α := ℝ) l])
    have hn2 : n = 2 := by
      exact_mod_cast (show (n : ℝ) = 2 by linarith [Nat.cast_nonneg (α := ℝ) l])
    subst hl0; subst hn2; norm_num [Real.Gamma_zero]
  · have h1 : (l : ℝ) + (n : ℝ) / 2 + 1 = (((l : ℝ) + (n : ℝ) / 2 - 1) + 1) + 1 := by ring
    have hGne : Real.Gamma ((l : ℝ) + (n : ℝ) / 2 - 1) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
    rw [h1, Real.Gamma_add_one (by linarith), Real.Gamma_add_one hpos.ne', ← mul_assoc,
      mul_div_cancel_right₀ _ hGne]; ring

/-- Product formula for the half-odd-integer ($\gamma = m + 1/2$) GJMS multiplier. -/
theorem gjmsEigenvalue_nat_add_half {n m l : ℕ} (h : 2 * m + 1 ≤ n + 2 * l) :
    gjmsEigenvalue n ((m : ℝ) + 1 / 2) l =
      ∏ j ∈ Finset.range (2 * m + 1),
        ((l : ℝ) + ((n : ℝ) - 1) / 2 - (m : ℝ) + (j : ℝ)) := by
  rw [gjmsEigenvalue_def]
  set x : ℝ := (l : ℝ) + ((n : ℝ) - 1) / 2 - (m : ℝ)
  have hx_nonneg : 0 ≤ x := by
    have hcast : (2 * (m : ℝ) + 1) ≤ (n : ℝ) + 2 * (l : ℝ) := by exact_mod_cast h
    dsimp only [x]; linarith
  rw [show (l : ℝ) + (n : ℝ) / 2 - ((m : ℝ) + 1 / 2) = x by dsimp only [x]; ring,
    show (l : ℝ) + (n : ℝ) / 2 + ((m : ℝ) + 1 / 2) = x + ((2 * m + 1 : ℕ) : ℝ) by
      dsimp only [x]; push_cast; ring]
  rcases eq_or_lt_of_le hx_nonneg with hx0 | hxpos
  · rw [← hx0, Real.Gamma_zero, div_zero]
    exact (Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos _)) (by simp)).symm
  · rw [← Real.prod_range_add_mul_Gamma hxpos (2 * m + 1),
      mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos hxpos).ne']

/-- Order-$3$ ($\gamma = 3/2$) GJMS multiplier on $\mathbb{S}^n$ ($n \ge 3$). -/
theorem gjmsEigenvalue_three_halves {n : ℕ} (l : ℕ) (hn : 3 ≤ n) :
    gjmsEigenvalue n (3 / 2) l =
      ((l : ℝ) + ((n : ℝ) + 1) / 2) * ((l : ℝ) + ((n : ℝ) - 1) / 2) *
        ((l : ℝ) + ((n : ℝ) - 3) / 2) := by
  have h := gjmsEigenvalue_nat_add_half (n := n) (m := 1) (l := l) (by omega)
  rw [show ((1 : ℕ) : ℝ) + 1 / 2 = (3 : ℝ) / 2 by norm_num] at h
  rw [h, show 2 * 1 + 1 = 3 by norm_num, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_one]
  push_cast; ring

/-! ### 3. Sharp Beckner–Lieb–Onofri Constants -/

/-- Sharp Beckner–Lieb fractional Sobolev constant on $\mathbb{S}^n$ and $\mathbb{R}^n$. -/
def becknerSobolevConst (n : ℕ) (γ : ℝ) : ℝ :=
  Real.Gamma ((n : ℝ) / 2 + γ) / Real.Gamma ((n : ℝ) / 2 - γ) *
    (TauCeti.roundSphereVolume n) ^ (2 * γ / (n : ℝ))

/-- Explicit formula for `becknerSobolevConst`. -/
theorem becknerSobolevConst_def (n : ℕ) (γ : ℝ) :
    becknerSobolevConst n γ =
      Real.Gamma ((n : ℝ) / 2 + γ) / Real.Gamma ((n : ℝ) / 2 - γ) *
        (TauCeti.roundSphereVolume n) ^ (2 * γ / (n : ℝ)) := by
  rfl

/-- Positivity of the sharp Beckner–Lieb constant for $0 \le \gamma < n/2$. -/
theorem becknerSobolevConst_pos {n : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγn : γ < (n : ℝ) / 2) :
    0 < becknerSobolevConst n γ := by
  rw [becknerSobolevConst_def]
  exact mul_pos
    (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    (Real.rpow_pos_of_pos (TauCeti.roundSphereVolume_pos n) _)

/-- Exact Beckner–Lieb constant at order $\gamma = 1/2$ ($n \ge 2$). -/
theorem becknerSobolevConst_half {n : ℕ} (hn : 2 ≤ n) :
    becknerSobolevConst n (1 / 2) =
      ((n : ℝ) - 1) / 2 * (TauCeti.roundSphereVolume n) ^ (1 / (n : ℝ)) := by
  rw [becknerSobolevConst_def]
  have h1 : Real.Gamma ((n : ℝ) / 2 + 1 / 2) / Real.Gamma ((n : ℝ) / 2 - 1 / 2) =
      ((n : ℝ) - 1) / 2 := by simpa [gjmsEigenvalue_zero] using gjmsEigenvalue_half 0 (by omega)
  rw [h1, show 2 * (1 / 2 : ℝ) / (n : ℝ) = 1 / (n : ℝ) by ring]

/-- Exact Beckner–Lieb constant at order $\gamma = 1$ ($n \ge 3$). -/
theorem becknerSobolevConst_one {n : ℕ} (hn : 3 ≤ n) :
    becknerSobolevConst n 1 =
      (n : ℝ) * ((n : ℝ) - 2) / 4 * (TauCeti.roundSphereVolume n) ^ (2 / (n : ℝ)) := by
  rw [becknerSobolevConst_def]
  have h1 : Real.Gamma ((n : ℝ) / 2 + 1) / Real.Gamma ((n : ℝ) / 2 - 1) =
      (n : ℝ) * ((n : ℝ) - 2) / 4 := by
    simpa [gjmsEigenvalue_zero] using gjmsEigenvalue_one 0 (by omega)
  rw [h1, mul_one]

/-- Sharp Beckner–Onofri constant $(2\,n!\,\omega_n)^{-1}$ on $\mathbb{S}^n$. -/
def becknerOnofriConst (n : ℕ) : ℝ :=
  1 / (2 * (Nat.factorial n : ℝ) * TauCeti.roundSphereVolume n)

/-- Explicit formula for `becknerOnofriConst`. -/
theorem becknerOnofriConst_def (n : ℕ) :
    becknerOnofriConst n = 1 / (2 * (Nat.factorial n : ℝ) * TauCeti.roundSphereVolume n) := by rfl

/-- Positivity of the sharp Beckner–Onofri constant in every dimension $n \in \mathbb{N}$. -/
theorem becknerOnofriConst_pos (n : ℕ) : 0 < becknerOnofriConst n := by
  rw [becknerOnofriConst_def]
  have hfac : (0 : ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
  have harea : 0 < TauCeti.roundSphereVolume n := TauCeti.roundSphereVolume_pos n
  positivity

/-- Lebedev–Milin constant on $\mathbb{S}^1$: $C_{\mathrm{BO}}(1) = 1 / (4\pi)$. -/
@[simp, grind =]
theorem becknerOnofriConst_one : becknerOnofriConst 1 = 1 / (4 * Real.pi) := by
  rw [becknerOnofriConst_def, roundSphereVolume_one]; norm_num; ring

/-- Moser–Onofri constant on $\mathbb{S}^2$: $C_{\mathrm{BO}}(2) = 1 / (16\pi)$. -/
@[simp, grind =]
theorem becknerOnofriConst_two : becknerOnofriConst 2 = 1 / (16 * Real.pi) := by
  rw [becknerOnofriConst_def, roundSphereVolume_two]; norm_num; ring

/-- Critical $3$-sphere Onofri constant on $\mathbb{S}^3$: $C_{\mathrm{BO}}(3) = 1 / (24\pi^2)$. -/
@[simp, grind =]
theorem becknerOnofriConst_three : becknerOnofriConst 3 = 1 / (24 * Real.pi ^ 2) := by
  rw [becknerOnofriConst_def, roundSphereVolume_three]; norm_num [Nat.factorial]; ring

/-! ### 4. Spherical Harmonics, GJMS Quadratic Form, and Euclidean Fractional Energy -/

/-- A function $Y : \mathbb{S}^n \to \mathbb{R}$ is a **spherical harmonic of degree $l$** if it
restricts a smooth, $l$-homogeneous harmonic function $P : \mathbb{R}^{n+1} \to \mathbb{R}$. -/
def IsSphericalHarmonic (n l : ℕ) (Y : 𝕊[n] → ℝ) : Prop :=
  ∃ P : 𝔼[n + 1] → ℝ, ContDiff ℝ ⊤ P ∧
    (∀ (t : ℝ) (x : 𝔼[n + 1]), P (t • x) = t ^ l * P x) ∧
    (∀ x, Laplacian.laplacian P x = 0) ∧ ∀ ξ : 𝕊[n], Y ξ = P ξ

@[simp, grind =]
theorem isSphericalHarmonic_iff (n l : ℕ) (Y : 𝕊[n] → ℝ) :
    IsSphericalHarmonic n l Y ↔
      ∃ P : 𝔼[n + 1] → ℝ, ContDiff ℝ ⊤ P ∧
        (∀ (t : ℝ) (x : 𝔼[n + 1]), P (t • x) = t ^ l * P x) ∧
        (∀ x, Laplacian.laplacian P x = 0) ∧ ∀ ξ : 𝕊[n], Y ξ = P ξ := by rfl

/-- Every constant function on $\mathbb{S}^n$ is a spherical harmonic of degree $0$. -/
theorem isSphericalHarmonic_const (n : ℕ) (c : ℝ) : IsSphericalHarmonic n 0 (fun _ ↦ c) :=
  ⟨fun _ ↦ c, contDiff_const, fun _ _ ↦ by simp,
    fun _ ↦ by simp [InnerProductSpace.laplacian_const], fun _ ↦ rfl⟩

/-- The zero function on $\mathbb{S}^n$ is a spherical harmonic of every degree $l$. -/
theorem isSphericalHarmonic_zero (n l : ℕ) : IsSphericalHarmonic n l (fun _ ↦ (0 : ℝ)) :=
  ⟨fun _ ↦ 0, contDiff_const, fun _ _ ↦ by simp,
    fun _ ↦ by simp [InnerProductSpace.laplacian_const], fun _ ↦ rfl⟩

/-- Negative witness: no nonzero constant function on $\mathbb{S}^n$ has degree $1$. -/
theorem not_isSphericalHarmonic_const_one {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    ¬ IsSphericalHarmonic n 1 (fun _ ↦ c) := by
  rintro ⟨P, -, hP_hom, -, hP_eq⟩
  let e0 : 𝔼[n + 1] := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let ξp : 𝕊[n] := ⟨e0, mem_sphere_zero_iff_norm.mpr he0⟩
  let ξm : 𝕊[n] := ⟨-e0, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, he0])⟩
  have hp : P e0 = c := (hP_eq ξp).symm
  have hm : P (-e0) = c := (hP_eq ξm).symm
  have hodd : P (-e0) = -P e0 := by simpa using hP_hom (-1) e0
  exact hc (by linarith)

/-- Spherical harmonics of degree $l$ are closed under scalar multiplication. -/
theorem IsSphericalHarmonic.smul {n l : ℕ} {Y : 𝕊[n] → ℝ}
    (hY : IsSphericalHarmonic n l Y) (s : ℝ) :
    IsSphericalHarmonic n l (fun ξ ↦ s * Y ξ) := by
  rcases hY with ⟨P, hP_smooth, hP_hom, hP_lap, hP_eq⟩
  refine ⟨fun x ↦ s * P x, contDiff_const.mul hP_smooth,
    fun t x ↦ by dsimp only; rw [hP_hom]; ring,
    fun x ↦ ?_, fun ξ ↦ by dsimp only; rw [hP_eq]⟩
  have hsmul : (fun y ↦ s * P y) = s • P := rfl
  rw [hsmul, InnerProductSpace.laplacian_smul s (hP_smooth.of_le le_top).contDiffAt, hP_lap x,
    smul_zero]

/-- Each coordinate restriction $\xi \mapsto \xi_i$ on $\mathbb{S}^n$ has degree $1$. -/
theorem isSphericalHarmonic_coord (n : ℕ) (i : Fin (n + 1)) :
    IsSphericalHarmonic n 1 (fun ξ : 𝕊[n] ↦ (ξ : 𝔼[n + 1]) i) := by
  let L : 𝔼[n + 1] →L[ℝ] ℝ := EuclideanSpace.proj i
  refine ⟨L, L.contDiff, fun t x ↦ by simp [L], fun x ↦ ?_, fun _ ↦ rfl⟩
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h2 : iteratedFDeriv ℝ 2 (⇑L) = 0 := by
    ext y v; rw [iteratedFDeriv_two_apply]
    have hfd : fderiv ℝ (⇑L) = Function.const _ L := by
      ext z w; exact congrArg (fun T ↦ T w) L.fderiv
    rw [hfd, fderiv_const]; simp
  simp [h2]

/-- Pointwise spherical harmonic decomposition $f(\xi) = \sum_{l=0}^\infty Y_l(\xi)$. -/
def HasSphericalHarmonicExpansion (n : ℕ) (f : 𝕊[n] → ℝ) (Y : ℕ → 𝕊[n] → ℝ) : Prop :=
  (∀ l, IsSphericalHarmonic n l (Y l)) ∧ ∀ ξ, HasSum (fun l ↦ Y l ξ) (f ξ)

@[simp, grind =]
theorem hasSphericalHarmonicExpansion_iff (n : ℕ) (f : 𝕊[n] → ℝ) (Y : ℕ → 𝕊[n] → ℝ) :
    HasSphericalHarmonicExpansion n f Y ↔
      (∀ l, IsSphericalHarmonic n l (Y l)) ∧ ∀ ξ, HasSum (fun l ↦ Y l ξ) (f ξ) := by rfl

/-- Scalar multiplication of a spherical harmonic expansion. -/
theorem HasSphericalHarmonicExpansion.const_mul {n : ℕ} {f : 𝕊[n] → ℝ}
    {Y : ℕ → 𝕊[n] → ℝ} (h : HasSphericalHarmonicExpansion n f Y) (s : ℝ) :
    HasSphericalHarmonicExpansion n (fun ξ ↦ s * f ξ) (fun l ξ ↦ s * Y l ξ) :=
  ⟨fun l ↦ (h.1 l).smul s, fun ξ ↦ (h.2 ξ).mul_left s⟩

/-- Single-mode spherical harmonic expansion of a constant function $c$ on $\mathbb{S}^n$. -/
def constHarmonicExpansion (n : ℕ) (c : ℝ) : ℕ → 𝕊[n] → ℝ
  | 0, _ => c
  | _ + 1, _ => 0

@[simp, grind =]
theorem constHarmonicExpansion_zero (n : ℕ) (c : ℝ) (ξ : 𝕊[n]) :
    constHarmonicExpansion n c 0 ξ = c := by rfl

@[simp, grind =]
theorem constHarmonicExpansion_succ (n : ℕ) (c : ℝ) (l : ℕ) (ξ : 𝕊[n]) :
    constHarmonicExpansion n c (l + 1) ξ = 0 := by rfl

/-- Every constant function $c$ on $\mathbb{S}^n$ has expansion `constHarmonicExpansion n c`. -/
theorem hasSphericalHarmonicExpansion_const (n : ℕ) (c : ℝ) :
    HasSphericalHarmonicExpansion n (fun _ ↦ c) (constHarmonicExpansion n c) := by
  refine ⟨fun l ↦ ?_, fun ξ ↦ ?_⟩
  · cases l with
    | zero => exact isSphericalHarmonic_const n c
    | succ l => exact isSphericalHarmonic_zero n (l + 1)
  · exact hasSum_single (f := fun l ↦ constHarmonicExpansion n c l ξ) 0 fun l hl ↦ by
      cases l with
      | zero => exact absurd rfl hl
      | succ l => rfl

/-- Spectral GJMS quadratic form $\sum_{l=0}^\infty \lambda_{n,\gamma}(l) \|Y_l\|_{L^2}^2$. -/
def gjmsQuadraticForm (n : ℕ) (γ : ℝ) (Y : ℕ → 𝕊[n] → ℝ) : ℝ :=
  ∑' l : ℕ, gjmsEigenvalue n γ l * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n]

/-- Explicit series formula for `gjmsQuadraticForm`. -/
theorem gjmsQuadraticForm_def (n : ℕ) (γ : ℝ) (Y : ℕ → 𝕊[n] → ℝ) :
    gjmsQuadraticForm n γ Y =
      ∑' l : ℕ, gjmsEigenvalue n γ l * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n] := by rfl

/-- Quadratic homogeneity of `gjmsQuadraticForm` under scalar multiplication. -/
theorem gjmsQuadraticForm_const_mul (n : ℕ) (γ s : ℝ) (Y : ℕ → 𝕊[n] → ℝ) :
    gjmsQuadraticForm n γ (fun l ξ ↦ s * Y l ξ) = s ^ 2 * gjmsQuadraticForm n γ Y := by
  rw [gjmsQuadraticForm_def, gjmsQuadraticForm_def, ← tsum_mul_left]
  congr 1; ext l; simp_rw [mul_pow, MeasureTheory.integral_const_mul]; ring

/-- Normalized surface average $\overline{f} = \omega_n^{-1} \int_{\mathbb{S}^n} f\,d\sigma$. -/
def sphereMean (n : ℕ) (f : 𝕊[n] → ℝ) : ℝ :=
  (TauCeti.roundSphereVolume n)⁻¹ * ∫ ξ, f ξ ∂σ[n]

/-- Explicit integral formula for `sphereMean`. -/
theorem sphereMean_def (n : ℕ) (f : 𝕊[n] → ℝ) :
    sphereMean n f = (TauCeti.roundSphereVolume n)⁻¹ * ∫ ξ, f ξ ∂σ[n] := by rfl

@[simp]
theorem sphereMean_const (n : ℕ) (c : ℝ) : sphereMean n (fun _ ↦ c) = c := by
  rw [sphereMean_def, MeasureTheory.integral_const, smul_eq_mul,
    toSphere_real_univ_eq_roundSphereVolume, ← mul_assoc,
    inv_mul_cancel₀ (TauCeti.roundSphereVolume_pos n).ne', one_mul]

/-- Homogeneity of `sphereMean` under scalar multiplication. -/
theorem sphereMean_const_mul (n : ℕ) (s : ℝ) (f : 𝕊[n] → ℝ) :
    sphereMean n (fun ξ ↦ s * f ξ) = s * sphereMean n f := by
  rw [sphereMean_def, sphereMean_def, MeasureTheory.integral_const_mul]; ring

/-- A locally integrable function `fhat : ℝⁿ → ℂ` represents the **distributional Fourier
transform** of `f : ℝⁿ → ℝ` if for every Schwartz test function `ϕ ∈ 𝓢(ℝⁿ, ℂ)`, both
`x ↦ (𝓕 ϕ)(x) f(x)` and `ξ ↦ ϕ(ξ) fhat(ξ)` are Bochner integrable and satisfy
`∫ ξ, ϕ(ξ) fhat(ξ) dξ = ∫ x, (𝓕 ϕ)(x) f(x) dx`. -/
def HasDistributionalFourier (n : ℕ) (f : 𝔼[n] → ℝ) (fhat : 𝔼[n] → ℂ) : Prop :=
  LocallyIntegrable fhat volume ∧
    ∀ ϕ : 𝓢(𝔼[n], ℂ),
      Integrable (fun x : 𝔼[n] ↦ (𝓕 ϕ) x * (f x : ℂ)) ∧
      Integrable (fun ξ : 𝔼[n] ↦ ϕ ξ * fhat ξ) ∧
      ∫ ξ : 𝔼[n], ϕ ξ * fhat ξ = ∫ x : 𝔼[n], (𝓕 ϕ) x * (f x : ℂ)

@[simp, grind =]
theorem hasDistributionalFourier_iff (n : ℕ) (f : 𝔼[n] → ℝ) (fhat : 𝔼[n] → ℂ) :
    HasDistributionalFourier n f fhat ↔
      LocallyIntegrable fhat volume ∧
        ∀ ϕ : 𝓢(𝔼[n], ℂ),
          Integrable (fun x : 𝔼[n] ↦ (𝓕 ϕ) x * (f x : ℂ)) ∧
          Integrable (fun ξ : 𝔼[n] ↦ ϕ ξ * fhat ξ) ∧
          ∫ ξ : 𝔼[n], ϕ ξ * fhat ξ = ∫ x : 𝔼[n], (𝓕 ϕ) x * (f x : ℂ) := by
  rfl

/-- Uniqueness almost everywhere of a distributional Fourier transform representative. -/
theorem HasDistributionalFourier.ae_eq {n : ℕ} {f : 𝔼[n] → ℝ} {g₁ g₂ : 𝔼[n] → ℂ}
    (h₁ : HasDistributionalFourier n f g₁) (h₂ : HasDistributionalFourier n f g₂) :
    g₁ =ᵐ[volume] g₂ := by
  refine ae_eq_of_integral_contDiff_smul_eq h₁.1 h₂.1 fun g hg_smooth hg_cpt ↦ ?_
  let ϕ : 𝓢(𝔼[n], ℂ) := (hg_cpt.comp_left rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg_smooth)
  have hsmul : ∀ (h : 𝔼[n] → ℂ), (fun ξ : 𝔼[n] ↦ g ξ • h ξ) = fun ξ ↦ ϕ ξ * h ξ := fun _ ↦ by
    ext ξ; simp [ϕ, Complex.real_smul]
  rw [hsmul g₁, hsmul g₂, (h₁.2 ϕ).2.2, (h₂.2 ϕ).2.2]

/-- Injectivity of the distributional Fourier transform on continuous functions: if `f` is
continuous and its distributional Fourier transform vanishes almost everywhere, then `f = 0`. -/
theorem HasDistributionalFourier.eq_zero_of_ae_zero {n : ℕ} {f : 𝔼[n] → ℝ} {fhat : 𝔼[n] → ℂ}
    (hf : Continuous f) (hF : HasDistributionalFourier n f fhat) (h0 : fhat =ᵐ[volume] 0) :
    f = 0 := by
  have haeC : ∀ᵐ x : 𝔼[n] ∂volume, (f x : ℂ) = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (Complex.continuous_ofReal.comp hf).locallyIntegrable fun g hg_smooth hg_cpt ↦ ?_
    let ψ : 𝓢(𝔼[n], ℂ) := (hg_cpt.comp_left rfl).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg_smooth)
    let ϕ : 𝓢(𝔼[n], ℂ) := 𝓕⁻ ψ
    have hzero : ∫ ξ : 𝔼[n], ϕ ξ * fhat ξ = 0 := by
      rw [integral_congr_ae (g := fun _ ↦ (0 : ℂ))
        (by filter_upwards [h0] with ξ hξ; simp [hξ]), integral_zero]
    have hsmul : (fun x : 𝔼[n] ↦ g x • (f x : ℂ)) = fun x ↦ (𝓕 ϕ) x * (f x : ℂ) := by
      ext x; rw [FourierTransform.fourier_fourierInv_eq ψ]; simp [ψ, Complex.real_smul]
    rw [hsmul, ← (hF.2 ϕ).2.2, hzero]
  exact (hf.ae_eq_iff_eq volume continuous_const).mp
    (by filter_upwards [haeC] with x hx; exact Complex.ofReal_eq_zero.mp hx)

/-- The zero function has distributional Fourier transform `0`. -/
theorem hasDistributionalFourier_zero (n : ℕ) :
    HasDistributionalFourier n (fun _ ↦ 0) (fun _ ↦ 0) :=
  ⟨locallyIntegrable_const 0, fun _ ↦ by simp⟩

/-- For every `L¹` function `f : ℝⁿ → ℝ`, its Bochner Fourier transform represents its
distributional Fourier transform. -/
theorem hasDistributionalFourier_of_integrable {n : ℕ} {f : 𝔼[n] → ℝ} (hf : Integrable f) :
    HasDistributionalFourier n f (FourierTransform.fourier (fun x ↦ (f x : ℂ))) := by
  have hfC : Integrable (fun x : 𝔼[n] ↦ (f x : ℂ)) := hf.ofReal
  have hcont : Continuous (FourierTransform.fourier (fun x : 𝔼[n] ↦ (f x : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hfC
  refine ⟨hcont.locallyIntegrable, fun ϕ ↦ ?_⟩
  obtain ⟨C, hC⟩ := (𝓕 ϕ).decay' 0 0
  have h1 : Integrable (fun x : 𝔼[n] ↦ (𝓕 ϕ) x * (f x : ℂ)) :=
    (hfC.norm.const_mul C).mono'
      ((𝓕 ϕ).continuous.aestronglyMeasurable.mul hfC.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (by change ‖(𝓕 ϕ).toFun x‖ ≤ C; simpa using hC x)
          (norm_nonneg _))
  have h2 : Integrable (fun ξ : 𝔼[n] ↦ ϕ ξ * FourierTransform.fourier (fun x ↦ (f x : ℂ)) ξ) :=
    (ϕ.integrable.norm.mul_const (∫ x : 𝔼[n], ‖(f x : ℂ)‖)).mono'
      (ϕ.continuous.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (VectorFourier.norm_fourierIntegral_le_integral_norm
          Real.fourierChar volume (innerₗ (𝔼[n])) (fun x : 𝔼[n] ↦ (f x : ℂ)) ξ) (norm_nonneg _))
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := (volume : Measure 𝔼[n])) (ν := (volume : Measure 𝔼[n])) (e := Real.fourierChar)
    (L := innerₗ (𝔼[n])) (f := (ϕ : 𝔼[n] → ℂ)) (g := fun x : 𝔼[n] ↦ (f x : ℂ))
    Real.continuous_fourierChar continuous_inner ϕ.integrable hfC
  rw [show (innerₗ (𝔼[n])).flip = innerₗ (𝔼[n]) from by ext x y; exact real_inner_comm x y] at hflip
  refine ⟨h1, h2, ?_⟩
  simpa only [SchwartzMap.fourier_coe, Real.fourier_eq, VectorFourier.fourierIntegral,
    innerₗ_apply_apply, smul_eq_mul] using hflip.symm

/-- For every `L²` function `f : ℝⁿ → ℝ`, its Plancherel `L²` Fourier transform represents its
distributional Fourier transform. -/
theorem hasDistributionalFourier_of_memLp_two {n : ℕ} {f : 𝔼[n] → ℝ}
    (hf : MemLp (fun x : 𝔼[n] ↦ (f x : ℂ)) 2 volume) :
    HasDistributionalFourier n f
      ((𝓕 (hf.toLp (fun x : 𝔼[n] ↦ (f x : ℂ))) : Lp ℂ 2 (volume : Measure 𝔼[n])) : 𝔼[n] → ℂ) := by
  let u : Lp ℂ 2 (volume : Measure 𝔼[n]) := hf.toLp (fun x : 𝔼[n] ↦ (f x : ℂ))
  refine ⟨(Lp.memLp (𝓕 u)).locallyIntegrable (by norm_num), fun ϕ ↦
    ⟨((𝓕 ϕ).memLp 2 volume).integrable_mul hf, (ϕ.memLp 2 volume).integrable_mul (Lp.memLp (𝓕 u)),
      ?_⟩⟩
  have htd := congrArg (fun T : 𝓢'(𝔼[n], ℂ) ↦ T ϕ) (Lp.fourier_toTemperedDistribution_eq u)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    smul_eq_mul] at htd
  rw [← htd]
  exact integral_congr_ae (by filter_upwards [hf.coeFn_toLp] with x hx; rw [hx])

/-- Canonical distributional Fourier transform of `f : ℝⁿ → ℝ`, choosing an a.e.-unique
representative satisfying `HasDistributionalFourier n f` when one exists and `0` otherwise. -/
def distributionalFourier (n : ℕ) (f : 𝔼[n] → ℝ) : 𝔼[n] → ℂ :=
  @dite _ _ (Classical.propDecidable _)
    (fun h : ∃ fhat : 𝔼[n] → ℂ, HasDistributionalFourier n f fhat ↦ Classical.choose h) (fun _ ↦ 0)

/-- Unfolding formula for `distributionalFourier`. -/
theorem distributionalFourier_def (n : ℕ) (f : 𝔼[n] → ℝ) :
    distributionalFourier n f = @dite _ _ (Classical.propDecidable _)
      (fun h : ∃ fhat : 𝔼[n] → ℂ, HasDistributionalFourier n f fhat ↦ Classical.choose h)
      (fun _ ↦ 0) := by rfl

/-- Whenever `f` has a distributional Fourier transform `fhat`, `distributionalFourier n f`
satisfies `HasDistributionalFourier n f`. -/
theorem HasDistributionalFourier.hasDistributionalFourier_distributionalFourier {n : ℕ}
    {f : 𝔼[n] → ℝ} {fhat : 𝔼[n] → ℂ} (hF : HasDistributionalFourier n f fhat) :
    HasDistributionalFourier n f (distributionalFourier n f) := by
  have hex : ∃ g : 𝔼[n] → ℂ, HasDistributionalFourier n f g := ⟨fhat, hF⟩
  rw [distributionalFourier_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

/-- Whenever `f` has a distributional Fourier transform `fhat`, `distributionalFourier n f` agrees
with `fhat` almost everywhere. -/
theorem HasDistributionalFourier.distributionalFourier_ae_eq {n : ℕ} {f : 𝔼[n] → ℝ}
    {fhat : 𝔼[n] → ℂ} (hF : HasDistributionalFourier n f fhat) :
    distributionalFourier n f =ᵐ[volume] fhat :=
  hF.hasDistributionalFourier_distributionalFourier.ae_eq hF

/-- Plancherel fractional energy $\int_{\mathbb{R}^n} (2\pi\|\xi\|)^{2\gamma} |\hat f(\xi)|^2$
defined via the distributional Fourier transform `distributionalFourier`. -/
def fractionalLaplacianEnergy (n : ℕ) (γ : ℝ) (f : 𝔼[n] → ℝ) : ℝ :=
  ∫ ξ : 𝔼[n], (2 * Real.pi * ‖ξ‖) ^ (2 * γ) * ‖distributionalFourier n f ξ‖ ^ 2

/-- Explicit Plancherel integral formula for `fractionalLaplacianEnergy`. -/
theorem fractionalLaplacianEnergy_def (n : ℕ) (γ : ℝ) (f : 𝔼[n] → ℝ) :
    fractionalLaplacianEnergy n γ f =
      ∫ ξ : 𝔼[n], (2 * Real.pi * ‖ξ‖) ^ (2 * γ) * ‖distributionalFourier n f ξ‖ ^ 2 := by rfl

/-- Evaluating `fractionalLaplacianEnergy` via any distributional Fourier representative `fhat`. -/
theorem HasDistributionalFourier.fractionalLaplacianEnergy_eq {n : ℕ} (γ : ℝ) {f : 𝔼[n] → ℝ}
    {fhat : 𝔼[n] → ℂ} (hF : HasDistributionalFourier n f fhat) :
    fractionalLaplacianEnergy n γ f =
      ∫ ξ : 𝔼[n], (2 * Real.pi * ‖ξ‖) ^ (2 * γ) * ‖fhat ξ‖ ^ 2 := by
  rw [fractionalLaplacianEnergy_def]
  exact integral_congr_ae (by filter_upwards [hF.distributionalFourier_ae_eq] with ξ hξ; rw [hξ])

/-- For `L¹` functions, `fractionalLaplacianEnergy` agrees with the Bochner Fourier integral. -/
theorem fractionalLaplacianEnergy_eq_fourier_of_integrable {n : ℕ} (γ : ℝ) {f : 𝔼[n] → ℝ}
    (hf : Integrable f) :
    fractionalLaplacianEnergy n γ f =
      ∫ ξ : 𝔼[n], (2 * Real.pi * ‖ξ‖) ^ (2 * γ) *
        ‖FourierTransform.fourier (fun x ↦ (f x : ℂ)) ξ‖ ^ 2 :=
  (hasDistributionalFourier_of_integrable hf).fractionalLaplacianEnergy_eq γ

/-- Nonnegativity of `fractionalLaplacianEnergy`. -/
theorem fractionalLaplacianEnergy_nonneg (n : ℕ) (γ : ℝ) (f : 𝔼[n] → ℝ) :
    0 ≤ fractionalLaplacianEnergy n γ f :=
  MeasureTheory.integral_nonneg fun _ ↦
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)

@[simp, grind =]
theorem fractionalLaplacianEnergy_zero (n : ℕ) (γ : ℝ) :
    fractionalLaplacianEnergy n γ (fun _ ↦ 0) = 0 := by
  rw [(hasDistributionalFourier_zero n).fractionalLaplacianEnergy_eq γ]; simp

/-- Non-degeneracy: in dimension `n ≥ 1`, any nonzero continuous function with a distributional
Fourier transform and integrable fractional energy has strictly positive
`fractionalLaplacianEnergy`. -/
theorem fractionalLaplacianEnergy_pos_of_ne_zero {n : ℕ} {γ : ℝ} {f : 𝔼[n] → ℝ}
    {fhat : 𝔼[n] → ℂ} (hn : 1 ≤ n) (hf : Continuous f) (hF : HasDistributionalFourier n f fhat)
    (hE : Integrable (fun ξ : 𝔼[n] ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * γ) * ‖fhat ξ‖ ^ 2))
    (hne : f ≠ 0) :
    0 < fractionalLaplacianEnergy n γ f := by
  rw [hF.fractionalLaplacianEnergy_eq γ]
  have hnn : ∀ ξ : 𝔼[n], 0 ≤ (2 * Real.pi * ‖ξ‖) ^ (2 * γ) * ‖fhat ξ‖ ^ 2 := fun _ ↦
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
  refine lt_of_le_of_ne (MeasureTheory.integral_nonneg hnn) fun hzero ↦ hne ?_
  have hae := (integral_eq_zero_iff_of_nonneg hnn hE).mp hzero.symm
  have hnt : Nontrivial 𝔼[n] := ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
    have := congrArg (fun v : 𝔼[n] ↦ v ⟨0, by omega⟩) h; simp at this⟩⟩
  have hne0 : ∀ᵐ ξ : 𝔼[n] ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp [measure_singleton]
  refine hF.eq_zero_of_ae_zero hf ?_
  filter_upwards [hae, hne0] with ξ hξ hξ0
  have hpos : 0 < (2 * Real.pi * ‖ξ‖) ^ (2 * γ) :=
    Real.rpow_pos_of_pos (mul_pos (by positivity) (norm_pos_iff.mpr hξ0)) _
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hξ).resolve_left hpos.ne'))

/-! ### 5. Extremal Families and Non-Vacuity / Non-Tautology Witnesses -/

/-- Beckner's sphere Sobolev extremal $c |1 - \langle \zeta, \xi\rangle|^{(2\gamma - n)/2}$. -/
def becknerSphereSobolevExtremal (n : ℕ) (γ c : ℝ) (ζ : 𝔼[n + 1]) (ξ : 𝕊[n]) : ℝ :=
  c * |1 - ⟪ζ, (ξ : 𝔼[n + 1])⟫| ^ ((2 * γ - (n : ℝ)) / 2)

/-- Explicit formula for `becknerSphereSobolevExtremal`. -/
theorem becknerSphereSobolevExtremal_def (n : ℕ) (γ c : ℝ) (ζ : 𝔼[n + 1]) (ξ : 𝕊[n]) :
    becknerSphereSobolevExtremal n γ c ζ ξ =
      c * |1 - ⟪ζ, (ξ : 𝔼[n + 1])⟫| ^ ((2 * γ - (n : ℝ)) / 2) := by rfl

@[simp, grind =]
theorem becknerSphereSobolevExtremal_zero (n : ℕ) (γ c : ℝ) (ξ : 𝕊[n]) :
    becknerSphereSobolevExtremal n γ c 0 ξ = c := by
  simp [becknerSphereSobolevExtremal_def]

/-- Membership in Beckner's sphere Sobolev extremal family ($\|\zeta\| < 1$). -/
def IsBecknerSphereSobolevExtremal (n : ℕ) (γ : ℝ) (f : 𝕊[n] → ℝ) : Prop :=
  ∃ (c : ℝ) (ζ : 𝔼[n + 1]),
    ‖ζ‖ < 1 ∧ ∀ ξ, f ξ = becknerSphereSobolevExtremal n γ c ζ ξ

@[simp, grind =]
theorem isBecknerSphereSobolevExtremal_iff (n : ℕ) (γ : ℝ) (f : 𝕊[n] → ℝ) :
    IsBecknerSphereSobolevExtremal n γ f ↔
      ∃ (c : ℝ) (ζ : 𝔼[n + 1]),
        ‖ζ‖ < 1 ∧ ∀ ξ, f ξ = becknerSphereSobolevExtremal n γ c ζ ξ := by rfl

/-- Every constant function on $\mathbb{S}^n$ is a Beckner sphere Sobolev extremal. -/
theorem isBecknerSphereSobolevExtremal_const (n : ℕ) (γ c : ℝ) :
    IsBecknerSphereSobolevExtremal n γ (fun _ ↦ c) :=
  ⟨c, 0, by simp, fun _ ↦ by simp⟩

/-- Negative witness: $\xi \mapsto \xi_0$ is never a Beckner sphere Sobolev extremal. -/
theorem not_isBecknerSphereSobolevExtremal_coord (n : ℕ) (γ : ℝ) :
    ¬ IsBecknerSphereSobolevExtremal n γ (fun ξ : 𝕊[n] ↦ (ξ : 𝔼[n + 1]) 0) := by
  rintro ⟨c, ζ, hζ, hEq⟩
  let e0 : 𝔼[n + 1] := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let ξp : 𝕊[n] := ⟨e0, mem_sphere_zero_iff_norm.mpr he0⟩
  let ξm : 𝕊[n] := ⟨-e0, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, he0])⟩
  have hcs : |⟪ζ, e0⟫| < 1 :=
    (abs_real_inner_le_norm ζ e0).trans_lt (by rw [he0, mul_one]; exact hζ)
  have hpos_p : 0 < |1 - ⟪ζ, (ξp : 𝔼[n + 1])⟫| ^ ((2 * γ - (n : ℝ)) / 2) :=
    Real.rpow_pos_of_pos (abs_pos.mpr (by dsimp [ξp]; linarith [(abs_lt.mp hcs).2])) _
  have hpos_m : 0 < |1 - ⟪ζ, (ξm : 𝔼[n + 1])⟫| ^ ((2 * γ - (n : ℝ)) / 2) :=
    Real.rpow_pos_of_pos
      (abs_pos.mpr (by dsimp [ξm]; rw [inner_neg_right]; linarith [(abs_lt.mp hcs).1])) _
  have hp : (1 : ℝ) = c * |1 - ⟪ζ, (ξp : 𝔼[n + 1])⟫| ^ ((2 * γ - (n : ℝ)) / 2) := by
    simpa [ξp, e0, becknerSphereSobolevExtremal_def] using hEq ξp
  have hm : (-1 : ℝ) = c * |1 - ⟪ζ, (ξm : 𝔼[n + 1])⟫| ^ ((2 * γ - (n : ℝ)) / 2) := by
    simpa [ξm, e0, becknerSphereSobolevExtremal_def] using hEq ξm
  have hc_pos : 0 < c := by nlinarith
  nlinarith

/-- Beckner's sphere Onofri extremal $\xi \mapsto -n \log |1 - \langle \zeta, \xi\rangle| + c$. -/
def becknerSphereOnofriExtremal (n : ℕ) (c : ℝ) (ζ : 𝔼[n + 1]) (ξ : 𝕊[n]) : ℝ :=
  -(n : ℝ) * Real.log |1 - ⟪ζ, (ξ : 𝔼[n + 1])⟫| + c

/-- Explicit formula for `becknerSphereOnofriExtremal`. -/
theorem becknerSphereOnofriExtremal_def (n : ℕ) (c : ℝ) (ζ : 𝔼[n + 1]) (ξ : 𝕊[n]) :
    becknerSphereOnofriExtremal n c ζ ξ =
      -(n : ℝ) * Real.log |1 - ⟪ζ, (ξ : 𝔼[n + 1])⟫| + c := by rfl

@[simp, grind =]
theorem becknerSphereOnofriExtremal_zero (n : ℕ) (c : ℝ) (ξ : 𝕊[n]) :
    becknerSphereOnofriExtremal n c 0 ξ = c := by
  simp [becknerSphereOnofriExtremal_def]

/-- Membership in Beckner's sphere Onofri extremal family ($\|\zeta\| < 1$). -/
def IsBecknerSphereOnofriExtremal (n : ℕ) (f : 𝕊[n] → ℝ) : Prop :=
  ∃ (c : ℝ) (ζ : 𝔼[n + 1]), ‖ζ‖ < 1 ∧ ∀ ξ, f ξ = becknerSphereOnofriExtremal n c ζ ξ

@[simp, grind =]
theorem isBecknerSphereOnofriExtremal_iff (n : ℕ) (f : 𝕊[n] → ℝ) :
    IsBecknerSphereOnofriExtremal n f ↔
      ∃ (c : ℝ) (ζ : 𝔼[n + 1]),
        ‖ζ‖ < 1 ∧ ∀ ξ, f ξ = becknerSphereOnofriExtremal n c ζ ξ := by rfl

/-- Every constant function on $\mathbb{S}^n$ is a Beckner sphere Onofri extremal. -/
theorem isBecknerSphereOnofriExtremal_const (n : ℕ) (c : ℝ) :
    IsBecknerSphereOnofriExtremal n (fun _ ↦ c) :=
  ⟨c, 0, by simp, fun _ ↦ by simp⟩

/-- Negative witness: for $n \ge 1$, $\xi \mapsto \xi_0^2$ is not a Beckner sphere Onofri extremal
on $\mathbb{S}^n$. -/
theorem not_isBecknerSphereOnofriExtremal_sq_coord {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsBecknerSphereOnofriExtremal n (fun ξ : 𝕊[n] ↦ ((ξ : 𝔼[n + 1]) 0) ^ 2) := by
  rintro ⟨c, ζ, hζ, hEq⟩
  let e0 : 𝔼[n + 1] := EuclideanSpace.single 0 1
  let e1 : 𝔼[n + 1] := EuclideanSpace.single ⟨1, by omega⟩ 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he1_norm : ‖e1‖ = 1 := by simp [e1]
  let ξ0 : 𝕊[n] := ⟨e0, mem_sphere_zero_iff_norm.mpr he0_norm⟩
  let ξ0n : 𝕊[n] := ⟨-e0, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, he0_norm])⟩
  let ξ1 : 𝕊[n] := ⟨e1, mem_sphere_zero_iff_norm.mpr he1_norm⟩
  let ξ1n : 𝕊[n] := ⟨-e1, mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, he1_norm])⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hzero_ip : ∀ (u : 𝔼[n + 1]), ‖u‖ = 1 → ∀ (ξp ξm : 𝕊[n]),
      (ξp : 𝔼[n + 1]) = u → (ξm : 𝔼[n + 1]) = -u →
      becknerSphereOnofriExtremal n c ζ ξp = becknerSphereOnofriExtremal n c ζ ξm →
      ⟪ζ, u⟫ = 0 := by
    intro u hu ξp ξm hp hm heq
    rw [becknerSphereOnofriExtremal_def, becknerSphereOnofriExtremal_def, hp, hm,
      inner_neg_right, sub_neg_eq_add] at heq
    have hlog : Real.log |1 - ⟪ζ, u⟫| = Real.log |1 + ⟪ζ, u⟫| :=
      mul_left_cancel₀ (neg_ne_zero.mpr hn_pos.ne') (by linarith)
    have hcs : |⟪ζ, u⟫| < 1 :=
      (abs_real_inner_le_norm ζ u).trans_lt (by rw [hu, mul_one]; exact hζ)
    have h1m : 0 < 1 - ⟪ζ, u⟫ := by linarith [(abs_lt.mp hcs).2]
    have h1p : 0 < 1 + ⟪ζ, u⟫ := by linarith [(abs_lt.mp hcs).1]
    rw [abs_of_pos h1m, abs_of_pos h1p] at hlog
    linarith [Real.log_injOn_pos (Set.mem_Ioi.mpr h1m) (Set.mem_Ioi.mpr h1p) hlog]
  have hip0 : ⟪ζ, e0⟫ = 0 :=
    hzero_ip e0 he0_norm ξ0 ξ0n rfl rfl (by rw [← hEq ξ0, ← hEq ξ0n]; simp [ξ0, ξ0n, e0])
  have hne : (0 : Fin (n + 1)) ≠ ⟨1, by omega⟩ := fun h ↦
    Nat.zero_ne_one (congrArg Fin.val h)
  have hip1 : ⟪ζ, e1⟫ = 0 :=
    hzero_ip e1 he1_norm ξ1 ξ1n rfl rfl
      (by rw [← hEq ξ1, ← hEq ξ1n]; simp [ξ1, ξ1n, e1, hne])
  have hval0 := hEq ξ0
  have hval1 := hEq ξ1
  rw [becknerSphereOnofriExtremal_def] at hval0 hval1
  simp only [ξ0, ξ1, hip0, hip1, sub_zero, abs_one, Real.log_one, mul_zero,
    zero_add] at hval0 hval1
  have hv0 : (e0 0) ^ 2 = 1 := by simp [e0]
  have hv1 : (e1 0) ^ 2 = 0 := by simp [e1, hne]
  linarith

/-- Lieb's Euclidean Sobolev extremal $c (\lambda^2 + \|x - x_0\|^2)^{-(n - 2\gamma)/2}$. -/
def liebEuclideanSobolevExtremal (n : ℕ) (γ c lam : ℝ) (x₀ x : 𝔼[n]) : ℝ :=
  c * (lam ^ 2 + ‖x - x₀‖ ^ 2) ^ (-(((n : ℝ) - 2 * γ) / 2))

/-- Explicit formula for `liebEuclideanSobolevExtremal`. -/
theorem liebEuclideanSobolevExtremal_def (n : ℕ) (γ c lam : ℝ) (x₀ x : 𝔼[n]) :
    liebEuclideanSobolevExtremal n γ c lam x₀ x =
      c * (lam ^ 2 + ‖x - x₀‖ ^ 2) ^ (-(((n : ℝ) - 2 * γ) / 2)) := by rfl

@[simp, grind =]
theorem liebEuclideanSobolevExtremal_zero (n : ℕ) (γ lam : ℝ) (x₀ x : 𝔼[n]) :
    liebEuclideanSobolevExtremal n γ 0 lam x₀ x = 0 := by
  simp [liebEuclideanSobolevExtremal_def]

/-- Membership in Lieb's Euclidean fractional Sobolev extremal family ($\lambda > 0$). -/
def IsLiebEuclideanSobolevExtremal (n : ℕ) (γ : ℝ) (f : 𝔼[n] → ℝ) : Prop :=
  ∃ (c lam : ℝ) (x₀ : 𝔼[n]),
    0 < lam ∧ ∀ x, f x = liebEuclideanSobolevExtremal n γ c lam x₀ x

@[simp, grind =]
theorem isLiebEuclideanSobolevExtremal_iff (n : ℕ) (γ : ℝ) (f : 𝔼[n] → ℝ) :
    IsLiebEuclideanSobolevExtremal n γ f ↔
      ∃ (c lam : ℝ) (x₀ : 𝔼[n]),
        0 < lam ∧ ∀ x, f x = liebEuclideanSobolevExtremal n γ c lam x₀ x := by rfl

/-- The zero function on $\mathbb{R}^n$ is a Lieb Euclidean Sobolev extremal. -/
theorem isLiebEuclideanSobolevExtremal_zero (n : ℕ) (γ : ℝ) :
    IsLiebEuclideanSobolevExtremal n γ (fun _ ↦ 0) :=
  ⟨0, 1, 0, zero_lt_one, fun _ ↦ by simp⟩

/-- Negative witness: for $n \ge 1$ and $2\gamma < n$, no nonzero constant function on
$\mathbb{R}^n$ belongs to Lieb's Euclidean Sobolev extremal family. -/
theorem not_isLiebEuclideanSobolevExtremal_const_ne_zero {n : ℕ} {γ c : ℝ}
    (hn : 1 ≤ n) (hγ : 2 * γ < (n : ℝ)) (hc : c ≠ 0) :
    ¬ IsLiebEuclideanSobolevExtremal n γ (fun _ : 𝔼[n] ↦ c) := by
  rintro ⟨a, lam, x₀, hlam, hEq⟩
  let e : 𝔼[n] := EuclideanSpace.single ⟨0, by omega⟩ 1
  have h0 := hEq x₀
  have h1 := hEq (x₀ + e)
  rw [liebEuclideanSobolevExtremal_def] at h0 h1
  have he : ‖e‖ = 1 := by simp [e]
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, add_sub_cancel_left, he, one_pow] at h0 h1
  have ha : a ≠ 0 := fun h ↦ hc (by rw [h, zero_mul] at h0; exact h0)
  have hpow : (lam ^ 2) ^ (-(((n : ℝ) - 2 * γ) / 2)) =
      (lam ^ 2 + 1) ^ (-(((n : ℝ) - 2 * γ) / 2)) :=
    mul_left_cancel₀ ha (h0.symm.trans h1)
  have hstrict : (lam ^ 2 + 1) ^ (-(((n : ℝ) - 2 * γ) / 2)) <
      (lam ^ 2) ^ (-(((n : ℝ) - 2 * γ) / 2)) :=
    Real.rpow_lt_rpow_of_neg (sq_pos_of_pos hlam) (by linarith) (by linarith)
  linarith

private lemma integrableOn_Ioi_rpow_mul_exp_neg_mul {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-(a * t))) (Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(a * t)) * (a * t) ^ (s - 1)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1)) 0 ha, mul_zero]
    exact Real.GammaIntegral_convergent hs
  refine (h1.const_mul (a ^ (s - 1))⁻¹).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.mul_rpow ha.le (mem_Ioi.mp ht).le]
  field_simp [(Real.rpow_pos_of_pos ha (s - 1)).ne']

private lemma integral_Ioi_rpow_mul_exp_neg_mul {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-(a * t)) = a ^ (-s) * Real.Gamma s := by
  have hsub := integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1)) 0 ha
  simp only [mul_zero, smul_eq_mul, ← Real.Gamma_eq_integral hs] at hsub
  have hcongr : ∫ t in Ioi (0 : ℝ), Real.exp (-(a * t)) * (a * t) ^ (s - 1) =
      a ^ (s - 1) * ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-(a * t)) := by
    rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [Real.mul_rpow ha.le (mem_Ioi.mp ht).le]; ring
  rw [hcongr] at hsub
  rw [show ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-(a * t)) =
      (a ^ (s - 1))⁻¹ * (a⁻¹ * Real.Gamma s) by
    rw [← hsub, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos ha _).ne'],
    ← mul_assoc, ← Real.rpow_neg ha.le, ← Real.rpow_neg_one a, ← Real.rpow_add ha]
  congr 2; ring

private lemma integrable_rexp_neg_mul_sq_norm {n : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : 𝔼[n] ↦ Real.exp (-b * ‖x‖ ^ 2)) := by
  refine ((GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := 𝔼[n])
    (b := (b : ℂ)) (by simpa using hb) 0 0).norm).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [Complex.norm_exp]; congr 1; simp [← Complex.ofReal_pow]

private lemma rpow_mul_exp_neg_half_le {y γ : ℝ} (hy : 0 ≤ y) (hγ : 0 ≤ γ) :
    y ^ γ * Real.exp (-y / 2) ≤ (2 * γ) ^ γ := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · simp only [Real.rpow_zero, one_mul, mul_zero]; exact Real.exp_le_one_iff.mpr (by linarith)
  · have h2γ : 0 < 2 * γ := by positivity
    have hrpow : y ^ γ / (2 * γ) ^ γ ≤ Real.exp (y / 2) := by
      rw [← Real.div_rpow hy h2γ.le,
        show y / 2 = y / (2 * γ) * γ by field_simp [hγ_pos.ne'], Real.exp_mul]
      exact Real.rpow_le_rpow (by positivity)
        (by linarith [Real.add_one_le_exp (y / (2 * γ))]) hγ_pos.le
    have hmul := mul_le_mul_of_nonneg_right hrpow
      (mul_nonneg (Real.rpow_nonneg h2γ.le γ) (Real.exp_pos (-y / 2)).le)
    rw [← mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos h2γ γ).ne',
      show Real.exp (y / 2) * ((2 * γ) ^ γ * Real.exp (-y / 2)) =
        (2 * γ) ^ γ * Real.exp (y / 2 + -y / 2) by rw [Real.exp_add]; ring,
      show y / 2 + -y / 2 = 0 by ring, Real.exp_zero, mul_one] at hmul
    exact hmul

private lemma fourier_rexp_neg_mul_sq_norm_sub {n : ℕ} {t : ℝ} (ht : 0 < t) (x₀ ξ : 𝔼[n]) :
    𝓕 (fun x : 𝔼[n] ↦ (Real.exp (-t * ‖x - x₀‖ ^ 2) : ℂ)) ξ =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪x₀, ξ⟫ : ℂ))) *
        (((Real.pi / t) ^ ((n : ℝ) / 2) * Real.exp (-(Real.pi ^ 2 / t) * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  have hfg := fourier_gaussian_innerProductSpace (V := 𝔼[n]) (b := (t : ℂ)) (by simpa using ht) ξ
  rw [Real.fourier_eq', ← integral_add_right_eq_self _ x₀]
  have hpull : ∫ x : 𝔼[n], Complex.exp (↑(-2 * Real.pi * ⟪x + x₀, ξ⟫) * Complex.I) •
        (Real.exp (-t * ‖x + x₀ - x₀‖ ^ 2) : ℂ) =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪x₀, ξ⟫ : ℂ))) *
        𝓕 (fun v : 𝔼[n] ↦ Complex.exp (-(t : ℂ) * (‖v‖ : ℂ) ^ 2)) ξ := by
    rw [Real.fourier_eq', ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [add_sub_cancel_right, smul_eq_mul, smul_eq_mul, Complex.ofReal_exp,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; rw [inner_add_left]; push_cast; ring
  rw [hpull, hfg, finrank_euclideanSpace_fin, Complex.ofReal_mul]
  congr 1
  rw [← Complex.ofReal_div, Complex.ofReal_cpow (div_pos Real.pi_pos ht).le, Complex.ofReal_exp]
  congr 1; · simp
  · congr 1; push_cast; ring

/-- Every Lieb Euclidean Sobolev extremal with $\lambda > 0$ is continuous on $\mathbb{R}^n$. -/
theorem continuous_liebEuclideanSobolevExtremal {n : ℕ} {γ c lam : ℝ} {x₀ : 𝔼[n]}
    (hlam : 0 < lam) :
    Continuous (liebEuclideanSobolevExtremal n γ c lam x₀) :=
  continuous_const.mul ((continuous_const.add
    ((continuous_id.sub continuous_const).norm.pow 2)).rpow_const fun _ ↦
      Or.inl (add_pos_of_pos_of_nonneg (sq_pos_of_pos hlam) (sq_nonneg _)).ne')

/-- For $n \ge 1$, $\gamma < n/2$, and $\lambda > 0$, every Lieb Euclidean Sobolev extremal belongs
to $L^{2^*}(\mathbb{R}^n)$ where $2^* = 2n / (n - 2\gamma)$. -/
theorem integrable_rpow_liebEuclideanSobolevExtremal {n : ℕ} {γ c lam : ℝ} {x₀ : 𝔼[n]}
    (hn : 1 ≤ n) (hγn : γ < (n : ℝ) / 2) (hlam : 0 < lam) :
    Integrable (fun x : 𝔼[n] ↦
      |liebEuclideanSobolevExtremal n γ c lam x₀ x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ))) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : (0 : ℝ) < (n : ℝ) - 2 * γ := by linarith
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let F : ℝ × 𝔼[n] → ℝ := fun p ↦
    p.1 ^ ((n : ℝ) - 1) * Real.exp (-(lam ^ 2 * p.1)) * Real.exp (-p.1 * ‖p.2‖ ^ 2)
  have hF_prod : Integrable F (μ.prod volume) := by
    rw [integrable_prod_iff (by fun_prop)]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      dsimp only [F]; exact (integrable_rexp_neg_mul_sq_norm (n := n) ht).const_mul _
    · refine ((integrableOn_Ioi_rpow_mul_exp_neg_mul (sq_pos_of_pos hlam)
        (half_pos hn_pos)).const_mul (Real.pi ^ ((n : ℝ) / 2))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := ht
      dsimp only [F]
      rw [integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_of_nonneg (by positivity)),
        MeasureTheory.integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm ht_pos,
        finrank_euclideanSpace_fin, Real.div_rpow Real.pi_pos.le ht_pos.le,
        show t ^ ((n : ℝ) - 1) * Real.exp (-(lam ^ 2 * t)) *
          (Real.pi ^ ((n : ℝ) / 2) / t ^ ((n : ℝ) / 2)) = Real.pi ^ ((n : ℝ) / 2) *
          ((t ^ ((n : ℝ) - 1) / t ^ ((n : ℝ) / 2)) * Real.exp (-(lam ^ 2 * t))) by ring,
        ← Real.rpow_sub ht_pos]
      congr 3; ring
  have hcore : Integrable (fun x : 𝔼[n] ↦ (lam ^ 2 + ‖x‖ ^ 2) ^ (-(n : ℝ))) := by
    refine ((hF_prod.swap.integral_prod_left).const_mul (Real.Gamma (n : ℝ))⁻¹).congr
      (ae_of_all _ fun x ↦ ?_)
    have ha : 0 < lam ^ 2 + ‖x‖ ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hlam) (sq_nonneg _)
    change (Real.Gamma (n : ℝ))⁻¹ * ∫ t, F (t, x) ∂μ = (lam ^ 2 + ‖x‖ ^ 2) ^ (-(n : ℝ))
    rw [show ∫ t, F (t, x) ∂μ = ∫ t in Ioi (0 : ℝ),
          t ^ ((n : ℝ) - 1) * Real.exp (-((lam ^ 2 + ‖x‖ ^ 2) * t)) from
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          dsimp only [F]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring,
      integral_Ioi_rpow_mul_exp_neg_mul ha hn_pos,
      mul_comm ((lam ^ 2 + ‖x‖ ^ 2) ^ (-(n : ℝ))),
      inv_mul_cancel_left₀ (Real.Gamma_pos_of_pos hn_pos).ne']
  refine ((hcore.comp_sub_right x₀).const_mul (|c| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ)))).congr
    (ae_of_all _ fun x ↦ ?_)
  have hb : 0 < lam ^ 2 + ‖x - x₀‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hlam) (sq_nonneg _)
  dsimp only
  rw [liebEuclideanSobolevExtremal_def, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hb _),
    Real.mul_rpow (abs_nonneg c) (Real.rpow_nonneg hb.le _), ← Real.rpow_mul hb.le]
  congr 2; field_simp [hsub.ne']

/-- For $n \ge 1$, $0 \le \gamma < n/2$, and $\lambda > 0$, every Lieb Euclidean Sobolev extremal
admits a distributional Fourier transform representative `fhat` with finite fractional energy
$\int_{\mathbb{R}^n} (2\pi\|\xi\|)^{2\gamma} |\hat f(\xi)|^2\,d\xi < \infty$. -/
theorem exists_hasDistributionalFourier_liebEuclideanSobolevExtremal {n : ℕ} {γ c lam : ℝ}
    {x₀ : 𝔼[n]} (hn : 1 ≤ n) (hγ0 : 0 ≤ γ) (hγn : γ < (n : ℝ) / 2) (hlam : 0 < lam) :
    ∃ fhat : 𝔼[n] → ℂ,
      HasDistributionalFourier n (liebEuclideanSobolevExtremal n γ c lam x₀) fhat ∧
      Integrable (fun ξ : 𝔼[n] ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * γ) * ‖fhat ξ‖ ^ 2) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  set s : ℝ := ((n : ℝ) - 2 * γ) / 2
  have hs : 0 < s := by dsimp only [s]; linarith
  have hΓ : 0 < Real.Gamma s := Real.Gamma_pos_of_pos hs
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let K : ℝ → 𝔼[n] → ℝ := fun t ξ ↦
    t ^ (-γ - 1) * Real.exp (-(lam ^ 2 * t)) * Real.exp (-(Real.pi ^ 2 / t) * ‖ξ‖ ^ 2)
  let g : 𝔼[n] → ℝ := fun ξ ↦ ∫ t in Ioi (0 : ℝ), K t ξ
  let C₀ : ℝ := c * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma s
  let fhat : 𝔼[n] → ℂ := fun ξ ↦
    (C₀ : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (⟪x₀, ξ⟫ : ℂ))) * (g ξ : ℂ)
  -- Step 1: Joint integrability of `K` on `(Ioi 0) × ℝⁿ`.
  have hK_prod : Integrable (Function.uncurry K) (μ.prod volume) := by
    rw [integrable_prod_iff (by
      change AEStronglyMeasurable (fun p : ℝ × 𝔼[n] ↦ K p.1 p.2) (μ.prod volume); fun_prop)]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      dsimp only [Function.uncurry, K]
      exact (integrable_rexp_neg_mul_sq_norm (n := n)
        (div_pos (sq_pos_of_pos Real.pi_pos) ht)).const_mul _
    · refine ((integrableOn_Ioi_rpow_mul_exp_neg_mul (sq_pos_of_pos hlam) hs).const_mul
        (Real.pi ^ ((n : ℝ) / 2))⁻¹).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := ht
      have hbt : 0 < Real.pi ^ 2 / t := div_pos (sq_pos_of_pos Real.pi_pos) ht_pos
      dsimp only [Function.uncurry, K]
      rw [integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_of_nonneg (by positivity)),
        MeasureTheory.integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hbt,
        finrank_euclideanSpace_fin,
        show Real.pi / (Real.pi ^ 2 / t) = t / Real.pi by field_simp [Real.pi_pos.ne', ht_pos.ne'],
        Real.div_rpow ht_pos.le Real.pi_pos.le,
        show t ^ (-γ - 1) * Real.exp (-(lam ^ 2 * t)) *
          (t ^ ((n : ℝ) / 2) / Real.pi ^ ((n : ℝ) / 2)) = (Real.pi ^ ((n : ℝ) / 2))⁻¹ *
          ((t ^ (-γ - 1) * t ^ ((n : ℝ) / 2)) * Real.exp (-(lam ^ 2 * t))) by ring,
        ← Real.rpow_add ht_pos]
      congr 3; dsimp only [s]; ring
  have hg_int : Integrable g volume := hK_prod.swap.integral_prod_left
  have hphase_norm : ∀ ξ : 𝔼[n],
      ‖Complex.exp (-(2 * Real.pi * Complex.I * (⟪x₀, ξ⟫ : ℂ)))‖ = 1 := fun ξ ↦ by
    rw [Complex.norm_exp, show (-(2 * Real.pi * Complex.I * (⟪x₀, ξ⟫ : ℂ))).re = 0 by simp,
      Real.exp_zero]
  have hfhat_norm : ∀ ξ : 𝔼[n], ‖fhat ξ‖ = |C₀| * g ξ := fun ξ ↦ by
    have hgn : 0 ≤ g ξ := setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
      have : 0 < t := ht; dsimp only [K]; positivity
    dsimp only [fhat]
    rw [norm_mul, norm_mul, hphase_norm, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hgn]
  have hfhat_meas : AEStronglyMeasurable fhat volume :=
    (show Continuous (fun ξ : 𝔼[n] ↦ (C₀ : ℂ) *
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪x₀, ξ⟫ : ℂ)))) by fun_prop).aestronglyMeasurable
    |>.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_int.aestronglyMeasurable)
  have hfhat_int : Integrable fhat volume :=
    (hg_int.const_mul |C₀|).mono' hfhat_meas (ae_of_all _ fun ξ ↦ (hfhat_norm ξ).le)
  -- Step 2: Distributional Fourier identity.
  refine ⟨fhat, ⟨hfhat_int.locallyIntegrable, fun ϕ ↦ ?_⟩, ?_⟩
  · have h1 : Integrable (fun x : 𝔼[n] ↦
        (𝓕 ϕ) x * (liebEuclideanSobolevExtremal n γ c lam x₀ x : ℂ)) :=
      ((𝓕 ϕ).integrable.norm.mul_const (|c| * (lam ^ 2) ^ (-s))).mono'
        ((𝓕 ϕ).continuous.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp
            (continuous_liebEuclideanSobolevExtremal hlam)).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, liebEuclideanSobolevExtremal_def,
            abs_mul, abs_of_pos (Real.rpow_pos_of_pos
              (add_pos_of_pos_of_nonneg (sq_pos_of_pos hlam) (sq_nonneg _)) _)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hlam) (by linarith [sq_nonneg ‖x - x₀‖])
              (by linarith)) (abs_nonneg c)) (norm_nonneg _))
    obtain ⟨M, hM⟩ := ϕ.decay' 0 0
    have hϕ_bound : ∀ ξ : 𝔼[n], ‖ϕ ξ‖ ≤ M := fun ξ ↦ by change ‖ϕ.toFun ξ‖ ≤ M; simpa using hM ξ
    have h2 : Integrable (fun ξ : 𝔼[n] ↦ ϕ ξ * fhat ξ) :=
      (hfhat_int.norm.const_mul M).mono' (ϕ.continuous.aestronglyMeasurable.mul hfhat_meas)
        (ae_of_all _ fun ξ ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hϕ_bound ξ) (norm_nonneg _))
    have hpos_ae : ∀ᵐ p : ℝ × 𝔼[n] ∂(μ.prod volume), 0 < p.1 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).mpr
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact ae_of_all _ fun _ ↦ ht)
    let H₁ : ℝ × 𝔼[n] → ℂ := fun p ↦ (𝓕 ϕ) p.2 * ((c / Real.Gamma s : ℝ) : ℂ) *
      ((p.1 ^ (s - 1) * Real.exp (-(lam ^ 2 * p.1)) * Real.exp (-p.1 * ‖p.2 - x₀‖ ^ 2) : ℝ) : ℂ)
    have hH₁_prod : Integrable H₁ (μ.prod volume) := by
      have hmH₁ : AEStronglyMeasurable H₁ (μ.prod volume) := by
        have : Continuous (fun p : ℝ × 𝔼[n] ↦ (𝓕 ϕ) p.2) := (𝓕 ϕ).continuous.comp continuous_snd
        dsimp only [H₁]; fun_prop
      refine (((integrableOn_Ioi_rpow_mul_exp_neg_mul (sq_pos_of_pos hlam) hs).const_mul
          |c / Real.Gamma s|).mul_prod (𝓕 ϕ).integrable.norm).mono' hmH₁ ?_
      filter_upwards [hpos_ae] with p hp
      dsimp only [H₁]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (by positivity)]
      have hexp : Real.exp (-p.1 * ‖p.2 - x₀‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖p.2 - x₀‖])
      nlinarith [mul_le_mul_of_nonneg_left hexp
        (show 0 ≤ p.1 ^ (s - 1) * Real.exp (-(lam ^ 2 * p.1)) by positivity),
        mul_nonneg (norm_nonneg ((𝓕 ϕ) p.2)) (abs_nonneg (c / Real.Gamma s))]
    let H₂ : ℝ × 𝔼[n] → ℂ := fun p ↦
      ϕ p.2 * (C₀ : ℂ) * Complex.exp (-(2 * Real.pi * Complex.I * (⟪x₀, p.2⟫ : ℂ))) *
        (K p.1 p.2 : ℂ)
    have hH₂_prod : Integrable H₂ (μ.prod volume) := by
      have hm : AEStronglyMeasurable H₂ (μ.prod volume) := by
        have : Continuous (fun p : ℝ × 𝔼[n] ↦ ϕ p.2) := ϕ.continuous.comp continuous_snd
        dsimp only [H₂, K]; fun_prop
      refine (hK_prod.const_mul (M * |C₀|)).mono' hm ?_
      filter_upwards [hpos_ae] with p hp
      dsimp only [H₂, Function.uncurry]
      rw [norm_mul, norm_mul, norm_mul, hphase_norm, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg (by dsimp only [K]; positivity)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hϕ_bound p.2) (abs_nonneg _)) (by dsimp only [K]; positivity)
    have h3_lhs : ∫ ξ : 𝔼[n], ϕ ξ * fhat ξ = ∫ p, H₂ p ∂(μ.prod volume) := by
      rw [integral_prod_symm H₂ hH₂_prod]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only [H₂, fhat, g, μ]; rw [MeasureTheory.integral_const_mul, integral_complex_ofReal]
      ring
    have h3_rhs : ∫ x : 𝔼[n], (𝓕 ϕ) x * (liebEuclideanSobolevExtremal n γ c lam x₀ x : ℂ) =
        ∫ p, H₁ p ∂(μ.prod volume) := by
      rw [integral_prod_symm H₁ hH₁_prod]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have ha : 0 < lam ^ 2 + ‖x - x₀‖ ^ 2 :=
        add_pos_of_pos_of_nonneg (sq_pos_of_pos hlam) (sq_nonneg _)
      dsimp only [H₁, μ]
      rw [MeasureTheory.integral_const_mul, integral_complex_ofReal,
        show ∫ t in Ioi (0 : ℝ),
            t ^ (s - 1) * Real.exp (-(lam ^ 2 * t)) * Real.exp (-t * ‖x - x₀‖ ^ 2) =
            ∫ t in Ioi (0 : ℝ), t ^ (s - 1) * Real.exp (-((lam ^ 2 + ‖x - x₀‖ ^ 2) * t)) from
          setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring,
        integral_Ioi_rpow_mul_exp_neg_mul ha hs, mul_assoc, ← Complex.ofReal_mul]
      congr 2; rw [liebEuclideanSobolevExtremal_def]; dsimp only [s]
      rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ hΓ.ne']
    have h3_mid : ∫ p, H₁ p ∂(μ.prod volume) = ∫ p, H₂ p ∂(μ.prod volume) := by
      rw [integral_prod H₁ hH₁_prod, integral_prod H₂ hH₂_prod]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := ht
      let Gt : 𝔼[n] → ℂ := fun x ↦ (Real.exp (-t * ‖x - x₀‖ ^ 2) : ℂ)
      have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
        (μ := (volume : Measure 𝔼[n])) (ν := (volume : Measure 𝔼[n])) (e := Real.fourierChar)
        (L := innerₗ (𝔼[n])) (f := (ϕ : 𝔼[n] → ℂ)) (g := Gt) Real.continuous_fourierChar
        continuous_inner ϕ.integrable
        ((integrable_rexp_neg_mul_sq_norm (n := n) ht_pos).comp_sub_right x₀).ofReal
      rw [show (innerₗ (𝔼[n])).flip = innerₗ (𝔼[n]) from by ext x y; exact real_inner_comm x y]
        at hflip
      have hpair : ∫ x : 𝔼[n], (𝓕 ϕ) x * Gt x = ∫ ξ : 𝔼[n], ϕ ξ * (𝓕 Gt) ξ := by
        simpa only [SchwartzMap.fourier_coe, Real.fourier_eq, VectorFourier.fourierIntegral,
          innerₗ_apply_apply, smul_eq_mul] using hflip
      rw [show ∫ x : 𝔼[n], H₁ (t, x) =
            ((c / Real.Gamma s * (t ^ (s - 1) * Real.exp (-(lam ^ 2 * t))) : ℝ) : ℂ) *
              ∫ x : 𝔼[n], (𝓕 ϕ) x * Gt x from by
          rw [← MeasureTheory.integral_const_mul]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [H₁, Gt]; push_cast; ring),
        hpair, ← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
      dsimp only; rw [fourier_rexp_neg_mul_sq_norm_sub ht_pos x₀ ξ]; dsimp only [H₂, K, C₀]
      have ht_pow : t ^ (s - 1) * (Real.pi / t) ^ ((n : ℝ) / 2) =
          Real.pi ^ ((n : ℝ) / 2) * t ^ (-γ - 1) := by
        rw [Real.div_rpow Real.pi_pos.le ht_pos.le,
          show t ^ (s - 1) * (Real.pi ^ ((n : ℝ) / 2) / t ^ ((n : ℝ) / 2)) =
            Real.pi ^ ((n : ℝ) / 2) * (t ^ (s - 1) / t ^ ((n : ℝ) / 2)) by ring,
          ← Real.rpow_sub ht_pos]; congr 2; dsimp only [s]; ring
      have hC_eq : ((c / Real.Gamma s * (t ^ (s - 1) * Real.exp (-(lam ^ 2 * t))) : ℝ) : ℂ) *
          (((Real.pi / t) ^ ((n : ℝ) / 2) * Real.exp (-(Real.pi ^ 2 / t) * ‖ξ‖ ^ 2) : ℝ) : ℂ) =
          ((c * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma s : ℝ) : ℂ) *
          ((t ^ (-γ - 1) * Real.exp (-(lam ^ 2 * t)) *
            Real.exp (-(Real.pi ^ 2 / t) * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
        linear_combination c / Real.Gamma s * Real.exp (-(lam ^ 2 * t)) *
          Real.exp (-(Real.pi ^ 2 / t) * ‖ξ‖ ^ 2) * ht_pow
      linear_combination ϕ ξ * Complex.exp (-(2 * Real.pi * Complex.I * (⟪x₀, ξ⟫ : ℂ))) * hC_eq
    exact ⟨h1, h2, by rw [h3_lhs, h3_rhs, h3_mid]⟩
  · -- Step 3: Finite weighted energy `∫ (2π‖ξ‖)^(2γ) ‖fhat ξ‖^2 < ∞`.
    let Q : (ℝ × ℝ) × 𝔼[n] → ℝ := fun q ↦
      (2 * Real.pi * ‖q.2‖) ^ (2 * γ) * (K q.1.1 q.2 * K q.1.2 q.2)
    have hQ_meas : AEStronglyMeasurable Q ((μ.prod μ).prod volume) := by dsimp only [Q, K]; fun_prop
    have hQ_ae_pos : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), 0 < p.1 ∧ 0 < p.2 := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    have hQ_bound : ∀ {t u : ℝ}, 0 < t → 0 < u → ∀ ξ : 𝔼[n],
        Q ((t, u), ξ) ≤
          (t ^ (-γ - 1) * u ^ (-γ - 1) * Real.exp (-(lam ^ 2 * t)) * Real.exp (-(lam ^ 2 * u)) *
            ((4 * Real.pi ^ 2 / (Real.pi ^ 2 * (1 / t + 1 / u))) ^ γ * (2 * γ) ^ γ)) *
          Real.exp (-(Real.pi ^ 2 * (1 / t + 1 / u) / 2) * ‖ξ‖ ^ 2) := by
      intro t u ht hu ξ
      set A : ℝ := Real.pi ^ 2 * (1 / t + 1 / u)
      have hA : 0 < A := by dsimp only [A]; positivity
      have hmain : (2 * Real.pi * ‖ξ‖) ^ (2 * γ) * Real.exp (-A * ‖ξ‖ ^ 2) ≤
          ((4 * Real.pi ^ 2 / A) ^ γ * (2 * γ) ^ γ) * Real.exp (-(A / 2) * ‖ξ‖ ^ 2) := by
        rw [show (2 * Real.pi * ‖ξ‖) ^ (2 * γ) = (4 * Real.pi ^ 2 / A) ^ γ * (A * ‖ξ‖ ^ 2) ^ γ by
              rw [← Real.mul_rpow (by positivity) (by positivity),
                show (4 * Real.pi ^ 2 / A) * (A * ‖ξ‖ ^ 2) = (2 * Real.pi * ‖ξ‖) ^ (2 : ℝ) by
                  rw [Real.rpow_two]; field_simp [hA.ne']; ring, ← Real.rpow_mul (by positivity)],
          show Real.exp (-A * ‖ξ‖ ^ 2) =
              Real.exp (-(A * ‖ξ‖ ^ 2) / 2) * Real.exp (-(A / 2) * ‖ξ‖ ^ 2) by
            rw [← Real.exp_add]; congr 1; ring]
        linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (rpow_mul_exp_neg_half_le (y := A * ‖ξ‖ ^ 2) (by positivity) hγ0)
          (show 0 ≤ (4 * Real.pi ^ 2 / A) ^ γ by positivity))
          (Real.exp_pos (-(A / 2) * ‖ξ‖ ^ 2)).le]
      dsimp only [Q]
      rw [show K t ξ * K u ξ = (t ^ (-γ - 1) * u ^ (-γ - 1) * Real.exp (-(lam ^ 2 * t)) *
          Real.exp (-(lam ^ 2 * u))) * Real.exp (-A * ‖ξ‖ ^ 2) from by
        dsimp only [K, A]
        have he : Real.exp (-(Real.pi ^ 2 / t) * ‖ξ‖ ^ 2) * Real.exp (-(Real.pi ^ 2 / u) * ‖ξ‖ ^ 2)
            = Real.exp (-(Real.pi ^ 2 * (1 / t + 1 / u)) * ‖ξ‖ ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        linear_combination (t ^ (-γ - 1) * u ^ (-γ - 1) * Real.exp (-(lam ^ 2 * t)) *
          Real.exp (-(lam ^ 2 * u))) * he]
      linarith [mul_le_mul_of_nonneg_left hmain (show 0 ≤ t ^ (-γ - 1) * u ^ (-γ - 1) *
        Real.exp (-(lam ^ 2 * t)) * Real.exp (-(lam ^ 2 * u)) by positivity)]
    have hQ_ξ_int : ∀ {t u : ℝ}, 0 < t → 0 < u → Integrable (fun ξ : 𝔼[n] ↦ Q ((t, u), ξ)) volume :=
      fun {t u} ht hu ↦
        ((integrable_rexp_neg_mul_sq_norm (n := n)
          (show 0 < Real.pi ^ 2 * (1 / t + 1 / u) / 2 by positivity)).const_mul _).mono'
          (by dsimp only [Q, K]; fun_prop)
          (ae_of_all _ fun ξ ↦ by
            rw [Real.norm_of_nonneg (by dsimp only [Q, K]; positivity)]; exact hQ_bound ht hu ξ)
    have hQ_prod : Integrable Q ((μ.prod μ).prod volume) := by
      rw [integrable_prod_iff hQ_meas]
      refine ⟨by filter_upwards [hQ_ae_pos] with p hp; exact hQ_ξ_int hp.1 hp.2, ?_⟩
      let C₁ : ℝ := 4 ^ γ * (2 * γ) ^ γ * (2 / Real.pi) ^ ((n : ℝ) / 2)
      have h1d : Integrable (fun t : ℝ ↦ t ^ (s / 2 - 1) * Real.exp (-(lam ^ 2 * t))) μ :=
        integrableOn_Ioi_rpow_mul_exp_neg_mul (sq_pos_of_pos hlam) (half_pos hs)
      refine ((h1d.mul_prod h1d).const_mul C₁).mono' hQ_meas.norm.integral_prod_right' ?_
      filter_upwards [hQ_ae_pos] with ⟨t, u⟩ ⟨ht, hu⟩
      set A : ℝ := Real.pi ^ 2 * (1 / t + 1 / u)
      have hA : 0 < A := by dsimp only [A]; positivity
      have hA2 : 0 < A / 2 := half_pos hA
      rw [Real.norm_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _),
        integral_congr_ae (ae_of_all _ fun ξ ↦
          Real.norm_of_nonneg (by dsimp only [Q, K]; positivity))]
      have hA_inv : Real.pi ^ 2 / A = t * u / (t + u) := by
        dsimp only [A]; field_simp [Real.pi_pos.ne', ht.ne', hu.ne', (add_pos ht hu).ne']; ring
      have hamgm : t * u / (t + u) ≤ t ^ ((1 : ℝ) / 2) * u ^ ((1 : ℝ) / 2) := by
        have ht12 : (t ^ ((1 : ℝ) / 2)) ^ 2 = t := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
        have hu12 : (u ^ ((1 : ℝ) / 2)) ^ 2 = u := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num
        rw [div_le_iff₀ (add_pos ht hu)]
        nlinarith [sq_nonneg (t ^ ((1 : ℝ) / 2) - u ^ ((1 : ℝ) / 2)),
          show 0 ≤ t ^ ((1 : ℝ) / 2) * u ^ ((1 : ℝ) / 2) by positivity, ht12, hu12]
      have hpow_le : (t * u / (t + u)) ^ (γ + (n : ℝ) / 2) ≤
          t ^ (γ / 2 + (n : ℝ) / 4) * u ^ (γ / 2 + (n : ℝ) / 4) := by
        refine (Real.rpow_le_rpow (by positivity) hamgm (by positivity)).trans_eq ?_
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht.le,
          ← Real.rpow_mul hu.le]; congr 2 <;> ring
      have hconst_split :
          ((4 * Real.pi ^ 2 / A) ^ γ * (2 * γ) ^ γ) * (Real.pi / (A / 2)) ^ ((n : ℝ) / 2) =
          C₁ * (t * u / (t + u)) ^ (γ + (n : ℝ) / 2) := by
        rw [mul_div_assoc, hA_inv, Real.mul_rpow (x := 4) (by norm_num) (by positivity),
          show Real.pi / (A / 2) = (2 / Real.pi) * (t * u / (t + u)) by
            rw [← hA_inv]; field_simp [Real.pi_pos.ne', hA.ne'],
          Real.mul_rpow (x := 2 / Real.pi) (by positivity) (by positivity),
          Real.rpow_add (by positivity)]; dsimp only [C₁]; ring
      have hint_le : ∫ ξ : 𝔼[n], Q ((t, u), ξ) ≤ C₁ * (t ^ (-γ - 1) * u ^ (-γ - 1) *
          Real.exp (-(lam ^ 2 * t)) * Real.exp (-(lam ^ 2 * u))) *
          (t * u / (t + u)) ^ (γ + (n : ℝ) / 2) := by
        have h := MeasureTheory.integral_mono (hQ_ξ_int ht hu)
          ((integrable_rexp_neg_mul_sq_norm (n := n) hA2).const_mul _) (hQ_bound ht hu)
        rw [MeasureTheory.integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hA2,
          finrank_euclideanSpace_fin] at h
        refine h.trans_eq ?_; dsimp only
        rw [mul_assoc, show Real.pi ^ 2 * (1 / t + 1 / u) = A from rfl, hconst_split]; ring
      refine (hint_le.trans (mul_le_mul_of_nonneg_left hpow_le
        (by dsimp only [C₁]; positivity))).trans_eq ?_
      rw [show C₁ * (t ^ (-γ - 1) * u ^ (-γ - 1) * Real.exp (-(lam ^ 2 * t)) *
          Real.exp (-(lam ^ 2 * u))) * (t ^ (γ / 2 + (n : ℝ) / 4) * u ^ (γ / 2 + (n : ℝ) / 4)) =
          C₁ * ((t ^ (-γ - 1) * t ^ (γ / 2 + (n : ℝ) / 4) * Real.exp (-(lam ^ 2 * t))) *
            (u ^ (-γ - 1) * u ^ (γ / 2 + (n : ℝ) / 4) * Real.exp (-(lam ^ 2 * u)))) by ring,
        ← Real.rpow_add ht, ← Real.rpow_add hu,
        show -γ - 1 + (γ / 2 + (n : ℝ) / 4) = s / 2 - 1 by dsimp only [s]; ring]
    have hE_g : Integrable (fun ξ : 𝔼[n] ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * γ) * (g ξ) ^ 2) volume := by
      refine hQ_prod.swap.integral_prod_left.congr (ae_of_all _ fun ξ ↦ ?_)
      change ∫ p : ℝ × ℝ, (2 * Real.pi * ‖ξ‖) ^ (2 * γ) * (K p.1 ξ * K p.2 ξ) ∂(μ.prod μ) =
        (2 * Real.pi * ‖ξ‖) ^ (2 * γ) * (g ξ) ^ 2
      rw [MeasureTheory.integral_const_mul, integral_prod_mul (fun t ↦ K t ξ) (fun u ↦ K u ξ), ← sq]
    refine (hE_g.const_mul (C₀ ^ 2)).congr (ae_of_all _ fun ξ ↦ ?_)
    dsimp only; rw [hfhat_norm, mul_pow, sq_abs]; ring

/-- For $n \ge 1$, $0 \le \gamma < n/2$, $\lambda > 0$, and $c \ne 0$, the fractional Laplacian
energy of the Lieb Euclidean Sobolev extremal is strictly positive (confirming that
`fractionalLaplacianEnergy` and `LiebEuclideanSobolev` are non-degenerate on all Lieb extremals,
even though they do not lie in $L^1(\mathbb{R}^n)$). -/
theorem fractionalLaplacianEnergy_liebEuclideanSobolevExtremal_pos {n : ℕ} {γ c lam : ℝ}
    {x₀ : 𝔼[n]} (hn : 1 ≤ n) (hγ0 : 0 ≤ γ) (hγn : γ < (n : ℝ) / 2) (hlam : 0 < lam)
    (hc : c ≠ 0) :
    0 < fractionalLaplacianEnergy n γ (liebEuclideanSobolevExtremal n γ c lam x₀) := by
  obtain ⟨fhat, hF, hE⟩ :=
    exists_hasDistributionalFourier_liebEuclideanSobolevExtremal (c := c) (x₀ := x₀) hn hγ0 hγn hlam
  refine fractionalLaplacianEnergy_pos_of_ne_zero hn
    (continuous_liebEuclideanSobolevExtremal hlam) hF hE fun h0 ↦ ?_
  have hx := congrFun h0 x₀
  simp only [liebEuclideanSobolevExtremal_def, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero, Pi.zero_apply, mul_eq_zero] at hx
  exact hx.elim hc (Real.rpow_pos_of_pos (sq_pos_of_pos hlam) _).ne'

/-! ### 6. Canonical standard Lean axioms Predicates for Beckner (1993) and Lieb (1983) -/

/-- **Beckner's (1993) sharp fractional Sobolev inequality on $\mathbb{S}^n$** (canonical (Lean with
standard axioms)
`Prop` predicate) with equality characterized by `IsBecknerSphereSobolevExtremal`. -/
def BecknerSphereSobolev (n : ℕ) (γ : ℝ) : Prop :=
  ∀ (f : 𝕊[n] → ℝ) (Y : ℕ → 𝕊[n] → ℝ), Continuous f → HasSphericalHarmonicExpansion n f Y →
    Summable (fun l ↦ gjmsEigenvalue n γ l * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n]) →
    becknerSobolevConst n γ *
        (∫ ξ, |f ξ| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ)) ∂σ[n]) ^
          (((n : ℝ) - 2 * γ) / (n : ℝ)) ≤ gjmsQuadraticForm n γ Y ∧
    (becknerSobolevConst n γ *
        (∫ ξ, |f ξ| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ)) ∂σ[n]) ^
          (((n : ℝ) - 2 * γ) / (n : ℝ)) =
      gjmsQuadraticForm n γ Y ↔ IsBecknerSphereSobolevExtremal n γ f)

@[simp, grind =]
theorem becknerSphereSobolev_iff (n : ℕ) (γ : ℝ) :
    BecknerSphereSobolev n γ ↔
      ∀ (f : 𝕊[n] → ℝ) (Y : ℕ → 𝕊[n] → ℝ), Continuous f → HasSphericalHarmonicExpansion n f Y →
        Summable (fun l ↦ gjmsEigenvalue n γ l * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n]) →
        becknerSobolevConst n γ *
            (∫ ξ, |f ξ| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ)) ∂σ[n]) ^
              (((n : ℝ) - 2 * γ) / (n : ℝ)) ≤ gjmsQuadraticForm n γ Y ∧
        (becknerSobolevConst n γ *
            (∫ ξ, |f ξ| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ)) ∂σ[n]) ^
              (((n : ℝ) - 2 * γ) / (n : ℝ)) =
          gjmsQuadraticForm n γ Y ↔ IsBecknerSphereSobolevExtremal n γ f) := by rfl

/-- **Beckner's (1993) sharp Moser–Trudinger–Onofri inequality on $\mathbb{S}^n$** (canonical
(under standard Lean axioms) `Prop` predicate) with equality characterized by
`IsBecknerSphereOnofriExtremal`. -/
def BecknerSphereOnofri (n : ℕ) : Prop :=
  ∀ (f : 𝕊[n] → ℝ) (Y : ℕ → 𝕊[n] → ℝ), Continuous f → HasSphericalHarmonicExpansion n f Y →
    Summable (fun l ↦ gjmsEigenvalue n ((n : ℝ) / 2) l * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n]) →
    Real.log ((TauCeti.roundSphereVolume n)⁻¹ * ∫ ξ, Real.exp (f ξ - sphereMean n f) ∂σ[n]) ≤
      becknerOnofriConst n * gjmsQuadraticForm n ((n : ℝ) / 2) Y ∧
    (Real.log ((TauCeti.roundSphereVolume n)⁻¹ * ∫ ξ, Real.exp (f ξ - sphereMean n f) ∂σ[n]) =
      becknerOnofriConst n * gjmsQuadraticForm n ((n : ℝ) / 2) Y ↔
      IsBecknerSphereOnofriExtremal n f)

@[simp, grind =]
theorem becknerSphereOnofri_iff (n : ℕ) :
    BecknerSphereOnofri n ↔
      ∀ (f : 𝕊[n] → ℝ) (Y : ℕ → 𝕊[n] → ℝ), Continuous f → HasSphericalHarmonicExpansion n f Y →
        Summable (fun l ↦ gjmsEigenvalue n ((n : ℝ) / 2) l * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n]) →
        Real.log ((TauCeti.roundSphereVolume n)⁻¹ * ∫ ξ, Real.exp (f ξ - sphereMean n f) ∂σ[n]) ≤
          becknerOnofriConst n * gjmsQuadraticForm n ((n : ℝ) / 2) Y ∧
        (Real.log ((TauCeti.roundSphereVolume n)⁻¹ * ∫ ξ, Real.exp (f ξ - sphereMean n f) ∂σ[n]) =
          becknerOnofriConst n * gjmsQuadraticForm n ((n : ℝ) / 2) Y ↔
          IsBecknerSphereOnofriExtremal n f) := by rfl

/-- **Lieb's (1983) sharp fractional Sobolev inequality on $\mathbb{R}^n$** (canonical (Lean with
standard axioms) `Prop` predicate) with equality characterized by `IsLiebEuclideanSobolevExtremal`,
formulated via a distributional Fourier transform representative `HasDistributionalFourier` so that
every finite-energy function in $L^{2^*}(\mathbb{R}^n) \cap \dot{H}^\gamma(\mathbb{R}^n)$
(including all Lieb extremals, which do not lie in $L^1(\mathbb{R}^n)$) is admissible. -/
def LiebEuclideanSobolev (n : ℕ) (γ : ℝ) : Prop :=
  ∀ (f : 𝔼[n] → ℝ) (fhat : 𝔼[n] → ℂ), Continuous f →
    Integrable (fun x ↦ |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ))) →
    HasDistributionalFourier n f fhat →
    Integrable (fun ξ : 𝔼[n] ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * γ) * ‖fhat ξ‖ ^ 2) →
    becknerSobolevConst n γ *
        (∫ x : 𝔼[n], |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ))) ^
          (((n : ℝ) - 2 * γ) / (n : ℝ)) ≤ fractionalLaplacianEnergy n γ f ∧
    (becknerSobolevConst n γ *
        (∫ x : 𝔼[n], |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ))) ^
          (((n : ℝ) - 2 * γ) / (n : ℝ)) =
      fractionalLaplacianEnergy n γ f ↔ IsLiebEuclideanSobolevExtremal n γ f)

@[simp, grind =]
theorem liebEuclideanSobolev_iff (n : ℕ) (γ : ℝ) :
    LiebEuclideanSobolev n γ ↔
      ∀ (f : 𝔼[n] → ℝ) (fhat : 𝔼[n] → ℂ), Continuous f →
        Integrable (fun x ↦ |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ))) →
        HasDistributionalFourier n f fhat →
        Integrable (fun ξ : 𝔼[n] ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * γ) * ‖fhat ξ‖ ^ 2) →
        becknerSobolevConst n γ *
            (∫ x : 𝔼[n], |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ))) ^
              (((n : ℝ) - 2 * γ) / (n : ℝ)) ≤ fractionalLaplacianEnergy n γ f ∧
        (becknerSobolevConst n γ *
            (∫ x : 𝔼[n], |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ))) ^
              (((n : ℝ) - 2 * γ) / (n : ℝ)) =
          fractionalLaplacianEnergy n γ f ↔ IsLiebEuclideanSobolevExtremal n γ f) := by rfl

/-! ### 7. Scaled Onofri, Classical Order-1/2 Consequences, and Constant-Mode Equalities -/

/-- **Scaled Beckner–Onofri inequality**: applying `BecknerSphereOnofri n` to $s f$ gives the
sharp $s$-scaled exponential trace bound and equality characterization. -/
theorem becknerSphereOnofri_scaled {n : ℕ} (hBO : BecknerSphereOnofri n) {s : ℝ}
    {f : 𝕊[n] → ℝ} {Y : ℕ → 𝕊[n] → ℝ} (hf : Continuous f)
    (hY : HasSphericalHarmonicExpansion n f Y)
    (hsum : Summable (fun l ↦
      gjmsEigenvalue n ((n : ℝ) / 2) l * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n])) :
    Real.log ((TauCeti.roundSphereVolume n)⁻¹ * ∫ ξ, Real.exp (s * (f ξ - sphereMean n f)) ∂σ[n]) ≤
      s ^ 2 * becknerOnofriConst n * gjmsQuadraticForm n ((n : ℝ) / 2) Y ∧
    (Real.log ((TauCeti.roundSphereVolume n)⁻¹ * ∫ ξ, Real.exp (s * (f ξ - sphereMean n f)) ∂σ[n]) =
      s ^ 2 * becknerOnofriConst n * gjmsQuadraticForm n ((n : ℝ) / 2) Y ↔
      IsBecknerSphereOnofriExtremal n (s • f)) := by
  have hsum_s : Summable (fun l ↦ gjmsEigenvalue n ((n : ℝ) / 2) l *
      ∫ ξ, (s * Y l ξ) ^ 2 ∂σ[n]) := by
    have hcongr : (fun l ↦
          gjmsEigenvalue n ((n : ℝ) / 2) l * ∫ ξ, (s * Y l ξ) ^ 2 ∂σ[n]) =
        fun l ↦ s ^ 2 * (gjmsEigenvalue n ((n : ℝ) / 2) l * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n]) := by
      ext l; simp_rw [mul_pow, MeasureTheory.integral_const_mul]; ring
    rw [hcongr]; exact hsum.mul_left (s ^ 2)
  have hinst := hBO (fun ξ ↦ s * f ξ) (fun l ξ ↦ s * Y l ξ)
    (continuous_const.mul hf) (hY.const_mul s) hsum_s
  have hmean : ∀ ξ,
      s * f ξ - sphereMean n (fun η ↦ s * f η) = s * (f ξ - sphereMean n f) := by
    intro ξ; rw [sphereMean_const_mul]; ring
  simp_rw [hmean] at hinst; rw [gjmsQuadraticForm_const_mul] at hinst
  have hrhs : becknerOnofriConst n * (s ^ 2 * gjmsQuadraticForm n ((n : ℝ) / 2) Y) =
      s ^ 2 * becknerOnofriConst n * gjmsQuadraticForm n ((n : ℝ) / 2) Y := by ring
  rw [hrhs] at hinst; exact hinst

/-- **Classical order-$2$ conformal-Laplacian Sobolev inequality on $\mathbb{S}^n$ ($n \ge 3$)** as
the $\gamma = 1$ specialization of `BecknerSphereSobolev n 1`. -/
theorem becknerSphereSobolev_one {n : ℕ} (hn : 3 ≤ n) (hBS : BecknerSphereSobolev n 1)
    {f : 𝕊[n] → ℝ} {Y : ℕ → 𝕊[n] → ℝ} (hf : Continuous f)
    (hY : HasSphericalHarmonicExpansion n f Y)
    (hsum : Summable (fun l : ℕ ↦
      ((l : ℝ) * ((l : ℝ) + (n : ℝ) - 1) + (n : ℝ) * ((n : ℝ) - 2) / 4) *
        ∫ ξ, (Y l ξ) ^ 2 ∂σ[n])) :
    (n : ℝ) * ((n : ℝ) - 2) / 4 * (TauCeti.roundSphereVolume n) ^ (2 / (n : ℝ)) *
        (∫ ξ, |f ξ| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂σ[n]) ^ (((n : ℝ) - 2) / (n : ℝ)) ≤
      ∑' l : ℕ, ((l : ℝ) * ((l : ℝ) + (n : ℝ) - 1) + (n : ℝ) * ((n : ℝ) - 2) / 4) *
        ∫ ξ, (Y l ξ) ^ 2 ∂σ[n] := by
  have heig : ∀ l, gjmsEigenvalue n 1 l =
      (l : ℝ) * ((l : ℝ) + (n : ℝ) - 1) + (n : ℝ) * ((n : ℝ) - 2) / 4 :=
    fun l ↦ gjmsEigenvalue_one l (by omega)
  have hsum' : Summable (fun l ↦ gjmsEigenvalue n 1 l * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n]) := by
    simpa only [heig] using hsum
  have h := (hBS f Y hf hY hsum').1
  rw [becknerSobolevConst_one hn, gjmsQuadraticForm_def, mul_one] at h
  simpa only [heig] using h

/-- **Classical order-$1$ Escobar fractional trace inequality on $\mathbb{S}^n$ ($n \ge 2$)** as
the $\gamma = 1/2$ specialization of `BecknerSphereSobolev n (1 / 2)`. -/
theorem becknerSphereSobolev_half {n : ℕ} (hn : 2 ≤ n) (hBS : BecknerSphereSobolev n (1 / 2))
    {f : 𝕊[n] → ℝ} {Y : ℕ → 𝕊[n] → ℝ} (hf : Continuous f)
    (hY : HasSphericalHarmonicExpansion n f Y)
    (hsum : Summable (fun l : ℕ ↦
      ((l : ℝ) + ((n : ℝ) - 1) / 2) * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n])) :
    ((n : ℝ) - 1) / 2 * (TauCeti.roundSphereVolume n) ^ (1 / (n : ℝ)) *
        (∫ ξ, |f ξ| ^ (2 * (n : ℝ) / ((n : ℝ) - 1)) ∂σ[n]) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      ∑' l : ℕ, ((l : ℝ) + ((n : ℝ) - 1) / 2) * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n] := by
  have heig : ∀ l, gjmsEigenvalue n (1 / 2) l = (l : ℝ) + ((n : ℝ) - 1) / 2 :=
    fun l ↦ gjmsEigenvalue_half l (by omega)
  have hsum' : Summable (fun l ↦ gjmsEigenvalue n (1 / 2) l * ∫ ξ, (Y l ξ) ^ 2 ∂σ[n]) := by
    simpa only [heig] using hsum
  have h := (hBS f Y hf hY hsum').1
  rw [becknerSobolevConst_half hn, gjmsQuadraticForm_def,
    show 2 * (1 / 2 : ℝ) = 1 by norm_num] at h
  simpa only [heig] using h

/-- **Classical Moser–Onofri inequality on $\mathbb{S}^2$** ($n = 2$ specialization of
`BecknerSphereOnofri 2`), with sharp constant $1 / (16\pi)$ and spectral multiplier $l(l + 1)$. -/
theorem becknerSphereOnofri_two (hBO : BecknerSphereOnofri 2)
    {f : 𝕊[2] → ℝ} {Y : ℕ → 𝕊[2] → ℝ} (hf : Continuous f)
    (hY : HasSphericalHarmonicExpansion 2 f Y)
    (hsum : Summable (fun l : ℕ ↦ (l : ℝ) * ((l : ℝ) + 1) * ∫ ξ, (Y l ξ) ^ 2 ∂σ[2])) :
    Real.log ((4 * Real.pi)⁻¹ * ∫ ξ, Real.exp (f ξ - sphereMean 2 f) ∂σ[2]) ≤
      1 / (16 * Real.pi) * ∑' l : ℕ, (l : ℝ) * ((l : ℝ) + 1) * ∫ ξ, (Y l ξ) ^ 2 ∂σ[2] := by
  have heig : ∀ l, gjmsEigenvalue 2 (((2 : ℕ) : ℝ) / 2) l = (l : ℝ) * ((l : ℝ) + 1) := by
    intro l; rw [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, gjmsEigenvalue_one l (by omega)]
    push_cast; ring
  have hsum' : Summable (fun l ↦ gjmsEigenvalue 2 (((2 : ℕ) : ℝ) / 2) l *
      ∫ ξ, (Y l ξ) ^ 2 ∂σ[2]) := by simpa only [heig] using hsum
  have h := (hBO f Y hf hY hsum').1
  rw [roundSphereVolume_two, becknerOnofriConst_two, gjmsQuadraticForm_def] at h
  simpa only [heig] using h

/-- **Classical Lebedev–Milin inequality on $\mathbb{S}^1$** ($n = 1$ specialization of
`BecknerSphereOnofri 1`), with sharp constant $1 / (4\pi)$ and spectral multiplier $l$. -/
theorem becknerSphereOnofri_one (hBO : BecknerSphereOnofri 1)
    {f : 𝕊[1] → ℝ} {Y : ℕ → 𝕊[1] → ℝ} (hf : Continuous f)
    (hY : HasSphericalHarmonicExpansion 1 f Y)
    (hsum : Summable (fun l : ℕ ↦ (l : ℝ) * ∫ ξ, (Y l ξ) ^ 2 ∂σ[1])) :
    Real.log ((2 * Real.pi)⁻¹ * ∫ ξ, Real.exp (f ξ - sphereMean 1 f) ∂σ[1]) ≤
      1 / (4 * Real.pi) * ∑' l : ℕ, (l : ℝ) * ∫ ξ, (Y l ξ) ^ 2 ∂σ[1] := by
  have heig : ∀ l, gjmsEigenvalue 1 (((1 : ℕ) : ℝ) / 2) l = (l : ℝ) := by
    intro l; rw [show ((1 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num, gjmsEigenvalue_half l (by omega)]
    push_cast; ring
  have hsum' : Summable (fun l ↦ gjmsEigenvalue 1 (((1 : ℕ) : ℝ) / 2) l *
      ∫ ξ, (Y l ξ) ^ 2 ∂σ[1]) := by simpa only [heig] using hsum
  have h := (hBO f Y hf hY hsum').1
  rw [roundSphereVolume_one, becknerOnofriConst_one, gjmsQuadraticForm_def] at h
  simpa only [heig] using h

/-- **Classical Aubin–Talenti Euclidean Sobolev inequality on $\mathbb{R}^n$ ($n \ge 3$)** as the
$\gamma = 1$ specialization of `LiebEuclideanSobolev n 1`. -/
theorem liebEuclideanSobolev_one {n : ℕ} (hn : 3 ≤ n) (hL : LiebEuclideanSobolev n 1)
    {f : 𝔼[n] → ℝ} {fhat : 𝔼[n] → ℂ} (hf : Continuous f)
    (hLp : Integrable (fun x ↦ |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2))))
    (hF : HasDistributionalFourier n f fhat)
    (hE : Integrable (fun ξ : 𝔼[n] ↦ (2 * Real.pi * ‖ξ‖) ^ (2 : ℝ) * ‖fhat ξ‖ ^ 2)) :
    (n : ℝ) * ((n : ℝ) - 2) / 4 * (TauCeti.roundSphereVolume n) ^ (2 / (n : ℝ)) *
        (∫ x : 𝔼[n], |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2))) ^ (((n : ℝ) - 2) / (n : ℝ)) ≤
      fractionalLaplacianEnergy n 1 f := by
  have hLp' : Integrable (fun x ↦ |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * 1))) := by
    simpa only [mul_one] using hLp
  have hE' : Integrable (fun ξ : 𝔼[n] ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * (1 : ℝ)) * ‖fhat ξ‖ ^ 2) := by
    simpa only [mul_one] using hE
  have h := (hL f fhat hf hLp' hF hE').1
  rw [becknerSobolevConst_one hn, mul_one] at h; exact h

/-- **Unconditional constant-function equality in Beckner's sphere Sobolev inequality**: for
$0 < \gamma < n/2$ and any constant $f \equiv c$ with expansion `constHarmonicExpansion n c`,
both sides of the Beckner sphere Sobolev inequality are unconditionally equal. -/
theorem becknerSphereSobolev_const_eq {n : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγn : γ < (n : ℝ) / 2)
    (c : ℝ) :
    becknerSobolevConst n γ *
        (∫ _ξ : 𝕊[n], |c| ^ (2 * (n : ℝ) / ((n : ℝ) - 2 * γ)) ∂σ[n]) ^
          (((n : ℝ) - 2 * γ) / (n : ℝ)) =
      gjmsQuadraticForm n γ (constHarmonicExpansion n c) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 2 * γ := by linarith
  have harea_pos : 0 < TauCeti.roundSphereVolume n := TauCeti.roundSphereVolume_pos n
  have hrhs : gjmsQuadraticForm n γ (constHarmonicExpansion n c) =
      Real.Gamma ((n : ℝ) / 2 + γ) / Real.Gamma ((n : ℝ) / 2 - γ) *
        (TauCeti.roundSphereVolume n * c ^ 2) := by
    rw [gjmsQuadraticForm_def, tsum_eq_single 0]
    · rw [gjmsEigenvalue_zero]
      simp only [constHarmonicExpansion_zero, MeasureTheory.integral_const, smul_eq_mul,
        toSphere_real_univ_eq_roundSphereVolume]
    · intro l hl; cases l with
      | zero => exact absurd rfl hl
      | succ l => simp
  rw [hrhs, MeasureTheory.integral_const, smul_eq_mul, toSphere_real_univ_eq_roundSphereVolume,
    Real.mul_rpow harea_pos.le (Real.rpow_nonneg (abs_nonneg c) _),
    ← Real.rpow_mul (abs_nonneg c)]
  have hexp_c : 2 * (n : ℝ) / ((n : ℝ) - 2 * γ) * (((n : ℝ) - 2 * γ) / (n : ℝ)) = 2 := by
    field_simp [hn_pos.ne', hsub_pos.ne']
  have hexp_ω : 2 * γ / (n : ℝ) + ((n : ℝ) - 2 * γ) / (n : ℝ) = 1 := by
    field_simp [hn_pos.ne']; ring
  rw [hexp_c, Real.rpow_two, sq_abs, becknerSobolevConst_def]
  calc Real.Gamma ((n : ℝ) / 2 + γ) / Real.Gamma ((n : ℝ) / 2 - γ) *
        TauCeti.roundSphereVolume n ^ (2 * γ / (n : ℝ)) *
        (TauCeti.roundSphereVolume n ^ (((n : ℝ) - 2 * γ) / (n : ℝ)) * c ^ 2)
      = Real.Gamma ((n : ℝ) / 2 + γ) / Real.Gamma ((n : ℝ) / 2 - γ) *
        ((TauCeti.roundSphereVolume n ^ (2 * γ / (n : ℝ)) *
          TauCeti.roundSphereVolume n ^ (((n : ℝ) - 2 * γ) / (n : ℝ))) * c ^ 2) := by ring
    _ = Real.Gamma ((n : ℝ) / 2 + γ) / Real.Gamma ((n : ℝ) / 2 - γ) *
        (TauCeti.roundSphereVolume n * c ^ 2) := by
        rw [← Real.rpow_add harea_pos, hexp_ω, Real.rpow_one]

/-- **Unconditional constant-function equality in Beckner's sphere Onofri inequality**: for any
$n \in \mathbb{N}$ and constant $f \equiv c$ with expansion `constHarmonicExpansion n c`, both
sides of the Beckner–Onofri inequality unconditionally equal $0$. -/
theorem becknerSphereOnofri_const_eq (n : ℕ) (c : ℝ) :
    Real.log ((TauCeti.roundSphereVolume n)⁻¹ *
        ∫ _ξ : 𝕊[n], Real.exp (c - sphereMean n (fun _ ↦ c)) ∂σ[n]) = 0 ∧
      becknerOnofriConst n *
        gjmsQuadraticForm n ((n : ℝ) / 2) (constHarmonicExpansion n c) = 0 := by
  constructor
  · rw [sphereMean_const, sub_self, Real.exp_zero, MeasureTheory.integral_const, smul_eq_mul,
      mul_one, toSphere_real_univ_eq_roundSphereVolume,
      inv_mul_cancel₀ (TauCeti.roundSphereVolume_pos n).ne', Real.log_one]
  · have hq : gjmsQuadraticForm n ((n : ℝ) / 2) (constHarmonicExpansion n c) = 0 := by
      rw [gjmsQuadraticForm_def, tsum_eq_single 0]
      · simp
      · intro l hl; cases l with
        | zero => exact absurd rfl hl
        | succ l => simp
    rw [hq, mul_zero]

end TauCeti.Sobolev
