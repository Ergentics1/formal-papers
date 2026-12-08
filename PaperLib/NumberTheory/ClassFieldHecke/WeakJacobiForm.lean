module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.NumberTheory.ModularForms.QExpansion

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.QPochhammer

/-!
# Weak Jacobi Forms

This module develops holomorphic weak Jacobi forms on $\mathbb{H} \times \mathbb{C}$
(`IsWeakJacobiFormZero`, `IsWeakJacobiForm`, `weakJacobiSubmodule`), establishes uniqueness of
Fourier expansions (`IsWeakJacobiExpansion.unique`, `weakJacobiCoeffMap`), and proves closure and
product-expansion properties for finite-support exponentially bounded Jacobi series
(`HasJacobiSeries`).
-/

public section

open Complex Filter Finset Topology
open UpperHalfPlane hiding I
open scoped BigOperators Manifold MatrixGroups ModularForm Real

local notation "𝕢" => Function.Periodic.qParam

namespace TauCeti

/-! ### 1. Weight-0 Weak Jacobi Forms and Expansions -/

/-- Convergent weak Jacobi Fourier expansion supported on $n \ge 0$. -/
def IsWeakJacobiExpansion (φ : ℍ → ℂ → ℂ) (c : ℕ → ℤ → ℂ) : Prop :=
  ∃ f : ℕ → ℂ → ℂ,
    (∀ (n : ℕ) (z : ℂ),
      HasSum (fun l : ℤ ↦ c n l * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * z))
        (f n z)) ∧
    ∀ (τ : ℍ) (z : ℂ), HasSum (fun n : ℕ ↦ f n z * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) (φ τ z)

@[simp, grind =] theorem isWeakJacobiExpansion_iff (φ : ℍ → ℂ → ℂ) (c : ℕ → ℤ → ℂ) :
    IsWeakJacobiExpansion φ c ↔ ∃ f : ℕ → ℂ → ℂ,
      (∀ (n : ℕ) (z : ℂ),
        HasSum (fun l : ℤ ↦ c n l * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * z))
          (f n z)) ∧
      ∀ (τ : ℍ) (z : ℂ), HasSum (fun n : ℕ ↦ f n z * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) (φ τ z) := Iff.rfl

/-- Constant functions admit a weak Jacobi Fourier expansion supported at $(0, 0)$. -/
theorem isWeakJacobiExpansion_const (a : ℂ) :
    IsWeakJacobiExpansion (fun _ _ ↦ a) (fun n l ↦ if n = 0 ∧ l = 0 then a else 0) := by
  refine ⟨fun n _ ↦ if n = 0 then a else 0, fun n z ↦ ?_, fun τ z ↦ ?_⟩
  · convert hasSum_single (f := fun l : ℤ ↦ (if n = 0 ∧ l = 0 then a else 0) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (l : ℂ) * z)) (0 : ℤ)
        (fun l hl ↦ by simp [hl]) using 1; simp
  · convert hasSum_single (f := fun n : ℕ ↦ (if n = 0 then a else 0) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n)
        0 (fun n hn ↦ by simp [hn]) using 1; simp

/-- Holomorphic weight-$0$, index-$m$ weak Jacobi forms on $\mathbb{H} \times \mathbb{C}$. -/
def IsWeakJacobiFormZero (m : ℕ) (φ : ℍ → ℂ → ℂ) : Prop :=
  (∀ z : ℂ, DifferentiableOn ℂ (fun τ : ℂ ↦ φ (UpperHalfPlane.ofComplex τ) z) {τ : ℂ | 0 < τ.im}) ∧
  (∀ τ : ℍ, Differentiable ℂ (φ τ)) ∧
  (∀ (γ : SL(2, ℤ)) (τ : ℍ) (z : ℂ),
    φ (γ • τ) (z / ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (γ 1 0 : ℂ) * z ^ 2 /
        ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) * φ τ z) ∧
  (∀ (lam mu : ℤ) (τ : ℍ) (z : ℂ),
    φ τ (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
        ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) * φ τ z) ∧
  ∃ c : ℕ → ℤ → ℂ, IsWeakJacobiExpansion φ c

@[simp, grind =] theorem isWeakJacobiFormZero_iff (m : ℕ) (φ : ℍ → ℂ → ℂ) :
    IsWeakJacobiFormZero m φ ↔
      (∀ z : ℂ, DifferentiableOn ℂ (fun τ : ℂ ↦ φ (UpperHalfPlane.ofComplex τ) z)
        {τ : ℂ | 0 < τ.im}) ∧ (∀ τ : ℍ, Differentiable ℂ (φ τ)) ∧
      (∀ (γ : SL(2, ℤ)) (τ : ℍ) (z : ℂ),
        φ (γ • τ) (z / ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (γ 1 0 : ℂ) * z ^ 2 /
            ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) * φ τ z) ∧
      (∀ (lam mu : ℤ) (τ : ℍ) (z : ℂ),
        φ τ (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) =
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
            ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) * φ τ z) ∧
      ∃ c : ℕ → ℤ → ℂ, IsWeakJacobiExpansion φ c := Iff.rfl

/-- The zero function is a weak Jacobi form of weight $0$ and index $m$. -/
theorem isWeakJacobiFormZero_zero (m : ℕ) : IsWeakJacobiFormZero m 0 :=
  ⟨fun _ ↦ differentiableOn_const 0, fun _ ↦ differentiable_const 0,
    fun _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp,
    ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ by simp [hasSum_zero], fun _ _ ↦ by simp [hasSum_zero]⟩⟩

/-- Closure of `IsWeakJacobiFormZero m` under pointwise addition. -/
theorem IsWeakJacobiFormZero.add {m : ℕ} {φ₁ φ₂ : ℍ → ℂ → ℂ}
    (h₁ : IsWeakJacobiFormZero m φ₁) (h₂ : IsWeakJacobiFormZero m φ₂) :
    IsWeakJacobiFormZero m (φ₁ + φ₂) := by
  obtain ⟨hτ₁, hz₁, hmod₁, hell₁, c₁, f₁, hf₁, hq₁⟩ := h₁
  obtain ⟨hτ₂, hz₂, hmod₂, hell₂, c₂, f₂, hf₂, hq₂⟩ := h₂
  refine ⟨fun z ↦ (hτ₁ z).add (hτ₂ z), fun τ ↦ (hz₁ τ).add (hz₂ τ),
    fun γ τ z ↦ by simp only [Pi.add_apply]; rw [hmod₁, hmod₂]; ring,
    fun lam mu τ z ↦ by simp only [Pi.add_apply]; rw [hell₁, hell₂]; ring,
    ⟨fun n l ↦ c₁ n l + c₂ n l, fun n z ↦ f₁ n z + f₂ n z,
      fun n z ↦ by simpa [add_mul] using (hf₁ n z).add (hf₂ n z),
      fun τ z ↦ by simpa [add_mul] using (hq₁ τ z).add (hq₂ τ z)⟩⟩

/-- Closure of `IsWeakJacobiFormZero m` under complex scalar multiplication. -/
theorem IsWeakJacobiFormZero.smul {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : IsWeakJacobiFormZero m φ) (a : ℂ) : IsWeakJacobiFormZero m (a • φ) := by
  obtain ⟨hτ, hz, hmod, hell, c, f, hf, hq⟩ := h
  refine ⟨fun z ↦ (hτ z).const_smul a, fun τ ↦ (hz τ).const_smul a,
    fun γ τ z ↦ by simp only [Pi.smul_apply, smul_eq_mul]; rw [hmod]; ring,
    fun lam mu τ z ↦ by simp only [Pi.smul_apply, smul_eq_mul]; rw [hell]; ring,
    ⟨fun n l ↦ a * c n l, fun n z ↦ a * f n z,
      fun n z ↦ by simpa [mul_assoc] using (hf n z).mul_left a,
      fun τ z ↦ by simpa [mul_assoc] using (hq τ z).mul_left a⟩⟩

/-- Concrete $\mathbb{C}$-vector space $J_{0,m}^{\mathrm{wk}}$ as a submodule of
$\mathbb{H} \to \mathbb{C} \to \mathbb{C}$. -/
def weakJacobiSubmodule (m : ℕ) : Submodule ℂ (ℍ → ℂ → ℂ) where
  carrier := {φ | IsWeakJacobiFormZero m φ}
  zero_mem' := isWeakJacobiFormZero_zero m
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' a _ h := h.smul a

@[simp, grind =] theorem coe_weakJacobiSubmodule (m : ℕ) :
    (weakJacobiSubmodule m : Set (ℍ → ℂ → ℂ)) = {φ | IsWeakJacobiFormZero m φ} := by rfl

@[simp, grind =] theorem mem_weakJacobiSubmodule_iff {m : ℕ} {φ : ℍ → ℂ → ℂ} :
    φ ∈ weakJacobiSubmodule m ↔ IsWeakJacobiFormZero m φ := by rfl

/-- Every constant function $\varphi(\tau, z) = a$ lies in $J_{0,0}^{\mathrm{wk}}$. -/
theorem isWeakJacobiFormZero_const_zero_index (a : ℂ) : IsWeakJacobiFormZero 0 (fun _ _ ↦ a) :=
  ⟨fun _ ↦ differentiableOn_const a, fun _ ↦ differentiable_const a,
    fun _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, ⟨_, isWeakJacobiExpansion_const a⟩⟩

/-- Positive `[Nontrivial]` witness for `IsWeakJacobiFormZero`. -/
theorem exists_nontrivial_isWeakJacobiFormZero :
    ∃ (φ₁ φ₂ : ℍ → ℂ → ℂ), φ₁ ≠ φ₂ ∧ IsWeakJacobiFormZero 0 φ₁ :=
  ⟨fun _ _ ↦ 1, 0, fun h ↦ one_ne_zero (congrFun (congrFun h UpperHalfPlane.I) 0),
    isWeakJacobiFormZero_const_zero_index 1⟩

/-- Negative witness: $\varphi(\tau, z) = z$ fails $\mathbb{Z}$-periodicity in $z$. -/
theorem exists_not_isWeakJacobiFormZero (m : ℕ) : ∃ φ : ℍ → ℂ → ℂ, ¬ IsWeakJacobiFormZero m φ :=
  ⟨fun _ z ↦ z, fun ⟨_, _, _, hell, _⟩ ↦ by have h01 := hell 0 1 UpperHalfPlane.I 0; simp at h01⟩

/-! ### 2. General Weight-`k` Weak Jacobi Forms and Uniqueness of Fourier Coefficients -/

/-- Holomorphic weak Jacobi forms of integer weight $k$ and index $m$. -/
def IsWeakJacobiForm (k : ℤ) (m : ℕ) (φ : ℍ → ℂ → ℂ) : Prop :=
  (∀ z : ℂ, DifferentiableOn ℂ (fun τ : ℂ ↦ φ (UpperHalfPlane.ofComplex τ) z) {τ : ℂ | 0 < τ.im}) ∧
  (∀ τ : ℍ, Differentiable ℂ (φ τ)) ∧
  (∀ (γ : SL(2, ℤ)) (τ : ℍ) (z : ℂ),
    φ (γ • τ) (z / ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) =
      ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) ^ k *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (γ 1 0 : ℂ) * z ^ 2 /
          ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ))) * φ τ z) ∧
  (∀ (lam mu : ℤ) (τ : ℍ) (z : ℂ),
    φ τ (z + (lam : ℂ) * (τ : ℂ) + (mu : ℂ)) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) *
        ((lam : ℂ) ^ 2 * (τ : ℂ) + 2 * (lam : ℂ) * z)) * φ τ z) ∧
  ∃ c : ℕ → ℤ → ℂ, IsWeakJacobiExpansion φ c

theorem isWeakJacobiForm_zero_iff (m : ℕ) (φ : ℍ → ℂ → ℂ) :
    IsWeakJacobiForm 0 m φ ↔ IsWeakJacobiFormZero m φ := by
  simp [IsWeakJacobiForm, IsWeakJacobiFormZero]

theorem IsWeakJacobiForm.add {k : ℤ} {m : ℕ} {φ₁ φ₂ : ℍ → ℂ → ℂ}
    (h₁ : IsWeakJacobiForm k m φ₁) (h₂ : IsWeakJacobiForm k m φ₂) :
    IsWeakJacobiForm k m (fun τ z ↦ φ₁ τ z + φ₂ τ z) := by
  obtain ⟨hτ₁, hz₁, hmod₁, hell₁, c₁, f₁, hf₁, hq₁⟩ := h₁
  obtain ⟨hτ₂, hz₂, hmod₂, hell₂, c₂, f₂, hf₂, hq₂⟩ := h₂
  refine ⟨fun z ↦ (hτ₁ z).add (hτ₂ z), fun τ ↦ (hz₁ τ).add (hz₂ τ),
    fun γ τ z ↦ by dsimp only; rw [hmod₁, hmod₂]; ring,
    fun lam mu τ z ↦ by dsimp only; rw [hell₁, hell₂]; ring,
    ⟨fun n l ↦ c₁ n l + c₂ n l, fun n z ↦ f₁ n z + f₂ n z,
      fun n z ↦ by simpa [add_mul] using (hf₁ n z).add (hf₂ n z),
      fun τ z ↦ by simpa [add_mul] using (hq₁ τ z).add (hq₂ τ z)⟩⟩

theorem IsWeakJacobiForm.smul {k : ℤ} {m : ℕ} {φ : ℍ → ℂ → ℂ}
    (h : IsWeakJacobiForm k m φ) (a : ℂ) :
    IsWeakJacobiForm k m (fun τ z ↦ a * φ τ z) := by
  obtain ⟨hτ, hz, hmod, hell, c, f, hf, hq⟩ := h
  refine ⟨fun z ↦ (hτ z).const_mul a, fun τ ↦ (hz τ).const_mul a,
    fun γ τ z ↦ by dsimp only; rw [hmod]; ring,
    fun lam mu τ z ↦ by dsimp only; rw [hell]; ring,
    ⟨fun n l ↦ a * c n l, fun n z ↦ a * f n z,
      fun n z ↦ by simpa [mul_assoc] using (hf n z).mul_left a,
      fun τ z ↦ by simpa [mul_assoc] using (hq τ z).mul_left a⟩⟩

theorem IsWeakJacobiForm.sub {k : ℤ} {m : ℕ} {φ₁ φ₂ : ℍ → ℂ → ℂ}
    (h₁ : IsWeakJacobiForm k m φ₁) (h₂ : IsWeakJacobiForm k m φ₂) :
    IsWeakJacobiForm k m (fun τ z ↦ φ₁ τ z - φ₂ τ z) := by
  simpa [sub_eq_add_neg] using h₁.add (h₂.smul (-1))

/-- Uniqueness of the `q`-expansion coefficients `f n z` for a convergent `q`-series on `ℍ`. -/
private lemma eq_of_hasSum_qParam {g : ℍ → ℂ} {a b : ℕ → ℂ}
    (ha : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) (g τ))
    (hb : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ b n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) (g τ)) :
    a = b := by
  suffices ∀ n, a n = b n from funext this
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hdiff : ∀ τ : ℍ,
        HasSum (fun k : ℕ ↦ (a (n + k) - b (n + k)) • 𝕢 (1 : ℝ) (τ : ℂ) ^ k) 0 := by
      intro τ
      have h0 : HasSum (fun m : ℕ ↦ (a m - b m) * 𝕢 (1 : ℝ) (τ : ℂ) ^ m) 0 := by
        simpa [sub_mul, sub_self] using (ha τ).sub (hb τ)
      have hshift := (hasSum_nat_add_iff' n).mpr h0
      have hfin : ∑ i ∈ Finset.range n, (a i - b i) * 𝕢 (1 : ℝ) (τ : ℂ) ^ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [ih i (Finset.mem_range.mp hi), sub_self, zero_mul]
      rw [hfin, sub_zero] at hshift
      have hqne : 𝕢 (1 : ℝ) (τ : ℂ) ^ n ≠ 0 := pow_ne_zero n (Function.Periodic.qParam_ne_zero _)
      have hdiv := hshift.div_const (𝕢 (1 : ℝ) (τ : ℂ) ^ n)
      rw [zero_div] at hdiv
      refine hdiv.congr_fun fun k ↦ ?_
      rw [smul_eq_mul, add_comm n k, pow_add, ← mul_assoc, mul_div_cancel_right₀ _ hqne]
    have hlim := UpperHalfPlane.tendsto_atImInfty_of_hasSum_qExpansion one_pos hdiff
    have h0 : (0 : ℂ) = a (n + 0) - b (n + 0) :=
      tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℂ))) hlim
    exact sub_eq_zero.mp h0.symm

/-- Uniqueness of the `y`-Fourier coefficients for an everywhere-convergent bilateral
exponential series `∑_{l : ℤ} c l * exp (2π i l z)`. -/
private lemma eq_of_hasSum_exp_int {f : ℂ → ℂ} {c₁ c₂ : ℤ → ℂ}
    (h₁ : ∀ z : ℂ, HasSum (fun l : ℤ ↦ c₁ l * exp (2 * π * I * (l : ℂ) * z)) (f z))
    (h₂ : ∀ z : ℂ, HasSum (fun l : ℤ ↦ c₂ l * exp (2 * π * I * (l : ℂ) * z)) (f z)) :
    c₁ = c₂ := by
  let d : ℤ → ℂ := fun l ↦ c₁ l - c₂ l
  have hd : ∀ z : ℂ, HasSum (fun l : ℤ ↦ d l * exp (2 * π * I * (l : ℂ) * z)) 0 := fun z ↦ by
    simpa [d, sub_mul, sub_self] using (h₁ z).sub (h₂ z)
  have hs_pos : Summable (fun n : ℕ ↦ ‖d (n : ℤ)‖) := by
    have hsum := ((hd (-I)).summable).comp_injective Int.ofNat_injective
    have hbd : ∀ᶠ n : ℕ in cofinite, ‖d (n : ℤ) * exp (2 * π * I * (n : ℂ) * (-I))‖ ≤ 1 := by
      have ht := hsum.tendsto_cofinite_zero.norm
      rw [norm_zero] at ht
      exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    refine Summable.of_norm_bounded_eventually (g := fun n : ℕ ↦ Real.exp (-(2 * π) * n)) ?_ ?_
    · have : (fun n : ℕ ↦ Real.exp (-(2 * π) * n)) = fun n : ℕ ↦ (Real.exp (-(2 * π))) ^ n := by
        ext n; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [this]
      exact summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
    · refine hbd.mono fun n hn ↦ ?_
      have hexp : ‖exp (2 * π * I * (n : ℂ) * (-I))‖ = Real.exp (2 * π * n) := by
        rw [Complex.norm_exp]
        congr 1
        have : 2 * (π : ℂ) * I * (n : ℂ) * (-I) = ((2 * π * n : ℝ) : ℂ) := by
          push_cast; linear_combination -2 * (π : ℂ) * (n : ℂ) * I_sq
        rw [this, Complex.ofReal_re]
      rw [norm_mul, hexp] at hn
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc ‖d (n : ℤ)‖ = ‖d (n : ℤ)‖ * Real.exp (2 * π * n) * Real.exp (-(2 * π) * n) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
        _ ≤ 1 * Real.exp (-(2 * π) * n) := by gcongr
        _ = Real.exp (-(2 * π) * n) := one_mul _
  have hs_neg : Summable (fun n : ℕ ↦ ‖d (-((n + 1 : ℕ) : ℤ))‖) := by
    have hinj : Function.Injective (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ)) := fun a b h ↦ by
      dsimp only at h; omega
    have hsum := ((hd I).summable).comp_injective hinj
    have hbd : ∀ᶠ n : ℕ in cofinite,
        ‖d (-((n + 1 : ℕ) : ℤ)) * exp (2 * π * I * (-((n + 1 : ℕ) : ℤ) : ℂ) * I)‖ ≤ 1 := by
      have ht := hsum.tendsto_cofinite_zero.norm
      rw [norm_zero] at ht
      exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ by
        simpa [Function.comp] using h.le
    refine Summable.of_norm_bounded_eventually
      (g := fun n : ℕ ↦ Real.exp (-(2 * π) * (n + 1))) ?_ ?_
    · have : (fun n : ℕ ↦ Real.exp (-(2 * π) * (n + 1))) =
          fun n : ℕ ↦ Real.exp (-(2 * π)) * (Real.exp (-(2 * π))) ^ n := by
        ext n; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      rw [this]
      exact (summable_geometric_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))).mul_left _
    · refine hbd.mono fun n hn ↦ ?_
      have hexp : ‖exp (2 * π * I * (-((n + 1 : ℕ) : ℤ) : ℂ) * I)‖ =
          Real.exp (2 * π * (n + 1)) := by
        rw [Complex.norm_exp]
        congr 1
        have : 2 * (π : ℂ) * I * (-((n + 1 : ℕ) : ℤ) : ℂ) * I =
            ((2 * π * (n + 1) : ℝ) : ℂ) := by
          push_cast; linear_combination -2 * (π : ℂ) * ((n : ℂ) + 1) * I_sq
        rw [this, Complex.ofReal_re]
      rw [norm_mul, hexp] at hn
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc ‖d (-((n + 1 : ℕ) : ℤ))‖
          = ‖d (-((n + 1 : ℕ) : ℤ))‖ * Real.exp (2 * π * (n + 1)) *
              Real.exp (-(2 * π) * (n + 1)) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
        _ ≤ 1 * Real.exp (-(2 * π) * (n + 1)) := by gcongr
        _ = Real.exp (-(2 * π) * (n + 1)) := one_mul _
  have hs_all : Summable (fun l : ℤ ↦ ‖d l‖) := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨hs_pos, ?_⟩
    rw [← summable_nat_add_iff 1]
    exact hs_neg.congr fun n ↦ by push_cast; rfl
  suffices ∀ k : ℤ, d k = 0 by
    funext k; exact sub_eq_zero.mp (this k)
  intro k
  have hterm_norm : ∀ (l : ℤ) (u : ℝ),
      ‖d l * exp (2 * π * I * ((l - k : ℤ) : ℂ) * (u : ℂ))‖ = ‖d l‖ := fun l u ↦ by
    rw [norm_mul, Complex.norm_exp]
    have hre : (2 * (π : ℂ) * I * ((l - k : ℤ) : ℂ) * (u : ℂ)).re = 0 := by
      have : 2 * (π : ℂ) * I * ((l - k : ℤ) : ℂ) * (u : ℂ) =
          (((2 * π * ((l - k : ℤ) : ℝ) * u : ℝ) : ℂ) * I) := by push_cast; ring
      rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [hre, Real.exp_zero, mul_one]
  have hsum_int : HasSum (fun l : ℤ ↦ ∫ u in (0 : ℝ)..1,
      d l * exp (2 * π * I * ((l - k : ℤ) : ℂ) * (u : ℂ))) 0 := by
    have h := intervalIntegral.hasSum_integral_of_dominated_convergence
      (a := (0 : ℝ)) (b := (1 : ℝ)) (μ := MeasureTheory.volume) (f := fun _ : ℝ ↦ (0 : ℂ))
      (fun l _ ↦ ‖d l‖)
      (fun l ↦ (by fun_prop : Continuous fun u : ℝ ↦
        d l * exp (2 * π * I * ((l - k : ℤ) : ℂ) * (u : ℂ))).aestronglyMeasurable)
      (fun l ↦ Filter.Eventually.of_forall fun u _ ↦ (hterm_norm l u).le)
      (Filter.Eventually.of_forall fun _ _ ↦ hs_all)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun u _ ↦ ?_)
    · simpa using h
    · have hu := (hd (u : ℂ)).mul_right (exp (2 * π * I * (-(k : ℤ) : ℂ) * (u : ℂ)))
      rw [zero_mul] at hu
      refine hu.congr_fun fun l ↦ ?_
      symm
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
  have horth : ∀ l : ℤ, (∫ u in (0 : ℝ)..1,
      d l * exp (2 * π * I * ((l - k : ℤ) : ℂ) * (u : ℂ))) = if l = k then d k else 0 := by
    intro l
    rw [intervalIntegral.integral_const_mul]
    by_cases hlk : l = k
    · subst hlk; simp
    · rw [ite_eq_right hlk]
      set c : ℂ := 2 * π * I * ((l - k : ℤ) : ℂ)
      have hc : c ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) ?_
        exact Int.cast_ne_zero.mpr (sub_ne_zero.mpr hlk)
      have hint : ∫ u in (0 : ℝ)..1, exp (c * (u : ℂ)) = 0 := by
        have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun t : ℝ ↦ exp (c * (t : ℂ)) / c) (exp (c * (u : ℂ))) u := fun u _ ↦ by
          have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c u := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
          have h2 := (Complex.hasDerivAt_exp (c * (u : ℂ))).comp u h1
          simpa [mul_div_cancel_right₀ _ hc] using h2.div_const c
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((by fun_prop : Continuous fun u : ℝ ↦ exp (c * (u : ℂ))).intervalIntegrable 0 1)]
        have hexp1 : exp c = 1 := by
          simp only [c]
          rw [show 2 * (π : ℂ) * I * ((l - k : ℤ) : ℂ) = ((l - k : ℤ) : ℂ) * (2 * π * I) by ring,
            Complex.exp_int_mul_two_pi_mul_I]
        simp [hexp1, div_eq_mul_inv]
      rw [hint, mul_zero]
  have hsingle : HasSum (fun l : ℤ ↦ if l = k then d k else 0) (d k) := by
    simpa using hasSum_ite_eq k (d k)
  exact hsingle.unique (hsum_int.congr_fun fun l ↦ (horth l).symm)

/-- Uniqueness of weak Jacobi expansion coefficients. -/
theorem IsWeakJacobiExpansion.unique {φ : ℍ → ℂ → ℂ} {c₁ c₂ : ℕ → ℤ → ℂ}
    (h₁ : IsWeakJacobiExpansion φ c₁) (h₂ : IsWeakJacobiExpansion φ c₂) :
    c₁ = c₂ := by
  obtain ⟨f₁, hf₁, hq₁⟩ := h₁
  obtain ⟨f₂, hf₂, hq₂⟩ := h₂
  have hf : ∀ n z, f₁ n z = f₂ n z := fun n z ↦
    congrFun (eq_of_hasSum_qParam (fun τ ↦ hq₁ τ z) (fun τ ↦ hq₂ τ z)) n
  funext n
  exact eq_of_hasSum_exp_int (hf₁ n) fun z ↦ (hf n z).symm ▸ hf₂ n z

/-- Canonical `ℂ`-linear Fourier coefficient map on `weakJacobiSubmodule m`. -/
noncomputable def weakJacobiCoeffMap (m : ℕ) : weakJacobiSubmodule m →ₗ[ℂ] (ℕ → ℤ → ℂ) where
  toFun φ := Classical.choose φ.2.2.2.2.2
  map_add' φ₁ φ₂ := by
    have h₁ : IsWeakJacobiExpansion φ₁.1 (Classical.choose φ₁.2.2.2.2.2) :=
      Classical.choose_spec φ₁.2.2.2.2.2
    have h₂ : IsWeakJacobiExpansion φ₂.1 (Classical.choose φ₂.2.2.2.2.2) :=
      Classical.choose_spec φ₂.2.2.2.2.2
    have hsum : IsWeakJacobiExpansion (φ₁ + φ₂).1
        (Classical.choose (φ₁ + φ₂).2.2.2.2.2) := Classical.choose_spec (φ₁ + φ₂).2.2.2.2.2
    obtain ⟨f₁, hf₁, hq₁⟩ := h₁
    obtain ⟨f₂, hf₂, hq₂⟩ := h₂
    have hsum' : IsWeakJacobiExpansion (φ₁ + φ₂).1
        (Classical.choose φ₁.2.2.2.2.2 + Classical.choose φ₂.2.2.2.2.2) :=
      ⟨fun n z ↦ f₁ n z + f₂ n z,
        fun n z ↦ by simpa [add_mul] using (hf₁ n z).add (hf₂ n z),
        fun τ z ↦ by simpa [add_mul] using (hq₁ τ z).add (hq₂ τ z)⟩
    exact hsum.unique hsum'
  map_smul' a φ := by
    have h : IsWeakJacobiExpansion φ.1 (Classical.choose φ.2.2.2.2.2) :=
      Classical.choose_spec φ.2.2.2.2.2
    have hsm : IsWeakJacobiExpansion (a • φ).1 (Classical.choose (a • φ).2.2.2.2.2) :=
      Classical.choose_spec (a • φ).2.2.2.2.2
    obtain ⟨f, hf, hq⟩ := h
    have hsm' : IsWeakJacobiExpansion (a • φ).1 (a • Classical.choose φ.2.2.2.2.2) :=
      ⟨fun n z ↦ a * f n z,
        fun n z ↦ by simpa [mul_assoc] using (hf n z).mul_left a,
        fun τ z ↦ by simpa [mul_assoc] using (hq τ z).mul_left a⟩
    exact hsm.unique hsm'

theorem isWeakJacobiExpansion_weakJacobiCoeffMap {m : ℕ} (φ : weakJacobiSubmodule m) :
    IsWeakJacobiExpansion φ.1 (weakJacobiCoeffMap m φ) :=
  Classical.choose_spec φ.2.2.2.2.2

/-- Any weak Jacobi expansion of `φ ∈ weakJacobiSubmodule m` agrees with `weakJacobiCoeffMap`. -/
theorem weakJacobiCoeffMap_eq {m : ℕ} (φ : weakJacobiSubmodule m) {c : ℕ → ℤ → ℂ}
    (hc : IsWeakJacobiExpansion φ.1 c) :
    weakJacobiCoeffMap m φ = c :=
  (isWeakJacobiExpansion_weakJacobiCoeffMap φ).unique hc

/-! ### 3. Finite-Support Exponentially Bounded Jacobi Series -/

/-- A function `φ : ℍ → ℂ → ℂ` has a *nice* weak Jacobi series with coefficients `c` if each
`q^n`-coefficient is a finite Laurent polynomial in `y = e^{2π i z}`, its `ℓ¹`-norms grow at most
exponentially in `n`, and the `q`-series converges to `φ τ z` everywhere on `ℍ × ℂ`. -/
def HasJacobiSeries (φ : ℍ → ℂ → ℂ) (c : ℕ → ℤ → ℂ) : Prop :=
  (∃ B : ℕ → ℕ, (∀ n l, B n < l.natAbs → c n l = 0) ∧
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧
      ∀ n : ℕ, ∑ l ∈ Finset.Icc (-(B n : ℤ)) (B n : ℤ), ‖c n l‖ ≤ C * R ^ n) ∧
  ∀ (τ : ℍ) (z : ℂ),
    HasSum (fun n : ℕ ↦
      (∑' l : ℤ, c n l * exp (2 * π * I * (l : ℂ) * z)) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) (φ τ z)

private lemma hasSum_exp_of_finite_support {B : ℕ} {a : ℤ → ℂ}
    (hB : ∀ l : ℤ, B < l.natAbs → a l = 0) (z : ℂ) :
    HasSum (fun l : ℤ ↦ a l * exp (2 * π * I * (l : ℂ) * z))
      (∑ l ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), a l * exp (2 * π * I * (l : ℂ) * z)) := by
  refine hasSum_sum_of_ne_finset_zero fun l hl ↦ ?_
  have hlt : B < l.natAbs := by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hl
    omega
  rw [hB l hlt, zero_mul]

theorem HasJacobiSeries.isWeakJacobiExpansion {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ}
    (h : HasJacobiSeries φ c) : IsWeakJacobiExpansion φ c := by
  obtain ⟨⟨B, hB, _⟩, hq⟩ := h
  refine ⟨fun n z ↦ ∑' l : ℤ, c n l * exp (2 * π * I * (l : ℂ) * z), fun n z ↦ ?_, hq⟩
  dsimp only
  have hs := hasSum_exp_of_finite_support (hB n) z
  rwa [hs.tsum_eq]

private lemma summable_norm_qSeries {g : ℍ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n) (g τ)) (τ : ℍ) :
    Summable fun n : ℕ ↦ ‖a n * 𝕢 (1 : ℝ) (τ : ℂ) ^ n‖ := by
  let τ' : ℍ := ⟨(τ : ℂ) / 2, by simp [UpperHalfPlane.im_pos]⟩
  have hqsq : 𝕢 (1 : ℝ) (τ : ℂ) = 𝕢 (1 : ℝ) (τ' : ℂ) ^ 2 := by
    simp only [Function.Periodic.qParam, τ', Complex.ofReal_one, div_one, sq, ← Complex.exp_add]
    congr 1; ring
  have hlt : ‖𝕢 (1 : ℝ) (τ' : ℂ)‖ < 1 := by
    simpa [Function.Periodic.qParam] using UpperHalfPlane.norm_exp_two_pi_I_lt_one τ'
  have hbd : ∀ᶠ n : ℕ in cofinite, ‖a n * 𝕢 (1 : ℝ) (τ' : ℂ) ^ n‖ ≤ 1 := by
    have ht := (ha τ').summable.tendsto_cofinite_zero.norm
    rw [norm_zero] at ht
    exact (ht.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  refine Summable.of_norm_bounded_eventually (g := fun n : ℕ ↦ ‖𝕢 (1 : ℝ) (τ' : ℂ)‖ ^ n)
    (summable_geometric_of_lt_one (norm_nonneg _) hlt) (hbd.mono fun n hn ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), hqsq, ← pow_mul, mul_comm 2 n, pow_mul, sq,
    ← mul_assoc, norm_mul, norm_pow]
  calc ‖a n * 𝕢 (1 : ℝ) (τ' : ℂ) ^ n‖ * ‖𝕢 (1 : ℝ) (τ' : ℂ)‖ ^ n
      ≤ 1 * ‖𝕢 (1 : ℝ) (τ' : ℂ)‖ ^ n := by gcongr
    _ = ‖𝕢 (1 : ℝ) (τ' : ℂ)‖ ^ n := one_mul _

theorem HasJacobiSeries.add {φ₁ φ₂ : ℍ → ℂ → ℂ} {c₁ c₂ : ℕ → ℤ → ℂ}
    (h₁ : HasJacobiSeries φ₁ c₁) (h₂ : HasJacobiSeries φ₂ c₂) :
    HasJacobiSeries (fun τ z ↦ φ₁ τ z + φ₂ τ z) (fun n l ↦ c₁ n l + c₂ n l) := by
  obtain ⟨⟨B₁, hB₁, C₁, R₁, hC₁, hR₁, hbd₁⟩, hq₁⟩ := h₁
  obtain ⟨⟨B₂, hB₂, C₂, R₂, hC₂, hR₂, hbd₂⟩, hq₂⟩ := h₂
  refine ⟨⟨fun n ↦ max (B₁ n) (B₂ n), fun n l hl ↦ ?_, C₁ + C₂, max R₁ R₂,
    add_nonneg hC₁ hC₂, le_max_of_le_left hR₁, fun n ↦ ?_⟩, fun τ z ↦ ?_⟩
  · dsimp only at hl ⊢
    rw [hB₁ n l (lt_of_le_of_lt (le_max_left _ _) hl),
      hB₂ n l (lt_of_le_of_lt (le_max_right _ _) hl), add_zero]
  · set B := max (B₁ n) (B₂ n)
    have hsub₁ : Finset.Icc (-(B₁ n : ℤ)) (B₁ n : ℤ) ⊆ Finset.Icc (-(B : ℤ)) (B : ℤ) :=
      Finset.Icc_subset_Icc (by omega) (by omega)
    have hsub₂ : Finset.Icc (-(B₂ n : ℤ)) (B₂ n : ℤ) ⊆ Finset.Icc (-(B : ℤ)) (B : ℤ) :=
      Finset.Icc_subset_Icc (by omega) (by omega)
    have hs₁ : ∑ l ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), ‖c₁ n l‖ =
        ∑ l ∈ Finset.Icc (-(B₁ n : ℤ)) (B₁ n : ℤ), ‖c₁ n l‖ :=
      (Finset.sum_subset hsub₁ fun l _ hl ↦ by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hl
        rw [hB₁ n l (by omega), norm_zero]).symm
    have hs₂ : ∑ l ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), ‖c₂ n l‖ =
        ∑ l ∈ Finset.Icc (-(B₂ n : ℤ)) (B₂ n : ℤ), ‖c₂ n l‖ :=
      (Finset.sum_subset hsub₂ fun l _ hl ↦ by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hl
        rw [hB₂ n l (by omega), norm_zero]).symm
    calc ∑ l ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), ‖c₁ n l + c₂ n l‖
        ≤ ∑ l ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (‖c₁ n l‖ + ‖c₂ n l‖) :=
          Finset.sum_le_sum fun _ _ ↦ norm_add_le _ _
      _ = ∑ l ∈ Finset.Icc (-(B₁ n : ℤ)) (B₁ n : ℤ), ‖c₁ n l‖ +
          ∑ l ∈ Finset.Icc (-(B₂ n : ℤ)) (B₂ n : ℤ), ‖c₂ n l‖ := by
          rw [Finset.sum_add_distrib, hs₁, hs₂]
      _ ≤ C₁ * R₁ ^ n + C₂ * R₂ ^ n := add_le_add (hbd₁ n) (hbd₂ n)
      _ ≤ C₁ * (max R₁ R₂) ^ n + C₂ * (max R₁ R₂) ^ n := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = (C₁ + C₂) * (max R₁ R₂) ^ n := by ring
  · have h := (hq₁ τ z).add (hq₂ τ z)
    refine h.congr_fun fun n ↦ ?_
    have hs₁ := hasSum_exp_of_finite_support (hB₁ n) z
    have hs₂ := hasSum_exp_of_finite_support (hB₂ n) z
    rw [← add_mul, ← (hs₁.summable.tsum_add hs₂.summable)]
    congr 1; exact tsum_congr fun l ↦ by ring

theorem HasJacobiSeries.const_mul {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ}
    (h : HasJacobiSeries φ c) (a : ℂ) :
    HasJacobiSeries (fun τ z ↦ a * φ τ z) (fun n l ↦ a * c n l) := by
  obtain ⟨⟨B, hB, C, R, hC, hR, hbd⟩, hq⟩ := h
  refine ⟨⟨B, fun n l hl ↦ by dsimp only; rw [hB n l hl, mul_zero], ‖a‖ * C, R,
    mul_nonneg (norm_nonneg a) hC, hR, fun n ↦ ?_⟩, fun τ z ↦ ?_⟩
  · simp_rw [norm_mul, ← Finset.mul_sum]
    calc ‖a‖ * ∑ l ∈ Finset.Icc (-(B n : ℤ)) (B n : ℤ), ‖c n l‖
        ≤ ‖a‖ * (C * R ^ n) := mul_le_mul_of_nonneg_left (hbd n) (norm_nonneg a)
      _ = (‖a‖ * C) * R ^ n := by ring
  · refine ((hq τ z).mul_left a).congr_fun fun n ↦ ?_
    rw [← mul_assoc, ← tsum_mul_left]
    congr 1; exact tsum_congr fun l ↦ by ring

theorem HasJacobiSeries.mul {φ₁ φ₂ : ℍ → ℂ → ℂ} {c₁ c₂ : ℕ → ℤ → ℂ}
    (h₁ : HasJacobiSeries φ₁ c₁) (h₂ : HasJacobiSeries φ₂ c₂) :
    ∃ c : ℕ → ℤ → ℂ, HasJacobiSeries (fun τ z ↦ φ₁ τ z * φ₂ τ z) c := by
  obtain ⟨⟨B₁, hB₁, C₁, R₁, hC₁, hR₁, hbd₁⟩, hq₁⟩ := h₁
  obtain ⟨⟨B₂, hB₂, C₂, R₂, hC₂, hR₂, hbd₂⟩, hq₂⟩ := h₂
  let M₁ : ℕ → ℕ := fun n ↦ (Finset.range (n + 1)).sup B₁
  let M₂ : ℕ → ℕ := fun n ↦ (Finset.range (n + 1)).sup B₂
  let B : ℕ → ℕ := fun n ↦ M₁ n + M₂ n
  let c : ℕ → ℤ → ℂ := fun n l ↦
    ∑ k ∈ Finset.range (n + 1),
      ∑ j ∈ Finset.Icc (-(B₁ k : ℤ)) (B₁ k : ℤ), c₁ k j * c₂ (n - k) (l - j)
  have hsupp : ∀ n l, B n < l.natAbs → c n l = 0 := by
    intro n l hl
    refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hnk : n - k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hB₁k : B₁ k ≤ M₁ n := Finset.le_sup (f := B₁) hk
    have hB₂nk : B₂ (n - k) ≤ M₂ n := Finset.le_sup (f := B₂) hnk
    have hj' : j.natAbs ≤ B₁ k := by
      rw [Finset.mem_Icc] at hj; omega
    have hlj : B₂ (n - k) < (l - j).natAbs := by
      have hBn : B n = M₁ n + M₂ n := rfl
      omega
    rw [hB₂ (n - k) (l - j) hlj, mul_zero]
  refine ⟨c, ⟨B, hsupp, C₁ * C₂, 2 * max R₁ R₂, mul_nonneg hC₁ hC₂,
    by linarith [le_max_left R₁ R₂], fun n ↦ ?_⟩, fun τ z ↦ ?_⟩
  · set R := max R₁ R₂
    have hR1 : R₁ ≤ R := le_max_left _ _
    have hR2 : R₂ ≤ R := le_max_right _ _
    have hR0 : 0 ≤ R := by linarith
    have hstep : ∀ k ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.Icc (-(B n : ℤ)) (B n : ℤ),
          ‖∑ j ∈ Finset.Icc (-(B₁ k : ℤ)) (B₁ k : ℤ), c₁ k j * c₂ (n - k) (l - j)‖ ≤
        (C₁ * R ^ k) * (C₂ * R ^ (n - k)) := by
      intro k hk
      have hnk : n - k ∈ Finset.range (n + 1) :=
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
      have hB₁k : B₁ k ≤ M₁ n := Finset.le_sup (f := B₁) hk
      have hB₂nk : B₂ (n - k) ≤ M₂ n := Finset.le_sup (f := B₂) hnk
      calc ∑ l ∈ Finset.Icc (-(B n : ℤ)) (B n : ℤ),
            ‖∑ j ∈ Finset.Icc (-(B₁ k : ℤ)) (B₁ k : ℤ), c₁ k j * c₂ (n - k) (l - j)‖
          ≤ ∑ l ∈ Finset.Icc (-(B n : ℤ)) (B n : ℤ),
              ∑ j ∈ Finset.Icc (-(B₁ k : ℤ)) (B₁ k : ℤ), ‖c₁ k j‖ * ‖c₂ (n - k) (l - j)‖ := by
            refine Finset.sum_le_sum fun l _ ↦ (norm_sum_le _ _).trans ?_
            exact Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le
        _ = ∑ j ∈ Finset.Icc (-(B₁ k : ℤ)) (B₁ k : ℤ),
              ‖c₁ k j‖ * ∑ l ∈ Finset.Icc (-(B n : ℤ)) (B n : ℤ), ‖c₂ (n - k) (l - j)‖ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
        _ ≤ ∑ j ∈ Finset.Icc (-(B₁ k : ℤ)) (B₁ k : ℤ),
              ‖c₁ k j‖ * (∑ r ∈ Finset.Icc (-(B₂ (n - k) : ℤ)) (B₂ (n - k) : ℤ),
                ‖c₂ (n - k) r‖) := by
            refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [← Finset.sum_image (f := fun r ↦ ‖c₂ (n - k) r‖) (g := fun l ↦ l - j)
              (fun a _ b _ h ↦ sub_left_injective h)]
            have hsub : (Finset.Icc (-(B n : ℤ)) (B n : ℤ)).image (fun l ↦ l - j) ∩
                Finset.Icc (-(B₂ (n - k) : ℤ)) (B₂ (n - k) : ℤ) ⊆
                Finset.Icc (-(B₂ (n - k) : ℤ)) (B₂ (n - k) : ℤ) := Finset.inter_subset_right
            calc ∑ r ∈ (Finset.Icc (-(B n : ℤ)) (B n : ℤ)).image (fun l ↦ l - j), ‖c₂ (n - k) r‖
                = ∑ r ∈ (Finset.Icc (-(B n : ℤ)) (B n : ℤ)).image (fun l ↦ l - j) ∩
                    Finset.Icc (-(B₂ (n - k) : ℤ)) (B₂ (n - k) : ℤ), ‖c₂ (n - k) r‖ := by
                  symm
                  refine Finset.sum_subset Finset.inter_subset_left fun r hr hnot ↦ ?_
                  have hr' : r ∉ Finset.Icc (-(B₂ (n - k) : ℤ)) (B₂ (n - k) : ℤ) := fun hm ↦
                    hnot (Finset.mem_inter.mpr ⟨hr, hm⟩)
                  simp only [Finset.mem_Icc, not_and_or, not_le] at hr'
                  rw [hB₂ (n - k) r (by omega), norm_zero]
              _ ≤ ∑ r ∈ Finset.Icc (-(B₂ (n - k) : ℤ)) (B₂ (n - k) : ℤ), ‖c₂ (n - k) r‖ :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
        _ = (∑ j ∈ Finset.Icc (-(B₁ k : ℤ)) (B₁ k : ℤ), ‖c₁ k j‖) *
              (∑ r ∈ Finset.Icc (-(B₂ (n - k) : ℤ)) (B₂ (n - k) : ℤ), ‖c₂ (n - k) r‖) := by
            rw [← Finset.sum_mul]
        _ ≤ (C₁ * R₁ ^ k) * (C₂ * R₂ ^ (n - k)) :=
            mul_le_mul (hbd₁ k) (hbd₂ (n - k))
              (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
              (mul_nonneg hC₁ (pow_nonneg (by linarith) _))
        _ ≤ (C₁ * R ^ k) * (C₂ * R ^ (n - k)) := by gcongr
    have hpow : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))
    calc ∑ l ∈ Finset.Icc (-(B n : ℤ)) (B n : ℤ), ‖c n l‖
        ≤ ∑ l ∈ Finset.Icc (-(B n : ℤ)) (B n : ℤ), ∑ k ∈ Finset.range (n + 1),
            ‖∑ j ∈ Finset.Icc (-(B₁ k : ℤ)) (B₁ k : ℤ), c₁ k j * c₂ (n - k) (l - j)‖ :=
          Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.Icc (-(B n : ℤ)) (B n : ℤ),
            ‖∑ j ∈ Finset.Icc (-(B₁ k : ℤ)) (B₁ k : ℤ), c₁ k j * c₂ (n - k) (l - j)‖ :=
          Finset.sum_comm
      _ ≤ ∑ k ∈ Finset.range (n + 1), (C₁ * R ^ k) * (C₂ * R ^ (n - k)) :=
          Finset.sum_le_sum hstep
      _ = ∑ k ∈ Finset.range (n + 1), (C₁ * C₂) * R ^ n := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          calc (C₁ * R ^ k) * (C₂ * R ^ (n - k))
              = (C₁ * C₂) * (R ^ k * R ^ (n - k)) := by ring
            _ = (C₁ * C₂) * R ^ n := by rw [← pow_add, Nat.add_sub_cancel' hk']
      _ = ((n + 1 : ℕ) : ℝ) * ((C₁ * C₂) * R ^ n) := by simp
      _ ≤ (2 : ℝ) ^ n * ((C₁ * C₂) * R ^ n) := by gcongr
      _ = (C₁ * C₂) * (2 * R) ^ n := by rw [mul_pow]; ring
  · have hs₁ := summable_norm_qSeries (fun τ' ↦ hq₁ τ' z) τ
    have hs₂ := summable_norm_qSeries (fun τ' ↦ hq₂ τ' z) τ
    have hprod := hasSum_sum_range_mul_of_summable_norm hs₁ hs₂
    rw [(hq₁ τ z).tsum_eq, (hq₂ τ z).tsum_eq] at hprod
    refine hprod.congr_fun fun n ↦ ?_
    have hsum_c : (∑' l : ℤ, c n l * exp (2 * π * I * (l : ℂ) * z)) =
        ∑ k ∈ Finset.range (n + 1),
          (∑' j : ℤ, c₁ k j * exp (2 * π * I * (j : ℂ) * z)) *
          (∑' r : ℤ, c₂ (n - k) r * exp (2 * π * I * (r : ℂ) * z)) := by
      rw [(hasSum_exp_of_finite_support (hsupp n) z).tsum_eq]
      simp_rw [c, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hnk : n - k ∈ Finset.range (n + 1) :=
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
      have hB₁k : B₁ k ≤ M₁ n := Finset.le_sup (f := B₁) hk
      have hB₂nk : B₂ (n - k) ≤ M₂ n := Finset.le_sup (f := B₂) hnk
      rw [(hasSum_exp_of_finite_support (hB₁ k) z).tsum_eq,
        (hasSum_exp_of_finite_support (hB₂ (n - k)) z).tsum_eq, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mul_sum]
      have hj' : j.natAbs ≤ B₁ k := by rw [Finset.mem_Icc] at hj; omega
      have hsub : (Finset.Icc (-(B₂ (n - k) : ℤ)) (B₂ (n - k) : ℤ)).image (fun r ↦ r + j) ⊆
          Finset.Icc (-(B n : ℤ)) (B n : ℤ) := by
        intro l hl
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hl
        simp only [Finset.mem_Icc] at hr ⊢
        have hBn : B n = M₁ n + M₂ n := rfl
        omega
      rw [← Finset.sum_subset hsub (fun l _ hl ↦ ?_),
        Finset.sum_image (fun a _ b _ h ↦ add_right_cancel h)]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hexp : exp (2 * π * I * ((r + j : ℤ) : ℂ) * z) =
            exp (2 * π * I * (j : ℂ) * z) * exp (2 * π * I * (r : ℂ) * z) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [add_sub_cancel_right, hexp]; ring
      · have hlj : B₂ (n - k) < (l - j).natAbs := by
          by_contra hle
          push Not at hle
          apply hl
          exact Finset.mem_image.mpr ⟨l - j, Finset.mem_Icc.mpr (by omega), sub_add_cancel l j⟩
        rw [hB₂ (n - k) (l - j) hlj, mul_zero, zero_mul]
    rw [hsum_c, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc (∑' j : ℤ, c₁ k j * exp (2 * π * I * (j : ℂ) * z)) *
            (∑' r : ℤ, c₂ (n - k) r * exp (2 * π * I * (r : ℂ) * z)) *
            𝕢 (1 : ℝ) (τ : ℂ) ^ n
        = (∑' j : ℤ, c₁ k j * exp (2 * π * I * (j : ℂ) * z)) * 𝕢 (1 : ℝ) (τ : ℂ) ^ k *
          ((∑' r : ℤ, c₂ (n - k) r * exp (2 * π * I * (r : ℂ) * z)) *
            𝕢 (1 : ℝ) (τ : ℂ) ^ (n - k)) := by
          rw [show 𝕢 (1 : ℝ) (τ : ℂ) ^ n = 𝕢 (1 : ℝ) (τ : ℂ) ^ k * 𝕢 (1 : ℝ) (τ : ℂ) ^ (n - k) by
            rw [← pow_add, Nat.add_sub_cancel' hk']]
          ring

theorem HasJacobiSeries.const (a : ℂ) :
    HasJacobiSeries (fun _ _ ↦ a) (fun n l ↦ if n = 0 ∧ l = 0 then a else 0) := by
  refine ⟨⟨fun _ ↦ 0, fun n l hl ↦ by dsimp only at hl ⊢; simp [show l ≠ 0 by omega], ‖a‖, 1,
    norm_nonneg a, le_rfl, fun n ↦ ?_⟩, fun τ z ↦ ?_⟩
  · simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, one_pow, mul_one]
    split_ifs <;> simp
  · have hsingle : HasSum (fun n : ℕ ↦
        (∑' l : ℤ, (if n = 0 ∧ l = 0 then a else 0) * exp (2 * π * I * (l : ℂ) * z)) *
          𝕢 (1 : ℝ) (τ : ℂ) ^ n)
        ((∑' l : ℤ, (if (0 : ℕ) = 0 ∧ l = 0 then a else 0) * exp (2 * π * I * (l : ℂ) * z)) *
          𝕢 (1 : ℝ) (τ : ℂ) ^ 0) :=
      hasSum_single 0 fun n hn ↦ by simp [hn]
    have h0 : (∑' l : ℤ, (if (0 : ℕ) = 0 ∧ l = 0 then a else 0) *
        exp (2 * π * I * (l : ℂ) * z)) * 𝕢 (1 : ℝ) (τ : ℂ) ^ 0 = a := by
      have : (fun l : ℤ ↦ (if (0 : ℕ) = 0 ∧ l = 0 then a else 0) *
          exp (2 * π * I * (l : ℂ) * z)) = fun l : ℤ ↦ if l = 0 then a else 0 := by
        ext l; by_cases h : l = 0 <;> simp [h]
      rw [this, tsum_ite_eq, pow_zero, mul_one]
    rwa [h0] at hsingle

theorem HasJacobiSeries.pow {φ : ℍ → ℂ → ℂ} {c : ℕ → ℤ → ℂ}
    (h : HasJacobiSeries φ c) (k : ℕ) :
    ∃ c' : ℕ → ℤ → ℂ, HasJacobiSeries (fun τ z ↦ φ τ z ^ k) c' := by
  induction k with
  | zero => exact ⟨_, by simpa using HasJacobiSeries.const 1⟩
  | succ k ih =>
    obtain ⟨ck, hck⟩ := ih
    obtain ⟨c', hc'⟩ := hck.mul h
    exact ⟨c', by simpa [pow_succ] using hc'⟩

theorem HasJacobiSeries.exp_int (m : ℤ) :
    HasJacobiSeries (fun _ z ↦ exp (2 * π * I * (m : ℂ) * z))
      (fun n l ↦ if n = 0 ∧ l = m then 1 else 0) := by
  refine ⟨⟨fun _ ↦ m.natAbs, fun n l hl ↦ by
      dsimp only at hl ⊢; simp [show l ≠ m by omega],
    1, 1, zero_le_one, le_rfl, fun n ↦ ?_⟩, fun τ z ↦ ?_⟩
  · simp only [one_pow, mul_one]
    by_cases hn : n = 0
    · subst hn
      have hm : m ∈ Finset.Icc (-(m.natAbs : ℤ)) (m.natAbs : ℤ) := Finset.mem_Icc.mpr (by omega)
      have hsum : ∑ l ∈ Finset.Icc (-(m.natAbs : ℤ)) (m.natAbs : ℤ),
          ‖(if (0 : ℕ) = 0 ∧ l = m then (1 : ℂ) else 0)‖ = 1 := by
        trans ∑ l ∈ Finset.Icc (-(m.natAbs : ℤ)) (m.natAbs : ℤ), (if l = m then (1 : ℝ) else 0)
        · exact Finset.sum_congr rfl fun l _ ↦ by by_cases h : l = m <;> simp [h]
        · rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ (h hm).elim)]
      exact hsum.le
    · simp [hn]
  · have hsingle : HasSum (fun n : ℕ ↦
        (∑' l : ℤ, (if n = 0 ∧ l = m then (1 : ℂ) else 0) * exp (2 * π * I * (l : ℂ) * z)) *
          𝕢 (1 : ℝ) (τ : ℂ) ^ n)
        ((∑' l : ℤ, (if (0 : ℕ) = 0 ∧ l = m then (1 : ℂ) else 0) * exp (2 * π * I * (l : ℂ) * z)) *
          𝕢 (1 : ℝ) (τ : ℂ) ^ 0) :=
      hasSum_single 0 fun n hn ↦ by simp [hn]
    have h0 : (∑' l : ℤ, (if (0 : ℕ) = 0 ∧ l = m then (1 : ℂ) else 0) *
        exp (2 * π * I * (l : ℂ) * z)) * 𝕢 (1 : ℝ) (τ : ℂ) ^ 0 =
        exp (2 * π * I * (m : ℂ) * z) := by
      have : (fun l : ℤ ↦ (if (0 : ℕ) = 0 ∧ l = m then (1 : ℂ) else 0) *
          exp (2 * π * I * (l : ℂ) * z)) =
          fun l : ℤ ↦ if l = m then exp (2 * π * I * (m : ℂ) * z) else 0 := by
        ext l; by_cases h : l = m <;> simp [h]
      rw [this, tsum_ite_eq, pow_zero, mul_one]
    rwa [h0] at hsingle

section Taylor
open scoped Nat

/-- Any function `g : ℂ → ℂ` holomorphic on the open unit disk `Metric.ball 0 1` yields a
`z`-independent `HasJacobiSeries` when composed with `q = 𝕢 1 τ`. -/
theorem hasJacobiSeries_of_differentiableOn_ball {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    ∃ a : ℕ → ℂ, a 0 = g 0 ∧
      HasJacobiSeries (fun τ _ ↦ g (𝕢 (1 : ℝ) (τ : ℂ)))
        (fun n l ↦ if l = 0 then a n else 0) := by
  let a : ℕ → ℂ := fun n ↦ (n ! : ℂ)⁻¹ * iteratedDeriv n g 0
  have hsum : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ a n * q ^ n) (g q) := fun q hq ↦ by
    have h := Complex.hasSum_taylorSeries_on_ball hg (mem_ball_zero_iff.mpr hq)
    refine h.congr_fun fun n ↦ ?_
    simp only [a, sub_zero, smul_eq_mul]; ring
  have hhalf : Summable fun n : ℕ ↦ a n * (1 / 2 : ℂ) ^ n :=
    (hsum (1 / 2) (by norm_num)).summable
  have ht := hhalf.tendsto_cofinite_zero.norm
  rw [norm_zero, Nat.cofinite_eq_atTop] at ht
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
  let C : ℝ := max 1 (∑ k ∈ Finset.range N, ‖a k‖ * (1 / 2 : ℝ) ^ k)
  have hC : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  refine ⟨a, by simp [a], ⟨fun _ ↦ 0, fun n l hl ↦ by
      dsimp only at hl ⊢; simp [show l ≠ 0 by omega],
    C, 2, hC, by norm_num, fun n ↦ ?_⟩, fun τ z ↦ ?_⟩
  · simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, ite_true]
    have hbound : ‖a n‖ * (1 / 2 : ℝ) ^ n ≤ C := by
      by_cases hn : N ≤ n
      · have h1 := (hN n hn).le
        rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at h1
        exact h1.trans (le_max_left _ _)
      · exact (Finset.single_le_sum (fun k _ ↦ mul_nonneg (norm_nonneg _) (by positivity))
          (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)
    calc ‖a n‖ = (‖a n‖ * (1 / 2 : ℝ) ^ n) * (2 : ℝ) ^ n := by
          rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ C * (2 : ℝ) ^ n := by gcongr
  · have hq : ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < 1 := by
      simpa [Function.Periodic.qParam] using UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
    refine (hsum _ hq).congr_fun fun n ↦ ?_
    have : (fun l : ℤ ↦ (if l = 0 then a n else 0) * exp (2 * π * I * (l : ℂ) * z)) =
        fun l : ℤ ↦ if l = 0 then a n else 0 := by
      ext l; split_ifs with h <;> simp [h]
    rw [this, tsum_ite_eq]

/-- If `T : ℂ → ℂ` is holomorphic on `ball 0 1`, `T 0 = 1`, and `‖T q - 1‖ ≤ K * ‖q‖ ^ (N + 1)`
near `0`, then `iteratedDeriv k (fun q ↦ T q - 1) 0 = 0` for all `k ≤ N`. -/
private lemma iteratedDeriv_sub_one_eq_zero_of_bound {T : ℂ → ℂ} {N : ℕ} {K : ℝ}
    (hT : DifferentiableOn ℂ T (Metric.ball 0 1)) (h0 : T 0 = 1)
    (hbd : ∀ᶠ q in 𝓝 (0 : ℂ), ‖T q - 1‖ ≤ K * ‖q‖ ^ (N + 1)) :
    ∀ k ≤ N, iteratedDeriv k (fun q ↦ T q - 1) 0 = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [h0]
    by_contra hne
    have hdiff : DifferentiableOn ℂ (fun q ↦ T q - 1) (Metric.ball 0 1) :=
      hT.sub (differentiableOn_const 1)
    -- Express `(T q - 1) / q ^ k → (k ! : ℂ)⁻¹ * iteratedDeriv k (T - 1) 0` as `q → 0`.
    have htsum : ∀ q ∈ Metric.ball (0 : ℂ) (1 / 2),
        T q - 1 = q ^ k * ∑' m : ℕ, ((k + m)! : ℂ)⁻¹ * iteratedDeriv (k + m) (fun q ↦ T q - 1) 0 *
          q ^ m := by
      intro q hq
      have hball : q ∈ Metric.ball (0 : ℂ) 1 :=
        Metric.ball_subset_ball (by norm_num) hq
      have hs := Complex.hasSum_taylorSeries_on_ball hdiff hball
      have hshift := (hasSum_nat_add_iff' k).mpr hs
      have hfin : ∑ j ∈ Finset.range k,
          (j ! : ℂ)⁻¹ • (q - 0) ^ j • iteratedDeriv j (fun q ↦ T q - 1) 0 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj' : j < k := Finset.mem_range.mp hj
          rw [ih j hj' (by omega), smul_zero, smul_zero]
      rw [hfin] at hshift
      simp only [sub_zero] at hshift
      have hfac : HasSum (fun m : ℕ ↦ q ^ k *
          (((k + m)! : ℂ)⁻¹ * iteratedDeriv (k + m) (fun q ↦ T q - 1) 0 * q ^ m)) (T q - 1) := by
        refine hshift.congr_fun fun m ↦ ?_
        simp only [smul_eq_mul, add_comm m k, pow_add]; ring
      have hsum_m : Summable (fun m : ℕ ↦
          ((k + m)! : ℂ)⁻¹ * iteratedDeriv (k + m) (fun q ↦ T q - 1) 0 * q ^ m) := by
        by_cases hq0 : q = 0
        · subst hq0
          exact summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
            simp only [Finset.mem_singleton] at hm; simp [zero_pow hm]
        · have hdiv := hfac.summable.mul_left (q ^ k)⁻¹
          exact hdiv.congr fun m ↦ by rw [inv_mul_cancel_left₀ (pow_ne_zero k hq0)]
      exact ((hsum_m.hasSum.mul_left (q ^ k)).unique hfac).symm
    set c : ℂ := (k ! : ℂ)⁻¹ * iteratedDeriv k (fun q ↦ T q - 1) 0
    have hc : c ≠ 0 :=
      mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))) hne
    have hs_half : Summable fun m : ℕ ↦
        ((k + m)! : ℂ)⁻¹ * iteratedDeriv (k + m) (fun q ↦ T q - 1) 0 * (1 / 2 : ℂ) ^ m := by
      have hs := Complex.hasSum_taylorSeries_on_ball hdiff
        (mem_ball_zero_iff.mpr (by norm_num : ‖(1 / 2 : ℂ)‖ < 1))
      have hshift := ((hasSum_nat_add_iff' k).mpr hs).summable
      have hmul := hshift.mul_left ((1 / 2 : ℂ) ^ k)⁻¹
      refine hmul.congr fun m ↦ ?_
      simp only [sub_zero, smul_eq_mul, add_comm m k, pow_add]
      have h2 : (1 / 2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      field_simp [h2]
    have hcoeff_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ,
        ‖((k + m)! : ℂ)⁻¹ * iteratedDeriv (k + m) (fun q ↦ T q - 1) 0‖ * (1 / 2 : ℝ) ^ m ≤ M := by
      have ht := hs_half.tendsto_cofinite_zero.norm
      rw [norm_zero, Nat.cofinite_eq_atTop] at ht
      obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds zero_lt_one))
      refine ⟨max 1 (∑ m ∈ Finset.range M₀,
        ‖((k + m)! : ℂ)⁻¹ * iteratedDeriv (k + m) (fun q ↦ T q - 1) 0‖ * (1 / 2 : ℝ) ^ m),
        le_trans zero_le_one (le_max_left _ _), fun m ↦ ?_⟩
      by_cases hm : M₀ ≤ m
      · have h1 := (hM₀ m hm).le
        rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at h1
        exact h1.trans (le_max_left _ _)
      · have hmem : m ∈ Finset.range M₀ := Finset.mem_range.mpr (by omega)
        have hle := Finset.single_le_sum
          (f := fun j ↦ ‖((k + j)! : ℂ)⁻¹ * iteratedDeriv (k + j) (fun q ↦ T q - 1) 0‖ *
            (1 / 2 : ℝ) ^ j)
          (fun j _ ↦ mul_nonneg (norm_nonneg _) (by positivity)) hmem
        exact hle.trans (le_max_right _ _)
    obtain ⟨M, hM0, hM⟩ := hcoeff_bd
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hbd
    set r : ℝ := min (min (1 / 4) (δ / 2)) (min (‖c‖ / (8 * (M + 1))) (‖c‖ / (4 * (|K| + 1))))
    have hr0 : 0 < r := by
      have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
      positivity
    have hr4 : r ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
    have hrδ : r < δ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
    have hq_mem : ((r : ℂ)) ∈ Metric.ball (0 : ℂ) (1 / 2) := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0.le]; linarith
    have hbd_r : ‖T (r : ℂ) - 1‖ ≤ K * r ^ (N + 1) := by
      have h1 := hδ (y := (r : ℂ)) (by
        rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hrδ)
      rwa [Complex.norm_real, Real.norm_of_nonneg hr0.le] at h1
    have hsplit : ∑' m : ℕ, ((k + m)! : ℂ)⁻¹ * iteratedDeriv (k + m) (fun q ↦ T q - 1) 0 *
        (r : ℂ) ^ m = c + ∑' m : ℕ, ((k + (m + 1))! : ℂ)⁻¹ *
          iteratedDeriv (k + (m + 1)) (fun q ↦ T q - 1) 0 * (r : ℂ) ^ (m + 1) := by
      have hsm : Summable fun m : ℕ ↦ ‖((k + m)! : ℂ)⁻¹ *
          iteratedDeriv (k + m) (fun q ↦ T q - 1) 0 * (r : ℂ) ^ m‖ := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).mul_left M)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        calc ‖((k + m)! : ℂ)⁻¹ * iteratedDeriv (k + m) (fun q ↦ T q - 1) 0‖ * r ^ m
            = (‖((k + m)! : ℂ)⁻¹ * iteratedDeriv (k + m) (fun q ↦ T q - 1) 0‖ * (1 / 2 : ℝ) ^ m) *
                (2 * r) ^ m := by rw [mul_assoc, ← mul_pow]; congr 2; ring
          _ ≤ M * (1 / 2 : ℝ) ^ m := by
              gcongr
              · exact hM m
              · linarith
      rw [hsm.of_norm.tsum_eq_zero_add]
      simp [c]
    have htail_le : ‖∑' m : ℕ, ((k + (m + 1))! : ℂ)⁻¹ *
        iteratedDeriv (k + (m + 1)) (fun q ↦ T q - 1) 0 * (r : ℂ) ^ (m + 1)‖ ≤ 4 * M * r := by
      have hterm : ∀ m : ℕ, ‖((k + (m + 1))! : ℂ)⁻¹ *
          iteratedDeriv (k + (m + 1)) (fun q ↦ T q - 1) 0 * (r : ℂ) ^ (m + 1)‖ ≤
          (2 * M * r) * (1 / 2 : ℝ) ^ m := fun m ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        have hpow2 : (2 * r) ^ (m + 1) ≤ (2 * r) * (1 / 2 : ℝ) ^ m := by
          rw [pow_succ']
          gcongr
          linarith
        calc ‖((k + (m + 1))! : ℂ)⁻¹ * iteratedDeriv (k + (m + 1)) (fun q ↦ T q - 1) 0‖ *
              r ^ (m + 1)
            = (‖((k + (m + 1))! : ℂ)⁻¹ * iteratedDeriv (k + (m + 1)) (fun q ↦ T q - 1) 0‖ *
                (1 / 2 : ℝ) ^ (m + 1)) * (2 * r) ^ (m + 1) := by
              rw [mul_assoc, ← mul_pow]; congr 2; ring
          _ ≤ M * ((2 * r) * (1 / 2 : ℝ) ^ m) := by
              gcongr
              exact hM (m + 1)
          _ = (2 * M * r) * (1 / 2 : ℝ) ^ m := by ring
      have hs_geo : Summable fun m : ℕ ↦ (2 * M * r) * (1 / 2 : ℝ) ^ m :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hs_t : Summable fun m : ℕ ↦ ‖((k + (m + 1))! : ℂ)⁻¹ *
          iteratedDeriv (k + (m + 1)) (fun q ↦ T q - 1) 0 * (r : ℂ) ^ (m + 1)‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hs_geo
      calc ‖∑' m : ℕ, ((k + (m + 1))! : ℂ)⁻¹ *
              iteratedDeriv (k + (m + 1)) (fun q ↦ T q - 1) 0 * (r : ℂ) ^ (m + 1)‖
          ≤ ∑' m : ℕ, ‖((k + (m + 1))! : ℂ)⁻¹ *
              iteratedDeriv (k + (m + 1)) (fun q ↦ T q - 1) 0 * (r : ℂ) ^ (m + 1)‖ :=
            norm_tsum_le_tsum_norm hs_t
        _ ≤ ∑' m : ℕ, (2 * M * r) * (1 / 2 : ℝ) ^ m := hs_t.tsum_le_tsum hterm hs_geo
        _ = 4 * M * r := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have hlow : ‖c‖ - 4 * M * r ≤ ‖T (r : ℂ) - 1‖ / r ^ k := by
      have hnorm : ‖T (r : ℂ) - 1‖ = r ^ k * ‖∑' m : ℕ, ((k + m)! : ℂ)⁻¹ *
          iteratedDeriv (k + m) (fun q ↦ T q - 1) 0 * (r : ℂ) ^ m‖ := by
        rw [htsum (r : ℂ) hq_mem, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hr0.le]
      rw [hnorm, mul_div_cancel_left₀ _ (pow_ne_zero k hr0.ne'), hsplit]
      set S : ℂ := ∑' m : ℕ, ((k + (m + 1))! : ℂ)⁻¹ *
        iteratedDeriv (k + (m + 1)) (fun q ↦ T q - 1) 0 * (r : ℂ) ^ (m + 1)
      have htri : ‖c‖ - ‖S‖ ≤ ‖c + S‖ := by
        have h1 := norm_sub_norm_le c (-S)
        rwa [sub_neg_eq_add, norm_neg] at h1
      linarith
    have hhi : ‖T (r : ℂ) - 1‖ / r ^ k ≤ |K| * r := by
      have hpow_le : r ^ (N + 1) ≤ r ^ k * r := by
        rw [← pow_succ]
        exact pow_le_pow_of_le_one hr0.le (by linarith) (by omega)
      calc ‖T (r : ℂ) - 1‖ / r ^ k ≤ (K * r ^ (N + 1)) / r ^ k := by gcongr
        _ ≤ (|K| * (r ^ k * r)) / r ^ k := by
            gcongr
            · exact le_abs_self K
        _ = |K| * r := by field_simp [pow_ne_zero k hr0.ne']
    have hM_small : 4 * M * r ≤ ‖c‖ / 2 := by
      have hrM : r ≤ ‖c‖ / (8 * (M + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      have hM1 : (0 : ℝ) < M + 1 := by linarith
      calc 4 * M * r ≤ 4 * (M + 1) * (‖c‖ / (8 * (M + 1))) := by gcongr; linarith
        _ = ‖c‖ / 2 := by field_simp [hM1.ne']; ring
    have hK_small : |K| * r < ‖c‖ / 2 := by
      have hrK : r ≤ ‖c‖ / (4 * (|K| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have hK1 : (0 : ℝ) < |K| + 1 := by positivity
      have hc0 : 0 < ‖c‖ := norm_pos_iff.mpr hc
      calc |K| * r ≤ |K| * (‖c‖ / (4 * (|K| + 1))) := by gcongr
        _ < (|K| + 1) * (‖c‖ / (4 * (|K| + 1))) := by gcongr; linarith
        _ = ‖c‖ / 4 := by field_simp [hK1.ne']
        _ < ‖c‖ / 2 := by linarith
    linarith

private lemma tprod_one_sub_arith_split {a b : ℕ} (ha : 1 ≤ a) (w q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    (∏' k : ℕ, (1 - q ^ (a * k + b) * w)) =
      (∏ k ∈ Finset.range n, (1 - q ^ (a * k + b) * w)) *
        ((1 - q ^ (a * n + b) * w) *
          ∏' k : ℕ, (1 - (q ^ a) ^ (k + 1) * (q ^ (a * n + b) * w))) := by
  have hqa : ‖q ^ a‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by omega)
  have htail : ∀ m : ℕ, (∏' k : ℕ, (1 - q ^ (a * (k + m) + b) * w)) =
      (1 - q ^ (a * m + b) * w) *
        ∏' k : ℕ, (1 - (q ^ a) ^ (k + 1) * (q ^ (a * m + b) * w)) := by
    intro m
    have hmul : Multipliable fun k : ℕ ↦ 1 - q ^ (a * (k + 1 + m) + b) * w :=
      (multipliable_one_sub_pow_mul hqa (q ^ (a * m + b) * w)).congr fun k ↦ by
        rw [← pow_mul, ← mul_assoc, ← pow_add]
        have hexp : a * (k + 1) + (a * m + b) = a * (k + 1 + m) + b := by ring
        rw [hexp]
    have h0 : (∏' k : ℕ, (1 - q ^ (a * (k + m) + b) * w)) =
        (1 - q ^ (a * (0 + m) + b) * w) * ∏' k : ℕ, (1 - q ^ (a * (k + 1 + m) + b) * w) :=
      tprod_eq_zero_mul' hmul
    rw [h0, zero_add]
    congr 1
    refine tprod_congr fun k ↦ ?_
    rw [← pow_mul, ← mul_assoc, ← pow_add]
    have hexp : a * (k + 1 + m) + b = a * (k + 1) + (a * m + b) := by ring
    rw [hexp]
  have hprod : ∀ m : ℕ, (∏' k : ℕ, (1 - q ^ (a * k + b) * w)) =
      (∏ k ∈ Finset.range m, (1 - q ^ (a * k + b) * w)) *
        ∏' k : ℕ, (1 - q ^ (a * (k + m) + b) * w) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ih, Finset.prod_range_succ, mul_assoc]
      congr 1
      have hmul : Multipliable fun k : ℕ ↦ 1 - q ^ (a * (k + 1 + m) + b) * w :=
        (multipliable_one_sub_pow_mul hqa (q ^ (a * m + b) * w)).congr fun k ↦ by
          rw [← pow_mul, ← mul_assoc, ← pow_add]
          have hexp : a * (k + 1) + (a * m + b) = a * (k + 1 + m) + b := by ring
          rw [hexp]
      have hstep : (∏' k : ℕ, (1 - q ^ (a * (k + m) + b) * w)) =
          (1 - q ^ (a * (0 + m) + b) * w) * ∏' k : ℕ, (1 - q ^ (a * (k + 1 + m) + b) * w) :=
        tprod_eq_zero_mul' hmul
      rw [hstep, zero_add]
      congr 1
      refine tprod_congr fun k ↦ ?_
      have hexp : k + 1 + m = k + (m + 1) := by omega
      rw [hexp]
  rw [hprod n, htail n]

/-- Explicit finite-subset-sum Taylor expansion on `ball 0 1` of the infinite product
`∏' k : ℕ, (1 - q ^ (a * k + b) * w)` for `a ≥ 1`, `b ≥ 1`. -/
theorem hasSum_tprod_one_sub_arith {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (w : ℂ) :
    ∀ q : ℂ, ‖q‖ < 1 →
      HasSum (fun n : ℕ ↦
        (∑ S ∈ (Finset.range n).powerset.filter (fun S ↦ ∑ k ∈ S, (a * k + b) = n),
          (-w) ^ S.card) * q ^ n)
        (∏' k : ℕ, (1 - q ^ (a * k + b) * w)) := by
  let F : ℂ → ℂ := fun q ↦ ∏' k : ℕ, (1 - q ^ (a * k + b) * w)
  have hF_split : ∀ q : ℂ, ‖q‖ < 1 →
      F q = (1 - q ^ b * w) * ∏' k : ℕ, (1 - (q ^ a) ^ (k + 1) * (q ^ b * w)) := by
    intro q hq
    simpa [F] using tprod_one_sub_arith_split ha w q hq 0
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) := by
    refine DifferentiableOn.congr ?_ fun q hq ↦ hF_split q (mem_ball_zero_iff.mp hq)
    refine ((differentiableOn_const 1).sub ((differentiableOn_id.pow b).mul_const w)).mul ?_
    exact differentiableOn_tprod_one_sub_pow_mul Metric.isOpen_ball (differentiableOn_id.pow a)
      (fun q hq ↦ by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq) (by omega))
      ((differentiableOn_id.pow b).mul_const w)
  have hcoeff : ∀ n : ℕ, (n ! : ℂ)⁻¹ * iteratedDeriv n F 0 =
      ∑ S ∈ (Finset.range n).powerset.filter (fun S ↦ ∑ k ∈ S, (a * k + b) = n), (-w) ^ S.card := by
    intro n
    let P : ℂ → ℂ := fun q ↦ ∏ k ∈ Finset.range n, (1 - q ^ (a * k + b) * w)
    let T : ℂ → ℂ := fun q ↦
      (1 - q ^ (a * n + b) * w) * ∏' k : ℕ, (1 - (q ^ a) ^ (k + 1) * (q ^ (a * n + b) * w))
    have hFT : ∀ q ∈ Metric.ball (0 : ℂ) 1, F q = P q * T q := fun q hq ↦
      tprod_one_sub_arith_split ha w q (mem_ball_zero_iff.mp hq) n
    have hT_diff : DifferentiableOn ℂ T (Metric.ball 0 1) := by
      refine ((differentiableOn_const 1).sub
        ((differentiableOn_id.pow (a * n + b)).mul_const w)).mul ?_
      exact differentiableOn_tprod_one_sub_pow_mul Metric.isOpen_ball (differentiableOn_id.pow a)
        (fun q hq ↦ by
          rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq) (by omega))
        ((differentiableOn_id.pow (a * n + b)).mul_const w)
    have hT0 : T 0 = 1 := by
      simp [T, zero_pow (show a * n + b ≠ 0 by omega), zero_pow (show a ≠ 0 by omega)]
    have hT_bd : ∀ᶠ q in 𝓝 (0 : ℂ), ‖T q - 1‖ ≤ (3 * ‖w‖ * Real.exp (2 * ‖w‖)) * ‖q‖ ^ (n + 1) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
      have hqn : ‖q‖ < 1 / 2 := mem_ball_zero_iff.mp hq
      have hqa : ‖q ^ a‖ ≤ 1 / 2 := by
        rw [norm_pow]
        exact (pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)).trans hqn.le
      have hqa_lt : ‖q ^ a‖ < 1 := by linarith
      set u : ℂ := ∏' k : ℕ, (1 - (q ^ a) ^ (k + 1) * (q ^ (a * n + b) * w))
      have hu1 : ‖u - 1‖ ≤ Real.exp (‖q ^ a‖ * ‖q ^ (a * n + b) * w‖ / (1 - ‖q ^ a‖)) - 1 :=
        norm_tprod_one_sub_pow_mul_sub_one_le hqa_lt _
      have hexp_arg :
          ‖q ^ a‖ * ‖q ^ (a * n + b) * w‖ / (1 - ‖q ^ a‖) ≤ 2 * ‖w‖ * ‖q‖ ^ (n + 1) := by
        have h1 : 1 / 2 ≤ 1 - ‖q ^ a‖ := by linarith
        have hpow : ‖q ^ (a * n + b)‖ ≤ ‖q‖ ^ (n + 1) := by
          rw [norm_pow]
          exact pow_le_pow_of_le_one (norm_nonneg _) (by linarith) (by nlinarith)
        have hqw : ‖q ^ (a * n + b) * w‖ ≤ ‖q‖ ^ (n + 1) * ‖w‖ := by
          rw [norm_mul]; gcongr
        calc ‖q ^ a‖ * ‖q ^ (a * n + b) * w‖ / (1 - ‖q ^ a‖)
            ≤ 1 * (‖q‖ ^ (n + 1) * ‖w‖) / (1 / 2) := by
              have hqa1 : ‖q ^ a‖ ≤ 1 := hqa_lt.le
              gcongr
          _ = 2 * ‖w‖ * ‖q‖ ^ (n + 1) := by ring
      have hexp_le : Real.exp (2 * ‖w‖ * ‖q‖ ^ (n + 1)) - 1 ≤
          (2 * ‖w‖ * ‖q‖ ^ (n + 1)) * Real.exp (2 * ‖w‖) := by
        set x : ℝ := 2 * ‖w‖ * ‖q‖ ^ (n + 1)
        have hx0 : 0 ≤ x := by positivity
        have hxle : x ≤ 2 * ‖w‖ := by
          have : ‖q‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
          nlinarith [norm_nonneg w]
        have hmv : Real.exp x - 1 ≤ x * Real.exp x := by
          have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
          linarith
        exact hmv.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxle) hx0)
      have hu_norm : ‖u‖ ≤ Real.exp (2 * ‖w‖) := by
        calc ‖u‖ ≤ Real.exp (‖q ^ a‖ * ‖q ^ (a * n + b) * w‖ / (1 - ‖q ^ a‖)) :=
              norm_tprod_one_sub_pow_mul_le hqa_lt _
          _ ≤ Real.exp (2 * ‖w‖ * ‖q‖ ^ (n + 1)) := Real.exp_le_exp.mpr hexp_arg
          _ ≤ Real.exp (2 * ‖w‖) := Real.exp_le_exp.mpr (by
              have : ‖q‖ ^ (n + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
              nlinarith [norm_nonneg w])
      have hdecomp : T q - 1 = (u - 1) - (q ^ (a * n + b) * w) * u := by simp only [T, u]; ring
      have hpow : ‖q ^ (a * n + b)‖ ≤ ‖q‖ ^ (n + 1) := by
        rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) (by linarith) (by nlinarith)
      have h2 : ‖u - 1‖ ≤ 2 * ‖w‖ * Real.exp (2 * ‖w‖) * ‖q‖ ^ (n + 1) := by
        have := hu1.trans (sub_le_sub_right (Real.exp_le_exp.mpr hexp_arg) 1) |>.trans hexp_le
        linarith
      calc ‖T q - 1‖ = ‖(u - 1) - (q ^ (a * n + b) * w) * u‖ := by rw [hdecomp]
        _ ≤ ‖u - 1‖ + ‖q ^ (a * n + b)‖ * ‖w‖ * ‖u‖ := by
            calc ‖(u - 1) - (q ^ (a * n + b) * w) * u‖
                ≤ ‖u - 1‖ + ‖(q ^ (a * n + b) * w) * u‖ := norm_sub_le _ _
              _ = ‖u - 1‖ + ‖q ^ (a * n + b)‖ * ‖w‖ * ‖u‖ := by simp only [norm_mul]
        _ ≤ 2 * ‖w‖ * Real.exp (2 * ‖w‖) * ‖q‖ ^ (n + 1) +
            ‖q‖ ^ (n + 1) * ‖w‖ * Real.exp (2 * ‖w‖) := by gcongr
        _ = (3 * ‖w‖ * Real.exp (2 * ‖w‖)) * ‖q‖ ^ (n + 1) := by ring
    have hT_zero := iteratedDeriv_sub_one_eq_zero_of_bound hT_diff hT0 hT_bd
    have hP_cd : ContDiffAt ℂ n P 0 :=
      ((by fun_prop : Differentiable ℂ P).contDiff (n := n)).contDiffAt
    have hT1_cd : ContDiffAt ℂ n (fun q ↦ T q - 1) 0 :=
      ((hT_diff.sub (differentiableOn_const 1)).contDiffOn Metric.isOpen_ball (n := n)).contDiffAt
        (Metric.ball_mem_nhds 0 zero_lt_one)
    have hrem_zero : iteratedDeriv n (fun q ↦ P q * (T q - 1)) 0 = 0 := by
      rw [iteratedDeriv_fun_mul hP_cd hT1_cd]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [hT_zero (n - j) (Nat.sub_le n j), mul_zero]
    have hFP_eq : iteratedDeriv n F 0 = iteratedDeriv n P 0 := by
      have hev : F =ᶠ[𝓝 (0 : ℂ)] fun q ↦ P q + P q * (T q - 1) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
        rw [hFT q hq]; ring
      rw [hev.iteratedDeriv_eq n, iteratedDeriv_fun_add hP_cd (hP_cd.mul hT1_cd), hrem_zero,
        add_zero]
    rw [hFP_eq]
    have hP_exp : P = fun q ↦
        ∑ S ∈ (Finset.range n).powerset, (-w) ^ S.card * q ^ (∑ k ∈ S, (a * k + b)) := by
      ext q
      have h1 : P q = ∏ k ∈ Finset.range n, (1 + (-(q ^ (a * k + b) * w))) := by
        simp only [P, sub_eq_add_neg]
      rw [h1, Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hprod : ∏ k ∈ S, -(q ^ (a * k + b) * w) =
          ∏ k ∈ S, ((-w) * q ^ (a * k + b)) :=
        Finset.prod_congr rfl fun k _ ↦ by ring
      rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    rw [hP_exp, iteratedDeriv_fun_sum (fun S _ ↦ by fun_prop), Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n).powerset
      (fun S ↦ ∑ k ∈ S, (a * k + b) = n)]
    have hother : ∑ S ∈ (Finset.range n).powerset.filter (fun S ↦ ¬(∑ k ∈ S, (a * k + b) = n)),
        (n ! : ℂ)⁻¹ *
          iteratedDeriv n (fun q : ℂ ↦ (-w) ^ S.card * q ^ (∑ k ∈ S, (a * k + b))) 0 = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      have hne : ∑ k ∈ S, (a * k + b) ≠ n := (Finset.mem_filter.mp hS).2
      rw [iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_fun_pow_zero,
        ite_eq_right_iff.mpr (fun h ↦ (hne h.symm).elim), Nat.cast_zero, mul_zero, mul_zero]
    rw [hother, add_zero]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have heq : ∑ k ∈ S, (a * k + b) = n := (Finset.mem_filter.mp hS).2
    have hnn : (if n = n then n ! else 0) = n ! := by simp
    rw [heq, iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_fun_pow_zero, hnn]
    have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfac]
  intro q hq
  have hs := Complex.hasSum_taylorSeries_on_ball hF_diff (mem_ball_zero_iff.mpr hq)
  refine hs.congr_fun fun n ↦ ?_
  simp only [sub_zero, smul_eq_mul]
  rw [← hcoeff n]; ring

end Taylor

/-- `HasJacobiSeries` for `∏' k : ℕ, (1 - q ^ (k + 1) * (u * e^{2π i s z}))` with `‖u‖ ≤ 1`. -/
theorem hasJacobiSeries_tprod_one_sub_pow_mul (u : ℂ) (hu : ‖u‖ ≤ 1) (s : ℤ) :
    ∃ c : ℕ → ℤ → ℂ, (∀ l, c 0 l = if l = 0 then 1 else 0) ∧
      HasJacobiSeries
        (fun τ z ↦
          ∏' k : ℕ, (1 - 𝕢 (1 : ℝ) (τ : ℂ) ^ (k + 1) * (u * exp (2 * π * I * (s : ℂ) * z))))
        c := by
  let B : ℕ → ℕ := fun n ↦ n * s.natAbs
  let c : ℕ → ℤ → ℂ := fun n l ↦
    ∑ S ∈ (Finset.range n).powerset.filter (fun S ↦ ∑ k ∈ S, (k + 1) = n),
      if (S.card : ℤ) * s = l then (-u) ^ S.card else 0
  have hsupp : ∀ n l, B n < l.natAbs → c n l = 0 := by
    intro n l hl
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hcard : S.card ≤ n := by
      have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      simpa using Finset.card_le_card hsub
    split_ifs with h
    · exfalso
      have hnat : l.natAbs = S.card * s.natAbs := by
        rw [← h, Int.natAbs_mul, Int.natAbs_natCast]
      have : l.natAbs ≤ n * s.natAbs := hnat ▸ Nat.mul_le_mul_right s.natAbs hcard
      dsimp only [B] at hl
      omega
    · rfl
  refine ⟨c, fun l ↦ ?_, ⟨B, hsupp, 1, 2, zero_le_one, by norm_num, fun n ↦ ?_⟩, fun τ z ↦ ?_⟩
  · simp [c, Finset.filter_singleton, eq_comm]
  · calc ∑ l ∈ Finset.Icc (-(B n : ℤ)) (B n : ℤ), ‖c n l‖
        ≤ ∑ l ∈ Finset.Icc (-(B n : ℤ)) (B n : ℤ),
            ∑ S ∈ (Finset.range n).powerset.filter (fun S ↦ ∑ k ∈ S, (k + 1) = n),
              ‖if (S.card : ℤ) * s = l then (-u) ^ S.card else 0‖ :=
          Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
      _ = ∑ S ∈ (Finset.range n).powerset.filter (fun S ↦ ∑ k ∈ S, (k + 1) = n),
            ∑ l ∈ Finset.Icc (-(B n : ℤ)) (B n : ℤ),
              ‖if (S.card : ℤ) * s = l then (-u) ^ S.card else 0‖ :=
          Finset.sum_comm
      _ ≤ ∑ S ∈ (Finset.range n).powerset.filter (fun S ↦ ∑ k ∈ S, (k + 1) = n), (1 : ℝ) := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          have hcard : S.card ≤ n := by
            have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
            simpa using Finset.card_le_card hsub
          have hmem : (S.card : ℤ) * s ∈ Finset.Icc (-(B n : ℤ)) (B n : ℤ) := by
            have habs : ((S.card : ℤ) * s).natAbs ≤ B n := by
              rw [Int.natAbs_mul, Int.natAbs_natCast]
              exact Nat.mul_le_mul_right s.natAbs hcard
            exact Finset.mem_Icc.mpr (by omega)
          have hsum_ite : ∑ l ∈ Finset.Icc (-(B n : ℤ)) (B n : ℤ),
              ‖if (S.card : ℤ) * s = l then (-u) ^ S.card else 0‖ = ‖(-u) ^ S.card‖ := by
            simp only [apply_ite norm, norm_zero, Finset.sum_ite_eq, hmem, ite_true]
          rw [hsum_ite, norm_pow, norm_neg]
          exact pow_le_one₀ (norm_nonneg u) hu
      _ ≤ ∑ _S ∈ (Finset.range n).powerset, (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ zero_le_one
      _ = 1 * (2 : ℝ) ^ n := by simp
  · have hq : ‖𝕢 (1 : ℝ) (τ : ℂ)‖ < 1 := by
      simpa [Function.Periodic.qParam] using UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
    have hs := hasSum_tprod_one_sub_arith (a := 1) (b := 1) le_rfl le_rfl
      (u * exp (2 * π * I * (s : ℂ) * z)) (𝕢 (1 : ℝ) (τ : ℂ)) hq
    simp only [one_mul] at hs
    refine hs.congr_fun fun n ↦ ?_
    congr 1
    rw [(hasSum_exp_of_finite_support (hsupp n) z).tsum_eq]
    simp_rw [c, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hcard : S.card ≤ n := by
      have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      simpa using Finset.card_le_card hsub
    have hmem : (S.card : ℤ) * s ∈ Finset.Icc (-(B n : ℤ)) (B n : ℤ) := by
      have habs : ((S.card : ℤ) * s).natAbs ≤ B n := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul_right s.natAbs hcard
      exact Finset.mem_Icc.mpr (by omega)
    have hite : ∑ l ∈ Finset.Icc (-(B n : ℤ)) (B n : ℤ),
        (if (S.card : ℤ) * s = l then (-u) ^ S.card else 0) * exp (2 * π * I * (l : ℂ) * z) =
        (-u) ^ S.card * exp (2 * π * I * (((S.card : ℤ) * s : ℤ) : ℂ) * z) := by
      have : ∀ l : ℤ, (if (S.card : ℤ) * s = l then (-u) ^ S.card else 0) *
          exp (2 * π * I * (l : ℂ) * z) =
          if (S.card : ℤ) * s = l then (-u) ^ S.card * exp (2 * π * I * (l : ℂ) * z) else 0 :=
        fun l ↦ by split_ifs <;> simp
      simp_rw [this, Finset.sum_ite_eq, hmem, ite_true]
    rw [hite, show -(u * exp (2 * π * I * (s : ℂ) * z)) = (-u) * exp (2 * π * I * (s : ℂ) * z) by
        ring, mul_pow, ← Complex.exp_nat_mul]
    congr 2; push_cast; ring

/-- Even part in `s = e^{π i τ}`: for a `q`-series built from products in `s` (`s ^ 2 = 𝕢 1 τ`),
adding `s ↦ G(s, z)` and `s ↦ G(-s, z)` cancels odd powers of `s` and produces a `HasJacobiSeries`
in `q = s ^ 2`. -/
theorem hasJacobiSeries_even_in_half_q {G : ℂ → ℂ → ℂ} {c : ℕ → ℤ → ℂ} {B : ℕ → ℕ}
    {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hB : ∀ m l, B m < l.natAbs → c m l = 0)
    (hbd : ∀ m : ℕ, ∑ l ∈ Finset.Icc (-(B m : ℤ)) (B m : ℤ), ‖c m l‖ ≤ C * R ^ m)
    (hG : ∀ (s : ℂ), ‖s‖ < 1 → ∀ z : ℂ,
      HasSum (fun m : ℕ ↦ (∑' l : ℤ, c m l * exp (2 * π * I * (l : ℂ) * z)) * s ^ m) (G s z)) :
    HasJacobiSeries
      (fun τ z ↦ G (exp (π * I * (τ : ℂ))) z + G (-exp (π * I * (τ : ℂ))) z)
      (fun n l ↦ 2 * c (2 * n) l) := by
  refine ⟨⟨fun n ↦ B (2 * n), fun n l hl ↦ by dsimp only at hl ⊢; rw [hB (2 * n) l hl, mul_zero],
    2 * C, R ^ 2, by positivity, one_le_pow₀ hR, fun n ↦ ?_⟩, fun τ z ↦ ?_⟩
  · simp_rw [norm_mul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, ← Finset.mul_sum]
    calc 2 * ∑ l ∈ Finset.Icc (-(B (2 * n) : ℤ)) (B (2 * n) : ℤ), ‖c (2 * n) l‖
        ≤ 2 * (C * R ^ (2 * n)) := mul_le_mul_of_nonneg_left (hbd (2 * n)) (by norm_num)
      _ = (2 * C) * (R ^ 2) ^ n := by rw [pow_mul]; ring
  · set s : ℂ := exp (π * I * (τ : ℂ))
    have hs : ‖s‖ < 1 := by
      rw [Complex.norm_exp, Real.exp_lt_one_iff]
      have hre : (π * I * (τ : ℂ)).re = -(π * τ.im) := by
        simp [Complex.mul_re, Complex.I_re, Complex.I_im]
      rw [hre]; nlinarith [Real.pi_pos, τ.im_pos]
    have hs_neg : ‖-s‖ < 1 := by rwa [norm_neg]
    have hsum := (hG s hs z).add (hG (-s) hs_neg z)
    have hsq : s ^ 2 = 𝕢 (1 : ℝ) (τ : ℂ) := by
      simp only [s, Function.Periodic.qParam, Complex.ofReal_one, div_one, sq, ← Complex.exp_add]
      congr 1; ring
    have heven : ∀ m : ℕ,
        (∑' l : ℤ, c m l * exp (2 * π * I * (l : ℂ) * z)) * s ^ m +
        (∑' l : ℤ, c m l * exp (2 * π * I * (l : ℂ) * z)) * (-s) ^ m =
        if Even m then
          (∑' l : ℤ, (2 * c m l) * exp (2 * π * I * (l : ℂ) * z)) * s ^ m
        else 0 := by
      intro m
      rcases Nat.even_or_odd m with hm | hm
      · rw [ite_eq_left_iff.mpr (fun h ↦ (h hm).elim), hm.neg_pow]
        have hts : ∑' l : ℤ, (2 * c m l) * exp (2 * π * I * (l : ℂ) * z) =
            2 * ∑' l : ℤ, c m l * exp (2 * π * I * (l : ℂ) * z) := by
          rw [← tsum_mul_left]; exact tsum_congr fun l ↦ by ring
        rw [hts]; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.not_even_iff_odd.mpr hm h).elim), hm.neg_pow]; ring
    have hsum' := hsum.congr_fun fun m ↦ (heven m).symm
    have hcomp : HasSum (fun n : ℕ ↦
        (∑' l : ℤ, (2 * c (2 * n) l) * exp (2 * π * I * (l : ℂ) * z)) * s ^ (2 * n))
        (G s z + G (-s) z) := by
      have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b h ↦ by dsimp only at h; omega
      have hcomp' := (hinj.hasSum_iff fun m hm ↦ ?_).mpr hsum'
      · refine hcomp'.congr_fun fun n ↦ ?_
        simp only [Function.comp, even_two, Even.mul_right, ite_true]
      · rw [Set.mem_range] at hm
        refine ite_eq_right_iff.mpr fun h ↦ ?_
        obtain ⟨k, hk⟩ := h
        exact (hm ⟨k, by omega⟩).elim
    refine hcomp.congr_fun fun n ↦ ?_
    rw [pow_mul, hsq]

end TauCeti
