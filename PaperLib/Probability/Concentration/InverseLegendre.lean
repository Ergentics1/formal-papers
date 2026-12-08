module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Inverse Legendre Transforms, Bercu–Delyon–Rio Barrier Infima, and Factorial-Tail Bounds

This module develops reusable scalar and convex-analytic concentration tools following Rio (2017,
Annexes A & B, Proposition 2.5(i), Lemma 3.6) and Bercu–Delyon–Rio (2015, eq. (2.17)):

1. **Inverse Legendre transform**: `ProbabilityTheory.invLegendre` (`inf_{t > 0} t⁻¹ (ψ t + x)`),
   definitional API (`invLegendre_def`, `invLegendre_apply`), nonnegativity, upper evaluation,
   monotonicity, subadditivity (`invLegendre_add_le_of_bddBelow`, `invLegendre_add_le`) under
   monotonicity of `t ↦ t⁻¹ * ψ t`, scaling identities, and the exact quadratic transform
   `invLegendre (fun t ↦ v * t ^ 2 / 2) x = √(2*v*x)`.
2. **Bercu–Delyon–Rio rational-barrier infimum**: exact algebraic identity `sInf_bercu_eq` and
   inverse-Legendre forms `invLegendre_bercu_eq`, `invLegendre_le_bercu_of_le`, and
   `invLegendre_eq_bercu` giving `c * x + √(2 * x * v)`.
3. **Log-root inequality**: `Real.log_le_div_exp_mul_rpow`, proving
   `Real.log x ≤ (q / Real.exp 1) * x ^ (1 / q)` for `x > 0` and `q > 0`.
4. **Factorial-tail inequality**: `Real.exp_sub_one_sub_sub_sq_div_two_le_fifth_mul_exp` and
   Rio's tail bounds `Real.tsum_ite_div_factorial_le` and `Real.tsum_div_factorial_le` for `q > 2`
   and `x ≥ 0`.
5. **Non-vacuity and sharpness witnesses**: equality attainment in `Real.log_le_div_exp_mul_rpow`
   at `x = Real.exp q`, exact Bercu evaluation at `(c, v, x) = (1, 2, 1)`, a sharpness witness
   showing `invLegendre_add_le` fails without monotonicity of `t ↦ t⁻¹ * ψ t`, and a non-vacuity
   witness showing `invLegendre_add_le_of_bddBelow` holds for strictly negative profiles with
   finite infima.

## Main declarations

* `ProbabilityTheory.invLegendre`, `ProbabilityTheory.invLegendre_def`,
  `ProbabilityTheory.invLegendre_apply`, `ProbabilityTheory.invLegendre_nonneg`,
  `ProbabilityTheory.invLegendre_le`, `ProbabilityTheory.invLegendre_mono`,
  `ProbabilityTheory.invLegendre_add_le_of_bddBelow`, `ProbabilityTheory.invLegendre_add_le`,
  `ProbabilityTheory.invLegendre_const_mul`, `ProbabilityTheory.invLegendre_comp_mul_left`,
  `ProbabilityTheory.invLegendre_quad_eq`
* `ProbabilityTheory.sInf_bercu_eq`, `ProbabilityTheory.invLegendre_bercu_eq`,
  `ProbabilityTheory.invLegendre_le_bercu_of_le`, `ProbabilityTheory.invLegendre_eq_bercu`
* `Real.log_le_div_exp_mul_rpow`
* `Real.exp_sub_one_sub_sub_sq_div_two_le_fifth_mul_exp`,
  `Real.tsum_ite_div_factorial_le_div`, `Real.tsum_ite_div_factorial_le`,
  `Real.tsum_div_factorial_le`
* `Real.log_exp_eq_div_exp_mul_rpow`, `Real.exists_eq_log_div_exp_mul_rpow`,
  `ProbabilityTheory.sInf_bercu_one_two_one`,
  `ProbabilityTheory.exists_invLegendre_bercu_witness`,
  `ProbabilityTheory.exists_not_invLegendre_add_le_of_not_monotoneOn`,
  `ProbabilityTheory.exists_invLegendre_add_le_of_neg`
-/

public section

open Filter Set
open scoped Nat Pointwise

namespace ProbabilityTheory

/-! ### 1. Inverse Legendre transform -/

/-- The inverse Legendre transform `(𝒯 ψ)(x) = inf_{t > 0} t⁻¹ * (ψ t + x)` of a scalar profile
`ψ : ℝ → ℝ` evaluated at `x : ℝ`. -/
noncomputable def invLegendre (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  sInf ((fun t : ℝ ↦ t⁻¹ * (ψ t + x)) '' Set.Ioi 0)

/-- Definitional equation for `invLegendre` as a function. -/
theorem invLegendre_def :
    invLegendre = fun (ψ : ℝ → ℝ) (x : ℝ) ↦ sInf ((fun t : ℝ ↦ t⁻¹ * (ψ t + x)) '' Set.Ioi 0) :=
  by rfl

/-- Pointwise evaluation characterization of `invLegendre`. -/
@[simp, grind =]
theorem invLegendre_apply (ψ : ℝ → ℝ) (x : ℝ) :
    invLegendre ψ x = sInf ((fun t : ℝ ↦ t⁻¹ * (ψ t + x)) '' Set.Ioi 0) := by
  rfl

private lemma bddBelow_invLegendre_image {ψ : ℝ → ℝ} {x : ℝ}
    (hψ : ∀ t > 0, 0 ≤ ψ t) (hx : 0 ≤ x) :
    BddBelow ((fun t : ℝ ↦ t⁻¹ * (ψ t + x)) '' Set.Ioi 0) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t, ht : 0 < t, rfl⟩
  exact mul_nonneg (inv_nonneg.mpr ht.le) (add_nonneg (hψ t ht) hx)

/-- Nonnegativity of `invLegendre ψ x` when `ψ ≥ 0` on `(0, ∞)` and `x ≥ 0`. -/
theorem invLegendre_nonneg {ψ : ℝ → ℝ} {x : ℝ} (hψ : ∀ t > 0, 0 ≤ ψ t) (hx : 0 ≤ x) :
    0 ≤ invLegendre ψ x := by
  rw [invLegendre_apply]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨t, ht : 0 < t, rfl⟩
  exact mul_nonneg (inv_nonneg.mpr ht.le) (add_nonneg (hψ t ht) hx)

/-- Pointwise upper bound `invLegendre ψ x ≤ s⁻¹ * (ψ s + x)` for any `s > 0` when `ψ ≥ 0` on
`(0, ∞)` and `x ≥ 0`. -/
theorem invLegendre_le {ψ : ℝ → ℝ} {x s : ℝ} (hs : 0 < s)
    (hψ : ∀ t > 0, 0 ≤ ψ t) (hx : 0 ≤ x) :
    invLegendre ψ x ≤ s⁻¹ * (ψ s + x) := by
  rw [invLegendre_apply]
  exact csInf_le (bddBelow_invLegendre_image hψ hx) ⟨s, hs, rfl⟩

/-- Monotonicity of `invLegendre` in the functional argument when `0 ≤ ψ₁ ≤ ψ₂` on `(0, ∞)` and
`x ≥ 0`. -/
theorem invLegendre_mono {ψ₁ ψ₂ : ℝ → ℝ} {x : ℝ}
    (hψ : ∀ t > 0, 0 ≤ ψ₁ t ∧ ψ₁ t ≤ ψ₂ t) (hx : 0 ≤ x) :
    invLegendre ψ₁ x ≤ invLegendre ψ₂ x := by
  rw [invLegendre_apply]
  refine le_csInf ((Set.nonempty_Ioi).image _) ?_
  rintro _ ⟨t, ht : 0 < t, rfl⟩
  calc
    invLegendre ψ₁ x ≤ t⁻¹ * (ψ₁ t + x) := invLegendre_le ht (fun s hs ↦ (hψ s hs).1) hx
    _ ≤ t⁻¹ * (ψ₂ t + x) := by
      gcongr
      exact (hψ t ht).2

/-- Subadditivity of `invLegendre` in its functional argument for arbitrary (possibly negative)
profiles whenever the summed infimum is finite (bounded below on `(0, ∞)`): if `x ≥ 0`,
`t ↦ t⁻¹ * ψ₁ t` and `t ↦ t⁻¹ * ψ₂ t` are both nondecreasing on `(0, ∞)`, and
`t ↦ t⁻¹ * ((ψ₁ + ψ₂) t + x)` is bounded below on `(0, ∞)`, then
`invLegendre (ψ₁ + ψ₂) x ≤ invLegendre ψ₁ x + invLegendre ψ₂ x`. -/
theorem invLegendre_add_le_of_bddBelow {ψ₁ ψ₂ : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hbdd : BddBelow ((fun t : ℝ ↦ t⁻¹ * ((ψ₁ + ψ₂) t + x)) '' Set.Ioi 0))
    (hm₁ : MonotoneOn (fun t ↦ t⁻¹ * ψ₁ t) (Set.Ioi 0))
    (hm₂ : MonotoneOn (fun t ↦ t⁻¹ * ψ₂ t) (Set.Ioi 0)) :
    invLegendre (ψ₁ + ψ₂) x ≤ invLegendre ψ₁ x + invLegendre ψ₂ x := by
  have hpair : ∀ t₁ > 0, ∀ t₂ > 0,
      invLegendre (ψ₁ + ψ₂) x ≤ t₁⁻¹ * (ψ₁ t₁ + x) + t₂⁻¹ * (ψ₂ t₂ + x) := by
    intro t₁ ht₁ t₂ ht₂
    set t := min t₁ t₂
    have ht : 0 < t := lt_min ht₁ ht₂
    have h1 : t⁻¹ * ψ₁ t ≤ t₁⁻¹ * ψ₁ t₁ := hm₁ ht ht₁ (min_le_left t₁ t₂)
    have h2 : t⁻¹ * ψ₂ t ≤ t₂⁻¹ * ψ₂ t₂ := hm₂ ht ht₂ (min_le_right t₁ t₂)
    have hinv : t⁻¹ ≤ t₁⁻¹ + t₂⁻¹ := by
      rcases min_cases t₁ t₂ with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [show t = t₁ from hmin]
        exact le_add_of_nonneg_right (inv_nonneg.mpr ht₂.le)
      · rw [show t = t₂ from hmin]
        exact le_add_of_nonneg_left (inv_nonneg.mpr ht₁.le)
    have hxle : t⁻¹ * x ≤ (t₁⁻¹ + t₂⁻¹) * x := mul_le_mul_of_nonneg_right hinv hx
    calc
      invLegendre (ψ₁ + ψ₂) x ≤ t⁻¹ * ((ψ₁ + ψ₂) t + x) := by
        rw [invLegendre_apply]
        exact csInf_le hbdd ⟨t, ht, rfl⟩
      _ = t⁻¹ * ψ₁ t + t⁻¹ * ψ₂ t + t⁻¹ * x := by simp only [Pi.add_apply]; ring
      _ ≤ t₁⁻¹ * ψ₁ t₁ + t₂⁻¹ * ψ₂ t₂ + (t₁⁻¹ + t₂⁻¹) * x := by linarith
      _ = t₁⁻¹ * (ψ₁ t₁ + x) + t₂⁻¹ * (ψ₂ t₂ + x) := by ring
  have hstep1 : ∀ t₁ > 0,
      invLegendre (ψ₁ + ψ₂) x - t₁⁻¹ * (ψ₁ t₁ + x) ≤ invLegendre ψ₂ x := by
    intro t₁ ht₁
    rw [invLegendre_apply ψ₂ x]
    refine le_csInf ((Set.nonempty_Ioi).image _) ?_
    rintro _ ⟨t₂, ht₂ : 0 < t₂, rfl⟩
    dsimp only
    linarith [hpair t₁ ht₁ t₂ ht₂]
  have hstep2 : invLegendre (ψ₁ + ψ₂) x - invLegendre ψ₂ x ≤ invLegendre ψ₁ x := by
    rw [invLegendre_apply ψ₁ x]
    refine le_csInf ((Set.nonempty_Ioi).image _) ?_
    rintro _ ⟨t₁, ht₁ : 0 < t₁, rfl⟩
    dsimp only
    linarith [hstep1 t₁ ht₁]
  linarith

/-- Subadditivity of `invLegendre` in its functional argument: if `x ≥ 0`, `ψ₁, ψ₂ ≥ 0` on
`(0, ∞)`, and `t ↦ t⁻¹ * ψ₁ t`, `t ↦ t⁻¹ * ψ₂ t` are both nondecreasing on `(0, ∞)`, then
`invLegendre (ψ₁ + ψ₂) x ≤ invLegendre ψ₁ x + invLegendre ψ₂ x`. (Nonnegativity is used only to
guarantee boundedness below; see `invLegendre_add_le_of_bddBelow`.) -/
theorem invLegendre_add_le {ψ₁ ψ₂ : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hψ₁ : ∀ t > 0, 0 ≤ ψ₁ t) (hψ₂ : ∀ t > 0, 0 ≤ ψ₂ t)
    (hm₁ : MonotoneOn (fun t ↦ t⁻¹ * ψ₁ t) (Set.Ioi 0))
    (hm₂ : MonotoneOn (fun t ↦ t⁻¹ * ψ₂ t) (Set.Ioi 0)) :
    invLegendre (ψ₁ + ψ₂) x ≤ invLegendre ψ₁ x + invLegendre ψ₂ x :=
  invLegendre_add_le_of_bddBelow hx
    (bddBelow_invLegendre_image (fun t ht ↦ add_nonneg (hψ₁ t ht) (hψ₂ t ht)) hx) hm₁ hm₂

/-- Positive scalar homogeneity of `invLegendre` in `(ψ, x)`. -/
theorem invLegendre_const_mul {ψ : ℝ → ℝ} {a x : ℝ} (ha : 0 ≤ a) :
    invLegendre (fun t ↦ a * ψ t) (a * x) = a * invLegendre ψ x := by
  have himg : (fun t : ℝ ↦ t⁻¹ * (a * ψ t + a * x)) '' Set.Ioi 0 =
      a • ((fun t : ℝ ↦ t⁻¹ * (ψ t + x)) '' Set.Ioi 0) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t⁻¹ * (ψ t + x), ⟨t, ht, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, by ring⟩
  rw [invLegendre_apply, invLegendre_apply, himg, Real.sInf_smul_of_nonneg ha, smul_eq_mul]

/-- Positive time-scaling identity `invLegendre (fun t ↦ ψ (b * t)) x = b * invLegendre ψ x`. -/
theorem invLegendre_comp_mul_left {ψ : ℝ → ℝ} {b x : ℝ} (hb : 0 < b) :
    invLegendre (fun t ↦ ψ (b * t)) x = b * invLegendre ψ x := by
  have himg : (fun t : ℝ ↦ t⁻¹ * (ψ (b * t) + x)) '' Set.Ioi 0 =
      b • ((fun s : ℝ ↦ s⁻¹ * (ψ s + x)) '' Set.Ioi 0) := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(b * t)⁻¹ * (ψ (b * t) + x), ⟨b * t, mul_pos hb ht, rfl⟩, ?_⟩
      field_simp [hb.ne', ht.ne']
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      refine ⟨s / b, div_pos hs hb, ?_⟩
      rw [mul_div_cancel₀ _ hb.ne']
      field_simp [hb.ne', hs.ne']
  rw [invLegendre_apply, invLegendre_apply, himg, Real.sInf_smul_of_nonneg hb.le, smul_eq_mul]

/-- Exact inverse Legendre transform of the quadratic profile `t ↦ v * t ^ 2 / 2`: for `v ≥ 0`
and `x ≥ 0`, `invLegendre (fun t ↦ v * t ^ 2 / 2) x = √(2 * v * x)`. -/
theorem invLegendre_quad_eq {v x : ℝ} (hv : 0 ≤ v) (hx : 0 ≤ x) :
    invLegendre (fun t ↦ v * t ^ 2 / 2) x = √(2 * v * x) := by
  rcases hv.eq_or_lt with rfl | hv_pos
  · have hfn : (fun t : ℝ ↦ (0 : ℝ) * t ^ 2 / 2) = fun _ ↦ 0 := by ext; simp
    have hψ₀ : ∀ t : ℝ, 0 < t → (0 : ℝ) ≤ (fun _ : ℝ ↦ (0 : ℝ)) t := fun _ _ ↦ le_rfl
    rw [hfn, mul_zero, zero_mul, Real.sqrt_zero]
    refine le_antisymm ?_ (invLegendre_nonneg hψ₀ hx)
    by_contra! hpos
    set L := invLegendre (fun _ : ℝ ↦ (0 : ℝ)) x
    have hL : L ≤ ((x + 1) / L)⁻¹ * (0 + x) :=
      invLegendre_le (div_pos (by linarith) hpos) hψ₀ hx
    have hlt : ((x + 1) / L)⁻¹ * (0 + x) < L := by
      rw [zero_add, inv_div, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  have hψ : ∀ t > 0, 0 ≤ v * t ^ 2 / 2 := fun t _ ↦ by positivity
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [mul_zero, Real.sqrt_zero]
    refine le_antisymm ?_ (invLegendre_nonneg hψ le_rfl)
    by_contra! hpos
    set L := invLegendre (fun t : ℝ ↦ v * t ^ 2 / 2) 0
    have hL : L ≤ (L / (v + 1))⁻¹ * (v * (L / (v + 1)) ^ 2 / 2 + 0) :=
      invLegendre_le (div_pos hpos (by linarith)) hψ le_rfl
    have heq : (L / (v + 1))⁻¹ * (v * (L / (v + 1)) ^ 2 / 2 + 0) = v / (2 * (v + 1)) * L := by
      field_simp [hpos.ne', (by linarith : v + 1 ≠ 0)]
      ring
    have hv_lt : v / (2 * (v + 1)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith
  have hsq_id : ∀ t > 0, t⁻¹ * (v * t ^ 2 / 2 + x) - √(2 * v * x) =
      (t * √v - √(2 * x)) ^ 2 / (2 * t) := by
    intro t ht
    have hprod : √v * √(2 * x) = √(2 * v * x) := by
      rw [← Real.sqrt_mul hv]
      congr 1; ring
    have hsqv : (√v) ^ 2 = v := Real.sq_sqrt hv
    have hsqx : (√(2 * x)) ^ 2 = 2 * x := Real.sq_sqrt (by linarith)
    rw [← hprod]
    field_simp [ht.ne']
    rw [sub_sq, mul_pow, hsqv, hsqx]
    ring
  refine le_antisymm ?_ ?_
  · set t₀ := √(2 * x) / √v
    have ht₀ : 0 < t₀ := div_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_pos.mpr hv_pos)
    have hle := invLegendre_le ht₀ hψ hx
    have hzero : t₀ * √v - √(2 * x) = 0 := by
      dsimp [t₀]
      rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hv_pos).ne', sub_self]
    have heq := hsq_id t₀ ht₀
    rw [hzero, zero_pow two_ne_zero, zero_div, sub_eq_zero] at heq
    linarith
  · rw [invLegendre_apply]
    refine le_csInf ((Set.nonempty_Ioi).image _) ?_
    rintro _ ⟨t, ht : 0 < t, rfl⟩
    dsimp only
    have hge : 0 ≤ (t * √v - √(2 * x)) ^ 2 / (2 * t) := by positivity
    linarith [hsq_id t ht]

/-! ### 2. Bercu–Delyon–Rio rational-barrier infimum -/

/-- **Bercu–Delyon–Rio (2015, eq. (2.17)) rational-barrier infimum**: for `c > 0`, `x > 0`, and
`v ≥ 0`,
`sInf ((fun t ↦ v * t / (2 * (1 - c * t)) + x / t) '' Set.Ioo 0 c⁻¹) = c * x + √(2 * x * v)`. -/
theorem sInf_bercu_eq {c x v : ℝ} (hc : 0 < c) (hx : 0 < x) (hv : 0 ≤ v) :
    sInf ((fun t : ℝ ↦ v * t / (2 * (1 - c * t)) + x / t) '' Set.Ioo 0 c⁻¹) =
      c * x + √(2 * x * v) := by
  rcases hv.eq_or_lt with rfl | hv_pos
  · have hfn : (fun t : ℝ ↦ 0 * t / (2 * (1 - c * t)) + x / t) = fun t ↦ x / t := by
      ext t; simp
    rw [hfn, mul_zero, Real.sqrt_zero, add_zero]
    have hne : ((fun t : ℝ ↦ x / t) '' Set.Ioo 0 c⁻¹).Nonempty :=
      ⟨_, ⟨(2 * c)⁻¹, ⟨by positivity, inv_strictAnti₀ hc (by linarith)⟩, rfl⟩⟩
    have hlow : ∀ t ∈ Set.Ioo 0 c⁻¹, c * x ≤ x / t := by
      intro t ⟨ht0, htc⟩
      have hct1 : c * t < 1 := by
        simpa [mul_inv_cancel₀ hc.ne'] using mul_lt_mul_of_pos_left htc hc
      rw [le_div_iff₀ ht0]
      nlinarith
    have hbdd : BddBelow ((fun t : ℝ ↦ x / t) '' Set.Ioo 0 c⁻¹) := by
      refine ⟨c * x, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact hlow t ht
    refine le_antisymm ?_ (le_csInf hne ?_)
    · by_contra! hgt
      set L := sInf ((fun t : ℝ ↦ x / t) '' Set.Ioo 0 c⁻¹)
      have hL_pos : 0 < L := lt_trans (mul_pos hc hx) hgt
      have hxL_lt : x / L < c⁻¹ := by
        rw [← one_div, div_lt_div_iff₀ hL_pos hc]
        linarith
      have hxL_pos : 0 < x / L := div_pos hx hL_pos
      set t := (x / L + c⁻¹) / 2
      have ht_pos : 0 < t := by dsimp [t]; positivity
      have htc : t < c⁻¹ := by dsimp [t]; linarith
      have ht_mem : t ∈ Set.Ioo 0 c⁻¹ := ⟨ht_pos, htc⟩
      have hL_le : L ≤ x / t := csInf_le hbdd ⟨t, ht_mem, rfl⟩
      have hxt_lt : x / t < L := by
        rw [div_lt_iff₀ ht_pos]
        have ht_gt : x / L < t := by dsimp [t]; linarith
        have hmul := mul_lt_mul_of_pos_right ht_gt hL_pos
        rwa [div_mul_cancel₀ _ hL_pos.ne', mul_comm] at hmul
      linarith
    · rintro _ ⟨t, ht, rfl⟩
      exact hlow t ht
  · have hne : ((fun t : ℝ ↦ v * t / (2 * (1 - c * t)) + x / t) '' Set.Ioo 0 c⁻¹).Nonempty :=
      ⟨_, ⟨(2 * c)⁻¹, ⟨by positivity, inv_strictAnti₀ hc (by linarith)⟩, rfl⟩⟩
    have hid : ∀ t ∈ Set.Ioo 0 c⁻¹,
        v * t / (2 * (1 - c * t)) + x / t - (c * x + √(2 * x * v)) =
          (t * √v - √(2 * x) * (1 - c * t)) ^ 2 / (2 * t * (1 - c * t)) := by
      intro t ⟨ht0, htc⟩
      have h1ct : 0 < 1 - c * t := by
        have := mul_lt_mul_of_pos_left htc hc
        rw [mul_inv_cancel₀ hc.ne'] at this
        linarith
      have hprod : √v * √(2 * x) = √(2 * x * v) := by
        rw [← Real.sqrt_mul hv]
        congr 1; ring
      have hsqv : (√v) ^ 2 = v := Real.sq_sqrt hv
      have hsqx : (√(2 * x)) ^ 2 = 2 * x := Real.sq_sqrt (by linarith)
      have hA : v * t / (2 * (1 - c * t)) * (2 * t * (1 - c * t)) = v * t ^ 2 := by
        rw [div_mul_eq_mul_div,
          show v * t * (2 * t * (1 - c * t)) = v * t ^ 2 * (2 * (1 - c * t)) by ring,
          mul_div_cancel_right₀ _ (by positivity)]
      have hB : x / t * (2 * t * (1 - c * t)) = 2 * x * (1 - c * t) := by
        rw [div_mul_eq_mul_div,
          show x * (2 * t * (1 - c * t)) = 2 * x * (1 - c * t) * t by ring,
          mul_div_cancel_right₀ _ ht0.ne']
      rw [eq_div_iff (by positivity), sub_mul, add_mul, hA, hB, ← hprod, sub_sq, mul_pow,
        mul_pow, hsqv, hsqx]
      ring
    have hlow : ∀ t ∈ Set.Ioo 0 c⁻¹,
        c * x + √(2 * x * v) ≤ v * t / (2 * (1 - c * t)) + x / t := by
      intro t ht_mem
      have ht0 := ht_mem.1
      have h1ct : 0 < 1 - c * t := by
        have := mul_lt_mul_of_pos_left ht_mem.2 hc
        rw [mul_inv_cancel₀ hc.ne'] at this
        linarith
      have hsq : 0 ≤ (t * √v - √(2 * x) * (1 - c * t)) ^ 2 / (2 * t * (1 - c * t)) := by
        positivity
      linarith [hid t ht_mem]
    have hbdd : BddBelow
        ((fun t : ℝ ↦ v * t / (2 * (1 - c * t)) + x / t) '' Set.Ioo 0 c⁻¹) := by
      refine ⟨c * x + √(2 * x * v), ?_⟩
      rintro _ ⟨t, ht_mem, rfl⟩
      exact hlow t ht_mem
    refine le_antisymm ?_ (le_csInf hne ?_)
    · set s := √(2 * x)
      set r := √v
      have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
      have hr : 0 < r := Real.sqrt_pos.mpr hv_pos
      have hden : 0 < c * s + r := by positivity
      set t₀ := s / (c * s + r)
      have ht₀_mem : t₀ ∈ Set.Ioo 0 c⁻¹ := by
        refine ⟨div_pos hs hden, ?_⟩
        rw [← one_div, div_lt_div_iff₀ hden hc]
        linarith
      have hle := csInf_le hbdd ⟨t₀, ht₀_mem, rfl⟩
      have hzero : t₀ * r - s * (1 - c * t₀) = 0 := by
        have ht₀_mul : t₀ * (c * s + r) = s := div_mul_cancel₀ s hden.ne'
        apply mul_right_cancel₀ hden.ne'
        rw [zero_mul, sub_mul, mul_sub, mul_one]
        linear_combination (r + c * s) * ht₀_mul
      have heq := hid t₀ ht₀_mem
      rw [hzero, zero_pow two_ne_zero, zero_div, sub_eq_zero] at heq
      linarith
    · rintro _ ⟨t, ht_mem, rfl⟩
      exact hlow t ht_mem

/-- Inverse-Legendre integrand form of `sInf_bercu_eq`: for `c > 0`, `x > 0`, and `v ≥ 0`,
`sInf ((fun t ↦ t⁻¹ * (v * t ^ 2 / (2 * (1 - c * t)) + x)) '' Set.Ioo 0 c⁻¹) = c * x + √(2*x*v)`. -/
theorem invLegendre_bercu_eq {c x v : ℝ} (hc : 0 < c) (hx : 0 < x) (hv : 0 ≤ v) :
    sInf ((fun t : ℝ ↦ t⁻¹ * (v * t ^ 2 / (2 * (1 - c * t)) + x)) '' Set.Ioo 0 c⁻¹) =
      c * x + √(2 * x * v) := by
  have himg :
      (fun t : ℝ ↦ t⁻¹ * (v * t ^ 2 / (2 * (1 - c * t)) + x)) '' Set.Ioo 0 c⁻¹ =
        (fun t : ℝ ↦ v * t / (2 * (1 - c * t)) + x / t) '' Set.Ioo 0 c⁻¹ := by
    refine Set.image_congr fun t ht ↦ ?_
    have ht0 : t ≠ 0 := ht.1.ne'
    have h1ct : 1 - c * t ≠ 0 := by
      have := mul_lt_mul_of_pos_left ht.2 hc
      rw [mul_inv_cancel₀ hc.ne'] at this
      linarith
    field_simp [ht0, h1ct]
  rw [himg]
  exact sInf_bercu_eq hc hx hv

/-- Upper bound for `invLegendre ψ x` by the Bercu–Delyon–Rio rational barrier when `ψ ≥ 0` on
`(0, ∞)` and `ψ t ≤ v * t ^ 2 / (2 * (1 - c * t))` on `(0, c⁻¹)`. -/
theorem invLegendre_le_bercu_of_le {c x v : ℝ} {ψ : ℝ → ℝ}
    (hc : 0 < c) (hx : 0 < x) (hv : 0 ≤ v)
    (hψ_nonneg : ∀ t > 0, 0 ≤ ψ t)
    (hψ_le : ∀ t ∈ Set.Ioo 0 c⁻¹, ψ t ≤ v * t ^ 2 / (2 * (1 - c * t))) :
    invLegendre ψ x ≤ c * x + √(2 * x * v) := by
  rw [← invLegendre_bercu_eq hc hx hv]
  refine le_csInf ⟨_, ⟨(2 * c)⁻¹, ⟨by positivity, inv_strictAnti₀ hc (by linarith)⟩, rfl⟩⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  calc
    invLegendre ψ x ≤ t⁻¹ * (ψ t + x) := invLegendre_le ht.1 hψ_nonneg hx.le
    _ ≤ t⁻¹ * (v * t ^ 2 / (2 * (1 - c * t)) + x) :=
      mul_le_mul_of_nonneg_left (add_le_add (hψ_le t ht) le_rfl) (inv_nonneg.mpr ht.1.le)

/-- Exact evaluation of `invLegendre ψ x` when `ψ t = v * t ^ 2 / (2 * (1 - c * t))` on
`(0, c⁻¹)` and `t⁻¹ * (ψ t + x) ≥ c * x + √(2 * x * v)` for all `t ≥ c⁻¹`. -/
theorem invLegendre_eq_bercu {c x v : ℝ} {ψ : ℝ → ℝ}
    (hc : 0 < c) (hx : 0 < x) (hv : 0 ≤ v)
    (hψ_eq : ∀ t ∈ Set.Ioo 0 c⁻¹, ψ t = v * t ^ 2 / (2 * (1 - c * t)))
    (hψ_ge : ∀ t : ℝ, c⁻¹ ≤ t → c * x + √(2 * x * v) ≤ t⁻¹ * (ψ t + x)) :
    invLegendre ψ x = c * x + √(2 * x * v) := by
  have hψ_nonneg : ∀ t > 0, 0 ≤ ψ t := by
    intro t ht
    by_cases htc : t < c⁻¹
    · rw [hψ_eq t ⟨ht, htc⟩]
      have h1ct : 0 < 1 - c * t := by
        have := mul_lt_mul_of_pos_left htc hc
        rw [mul_inv_cancel₀ hc.ne'] at this
        linarith
      positivity
    · have hge := hψ_ge t (not_lt.mp htc)
      have hmul := mul_le_mul_of_nonneg_left hge ht.le
      rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hmul
      have hct : 1 ≤ c * t := by
        simpa [mul_inv_cancel₀ hc.ne'] using mul_le_mul_of_nonneg_left (not_lt.mp htc) hc.le
      nlinarith [Real.sqrt_nonneg (2 * x * v)]
  refine le_antisymm
    (invLegendre_le_bercu_of_le hc hx hv hψ_nonneg fun t ht ↦ (hψ_eq t ht).le) ?_
  rw [invLegendre_apply]
  refine le_csInf ((Set.nonempty_Ioi).image _) ?_
  rintro _ ⟨t, ht : 0 < t, rfl⟩
  dsimp only
  by_cases htc : t < c⁻¹
  · rw [hψ_eq t ⟨ht, htc⟩, ← invLegendre_bercu_eq hc hx hv]
    refine csInf_le ?_ ⟨t, ⟨ht, htc⟩, rfl⟩
    refine ⟨0, ?_⟩
    rintro _ ⟨s, ⟨hs0, hsc⟩, rfl⟩
    dsimp only
    have h1cs : 0 < 1 - c * s := by
      have := mul_lt_mul_of_pos_left hsc hc
      rw [mul_inv_cancel₀ hc.ne'] at this
      linarith
    positivity
  · exact hψ_ge t (not_lt.mp htc)

end ProbabilityTheory

namespace Real

/-! ### 3. Log-root inequality -/

/-- **Log-root inequality**: for all `x > 0` and `q > 0`,
`Real.log x ≤ (q / Real.exp 1) * x ^ (1 / q)`. This follows in one step from `z ≤ exp (z - 1)` at
`z = log x / q`. -/
theorem log_le_div_exp_mul_rpow {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    Real.log x ≤ (q / Real.exp 1) * x ^ (1 / q) := by
  have hz : Real.log x / q ≤ Real.exp (Real.log x / q - 1) := by
    linarith [Real.add_one_le_exp (Real.log x / q - 1)]
  rw [Real.exp_sub, div_le_div_iff₀ hq (Real.exp_pos 1),
    show Real.log x / q = Real.log x * (1 / q) by ring, ← Real.rpow_def_of_pos hx] at hz
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos 1)]
  linarith

/-! ### 4. Factorial-tail inequality (Rio 2017, Lemma 3.6) -/

private lemma rio_poly_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1 + x - x ^ 2 / 3 - x ^ 3 / 24 + x ^ 5 / 720 + x ^ 6 / 2520 + x ^ 7 / 13440 := by
  by_cases hx2 : x ≤ 2
  · have hlin : 0 ≤ 1 - x / 3 - x ^ 2 / 24 := by nlinarith
    have h1 : 0 ≤ 1 + x - x ^ 2 / 3 - x ^ 3 / 24 := by
      calc
        0 ≤ 1 + x * (1 - x / 3 - x ^ 2 / 24) := by positivity
        _ = 1 + x - x ^ 2 / 3 - x ^ 3 / 24 := by ring
    linarith [show 0 ≤ x ^ 5 / 720 + x ^ 6 / 2520 + x ^ 7 / 13440 by positivity]
  push Not at hx2
  by_cases hx3 : x ≤ 3
  · set z := 3 - x
    have hz0 : 0 ≤ z := by linarith
    have hz1 : z ≤ 1 := by linarith
    have hid : 1 + x - x ^ 2 / 3 - x ^ 3 / 24 + x ^ 5 / 720 + x ^ 6 / 2520 + x ^ 7 / 13440 =
        (2977 / 4480 - 1367 / 2688 * z ^ 3) + 2707 / 4480 * z + 7103 / 13440 * z ^ 2 +
          z ^ 4 * (389 / 2688 - 911 / 40320 * z) + z ^ 6 * (79 / 40320 - 1 / 13440 * z) := by
      dsimp [z]; ring
    rw [hid]
    have hz3 : z ^ 3 ≤ 1 := pow_le_one₀ hz0 hz1
    have hA : 0 ≤ 2977 / 4480 - 1367 / 2688 * z ^ 3 := by linarith
    have hB : 0 ≤ 389 / 2688 - 911 / 40320 * z := by linarith
    have hC : 0 ≤ 79 / 40320 - 1 / 13440 * z := by linarith
    positivity
  push Not at hx3
  set y := x - 3
  have hy : 0 ≤ y := by linarith
  have hid : 1 + x - x ^ 2 / 3 - x ^ 3 / 24 + x ^ 5 / 720 + x ^ 6 / 2520 + x ^ 7 / 13440 =
      ((14206 / 13440 * y - 2707 / 4480) ^ 2 + 8942711 / 8601600) / (4 * (7103 / 13440)) +
        (1367 / 2688 * y ^ 3 + 389 / 2688 * y ^ 4 + 911 / 40320 * y ^ 5 +
          79 / 40320 * y ^ 6 + 1 / 13440 * y ^ 7) := by
    dsimp [y]; ring
  rw [hid]
  positivity

/-- For every `x ≥ 0`, the third-order exponential remainder satisfies
`Real.exp x - 1 - x - x ^ 2 / 2 ≤ (1 / 5) * x * Real.exp x`. -/
theorem exp_sub_one_sub_sub_sq_div_two_le_fifth_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - 1 - x - x ^ 2 / 2 ≤ (1 / 5) * x * Real.exp x := by
  have hs : HasSum (fun n : ℕ ↦ x ^ n / (n ! : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hsx : HasSum (fun n : ℕ ↦ x ^ (n + 1) / (n ! : ℝ)) (x * Real.exp x) := by
    simpa only [pow_succ', mul_div_assoc] using hs.mul_left x
  have hsx_tail : HasSum (fun n : ℕ ↦ x ^ (n + 9) / ((n + 8)! : ℝ))
      (x * Real.exp x - ∑ n ∈ Finset.range 8, x ^ (n + 1) / (n ! : ℝ)) := by
    have h := (hasSum_nat_add_iff' 8).2 hsx
    simpa only [Nat.add_assoc] using h
  have hs_tail : HasSum (fun n : ℕ ↦ x ^ (n + 9) / ((n + 9)! : ℝ))
      (Real.exp x - ∑ n ∈ Finset.range 9, x ^ n / (n ! : ℝ)) :=
    (hasSum_nat_add_iff' 9).2 hs
  have h5_tail : HasSum (fun n : ℕ ↦ 5 * (x ^ (n + 9) / ((n + 9)! : ℝ)))
      (5 * (Real.exp x - ∑ n ∈ Finset.range 9, x ^ n / (n ! : ℝ))) :=
    hs_tail.mul_left 5
  have htail_le :
      5 * (Real.exp x - ∑ n ∈ Finset.range 9, x ^ n / (n ! : ℝ)) ≤
        x * Real.exp x - ∑ n ∈ Finset.range 8, x ^ (n + 1) / (n ! : ℝ) := by
    refine hasSum_le (fun n ↦ ?_) h5_tail hsx_tail
    rw [Nat.factorial_succ (n + 8)]
    push_cast
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have h5n : (5 : ℝ) ≤ (n : ℝ) + 8 + 1 := by linarith
    have hpow : 0 ≤ x ^ (n + 9) * ((n + 8)! : ℝ) := by positivity
    calc
      5 * x ^ (n + 9) * ((n + 8)! : ℝ) = 5 * (x ^ (n + 9) * ((n + 8)! : ℝ)) := by ring
      _ ≤ ((n : ℝ) + 8 + 1) * (x ^ (n + 9) * ((n + 8)! : ℝ)) :=
        mul_le_mul_of_nonneg_right h5n hpow
      _ = x ^ (n + 9) * (((n : ℝ) + 8 + 1) * ((n + 8)! : ℝ)) := by ring
  have hdiff_id :
      (∑ n ∈ Finset.range 8, x ^ (n + 1) / (n ! : ℝ)) -
        5 * ((∑ n ∈ Finset.range 9, x ^ n / (n ! : ℝ)) - (1 + x + x ^ 2 / 2)) =
      x * (1 + x - x ^ 2 / 3 - x ^ 3 / 24 + x ^ 5 / 720 + x ^ 6 / 2520 + x ^ 7 / 13440) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial]
    ring
  have hpoly : 0 ≤ x * (1 + x - x ^ 2 / 3 - x ^ 3 / 24 +
      x ^ 5 / 720 + x ^ 6 / 2520 + x ^ 7 / 13440) :=
    mul_nonneg hx (rio_poly_nonneg hx)
  linarith

/-- For `q > 0` and `x ≥ 0`,
`∑' k : ℕ, (if q ≤ (k : ℝ) then x ^ k / (k ! : ℝ) else 0) ≤ (1 / q) * x * Real.exp x`. -/
theorem tsum_ite_div_factorial_le_div {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) :
    ∑' k : ℕ, (if q ≤ (k : ℝ) then x ^ k / (Nat.factorial k : ℝ) else 0) ≤
      (1 / q) * x * Real.exp x := by
  let f : ℕ → ℝ := fun k ↦ if q ≤ (k : ℝ) then x ^ k / (Nat.factorial k : ℝ) else 0
  let g : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (1 / q) * x * (x ^ (k - 1) / ((k - 1)! : ℝ))
  have hf_sum : Summable f :=
    (Real.summable_pow_div_factorial x).of_nonneg_of_le
      (fun k ↦ by dsimp [f]; split_ifs <;> positivity)
      (fun k ↦ by
        dsimp [f]
        split_ifs
        · exact le_rfl
        · positivity)
  have hg_succ : HasSum (fun m : ℕ ↦ g (m + 1)) ((1 / q) * x * Real.exp x) := by
    have hs : HasSum (fun m : ℕ ↦ x ^ m / (Nat.factorial m : ℝ)) (Real.exp x) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp x
    simpa only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] using hs.mul_left ((1 / q) * x)
  have hg_sum : HasSum g ((1 / q) * x * Real.exp x) :=
    (hasSum_nat_add_iff' 1).mp (by simpa [g] using hg_succ)
  have hle : ∀ k : ℕ, f k ≤ g k := by
    intro k
    cases k with
    | zero =>
      have hnot : ¬ q ≤ ((0 : ℕ) : ℝ) := by simpa using hq
      simp only [f, g, hnot, ↓reduceIte, le_rfl]
    | succ m =>
      simp only [f, g, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
      split_ifs with hmk
      · have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / q :=
          one_div_le_one_div_of_le hq (by simpa using hmk)
        have hrew : x ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) =
            (1 / ((m : ℝ) + 1)) * x * (x ^ m / (Nat.factorial m : ℝ)) := by
          rw [Nat.factorial_succ, pow_succ']
          push_cast
          field_simp [show ((m : ℝ) + 1) ≠ 0 by positivity]
        rw [hrew]
        gcongr
      · positivity
  exact (hf_sum.tsum_le_tsum hle hg_sum.summable).trans_eq hg_sum.tsum_eq

/-- **Rio's factorial-tail inequality (Rio 2017, Lemma 3.6)**: for `q > 2` and `x ≥ 0`,
`∑' k : ℕ, (if q ≤ (k : ℝ) then x ^ k / (k ! : ℝ) else 0) ≤ min (1 / q) (1 / 5) * x * exp x`. -/
theorem tsum_ite_div_factorial_le {q x : ℝ} (hq : 2 < q) (hx : 0 ≤ x) :
    ∑' k : ℕ, (if q ≤ (k : ℝ) then x ^ k / (Nat.factorial k : ℝ) else 0) ≤
      min (1 / q) (1 / 5) * x * Real.exp x := by
  have hxe : 0 ≤ x * Real.exp x := mul_nonneg hx (Real.exp_pos x).le
  rw [mul_assoc, min_mul_of_nonneg _ _ hxe, ← mul_assoc, ← mul_assoc]
  refine le_min (tsum_ite_div_factorial_le_div (by linarith) hx) ?_
  let f : ℕ → ℝ := fun k ↦ if q ≤ (k : ℝ) then x ^ k / (Nat.factorial k : ℝ) else 0
  let h : ℕ → ℝ := fun k ↦ if 3 ≤ k then x ^ k / (Nat.factorial k : ℝ) else 0
  have hf_sum : Summable f :=
    (Real.summable_pow_div_factorial x).of_nonneg_of_le
      (fun k ↦ by dsimp [f]; split_ifs <;> positivity)
      (fun k ↦ by
        dsimp [f]
        split_ifs
        · exact le_rfl
        · positivity)
  have hs : HasSum (fun k : ℕ ↦ x ^ k / (Nat.factorial k : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp x
  have hh_sum : HasSum h (Real.exp x - 1 - x - x ^ 2 / 2) := by
    have hshift : HasSum (fun k : ℕ ↦ h (k + 3)) (Real.exp x - 1 - x - x ^ 2 / 2) := by
      have htail := (hasSum_nat_add_iff' 3).2 hs
      have hcongr : (fun k : ℕ ↦ h (k + 3)) = fun k : ℕ ↦ x ^ (k + 3) / ((k + 3)! : ℝ) := by
        ext k; simp [h]
      rw [hcongr]
      simpa [Finset.sum_range_succ, Nat.factorial, sub_sub] using htail
    exact (hasSum_nat_add_iff' 3).mp (by simpa [Finset.sum_range_succ, h] using hshift)
  have hfh : ∀ k : ℕ, f k ≤ h k := by
    intro k
    dsimp [f, h]
    split_ifs with hqk h3k h3k
    · exact le_rfl
    · exfalso
      have hk_lt : k ≤ 2 := by omega
      have hk_cast : (k : ℝ) ≤ 2 := by exact_mod_cast hk_lt
      linarith
    · positivity
    · exact le_rfl
  exact (hf_sum.tsum_le_tsum hfh hh_sum.summable).trans
    (hh_sum.tsum_eq.symm ▸ exp_sub_one_sub_sub_sq_div_two_le_fifth_mul_exp hx)

/-- Subtype `tsum` form of Rio's factorial-tail inequality (Rio 2017, Lemma 3.6): for `q > 2` and
`x ≥ 0`, `∑' k : {k : ℕ // q ≤ (k : ℝ)}, x ^ k.1 / (k.1 ! : ℝ) ≤ min (1 / q) (1 / 5) * x * exp x`.
-/
theorem tsum_div_factorial_le {q x : ℝ} (hq : 2 < q) (hx : 0 ≤ x) :
    ∑' k : {k : ℕ // q ≤ (k : ℝ)}, x ^ k.1 / (Nat.factorial k.1 : ℝ) ≤
      min (1 / q) (1 / 5) * x * Real.exp x := by
  have hsub : ∑' k : {k : ℕ // q ≤ (k : ℝ)}, x ^ k.1 / (Nat.factorial k.1 : ℝ) =
      ∑' k : ℕ, (if q ≤ (k : ℝ) then x ^ k / (Nat.factorial k : ℝ) else 0) := by
    change ∑' k : ↥({k : ℕ | q ≤ (k : ℝ)}), x ^ (k : ℕ) / (Nat.factorial (k : ℕ) : ℝ) = _
    rw [tsum_subtype {k : ℕ | q ≤ (k : ℝ)} (fun k ↦ x ^ k / (Nat.factorial k : ℝ))]
    refine tsum_congr fun k ↦ ?_
    simp [Set.indicator_apply]
  rw [hsub]
  exact tsum_ite_div_factorial_le hq hx

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- Equality in `Real.log_le_div_exp_mul_rpow` is attained at `x = Real.exp q` for every `q : ℝ`.
-/
theorem log_exp_eq_div_exp_mul_rpow (q : ℝ) :
    Real.log (Real.exp q) = (q / Real.exp 1) * (Real.exp q) ^ (1 / q) := by
  by_cases hq : q = 0
  · subst hq; simp
  rw [Real.log_exp, ← Real.exp_mul, mul_one_div_cancel hq, div_mul_cancel₀ _ (Real.exp_pos 1).ne']

/-- Non-vacuity and equality witness for `Real.log_le_div_exp_mul_rpow` at every `q > 0`. -/
theorem exists_eq_log_div_exp_mul_rpow {q : ℝ} (hq : 0 < q) :
    ∃ x > 0, Real.log x = (q / Real.exp 1) * x ^ (1 / q) := by
  refine ⟨Real.exp q, Real.exp_pos q, ?_⟩
  rw [Real.log_exp, ← Real.exp_mul, mul_one_div_cancel hq.ne',
    div_mul_cancel₀ _ (Real.exp_pos 1).ne']

end Real

namespace ProbabilityTheory

/-- Exact value of the Bercu–Delyon–Rio rational-barrier infimum at `(c, v, x) = (1, 2, 1)`. -/
theorem sInf_bercu_one_two_one :
    sInf ((fun t : ℝ ↦ 2 * t / (2 * (1 - 1 * t)) + 1 / t) '' Set.Ioo 0 (1 : ℝ)⁻¹) = 3 := by
  have h := sInf_bercu_eq (c := 1) (x := 1) (v := 2) one_pos one_pos (by norm_num)
  have h3 : (1 : ℝ) * 1 + √(2 * 1 * 2) = 3 := by
    rw [one_mul, mul_one, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rwa [h3] at h

/-- Joint non-vacuity witness for `invLegendre_eq_bercu` at `(c, v, x) = (1, 2, 1)`. -/
theorem exists_invLegendre_bercu_witness :
    ∃ (c x v : ℝ) (ψ : ℝ → ℝ),
      0 < c ∧ 0 < x ∧ 0 ≤ v ∧
        (∀ t ∈ Set.Ioo 0 c⁻¹, ψ t = v * t ^ 2 / (2 * (1 - c * t))) ∧
        (∀ t : ℝ, c⁻¹ ≤ t → c * x + √(2 * x * v) ≤ t⁻¹ * (ψ t + x)) ∧
        invLegendre ψ x = 3 := by
  have h3 : (1 : ℝ) * 1 + √(2 * 1 * 2) = 3 := by
    rw [one_mul, mul_one, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨1, 1, 2, fun t ↦ if t < 1 then 2 * t ^ 2 / (2 * (1 - 1 * t)) else 3 * t,
    one_pos, one_pos, by norm_num, ?_, ?_, ?_⟩
  · intro t ht
    have hlt : t < 1 := by simpa using ht.2
    simp [hlt]
  · intro t ht
    have h1 : ¬ t < 1 := by simpa using ht
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos (by simpa using ht)
    rw [h3]
    simp only [h1, ↓reduceIte]
    have heq : t⁻¹ * (3 * t + 1) = 3 + t⁻¹ := by field_simp [ht_pos.ne']
    rw [heq]
    linarith [inv_pos.mpr ht_pos]
  · have h := invLegendre_eq_bercu (c := 1) (x := 1) (v := 2)
      (ψ := fun t ↦ if t < 1 then 2 * t ^ 2 / (2 * (1 - 1 * t)) else 3 * t)
      one_pos one_pos (by norm_num)
      (fun t ht ↦ by
        have hlt : t < 1 := by simpa using ht.2
        simp [hlt])
      (fun t ht ↦ by
        have h1 : ¬ t < 1 := by simpa using ht
        have ht_pos : 0 < t := lt_of_lt_of_le one_pos (by simpa using ht)
        rw [h3]
        simp only [h1, ↓reduceIte]
        have heq : t⁻¹ * (3 * t + 1) = 3 + t⁻¹ := by field_simp [ht_pos.ne']
        rw [heq]
        linarith [inv_pos.mpr ht_pos])
    rwa [h3] at h

/-- Sharpness witness showing `invLegendre_add_le` fails when monotonicity of `t ↦ t⁻¹ * ψ t`
on `(0, ∞)` is omitted, even for smooth nonnegative functions `ψ₁, ψ₂` and `x > 0`. -/
theorem exists_not_invLegendre_add_le_of_not_monotoneOn :
    ∃ (ψ₁ ψ₂ : ℝ → ℝ) (x : ℝ),
      0 < x ∧ (∀ t > 0, 0 ≤ ψ₁ t) ∧ (∀ t > 0, 0 ≤ ψ₂ t) ∧
        invLegendre ψ₁ x + invLegendre ψ₂ x < invLegendre (ψ₁ + ψ₂) x := by
  let ψ₁ : ℝ → ℝ := fun t ↦ 4 * (t - 1) ^ 2
  let ψ₂ : ℝ → ℝ := fun t ↦ 4 * (t - 3) ^ 2
  refine ⟨ψ₁, ψ₂, 1, one_pos, fun t _ ↦ by positivity, fun t _ ↦ by positivity, ?_⟩
  have h1 : invLegendre ψ₁ 1 ≤ 1 := by
    refine (invLegendre_le (s := 1) one_pos (fun t _ ↦ by positivity) zero_le_one).trans_eq ?_
    norm_num [ψ₁]
  have h2 : invLegendre ψ₂ 1 ≤ 1 / 3 := by
    refine (invLegendre_le (s := 3) (by norm_num)
      (fun t _ ↦ by positivity) zero_le_one).trans_eq ?_
    norm_num [ψ₂]
  have hsum : 4 ≤ invLegendre (ψ₁ + ψ₂) 1 := by
    rw [invLegendre_apply]
    refine le_csInf ((Set.nonempty_Ioi).image _) ?_
    rintro _ ⟨t, ht : 0 < t, rfl⟩
    dsimp only
    rw [mul_comm t⁻¹, ← div_eq_mul_inv, le_div_iff₀ ht]
    dsimp [ψ₁, ψ₂]
    nlinarith [sq_nonneg (t - 9 / 4)]
  linarith

private lemma invLegendre_linear_eq {c x : ℝ} (hx : 0 ≤ x) :
    invLegendre (fun t ↦ c * t) x = c := by
  rw [invLegendre_apply]
  have hne : ((fun t : ℝ ↦ t⁻¹ * (c * t + x)) '' Set.Ioi 0).Nonempty :=
    ⟨_, ⟨1, one_pos, rfl⟩⟩
  have hlow : ∀ t > 0, c ≤ t⁻¹ * (c * t + x) := by
    intro t ht
    have heq : t⁻¹ * (c * t + x) = c + t⁻¹ * x := by field_simp [ht.ne']
    rw [heq]
    linarith [mul_nonneg (inv_nonneg.mpr ht.le) hx]
  have hbdd : BddBelow ((fun t : ℝ ↦ t⁻¹ * (c * t + x)) '' Set.Ioi 0) := by
    refine ⟨c, ?_⟩
    rintro _ ⟨t, ht : 0 < t, rfl⟩
    exact hlow t ht
  refine le_antisymm ?_ (le_csInf hne ?_)
  · by_contra! hlt
    set L := sInf ((fun t : ℝ ↦ t⁻¹ * (c * t + x)) '' Set.Ioi 0)
    set t := (x + 1) / (L - c)
    have ht : 0 < t := div_pos (by linarith) (by linarith)
    have hle := csInf_le hbdd ⟨t, ht, rfl⟩
    have heq : t⁻¹ * (c * t + x) = c + x * (L - c) / (x + 1) := by
      dsimp [t]
      field_simp [(by linarith : L - c ≠ 0), (by linarith : x + 1 ≠ 0)]
    have hfrac : x * (L - c) / (x + 1) < L - c := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  · rintro _ ⟨t, ht : 0 < t, rfl⟩
    exact hlow t ht

/-- Non-vacuity witness showing that `invLegendre_add_le_of_bddBelow` applies to strictly negative
profiles with finite infima: nonnegativity of `ψ₁, ψ₂` is used in `invLegendre_add_le` only to
ensure boundedness below, not as a structural hypothesis for subadditivity. -/
theorem exists_invLegendre_add_le_of_neg :
    ∃ (ψ₁ ψ₂ : ℝ → ℝ) (x : ℝ),
      0 < x ∧
        (∀ t > 0, ψ₁ t < 0) ∧ (∀ t > 0, ψ₂ t < 0) ∧
        MonotoneOn (fun t ↦ t⁻¹ * ψ₁ t) (Set.Ioi 0) ∧
        MonotoneOn (fun t ↦ t⁻¹ * ψ₂ t) (Set.Ioi 0) ∧
        BddBelow ((fun t : ℝ ↦ t⁻¹ * ((ψ₁ + ψ₂) t + x)) '' Set.Ioi 0) ∧
        invLegendre (ψ₁ + ψ₂) x = invLegendre ψ₁ x + invLegendre ψ₂ x := by
  let ψ₁ : ℝ → ℝ := fun t ↦ (-1 : ℝ) * t
  let ψ₂ : ℝ → ℝ := fun t ↦ (-2 : ℝ) * t
  have hsum : ψ₁ + ψ₂ = fun t ↦ (-3 : ℝ) * t := by
    ext t
    simp only [Pi.add_apply, ψ₁, ψ₂]
    ring
  refine ⟨ψ₁, ψ₂, 1, one_pos,
    fun t ht ↦ by dsimp [ψ₁]; linarith,
    fun t ht ↦ by dsimp [ψ₂]; linarith,
    ?_, ?_, ?_, ?_⟩
  · intro a ha b hb _
    have ha0 : a ≠ 0 := (Set.mem_Ioi.mp ha).ne'
    have hb0 : b ≠ 0 := (Set.mem_Ioi.mp hb).ne'
    dsimp [ψ₁]
    field_simp [ha0, hb0]
    exact le_rfl
  · intro a ha b hb _
    have ha0 : a ≠ 0 := (Set.mem_Ioi.mp ha).ne'
    have hb0 : b ≠ 0 := (Set.mem_Ioi.mp hb).ne'
    dsimp [ψ₂]
    field_simp [ha0, hb0]
    exact le_rfl
  · refine ⟨-3, ?_⟩
    rintro _ ⟨t, ht : 0 < t, rfl⟩
    dsimp only
    rw [hsum]
    have heq : t⁻¹ * ((-3 : ℝ) * t + 1) = -3 + t⁻¹ := by field_simp [ht.ne']
    rw [heq]
    linarith [inv_pos.mpr ht]
  · rw [hsum, invLegendre_linear_eq zero_le_one,
      invLegendre_linear_eq zero_le_one, invLegendre_linear_eq zero_le_one]
    norm_num

end ProbabilityTheory
