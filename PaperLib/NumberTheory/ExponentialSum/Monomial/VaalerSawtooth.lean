module

public import PaperLib.NumberTheory.Analytic.VaalerApproximation

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic

/-!
# Sawtooth Function, Vaaler's Bandlimited Approximation, and Multiplicative Interval Separation

This module develops the classical sawtooth function $\psi(x) = x - \lfloor x \rfloor - 1/2$
(`CircleMethod.sawtooth`), its connection to Vaaler's bandlimited trigonometric polynomial
`CircleMethod.vaalerSawtooth` and Fejér error majorant `CircleMethod.vaalerError`, weighted
sawtooth exponential-sum bounds, and additive and multiplicative interval-indicator separation
estimates via Vaaler's method:

- **Sawtooth function (`CircleMethod.sawtooth`)**: periodicity, parity away from integers, floor and
  natural-floor difference identities (`CircleMethod.floor_sub_floor_eq_sub_sawtooth`,
  `CircleMethod.natFloor_sub_natFloor_eq_sub_sawtooth`), and exact half-open interval indicator
  decomposition (`ite_mem_Ioc_eq_sub_sawtooth`).
- **Vaaler's weight, complex exponential-sum expansions, and quadratic Fejér decay**: cotangent
  form `CircleMethod.vaalerWeight_eq_cot_of_ne_zero`, uniform magnitude bound
  `CircleMethod.abs_vaalerWeight_le_one`, symmetric `CircleMethod.stdExp` expansions
  `CircleMethod.vaalerSawtooth_coe_eq_neg_sum` and `CircleMethod.vaalerError_coe_eq_sum`,
  closed-form sine-square evaluation `CircleMethod.vaalerError_eq_sin_sq`, nearest-integer
  quadratic decay `CircleMethod.vaalerError_le_inv_distInt_sq`, and the sawtooth approximation
  bound `CircleMethod.abs_vaalerSawtooth_sub_sawtooth_le`.
- **Weighted sawtooth and interval-separation exponential-sum bounds**: weighted sawtooth sum
  bound `CircleMethod.abs_sum_mul_sawtooth_le_vaaler`, additive interval-indicator separation on
  $[0, 1)$ (`CircleMethod.norm_sum_filter_mem_Ioc_le_vaaler`), and multiplicative dyadic product
  separation $D < m n \le 2 D$ (`CircleMethod.norm_sum_filter_prod_mem_Ioc_le_vaaler`).

## Main declarations

- `CircleMethod.sawtooth`, `CircleMethod.sawtooth_eq_fract_sub_half`,
  `CircleMethod.sawtooth_eq_periodicBernoulli_one`, `CircleMethod.sawtooth_periodic`,
  `CircleMethod.abs_sawtooth_le_half`, `CircleMethod.sawtooth_of_mem_Ico`,
  `CircleMethod.sawtooth_neg_of_not_int`, `CircleMethod.floor_sub_floor_eq_sub_sawtooth`,
  `CircleMethod.natFloor_sub_natFloor_eq_sub_sawtooth`, `CircleMethod.ite_mem_Ioc_eq_sub_sawtooth`:
  the sawtooth function and its floor-difference and interval-indicator identities.
- `CircleMethod.vaalerWeight_eq_cot_of_ne_zero`, `CircleMethod.abs_vaalerWeight_le_one`,
  `CircleMethod.vaalerSawtooth_coe_eq_neg_sum`, `CircleMethod.vaalerError_coe_eq_sum`,
  `CircleMethod.vaalerError_eq_sin_sq`, `CircleMethod.vaalerError_le_inv_distInt_sq`,
  `CircleMethod.abs_vaalerSawtooth_sub_sawtooth_le`: cotangent formula for `vaalerWeight`,
  complex Fourier expansions, quadratic Fejér decay, and Vaaler's sawtooth inequality.
- `CircleMethod.abs_sum_mul_sawtooth_le_vaaler`, `CircleMethod.norm_sum_filter_mem_Ioc_le_vaaler`,
  `CircleMethod.norm_sum_filter_prod_mem_Ioc_le_vaaler`: weighted sawtooth sum bound and additive
  and multiplicative interval separation bounds.
-/

public section

/-! ### 1. The Sawtooth Function `CircleMethod.sawtooth` -/

namespace CircleMethod

/-- The $1$-periodic sawtooth function $\psi(x) = x - \lfloor x \rfloor - 1 / 2$ on $\mathbb{R}$. -/
noncomputable def sawtooth (x : ℝ) : ℝ :=
  x - ⌊x⌋ - 1 / 2

/-- Definitional unfolding of `CircleMethod.sawtooth`. -/
theorem sawtooth_def (x : ℝ) : sawtooth x = x - ⌊x⌋ - 1 / 2 := by rfl

/-- Fractional-part representation $\psi(x) = \{x\} - 1 / 2$ of `CircleMethod.sawtooth`. -/
theorem sawtooth_eq_fract_sub_half (x : ℝ) : sawtooth x = Int.fract x - 1 / 2 := by
  rw [sawtooth_def, Int.fract]

/-- Identification of `CircleMethod.sawtooth` with the first periodic Bernoulli function
`Asymptotics.periodicBernoulli 1`. -/
theorem sawtooth_eq_periodicBernoulli_one (x : ℝ) :
    sawtooth x = Asymptotics.periodicBernoulli 1 x := by
  rw [sawtooth_eq_fract_sub_half, Asymptotics.periodicBernoulli_one_eq]

/-- Evaluation $\psi(0) = -1 / 2$ of `CircleMethod.sawtooth` at $0$. -/
@[simp, grind =]
theorem sawtooth_zero : sawtooth 0 = -(1 / 2) := by
  simp [sawtooth_def]

/-- At every integer $m \in \mathbb{Z}$, $\psi(m) = -1 / 2$. -/
@[simp, grind =]
theorem sawtooth_intCast (m : ℤ) : sawtooth (m : ℝ) = -(1 / 2) := by
  simp [sawtooth_def]

/-- At every natural number $n \in \mathbb{N}$, $\psi(n) = -1 / 2$. -/
@[simp, grind =]
theorem sawtooth_natCast (n : ℕ) : sawtooth (n : ℝ) = -(1 / 2) := by
  exact_mod_cast sawtooth_intCast n

/-- Integer-translation invariance $\psi(x + m) = \psi(x)$ for $m \in \mathbb{Z}$. -/
@[simp, grind =]
theorem sawtooth_add_intCast (x : ℝ) (m : ℤ) : sawtooth (x + m) = sawtooth x := by
  rw [sawtooth_eq_fract_sub_half, sawtooth_eq_fract_sub_half, Int.fract_add_intCast]

/-- Integer-subtraction invariance $\psi(x - m) = \psi(x)$ for $m \in \mathbb{Z}$. -/
@[simp, grind =]
theorem sawtooth_sub_intCast (x : ℝ) (m : ℤ) : sawtooth (x - m) = sawtooth x := by
  rw [sawtooth_eq_fract_sub_half, sawtooth_eq_fract_sub_half, Int.fract_sub_intCast]

/-- Unit-shift invariance $\psi(x + 1) = \psi(x)$ of `CircleMethod.sawtooth`. -/
@[simp, grind =]
theorem sawtooth_add_one (x : ℝ) : sawtooth (x + 1) = sawtooth x := by
  simpa using sawtooth_add_intCast x 1

/-- Unit-subtraction invariance $\psi(x - 1) = \psi(x)$ of `CircleMethod.sawtooth`. -/
@[simp, grind =]
theorem sawtooth_sub_one (x : ℝ) : sawtooth (x - 1) = sawtooth x := by
  simpa using sawtooth_sub_intCast x 1

/-- The sawtooth function `CircleMethod.sawtooth` is periodic with period $1$. -/
theorem sawtooth_periodic : Function.Periodic sawtooth 1 :=
  sawtooth_add_one

/-- Uniform bound $|\psi(x)| \le 1 / 2$ for every $x \in \mathbb{R}$. -/
theorem abs_sawtooth_le_half (x : ℝ) : |sawtooth x| ≤ 1 / 2 := by
  rw [sawtooth_eq_fract_sub_half, abs_le]
  exact ⟨by linarith [Int.fract_nonneg x], by linarith [Int.fract_lt_one x]⟩

/-- On $[0, 1)$, the sawtooth function equals $x - 1 / 2$. -/
theorem sawtooth_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico 0 1) : sawtooth x = x - 1 / 2 := by
  rw [sawtooth_eq_fract_sub_half, Int.fract_eq_self.mpr hx]

/-- Oddness $\psi(-x) = -\psi(x)$ of `CircleMethod.sawtooth` at every non-integer
$x \in \mathbb{R}$. -/
theorem sawtooth_neg_of_not_int {x : ℝ} (hx : ∀ m : ℤ, x ≠ m) :
    sawtooth (-x) = -sawtooth x := by
  have hfr_ne : Int.fract x ≠ 0 := by
    rw [ne_eq, Int.fract_eq_zero_iff]
    exact fun ⟨m, hm⟩ ↦ hx m hm.symm
  rw [sawtooth_eq_fract_sub_half, sawtooth_eq_fract_sub_half, Int.fract_neg hfr_ne]
  ring

/-- Exact floor-difference identity $\lfloor u \rfloor - \lfloor v \rfloor = u - v - \psi(u) +
\psi(v)$ for all $u, v \in \mathbb{R}$. -/
theorem floor_sub_floor_eq_sub_sawtooth (u v : ℝ) :
    ((⌊u⌋ : ℝ) - (⌊v⌋ : ℝ)) = u - v - sawtooth u + sawtooth v := by
  rw [sawtooth_def, sawtooth_def]
  ring

/-- Exact natural-floor difference identity $\lfloor u \rfloor_+ - \lfloor v \rfloor_+ =
u - v - \psi(u) + \psi(v)$ for nonnegative reals $u, v \ge 0$. -/
theorem natFloor_sub_natFloor_eq_sub_sawtooth {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ((⌊u⌋₊ : ℝ) - (⌊v⌋₊ : ℝ)) = u - v - sawtooth u + sawtooth v := by
  have huZ : (⌊u⌋₊ : ℤ) = ⌊u⌋ := by
    rw [← Int.floor_toNat, Int.toNat_of_nonneg (Int.floor_nonneg.mpr hu)]
  have hvZ : (⌊v⌋₊ : ℤ) = ⌊v⌋ := by
    rw [← Int.floor_toNat, Int.toNat_of_nonneg (Int.floor_nonneg.mpr hv)]
  have huR : (⌊u⌋₊ : ℝ) = (⌊u⌋ : ℝ) := by exact_mod_cast huZ
  have hvR : (⌊v⌋₊ : ℝ) = (⌊v⌋ : ℝ) := by exact_mod_cast hvZ
  rw [huR, hvR]
  exact floor_sub_floor_eq_sub_sawtooth u v

/-- Exact half-open interval indicator identity on $[0, 1)$: for $0 \le a \le b < 1$ and
$y \in [0, 1)$ with $y \ne a$ and $y \ne b$,
$\mathbf{1}_{(a, b]}(y) = (b - a) - \psi(y - a) + \psi(y - b)$. -/
theorem ite_mem_Ioc_eq_sub_sawtooth {a b y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1)
    (hy : y ∈ Set.Ico 0 1) (hya : y ≠ a) (hyb : y ≠ b) :
    (if y ∈ Set.Ioc a b then (1 : ℝ) else 0) = (b - a) - sawtooth (y - a) + sawtooth (y - b) := by
  rw [Set.mem_Ico] at hy
  have hsaw_neg {z : ℝ} (hz0 : -1 < z) (hz1 : z < 0) : sawtooth z = z + 1 / 2 := by
    rw [← sawtooth_add_one, sawtooth_of_mem_Ico ⟨by linarith, by linarith⟩]
    ring
  rcases lt_or_gt_of_ne hya with hlt_a | hgt_a
  · have hlt_b : y < b := hlt_a.trans_le hab
    have hnot : y ∉ Set.Ioc a b := fun h ↦ not_lt.mpr hlt_a.le h.1
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
      hsaw_neg (z := y - b) (by linarith) (by linarith),
      hsaw_neg (z := y - a) (by linarith) (by linarith)]
    ring
  · rcases lt_or_gt_of_ne hyb with hlt_b | hgt_b
    · have hmem : y ∈ Set.Ioc a b := ⟨hgt_a, hlt_b.le⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmem)),
        hsaw_neg (z := y - b) (by linarith) (by linarith),
        sawtooth_of_mem_Ico (x := y - a) ⟨by linarith, by linarith⟩]
      ring
    · have hnot : y ∉ Set.Ioc a b := fun h ↦ not_le.mpr hgt_b h.2
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)),
        sawtooth_of_mem_Ico (x := y - b) ⟨by linarith, by linarith⟩,
        sawtooth_of_mem_Ico (x := y - a) ⟨by linarith, by linarith⟩]
      ring

/-! ### 2. Vaaler's Weight, Complex Exponential Expansions, and Fejér Decay -/

/-- Cotangent formula $W(t) = \pi t (1 - |t|) \cot(\pi t) + |t|$ for `CircleMethod.vaalerWeight`
at every $t$ with $0 < |t| < 1$. -/
theorem vaalerWeight_eq_cot_of_ne_zero {t : ℝ} (ht : t ≠ 0) (ht1 : |t| < 1) :
    vaalerWeight t = Real.pi * t * (1 - |t|) * Real.cot (Real.pi * t) + |t| := by
  rw [vaalerWeight_of_ne_zero ht ht1]
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · rw [abs_of_neg hneg, show Real.pi * (-t) = -(Real.pi * t) by ring,
      Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]
    ring
  · rw [abs_of_pos hpos]

/-- Uniform magnitude bound $|W(t)| \le 1$ on $[-1, 1]$ for `CircleMethod.vaalerWeight`. -/
theorem abs_vaalerWeight_le_one {t : ℝ} (ht : |t| ≤ 1) : |vaalerWeight t| ≤ 1 := by
  rw [abs_of_nonneg (vaalerWeight_nonneg ht)]
  exact vaalerWeight_le_one ht

/-- Symmetric complex exponential-sum formula for `(vaalerSawtooth H x : ℂ)`:
$$\psi^*_H(x) = -\sum_{1 \le |h| \le H} (2\pi i h)^{-1} W\!\left(\frac{h}{H + 1}\right) e(h x).$$ -/
theorem vaalerSawtooth_coe_eq_neg_sum (H : ℕ) (x : ℝ) :
    (vaalerSawtooth H x : ℂ) =
      -∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
        (2 * (Real.pi : ℂ) * Complex.I * (h : ℂ))⁻¹ *
          (vaalerWeight ((h : ℝ) / ((H : ℝ) + 1)) : ℂ) * stdExp ((h : ℝ) * x) := by
  rw [vaalerSawtooth_eq_sum_stdExp, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  rw [Finset.mem_erase, Finset.mem_Icc] at hh
  have hnot : ¬ (h = 0 ∨ (H : ℤ) < |h|) := by
    rw [not_or, not_lt]
    exact ⟨hh.1, abs_le.mpr hh.2⟩
  simp only [vaalerCoeff_def, hnot, ↓reduceIte]
  ring

/-- Symmetric complex exponential-sum formula for `(vaalerError H x : ℂ)`:
$$\sigma_H(x) = \frac{1}{2(H + 1)} \sum_{|h| \le H} \left(1 - \frac{|h|}{H + 1}\right) e(h x).$$ -/
theorem vaalerError_coe_eq_sum (H : ℕ) (x : ℝ) :
    (vaalerError H x : ℂ) =
      (2 * ((H : ℂ) + 1))⁻¹ *
        ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
          ((1 - |(h : ℝ)| / ((H : ℝ) + 1) : ℝ) : ℂ) * stdExp ((h : ℝ) * x) := by
  rw [vaalerError_eq_sum_stdExp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  rw [Finset.mem_Icc] at hh
  have hnot : ¬ ((H : ℤ) < |h|) := not_lt.mpr (abs_le.mpr hh)
  simp only [vaalerErrorCoeff_def, hnot, ↓reduceIte]
  push_cast
  ring

private lemma norm_stdExp_sub_one_eq_two_abs_sin (u : ℝ) :
    ‖stdExp u - 1‖ = 2 * |Real.sin (Real.pi * u)| := by
  have hexp : stdExp u = Complex.exp (Complex.I * ((2 * Real.pi * u : ℝ) : ℂ)) := by
    rw [stdExp_def]
    push_cast
    ring_nf
  rw [hexp, Complex.norm_exp_I_mul_ofReal_sub_one,
    show (2 * Real.pi * u) / 2 = Real.pi * u by ring, Real.norm_eq_abs, abs_mul,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]

/-- Closed-form Fejér evaluation $\sigma_H(x) = \frac{\sin^2(\pi (H + 1) x)}{2 (H + 1)^2
\sin^2(\pi x)}$ whenever $\sin(\pi x) \ne 0$. -/
theorem vaalerError_eq_sin_sq {H : ℕ} {x : ℝ} (hx : Real.sin (Real.pi * x) ≠ 0) :
    vaalerError H x =
      Real.sin (Real.pi * ((H : ℝ) + 1) * x) ^ 2 /
        (2 * ((H : ℝ) + 1) ^ 2 * Real.sin (Real.pi * x) ^ 2) := by
  rw [vaalerError_eq_fejer_norm_sq]
  have hne1 : stdExp x ≠ 1 := by
    intro heq
    have hnorm := norm_stdExp_sub_one_eq_two_abs_sin x
    rw [heq, sub_self, norm_zero] at hnorm
    exact hx (abs_eq_zero.mp (by linarith))
  have hsum : ∑ k ∈ Finset.range (H + 1), stdExp ((k : ℝ) * x) =
      (stdExp (((H : ℝ) + 1) * x) - 1) / (stdExp x - 1) := by
    have hcongr : ∑ k ∈ Finset.range (H + 1), stdExp ((k : ℝ) * x) =
        ∑ k ∈ Finset.range (H + 1), stdExp x ^ k :=
      Finset.sum_congr rfl fun k _ ↦ stdExp_nat_mul k x
    rw [hcongr, geom_sum_eq hne1, ← stdExp_nat_mul]
    push_cast
    rfl
  rw [hsum, norm_div, div_pow, norm_stdExp_sub_one_eq_two_abs_sin,
    norm_stdExp_sub_one_eq_two_abs_sin, mul_pow, mul_pow, sq_abs, sq_abs,
    show Real.pi * (((H : ℝ) + 1) * x) = Real.pi * ((H : ℝ) + 1) * x by ring]
  have hH1 : (H : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hH1, hx]

/-- Nearest-integer quadratic decay $\sigma_H(x) \le \bigl(8 (H + 1)^2 \|x\|^2\bigr)^{-1}$ for
every $H \in \mathbb{N}$ and every $x \in \mathbb{R}$ with $\|x\| \ne 0$. -/
theorem vaalerError_le_inv_distInt_sq {H : ℕ} {x : ℝ} (hx : Real.distInt x ≠ 0) :
    vaalerError H x ≤ (8 * ((H : ℝ) + 1) ^ 2 * Real.distInt x ^ 2)⁻¹ := by
  have hpos : 0 < Real.distInt x := lt_of_le_of_ne (Real.distInt_nonneg x) (Ne.symm hx)
  have h4 := four_mul_distInt_le_norm_stdExp_sub_one x
  have hne1 : stdExp x ≠ 1 := fun heq ↦ by
    rw [heq, sub_self, norm_zero] at h4
    linarith
  have hsum : ∑ k ∈ Finset.range (H + 1), stdExp ((k : ℝ) * x) =
      (stdExp x ^ (H + 1) - 1) / (stdExp x - 1) := by
    rw [← geom_sum_eq hne1]
    exact Finset.sum_congr rfl fun k _ ↦ stdExp_nat_mul k x
  have hnum : ‖stdExp x ^ (H + 1) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by norm_num [norm_pow])
  have hquot : ‖(stdExp x ^ (H + 1) - 1) / (stdExp x - 1)‖ ≤ 2 / (4 * Real.distInt x) := by
    rw [norm_div]
    exact div_le_div₀ zero_le_two hnum (by positivity) h4
  have hsq : ‖(stdExp x ^ (H + 1) - 1) / (stdExp x - 1)‖ ^ 2 ≤ (2 / (4 * Real.distInt x)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hquot 2
  rw [vaalerError_eq_fejer_norm_sq, hsum]
  have hH1 : (H : ℝ) + 1 ≠ 0 := by positivity
  refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq ?_
  field_simp [hH1, hx]
  ring

/-- **Vaaler's sawtooth inequality**: $|\psi^*_H(x) - \psi(x)| \le \sigma_H(x)$ for every
$H \in \mathbb{N}$ and every $x \in \mathbb{R}$. -/
theorem abs_vaalerSawtooth_sub_sawtooth_le (H : ℕ) (x : ℝ) :
    |vaalerSawtooth H x - sawtooth x| ≤ vaalerError H x := by
  rw [sawtooth_eq_periodicBernoulli_one]
  exact abs_vaalerSawtooth_sub_periodicBernoulli_le H x

/-! ### 3. Weighted Sawtooth Exponential-Sum Bound and Interval Separation -/

private lemma sum_erase_zero_Icc_pair {M : Type*} [AddCommMonoid M] (H : ℕ) (f : ℤ → M) :
    ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0, f h =
      ∑ h ∈ Finset.Icc 1 H, (f (h : ℤ) + f (-(h : ℤ))) := by
  induction H with
  | zero => simp
  | succ H ih =>
    have hsp : (Finset.Icc (-((H + 1 : ℕ) : ℤ)) ((H + 1 : ℕ) : ℤ)).erase 0 =
        insert ((H + 1 : ℕ) : ℤ) (insert (-((H + 1 : ℕ) : ℤ))
          ((Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0)) := by
      ext h; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc : Finset.Icc 1 (H + 1) = insert (H + 1) (Finset.Icc 1 H) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih, hIcc,
      Finset.sum_insert (by simp)]
    abel

private lemma norm_sum_real_mul_stdExp_neg {ι : Type*} (s : Finset ι) (w y : ι → ℝ) (h : ℕ) :
    ‖∑ i ∈ s, (w i : ℂ) * stdExp (((-(h : ℤ) : ℤ) : ℝ) * y i)‖ =
      ‖∑ i ∈ s, (w i : ℂ) * stdExp ((h : ℝ) * y i)‖ := by
  have hconj : (∑ i ∈ s, (w i : ℂ) * stdExp (((-(h : ℤ) : ℤ) : ℝ) * y i)) =
      star (∑ i ∈ s, (w i : ℂ) * stdExp ((h : ℝ) * y i)) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_stdExp,
      Int.cast_neg, Int.cast_natCast, neg_mul]
  rw [hconj, norm_star]

/-- **Weighted Vaaler sawtooth exponential-sum bound**: for nonnegative weights $w_i \ge 0$,
real phases $y_i \in \mathbb{R}$, and any truncation $H \in \mathbb{N}$,
$$\Bigl|\sum_{i \in s} w_i\,\psi(y_i)\Bigr| \le \frac{1}{2(H + 1)} \sum_{i \in s} w_i +
  2 \sum_{h = 1}^{H} \frac{1}{h} \Bigl\|\sum_{i \in s} w_i\,e(h y_i)\Bigr\|.$$ -/
theorem abs_sum_mul_sawtooth_le_vaaler {ι : Type*} (s : Finset ι) (w y : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (H : ℕ) :
    |∑ i ∈ s, w i * sawtooth (y i)| ≤
      (2 * ((H : ℝ) + 1))⁻¹ * (∑ i ∈ s, w i) +
        2 * ∑ h ∈ Finset.Icc 1 H, (h : ℝ)⁻¹ * ‖∑ i ∈ s, (w i : ℂ) * stdExp ((h : ℝ) * y i)‖ := by
  have hpoint : ∀ i ∈ s,
      |w i * sawtooth (y i) - w i * vaalerSawtooth H (y i)| ≤ w i * vaalerError H (y i) := by
    intro i hi
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw i hi), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (abs_vaalerSawtooth_sub_sawtooth_le H (y i)) (hw i hi)
  have hsplit : |∑ i ∈ s, w i * sawtooth (y i)| ≤
      |∑ i ∈ s, w i * vaalerSawtooth H (y i)| + ∑ i ∈ s, w i * vaalerError H (y i) := by
    rw [show (∑ i ∈ s, w i * sawtooth (y i)) =
        (∑ i ∈ s, w i * vaalerSawtooth H (y i)) +
          ∑ i ∈ s, (w i * sawtooth (y i) - w i * vaalerSawtooth H (y i)) by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact (abs_add_le _ _).trans (add_le_add le_rfl
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpoint)))
  have hsaw_bound : |∑ i ∈ s, w i * vaalerSawtooth H (y i)| ≤
      ∑ h ∈ Finset.Icc 1 H,
        2 * (2 * Real.pi * (h : ℝ))⁻¹ * ‖∑ i ∈ s, (w i : ℂ) * stdExp ((h : ℝ) * y i)‖ := by
    have hcoe : ((∑ i ∈ s, w i * vaalerSawtooth H (y i) : ℝ) : ℂ) =
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
          vaalerCoeff H h * ∑ i ∈ s, (w i : ℂ) * stdExp ((h : ℝ) * y i) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, vaalerSawtooth_eq_sum_stdExp,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hnorm := congrArg norm hcoe
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
    rw [hnorm]
    refine (norm_sum_le _ _).trans ?_
    rw [sum_erase_zero_Icc_pair]
    refine Finset.sum_le_sum fun h hh ↦ ?_
    rw [Finset.mem_Icc] at hh
    have hh0 : (h : ℤ) ≠ 0 := by omega
    have hnh0 : -(h : ℤ) ≠ 0 := by omega
    rw [norm_mul, norm_mul, Int.cast_natCast, norm_sum_real_mul_stdExp_neg, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hc1 := norm_vaalerCoeff_le H hh0
    have hc2 := norm_vaalerCoeff_le H hnh0
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg h), one_div] at hc1
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg h), one_div] at hc2
    linarith
  have herr_bound : ∑ i ∈ s, w i * vaalerError H (y i) ≤
      (2 * ((H : ℝ) + 1))⁻¹ * (∑ i ∈ s, w i) +
        ∑ h ∈ Finset.Icc 1 H,
          ((H : ℝ) + 1)⁻¹ * ‖∑ i ∈ s, (w i : ℂ) * stdExp ((h : ℝ) * y i)‖ := by
    have hcoe : ((∑ i ∈ s, w i * vaalerError H (y i) : ℝ) : ℂ) =
        vaalerErrorCoeff H 0 * (∑ i ∈ s, (w i : ℂ)) +
          ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0,
            vaalerErrorCoeff H h * ∑ i ∈ s, (w i : ℂ) * stdExp ((h : ℝ) * y i) := by
      have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(H : ℤ)) (H : ℤ) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hexp : ((∑ i ∈ s, w i * vaalerError H (y i) : ℝ) : ℂ) =
          ∑ h ∈ Finset.Icc (-(H : ℤ)) (H : ℤ),
            vaalerErrorCoeff H h * ∑ i ∈ s, (w i : ℂ) * stdExp ((h : ℝ) * y i) := by
        simp only [Complex.ofReal_sum, Complex.ofReal_mul, vaalerError_eq_sum_stdExp,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, ← Finset.add_sum_erase (Finset.Icc (-(H : ℤ)) (H : ℤ)) _ h0_mem]
      simp
    have herr_nn : 0 ≤ ∑ i ∈ s, w i * vaalerError H (y i) :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (vaalerError_nonneg H (y i))
    have hnorm := congrArg norm hcoe
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg herr_nn] at hnorm
    rw [hnorm]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have hw_nn : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hw
      rw [vaalerErrorCoeff_zero, ← Complex.ofReal_sum, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hw_nn]
      have h0_norm : ‖(1 / (2 * ((H : ℂ) + 1)) : ℂ)‖ = (2 * ((H : ℝ) + 1))⁻¹ := by
        rw [one_div, norm_inv, show (2 * ((H : ℂ) + 1) : ℂ) = ((2 * ((H : ℝ) + 1) : ℝ) : ℂ) by
          push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [h0_norm]
    · refine (norm_sum_le _ _).trans ?_
      rw [sum_erase_zero_Icc_pair]
      refine Finset.sum_le_sum fun h _ ↦ ?_
      rw [norm_mul, norm_mul, Int.cast_natCast, norm_sum_real_mul_stdExp_neg, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have he1 := norm_vaalerErrorCoeff_le H (h : ℤ)
      have he2 := norm_vaalerErrorCoeff_le H (-(h : ℤ))
      have hH1 : (H : ℝ) + 1 ≠ 0 := by positivity
      have hsum_eq : 1 / (2 * ((H : ℝ) + 1)) + 1 / (2 * ((H : ℝ) + 1)) = ((H : ℝ) + 1)⁻¹ := by
        field_simp [hH1]; ring
      linarith
  have hcomb :
      (∑ h ∈ Finset.Icc 1 H,
          2 * (2 * Real.pi * (h : ℝ))⁻¹ * ‖∑ i ∈ s, (w i : ℂ) * stdExp ((h : ℝ) * y i)‖) +
        (∑ h ∈ Finset.Icc 1 H,
          ((H : ℝ) + 1)⁻¹ * ‖∑ i ∈ s, (w i : ℂ) * stdExp ((h : ℝ) * y i)‖) ≤
      2 * ∑ h ∈ Finset.Icc 1 H, (h : ℝ)⁻¹ * ‖∑ i ∈ s, (w i : ℂ) * stdExp ((h : ℝ) * y i)‖ := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh ↦ ?_
    rw [Finset.mem_Icc] at hh
    rw [← add_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hh_pos : (0 : ℝ) < h := Nat.cast_pos.mpr hh.1
    have hH_pos : (0 : ℝ) < (H : ℝ) + 1 := by positivity
    have h1 : 2 * (2 * Real.pi * (h : ℝ))⁻¹ ≤ (h : ℝ)⁻¹ := by
      rw [show 2 * (2 * Real.pi * (h : ℝ))⁻¹ = (Real.pi)⁻¹ * (h : ℝ)⁻¹ by
        field_simp [Real.pi_ne_zero, hh_pos.ne']]
      refine mul_le_of_le_one_left (inv_nonneg.mpr hh_pos.le) ?_
      exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
    have h2 : ((H : ℝ) + 1)⁻¹ ≤ (h : ℝ)⁻¹ :=
      inv_anti₀ hh_pos (by exact_mod_cast (by omega : h ≤ H + 1))
    linarith
  linarith

/-- **Additive interval-indicator separation on $[0, 1)$ via Vaaler**: for $0 \le a \le b < 1$,
$\delta > 0$, points $y_i \in [0, 1)$ separated from $a$ and $b$ modulo $1$ by at least $\delta$,
complex weights $F_i \in \mathbb{C}$, and any truncation $J \in \mathbb{N}$,
$$\Bigl\|\sum_{\substack{i \in s \\ y_i \in (a, b]}} F_i\Bigr\| \le (b - a)\Bigl\|\sum_{i \in s}
  F_i\Bigr\| + 2 \sum_{1 \le |j| \le J} \frac{1}{2\pi |j|} \Bigl\|\sum_{i \in s} F_i\,e(j y_i)
  \Bigr\| + \frac{1}{4 (J + 1)^2 \delta^2} \sum_{i \in s} \|F_i\|.$$ -/
theorem norm_sum_filter_mem_Ioc_le_vaaler {ι : Type*} (s : Finset ι) (y : ι → ℝ) (F : ι → ℂ)
    {a b δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) (hδ : 0 < δ)
    (hy : ∀ i ∈ s, y i ∈ Set.Ico 0 1)
    (hsep : ∀ i ∈ s, δ ≤ Real.distInt (y i - a) ∧ δ ≤ Real.distInt (y i - b)) (J : ℕ) :
    ‖∑ i ∈ s with y i ∈ Set.Ioc a b, F i‖ ≤
      (b - a) * ‖∑ i ∈ s, F i‖ +
        2 * (∑ j ∈ (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0,
          (2 * Real.pi * |(j : ℝ)|)⁻¹ * ‖∑ i ∈ s, F i * stdExp ((j : ℝ) * y i)‖) +
        (4 * ((J : ℝ) + 1) ^ 2 * δ ^ 2)⁻¹ * ∑ i ∈ s, ‖F i‖ := by
  classical
  have hind : (∑ i ∈ s with y i ∈ Set.Ioc a b, F i) =
      ∑ i ∈ s, F i * ((if y i ∈ Set.Ioc a b then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have hdecomp : ∀ i ∈ s,
      ((if y i ∈ Set.Ioc a b then (1 : ℝ) else 0 : ℝ) : ℂ) =
        ((b - a : ℝ) : ℂ) +
          ((vaalerSawtooth J (y i - b) : ℂ) - (vaalerSawtooth J (y i - a) : ℂ)) -
          (((vaalerSawtooth J (y i - b) - sawtooth (y i - b)) -
            (vaalerSawtooth J (y i - a) - sawtooth (y i - a)) : ℝ) : ℂ) := by
    intro i hi
    have hne_a : y i ≠ a := fun heq ↦ by
      have := (hsep i hi).1
      rw [heq, sub_self, Real.distInt_zero] at this
      linarith
    have hne_b : y i ≠ b := fun heq ↦ by
      have := (hsep i hi).2
      rw [heq, sub_self, Real.distInt_zero] at this
      linarith
    rw [ite_mem_Ioc_eq_sub_sawtooth ha hab hb (hy i hi) hne_a hne_b]
    push_cast
    ring
  have hsum_eq : (∑ i ∈ s with y i ∈ Set.Ioc a b, F i) =
      ((b - a : ℝ) : ℂ) * (∑ i ∈ s, F i) +
        (∑ i ∈ s, F i * ((vaalerSawtooth J (y i - b) : ℂ) - (vaalerSawtooth J (y i - a) : ℂ))) -
        ∑ i ∈ s, F i * (((vaalerSawtooth J (y i - b) - sawtooth (y i - b)) -
          (vaalerSawtooth J (y i - a) - sawtooth (y i - a)) : ℝ) : ℂ) := by
    rw [hind, Finset.sum_congr rfl fun i hi ↦ by rw [hdecomp i hi], Finset.mul_sum]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmain_norm : ‖((b - a : ℝ) : ℂ) * (∑ i ∈ s, F i)‖ = (b - a) * ‖∑ i ∈ s, F i‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)]
  have htrig_bound :
      ‖∑ i ∈ s, F i * ((vaalerSawtooth J (y i - b) : ℂ) - (vaalerSawtooth J (y i - a) : ℂ))‖ ≤
        2 * ∑ j ∈ (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0,
          (2 * Real.pi * |(j : ℝ)|)⁻¹ * ‖∑ i ∈ s, F i * stdExp ((j : ℝ) * y i)‖ := by
    have hfour :
        (∑ i ∈ s, F i * ((vaalerSawtooth J (y i - b) : ℂ) - (vaalerSawtooth J (y i - a) : ℂ))) =
          ∑ j ∈ (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0,
            (vaalerCoeff J j * (stdExp (-((j : ℝ) * b)) - stdExp (-((j : ℝ) * a)))) *
              ∑ i ∈ s, F i * stdExp ((j : ℝ) * y i) := by
      have hterm : ∀ i ∈ s,
          F i * ((vaalerSawtooth J (y i - b) : ℂ) - (vaalerSawtooth J (y i - a) : ℂ)) =
            ∑ j ∈ (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0,
              (vaalerCoeff J j * (stdExp (-((j : ℝ) * b)) - stdExp (-((j : ℝ) * a)))) *
                (F i * stdExp ((j : ℝ) * y i)) := by
        intro i _
        rw [vaalerSawtooth_eq_sum_stdExp, vaalerSawtooth_eq_sum_stdExp, ← Finset.sum_sub_distrib,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show (j : ℝ) * (y i - b) = (j : ℝ) * y i + -((j : ℝ) * b) by ring,
          show (j : ℝ) * (y i - a) = (j : ℝ) * y i + -((j : ℝ) * a) by ring,
          stdExp_add, stdExp_add]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hfour]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_erase] at hj
    rw [norm_mul, norm_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hc := norm_vaalerCoeff_le J hj.1
    have he : ‖stdExp (-((j : ℝ) * b)) - stdExp (-((j : ℝ) * a))‖ ≤ 2 :=
      (norm_sub_le _ _).trans_eq (by simp [norm_stdExp]; norm_num)
    refine (mul_le_mul hc he (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [one_div, mul_comm]
  have herr_bound :
      ‖∑ i ∈ s, F i * (((vaalerSawtooth J (y i - b) - sawtooth (y i - b)) -
          (vaalerSawtooth J (y i - a) - sawtooth (y i - a)) : ℝ) : ℂ)‖ ≤
        (4 * ((J : ℝ) + 1) ^ 2 * δ ^ 2)⁻¹ * ∑ i ∈ s, ‖F i‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hda_ne : Real.distInt (y i - a) ≠ 0 := (hδ.trans_le (hsep i hi).1).ne'
    have hdb_ne : Real.distInt (y i - b) ≠ 0 := (hδ.trans_le (hsep i hi).2).ne'
    have h1 : |vaalerSawtooth J (y i - b) - sawtooth (y i - b)| ≤
        (8 * ((J : ℝ) + 1) ^ 2 * δ ^ 2)⁻¹ := by
      refine (abs_vaalerSawtooth_sub_sawtooth_le J (y i - b)).trans
        ((vaalerError_le_inv_distInt_sq hdb_ne).trans ?_)
      refine inv_anti₀ (by positivity) ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le (hsep i hi).2 2) (by positivity)
    have h2 : |vaalerSawtooth J (y i - a) - sawtooth (y i - a)| ≤
        (8 * ((J : ℝ) + 1) ^ 2 * δ ^ 2)⁻¹ := by
      refine (abs_vaalerSawtooth_sub_sawtooth_le J (y i - a)).trans
        ((vaalerError_le_inv_distInt_sq hda_ne).trans ?_)
      refine inv_anti₀ (by positivity) ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le (hsep i hi).1 2) (by positivity)
    have hsum_inv : (8 * ((J : ℝ) + 1) ^ 2 * δ ^ 2)⁻¹ + (8 * ((J : ℝ) + 1) ^ 2 * δ ^ 2)⁻¹ =
        (4 * ((J : ℝ) + 1) ^ 2 * δ ^ 2)⁻¹ := by
      have hJ1 : (J : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hJ1, hδ.ne']
      ring
    exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq hsum_inv)
  rw [hsum_eq]
  calc ‖((b - a : ℝ) : ℂ) * (∑ i ∈ s, F i) +
          (∑ i ∈ s, F i * ((vaalerSawtooth J (y i - b) : ℂ) - (vaalerSawtooth J (y i - a) : ℂ))) -
          ∑ i ∈ s, F i * (((vaalerSawtooth J (y i - b) - sawtooth (y i - b)) -
            (vaalerSawtooth J (y i - a) - sawtooth (y i - a)) : ℝ) : ℂ)‖
      ≤ ‖((b - a : ℝ) : ℂ) * (∑ i ∈ s, F i) +
          (∑ i ∈ s, F i * ((vaalerSawtooth J (y i - b) : ℂ) -
            (vaalerSawtooth J (y i - a) : ℂ)))‖ +
        ‖∑ i ∈ s, F i * (((vaalerSawtooth J (y i - b) - sawtooth (y i - b)) -
          (vaalerSawtooth J (y i - a) - sawtooth (y i - a)) : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ (‖((b - a : ℝ) : ℂ) * (∑ i ∈ s, F i)‖ +
          ‖∑ i ∈ s, F i * ((vaalerSawtooth J (y i - b) : ℂ) -
            (vaalerSawtooth J (y i - a) : ℂ))‖) +
        ‖∑ i ∈ s, F i * (((vaalerSawtooth J (y i - b) - sawtooth (y i - b)) -
          (vaalerSawtooth J (y i - a) - sawtooth (y i - a)) : ℝ) : ℂ)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (b - a) * ‖∑ i ∈ s, F i‖ +
          2 * (∑ j ∈ (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0,
            (2 * Real.pi * |(j : ℝ)|)⁻¹ * ‖∑ i ∈ s, F i * stdExp ((j : ℝ) * y i)‖) +
          (4 * ((J : ℝ) + 1) ^ 2 * δ ^ 2)⁻¹ * ∑ i ∈ s, ‖F i‖ := by
        rw [hmain_norm]
        exact add_le_add (add_le_add le_rfl htrig_bound) herr_bound

private lemma abs_le_distInt_of_abs_le_half {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |u| ≤ Real.distInt u := by
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq u
  rw [hm]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have htri : |(m : ℝ)| ≤ |u - m| + |u| := by
      simpa [abs_sub_comm (m : ℝ) u] using abs_sub_le (m : ℝ) u 0
    linarith

private lemma inv_sixteen_mul_le_abs_log_nat_sub_half {D : ℝ} (hD : 1 ≤ D) {N M : ℕ}
    (hN_pos : 1 ≤ N) (hM_lt : (M : ℝ) + 1 / 2 < 4 * D) :
    (16 * D)⁻¹ ≤ |Real.log (N : ℝ) - Real.log ((M : ℝ) + 1 / 2)| := by
  have hNR_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hMR_pos : (0 : ℝ) < (M : ℝ) + 1 / 2 := by positivity
  have hlog_lower {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
      (v - u) / v ≤ Real.log v - Real.log u := by
    have hv : 0 < v := hu.trans_le huv
    have hle := Real.one_sub_inv_le_log_of_pos (div_pos hv hu)
    rw [inv_div, Real.log_div hv.ne' hu.ne', show 1 - u / v = (v - u) / v by field_simp [hv.ne']]
      at hle
    exact hle
  rcases le_or_gt N M with hNM | hMN
  · have hNM_R : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
    have hlt : (N : ℝ) < (M : ℝ) + 1 / 2 := by linarith
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Real.log_lt_log hNR_pos hlt))]
    calc (16 * D)⁻¹ ≤ (1 / 2 : ℝ) / (4 * D) := by
          rw [show (1 / 2 : ℝ) / (4 * D) = (8 * D)⁻¹ by field_simp; ring]
          exact inv_anti₀ (by positivity) (by linarith)
      _ ≤ (((M : ℝ) + 1 / 2) - (N : ℝ)) / ((M : ℝ) + 1 / 2) := by
          have h1 : (1 / 2 : ℝ) ≤ ((M : ℝ) + 1 / 2) - (N : ℝ) := by linarith
          exact (div_le_div_of_nonneg_left (by positivity) hMR_pos hM_lt.le).trans
            (div_le_div_of_nonneg_right h1 hMR_pos.le)
      _ ≤ Real.log ((M : ℝ) + 1 / 2) - Real.log (N : ℝ) := hlog_lower hNR_pos hlt.le
  · have hMN_R : (M : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hMN
    have hlt : (M : ℝ) + 1 / 2 < (N : ℝ) := by linarith
    rw [abs_of_pos (sub_pos.mpr (Real.log_lt_log hMR_pos hlt))]
    rcases le_or_gt (N : ℝ) (8 * D) with hN8 | hN8
    · calc (16 * D)⁻¹ = (1 / 2 : ℝ) / (8 * D) := by field_simp; ring
        _ ≤ ((N : ℝ) - ((M : ℝ) + 1 / 2)) / (N : ℝ) := by
            have h1 : (1 / 2 : ℝ) ≤ (N : ℝ) - ((M : ℝ) + 1 / 2) := by linarith
            exact (div_le_div_of_nonneg_left (by positivity) hNR_pos hN8).trans
              (div_le_div_of_nonneg_right h1 hNR_pos.le)
        _ ≤ Real.log (N : ℝ) - Real.log ((M : ℝ) + 1 / 2) := hlog_lower hMR_pos hlt.le
    · calc (16 * D)⁻¹ ≤ (1 / 2 : ℝ) := by
            rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
            exact inv_anti₀ two_pos (by linarith)
        _ = (8 * D - 4 * D) / (8 * D) := by field_simp [show D ≠ 0 by positivity]; ring
        _ ≤ Real.log (8 * D) - Real.log (4 * D) := hlog_lower (by positivity) (by linarith)
        _ ≤ Real.log (N : ℝ) - Real.log ((M : ℝ) + 1 / 2) :=
            sub_le_sub (Real.log_le_log (by positivity) hN8.le)
              (Real.log_le_log hMR_pos hM_lt.le)

private lemma nat_prod_mem_Ioc_iff_half_shift {D : ℝ} (hD : 0 ≤ D) (m n : ℕ) :
    (m : ℝ) * (n : ℝ) ∈ Set.Ioc D (2 * D) ↔
      (m : ℝ) * (n : ℝ) ∈ Set.Ioc ((⌊D⌋₊ : ℝ) + 1 / 2) ((⌊2 * D⌋₊ : ℝ) + 1 / 2) := by
  have hflD_le : (⌊D⌋₊ : ℝ) ≤ D := Nat.floor_le hD
  have hD_lt_fl : D < (⌊D⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one D
  have hfl2D_le : (⌊2 * D⌋₊ : ℝ) ≤ 2 * D := Nat.floor_le (by linarith)
  have h2D_lt_fl : 2 * D < (⌊2 * D⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * D)
  have hnat_eq : (m : ℝ) * (n : ℝ) = ((m * n : ℕ) : ℝ) := by push_cast; rfl
  simp only [Set.mem_Ioc]
  constructor
  · rintro ⟨hgtD, hle2D⟩
    have hge_succ : ⌊D⌋₊ + 1 ≤ m * n := by
      by_contra hlt
      have hle_R : (m : ℝ) * (n : ℝ) ≤ (⌊D⌋₊ : ℝ) := by
        rw [hnat_eq]; exact_mod_cast (by omega : m * n ≤ ⌊D⌋₊)
      linarith
    have hle_fl2 : m * n ≤ ⌊2 * D⌋₊ := Nat.le_floor (by rw [← hnat_eq]; exact hle2D)
    have hge_R : (⌊D⌋₊ : ℝ) + 1 ≤ (m : ℝ) * (n : ℝ) := by
      rw [hnat_eq]; exact_mod_cast hge_succ
    have hle_R2 : (m : ℝ) * (n : ℝ) ≤ (⌊2 * D⌋₊ : ℝ) := by
      rw [hnat_eq]; exact_mod_cast hle_fl2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hgtA, hleB⟩
    have hgt_fl : ⌊D⌋₊ < m * n := by
      by_contra hle
      have hle_R : (m : ℝ) * (n : ℝ) ≤ (⌊D⌋₊ : ℝ) := by
        rw [hnat_eq]; exact_mod_cast not_lt.mp hle
      linarith
    have hle_fl2 : m * n ≤ ⌊2 * D⌋₊ := by
      by_contra hgt
      have hge_R : (⌊2 * D⌋₊ : ℝ) + 1 ≤ (m : ℝ) * (n : ℝ) := by
        rw [hnat_eq]; exact_mod_cast (by omega : ⌊2 * D⌋₊ + 1 ≤ m * n)
      linarith
    have hge_R : (⌊D⌋₊ : ℝ) + 1 ≤ (m : ℝ) * (n : ℝ) := by
      rw [hnat_eq]; exact_mod_cast (by omega : ⌊D⌋₊ + 1 ≤ m * n)
    have hle_R2 : (m : ℝ) * (n : ℝ) ≤ (⌊2 * D⌋₊ : ℝ) := by
      rw [hnat_eq]; exact_mod_cast hle_fl2
    exact ⟨by linarith, by linarith⟩

/-- **Multiplicative dyadic product separation via Vaaler**: for finite subsets
$I_M, I_N \subseteq \mathbb{N}$ of positive integers whose products $m n$ lie in $[2^{-k} D, 2^k D]$
($D \ge 1$, $k \in \mathbb{N}$), complex weights $F(m, n) \in \mathbb{C}$, and any truncation
$J \in \mathbb{N}$ with $L = (2 k + 6) \log 2$,
$$\Bigl\|\sum_{\substack{(m, n) \in I_M \times I_N \\ D < m n \le 2 D}} F(m, n)\Bigr\| \le
  \Bigl\|\sum_{(m, n) \in I_M \times I_N} F(m, n)\Bigr\| +
  2 \sum_{1 \le |j| \le J} \frac{1}{2\pi |j|} \Bigl\|\sum_{(m, n) \in I_M \times I_N} F(m, n)\,
    e\!\left(\frac{j}{L}\log m\right) e\!\left(\frac{j}{L}\log n\right)\Bigr\| +
  \frac{64 L^2 D^2}{(J + 1)^2} \sum_{(m, n) \in I_M \times I_N} \|F(m, n)\|.$$ -/
theorem norm_sum_filter_prod_mem_Ioc_le_vaaler (I_M I_N : Finset ℕ) (F : ℕ × ℕ → ℂ)
    {D : ℝ} {k : ℕ} (hD : 1 ≤ D) (hM : ∀ m ∈ I_M, 1 ≤ m) (hN : ∀ n ∈ I_N, 1 ≤ n)
    (hprod : ∀ m ∈ I_M, ∀ n ∈ I_N,
      (2 : ℝ) ^ (-(k : ℤ)) * D ≤ (m : ℝ) * (n : ℝ) ∧ (m : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ k * D)
    (J : ℕ) :
    ‖∑ p ∈ I_M ×ˢ I_N with (p.1 : ℝ) * (p.2 : ℝ) ∈ Set.Ioc D (2 * D), F p‖ ≤
      ‖∑ p ∈ I_M ×ˢ I_N, F p‖ +
        2 * (∑ j ∈ (Finset.Icc (-(J : ℤ)) (J : ℤ)).erase 0,
          (2 * Real.pi * |(j : ℝ)|)⁻¹ *
            ‖∑ p ∈ I_M ×ˢ I_N, F p *
              stdExp (((j : ℝ) / ((2 * (k : ℝ) + 6) * Real.log 2)) * Real.log (p.1 : ℝ)) *
              stdExp (((j : ℝ) / ((2 * (k : ℝ) + 6) * Real.log 2)) * Real.log (p.2 : ℝ))‖) +
        (64 * ((2 * (k : ℝ) + 6) * Real.log 2) ^ 2 * D ^ 2 / ((J : ℝ) + 1) ^ 2) *
          ∑ p ∈ I_M ×ˢ I_N, ‖F p‖ := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk_nn : 0 ≤ (k : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg k) hlog2.le
  set L : ℝ := (2 * (k : ℝ) + 6) * Real.log 2
  have hL_pos : 0 < L := mul_pos (by positivity) hlog2
  have hL_half : L / 2 = (k : ℝ) * Real.log 2 + 3 * Real.log 2 := by dsimp [L]; ring
  set A : ℝ := (⌊D⌋₊ : ℝ) + 1 / 2
  set B : ℝ := (⌊2 * D⌋₊ : ℝ) + 1 / 2
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hAB : A ≤ B := by
    dsimp [A, B]
    have : (⌊D⌋₊ : ℝ) ≤ (⌊2 * D⌋₊ : ℝ) := by exact_mod_cast Nat.floor_mono (by linarith : D ≤ 2 * D)
    linarith
  have hA_gt_halfD : D / 2 < A := by
    dsimp [A]
    have h1 : (1 : ℝ) ≤ (⌊D⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hD
    linarith [Nat.lt_floor_add_one D]
  have hA_lt_2D : A < 2 * D := by
    dsimp [A]; linarith [Nat.floor_le (zero_le_one.trans hD)]
  have hB_lt_4D : B < 4 * D := by
    dsimp [B]; linarith [Nat.floor_le (by linarith : 0 ≤ 2 * D)]
  have hlogA_lo : Real.log D - Real.log 2 < Real.log A := by
    rw [← Real.log_div (by positivity) two_ne_zero]
    exact Real.log_lt_log (by positivity) hA_gt_halfD
  have hlogA_hi : Real.log A < Real.log D + Real.log 2 := by
    rw [← Real.log_mul (by positivity) two_ne_zero]
    exact Real.log_lt_log hA_pos (by linarith)
  have hlogB_lo : Real.log D - Real.log 2 < Real.log B :=
    hlogA_lo.trans_le (Real.log_le_log hA_pos hAB)
  have hlogB_hi : Real.log B < Real.log D + 2 * Real.log 2 := by
    have h4 : Real.log (4 * D) = Real.log D + 2 * Real.log 2 := by
      rw [mul_comm, Real.log_mul (by positivity) (by norm_num),
        show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      push_cast; rfl
    rw [← h4]
    exact Real.log_lt_log hB_pos hB_lt_4D
  have hlog_bounds : ∀ p ∈ I_M ×ˢ I_N,
      -(k : ℝ) * Real.log 2 + Real.log D ≤ Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ∧
        Real.log ((p.1 : ℝ) * (p.2 : ℝ)) ≤ (k : ℝ) * Real.log 2 + Real.log D := by
    intro p hp
    rw [Finset.mem_product] at hp
    have hm1 : 1 ≤ p.1 := hM p.1 hp.1
    have hn1 : 1 ≤ p.2 := hN p.2 hp.2
    have hmn_pos : (0 : ℝ) < (p.1 : ℝ) * (p.2 : ℝ) := by positivity
    obtain ⟨hlo, hhi⟩ := hprod p.1 hp.1 p.2 hp.2
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := by positivity
    have h1 := Real.log_le_log (mul_pos h2pow_pos (by positivity)) hlo
    rw [Real.log_mul h2pow_pos.ne' (by positivity), Real.log_zpow, Int.cast_neg,
      Int.cast_natCast] at h1
    have h2 := Real.log_le_log hmn_pos hhi
    have hlog_rhs : Real.log ((2 : ℝ) ^ k * D) = (k : ℝ) * Real.log 2 + Real.log D := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    rw [hlog_rhs] at h2
    exact ⟨h1, h2⟩
  let y : ℕ × ℕ → ℝ := fun p ↦ (Real.log ((p.1 : ℝ) * (p.2 : ℝ)) - Real.log D + L / 2) / L
  let a : ℝ := (Real.log A - Real.log D + L / 2) / L
  let b : ℝ := (Real.log B - Real.log D + L / 2) / L
  let δ : ℝ := (16 * L * D)⁻¹
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have ha0 : 0 ≤ a := div_nonneg (by rw [hL_half]; linarith) hL_pos.le
  have hab : a ≤ b :=
    div_le_div_of_nonneg_right (by linarith [Real.log_le_log hA_pos hAB]) hL_pos.le
  have hb1 : b < 1 := (div_lt_one hL_pos).mpr (by
    change Real.log B - Real.log D + L / 2 < L
    linarith [hL_half])
  have hy_mem : ∀ p ∈ I_M ×ˢ I_N, y p ∈ Set.Ico 0 1 := by
    intro p hp
    obtain ⟨hlo, hhi⟩ := hlog_bounds p hp
    refine ⟨div_nonneg (by
        change 0 ≤ Real.log ((p.1 : ℝ) * (p.2 : ℝ)) - Real.log D + L / 2
        linarith [hL_half]) hL_pos.le,
      (div_lt_one hL_pos).mpr (by
        change Real.log ((p.1 : ℝ) * (p.2 : ℝ)) - Real.log D + L / 2 < L
        linarith [hL_half])⟩
  have hsep : ∀ p ∈ I_M ×ˢ I_N, δ ≤ Real.distInt (y p - a) ∧ δ ≤ Real.distInt (y p - b) := by
    intro p hp
    obtain ⟨hlo, hhi⟩ := hlog_bounds p hp
    rw [Finset.mem_product] at hp
    have hprod_nat : 1 ≤ p.1 * p.2 := Nat.mul_pos (hM p.1 hp.1) (hN p.2 hp.2)
    have hsub_a : y p - a = (Real.log ((p.1 : ℝ) * (p.2 : ℝ)) - Real.log A) / L := by
      dsimp [y, a]; ring
    have hsub_b : y p - b = (Real.log ((p.1 : ℝ) * (p.2 : ℝ)) - Real.log B) / L := by
      dsimp [y, b]; ring
    have hhalf_a : |y p - a| ≤ 1 / 2 := by
      rw [hsub_a, abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos,
        show (1 / 2 : ℝ) * L = L / 2 by ring, hL_half, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hhalf_b : |y p - b| ≤ 1 / 2 := by
      rw [hsub_b, abs_div, abs_of_pos hL_pos, div_le_iff₀ hL_pos,
        show (1 / 2 : ℝ) * L = L / 2 by ring, hL_half, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hcast_prod : (p.1 : ℝ) * (p.2 : ℝ) = ((p.1 * p.2 : ℕ) : ℝ) := by push_cast; rfl
    constructor
    · refine ( ?_ : δ ≤ |y p - a|).trans (abs_le_distInt_of_abs_le_half hhalf_a)
      rw [hsub_a, hcast_prod, abs_div, abs_of_pos hL_pos]
      have h1 := inv_sixteen_mul_le_abs_log_nat_sub_half hD hprod_nat
        (M := ⌊D⌋₊) (by dsimp [A] at hA_lt_2D; linarith)
      rw [show δ = (16 * D)⁻¹ / L by dsimp [δ]; field_simp [hL_pos.ne']]
      exact div_le_div_of_nonneg_right h1 hL_pos.le
    · refine ( ?_ : δ ≤ |y p - b|).trans (abs_le_distInt_of_abs_le_half hhalf_b)
      rw [hsub_b, hcast_prod, abs_div, abs_of_pos hL_pos]
      have h1 := inv_sixteen_mul_le_abs_log_nat_sub_half hD hprod_nat (M := ⌊2 * D⌋₊) hB_lt_4D
      rw [show δ = (16 * D)⁻¹ / L by dsimp [δ]; field_simp [hL_pos.ne']]
      exact div_le_div_of_nonneg_right h1 hL_pos.le
  have hfilter_eq :
      (Finset.filter (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * (p.2 : ℝ) ∈ Set.Ioc D (2 * D)) (I_M ×ˢ I_N)) =
        Finset.filter (fun p : ℕ × ℕ ↦ y p ∈ Set.Ioc a b) (I_M ×ˢ I_N) := by
    ext p
    simp only [Finset.mem_filter]
    refine and_congr_right fun hp ↦ ?_
    rw [Finset.mem_product] at hp
    have hm1 : 1 ≤ p.1 := hM p.1 hp.1
    have hn1 : 1 ≤ p.2 := hN p.2 hp.2
    have hmn_pos : (0 : ℝ) < (p.1 : ℝ) * (p.2 : ℝ) := by positivity
    rw [nat_prod_mem_Ioc_iff_half_shift (zero_le_one.trans hD) p.1 p.2]
    dsimp [y, a, b, A, B]
    simp only [Set.mem_Ioc, div_lt_div_iff_of_pos_right hL_pos,
      div_le_div_iff_of_pos_right hL_pos]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith [Real.log_lt_log hA_pos h1], by linarith [Real.log_le_log hmn_pos h2]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(Real.log_lt_log_iff hA_pos hmn_pos).mp (by linarith),
        (Real.log_le_log_iff hmn_pos hB_pos).mp (by linarith)⟩
  have hmain := norm_sum_filter_mem_Ioc_le_vaaler (I_M ×ˢ I_N) y F ha0 hab hb1 hδ_pos hy_mem hsep J
  rw [← hfilter_eq] at hmain
  have hexp_norm : ∀ j : ℤ,
      ‖∑ p ∈ I_M ×ˢ I_N, F p * stdExp ((j : ℝ) * y p)‖ =
        ‖∑ p ∈ I_M ×ˢ I_N, F p *
          stdExp (((j : ℝ) / L) * Real.log (p.1 : ℝ)) *
          stdExp (((j : ℝ) / L) * Real.log (p.2 : ℝ))‖ := by
    intro j
    have hfac : (∑ p ∈ I_M ×ˢ I_N, F p * stdExp ((j : ℝ) * y p)) =
        stdExp ((j : ℝ) * ((-Real.log D + L / 2) / L)) *
          ∑ p ∈ I_M ×ˢ I_N, F p *
            stdExp (((j : ℝ) / L) * Real.log (p.1 : ℝ)) *
            stdExp (((j : ℝ) / L) * Real.log (p.2 : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_product] at hp
      have hm_ne : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hM p.1 hp.1; omega)
      have hn_ne : (p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hN p.2 hp.2; omega)
      have hy_split : (j : ℝ) * y p =
          (j : ℝ) * ((-Real.log D + L / 2) / L) +
            (((j : ℝ) / L) * Real.log (p.1 : ℝ) + ((j : ℝ) / L) * Real.log (p.2 : ℝ)) := by
        dsimp [y]
        rw [Real.log_mul hm_ne hn_ne]
        field_simp [hL_pos.ne']
        ring
      rw [hy_split, stdExp_add, stdExp_add]
      ring
    rw [hfac, norm_mul, norm_stdExp, one_mul]
  have herr_eq : (4 * ((J : ℝ) + 1) ^ 2 * δ ^ 2)⁻¹ =
      64 * L ^ 2 * D ^ 2 / ((J : ℝ) + 1) ^ 2 := by
    have hJ1 : (J : ℝ) + 1 ≠ 0 := by positivity
    dsimp [δ]
    field_simp [hJ1, hL_pos.ne', (zero_lt_one.trans_le hD).ne']
    ring
  refine hmain.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  · rw [Finset.sum_congr rfl fun j _ ↦ by rw [hexp_norm j]]
  · rw [herr_eq]

end CircleMethod
