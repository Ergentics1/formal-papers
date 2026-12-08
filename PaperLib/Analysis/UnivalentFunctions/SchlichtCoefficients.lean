module

public import PaperLib.Analysis.Complex.UnivalentDistortion.DeBranges
public import PaperLib.Analysis.Prestarlike.Basic

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Schlicht Taylor Coefficient Bounds, Odd-Lift Area Inequalities, and De Branges Corollaries

This module develops initial Taylor coefficient bounds, direct and odd square-root lift Gronwall
area inequalities, second Hankel determinant bounds, and `taylorCoeffZero` specializations of
de Branges's theorem $|a_n| \le n$ on the normalized univalent (*schlicht*) class $\mathcal{S}$
(`Complex.IsSchlicht`) over the open unit disc `Metric.ball (0 : ℂ) 1`.

## Main declarations

- `PaperLib.Complex.IsSchlicht.norm_taylorCoeffZero_zero`,
  `PaperLib.Complex.IsSchlicht.norm_taylorCoeffZero_one`,
  `PaperLib.Complex.IsSchlicht.norm_taylorCoeffZero_two_le`: base cases $|a_0| = 0$, $|a_1| = 1$,
  and Bieberbach's bound $|a_2| \le 2$.
- `PaperLib.Complex.taylorCoeffZero_rotatedKoebeFun_succ`,
  `PaperLib.Complex.norm_taylorCoeffZero_rotatedKoebeFun`,
  `PaperLib.Complex.exists_isNormalizedAnalytic_norm_taylorCoeffZero_gt`: rotated Koebe coefficient
  evaluations, sharpness $|a_n(k_\theta)| = n$ for all $n \in \mathbb{N}$, and non-univalent
  sharpness counterexample.
- `PaperLib.Complex.IsSchlicht.inversion_area_three_sum_le`,
  `PaperLib.Complex.IsSchlicht.odd_lift_area_three_sum_le`,
  `PaperLib.Complex.IsSchlicht.odd_lift_area_sum_of_two_eq_zero`: truncated Gronwall area
  inequalities for $1 / f(1 / \zeta)$ and for the odd square-root lift $1 / h(1 / \zeta)$.
- `PaperLib.Complex.IsSchlicht.norm_sq_three_add_two_mul_norm_sq_four_le_one_of_two_eq_zero`,
  `PaperLib.Complex.IsSchlicht.norm_taylorCoeffZero_three_le_one_of_two_eq_zero`,
  `PaperLib.Complex.IsSchlicht.norm_taylorCoeffZero_four_le_inv_sqrt_two_of_two_eq_zero`,
  `PaperLib.Complex.IsSchlicht.norm_taylorCoeffZero_five_le_of_two_eq_zero`,
  `PaperLib.Complex.IsSchlicht.norm_hankel_two_two_le_one_of_two_eq_zero`,
  `PaperLib.Complex.IsSchlicht.norm_hankel_two_two_le`,
  `PaperLib.Complex.IsSchlicht.norm_hankel_two_three_le_three`,
  `PaperLib.Complex.IsSchlicht.norm_hankel_two_three_le_two_of_two_eq_zero`:
  vanishing-$a_2$ coefficient bounds and quantitative bounds on the second Hankel determinants
  $H_{2,2}(f) = a_2 a_4 - a_3^2$ and $H_{2,3}(f) = a_3 a_5 - a_4^2$.
- `PaperLib.Complex.IsSchlicht.norm_taylorCoeffZero_le`:
  specialization of `Complex.IsSchlicht.norm_iteratedDeriv_zero_div_factorial_le` ($|a_n| \le n$
  on $\mathcal{S}$) to `Complex.taylorCoeffZero`.
-/

public section

namespace PaperLib.Complex

open _root_.Complex Filter Metric Set
open scoped Topology

/-! ### 1. Initial coefficient bounds, Koebe evaluations, area inequalities, and Hankel bounds -/

section AreaAndHankelBounds

/-- For every $f \in \mathcal{S}$, the zeroth Taylor coefficient vanishes: $|a_0(f)| = 0$. -/
theorem IsSchlicht.norm_taylorCoeffZero_zero {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorCoeffZero f 0‖ = 0 := by
  rw [taylorCoeffZero_zero, hf.map_zero, norm_zero]

/-- For every $f \in \mathcal{S}$, the first Taylor coefficient has modulus $1$: $|a_1(f)| = 1$. -/
theorem IsSchlicht.norm_taylorCoeffZero_one {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorCoeffZero f 1‖ = 1 := by
  rw [taylorCoeffZero_one, hf.deriv_zero, norm_one]

/-- **Bieberbach's second-coefficient bound** in `taylorCoeffZero` form: $|a_2(f)| \le 2$ for every
$f \in \mathcal{S}$. -/
theorem IsSchlicht.norm_taylorCoeffZero_two_le {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorCoeffZero f 2‖ ≤ 2 := by
  rw [taylorCoeffZero_def, Nat.factorial_two, Nat.cast_ofNat]
  exact norm_iteratedDeriv_two_zero_div_two_le_two hf

/-- Closed-form Taylor coefficients of the rotated Koebe function $k_\theta(z) =
z / (1 - e^{i\theta} z)^2$: $a_{n+1}(k_\theta) = (n + 1) e^{i n \theta}$ for all $n \in \mathbb{N}$.
-/
theorem taylorCoeffZero_rotatedKoebeFun_succ (θ : ℝ) (n : ℕ) :
    taylorCoeffZero (rotatedKoebeFun θ) (n + 1) =
      ((n + 1 : ℕ) : ℂ) * Complex.exp (((n : ℕ) : ℂ) * θ * I) := by
  let a : ℕ → ℂ := fun k ↦ match k with
    | 0 => 0
    | m + 1 => ((m + 1 : ℕ) : ℂ) * Complex.exp (((m : ℕ) : ℂ) * θ * I)
  exact taylorCoeffZero_eq_of_hasSum_on_ball (a := a) (fun z hz ↦
    (hasSum_nat_add_iff' (f := fun k ↦ a k * z ^ k) 1).mp
      (by simpa [a] using hasSum_rotatedKoebeFun θ hz)) (n + 1)

/-- Sharpness of de Branges's bound along every rotated Koebe function:
$|a_n(k_\theta)| = n$ for all $\theta \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem norm_taylorCoeffZero_rotatedKoebeFun (θ : ℝ) (n : ℕ) :
    ‖taylorCoeffZero (rotatedKoebeFun θ) n‖ = (n : ℝ) := by
  cases n with
  | zero =>
    rw [taylorCoeffZero_zero, rotatedKoebeFun_zero_right, norm_zero, Nat.cast_zero]
  | succ m =>
    rw [taylorCoeffZero_rotatedKoebeFun_succ, norm_mul, Complex.norm_natCast]
    have hexp : (((m : ℕ) : ℂ) * (θ : ℂ) * I) = ((((m : ℝ) * θ : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one, Nat.cast_add, Nat.cast_one]

/-- **Sharpness of univalence in de Branges's theorem:** for every $n \ge 2$, there exists a
normalized analytic function $f \in \mathcal{A}$ (`IsNormalizedAnalytic f`) violating $|a_n(f)| \le
n$, namely $f(z) = z + (n + 1) z^n$. -/
theorem exists_isNormalizedAnalytic_norm_taylorCoeffZero_gt (n : ℕ) (hn : 2 ≤ n) :
    ∃ f : ℂ → ℂ, IsNormalizedAnalytic f ∧ (n : ℝ) < ‖taylorCoeffZero f n‖ := by
  let f : ℂ → ℂ := fun z ↦ z + ((n + 1 : ℕ) : ℂ) * z ^ n
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hnm1 : n - 1 ≠ 0 := by omega
  have hd : HasDerivAt f (1 + ((n + 1 : ℕ) : ℂ) * ((n : ℂ) * (0 : ℂ) ^ (n - 1))) 0 :=
    (hasDerivAt_id (0 : ℂ)).add (((hasDerivAt_pow n (0 : ℂ)).const_mul ((n + 1 : ℕ) : ℂ)))
  have hfA : IsNormalizedAnalytic f := by
    rw [isNormalizedAnalytic_iff]
    refine ⟨differentiableOn_id.add ((differentiableOn_id.pow n).const_mul _), ?_, ?_⟩
    · simp [f, zero_pow hn0]
    · rw [hd.deriv, zero_pow hnm1]; ring
  let a : ℕ → ℂ := fun k ↦ if k = 1 then 1 else if k = n then ((n + 1 : ℕ) : ℂ) else 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * z ^ k) (f z) := fun z _ ↦ by
    have hfin : HasSum (fun k : ℕ ↦ a k * z ^ k)
        (∑ k ∈ ({1, n} : Finset ℕ), a k * z ^ k) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [a, hk.1, hk.2]
    have hval : (∑ k ∈ ({1, n} : Finset ℕ), a k * z ^ k) = f z := by
      rw [Finset.sum_pair hn1.symm]
      simp [a, f, hn1]
    rwa [hval] at hfin
  refine ⟨f, hfA, ?_⟩
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum n]
  simp only [a, hn1, ite_false, ite_true, Complex.norm_natCast]
  exact_mod_cast Nat.lt_succ_self n

private lemma taylorCoeffZero_congr {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero f₁ n = taylorCoeffZero f₂ n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def,
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))).iteratedDeriv_eq]

private lemma taylorCoeffZero_const_one (n : ℕ) :
    taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [taylorCoeffZero_zero]
  | succ m =>
    rw [taylorCoeffZero_def, iteratedDeriv_const, ite_eq_right (Nat.succ_ne_zero m), zero_div]

private lemma taylorCoeffZero_mul {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z * g z) n =
      ∑ k ∈ Finset.range (n + 1), taylorCoeffZero f k * taylorCoeffZero g (n - k) := by
  have h0 : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  have hfc : ContDiffAt ℂ n f 0 := (hf.analyticAt h0).contDiffAt
  have hgc : ContDiffAt ℂ n g 0 := (hg.analyticAt h0).contDiffAt
  rw [taylorCoeffZero_def, iteratedDeriv_fun_mul hfc hgc, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch : (n.factorial : ℂ) =
      (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hle).symm
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hck0 : (n.choose k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
  rw [taylorCoeffZero_def, taylorCoeffZero_def, hch]
  field_simp [hk0, hnk0, hck0]

private lemma taylorCoeffZero_dslope_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (n : ℕ) :
    taylorCoeffZero (dslope f 0) n = taylorCoeffZero f (n + 1) := by
  let a : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | m + 1 => taylorCoeffZero (dslope f 0) m
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * z ^ k) (f z) := fun z hz ↦ by
    have hd := (hasSum_taylorCoeffZero_mul_pow hf.differentiableOn_dslope hz).mul_left z
    rw [← hf.eq_mul_dslope z] at hd
    exact (hasSum_nat_add_iff' (f := fun k ↦ a k * z ^ k) 1).mp
      (by simpa [a, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hd)
  exact (taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 1)).symm

private lemma taylorCoeffZero_odd_eq_zero_of_even {f : ℂ → ℂ}
    (heven : ∀ z ∈ Metric.ball (0 : ℂ) 1, f (-z) = f z) (k : ℕ) :
    taylorCoeffZero f (2 * k + 1) = 0 := by
  have h1 := taylorCoeffZero_congr (f₁ := fun z ↦ f (-z)) (f₂ := f) (fun z hz ↦ heven z hz)
    (2 * k + 1)
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_comp_neg, neg_zero, smul_eq_mul,
    pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul, neg_div] at h1
  rw [taylorCoeffZero_def]
  linear_combination -h1 / 2

private lemma taylorCoeffZero_comp_sq {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ f (z ^ 2)) n =
      if 2 ∣ n then taylorCoeffZero f (n / 2) else 0 := by
  let c : ℕ → ℂ := fun k ↦ if 2 ∣ k then taylorCoeffZero f (k / 2) else 0
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun a b (h : 2 * a = 2 * b) ↦ by omega
  refine taylorCoeffZero_eq_of_hasSum_on_ball (a := c) (fun z hz ↦ ?_) n
  have hz2 : z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hz ⊢
    simpa [norm_pow] using pow_lt_one₀ (norm_nonneg z) hz two_ne_zero
  have hs := hasSum_taylorCoeffZero_mul_pow hf hz2
  refine (hinj.hasSum_iff (f := fun k ↦ c k * z ^ k) fun k hk ↦ ?_).mp (hs.congr_fun fun m ↦ ?_)
  · dsimp only [c]
    split_ifs with h2
    · exact absurd ⟨k / 2, Nat.mul_div_cancel' h2⟩ hk
    · simp
  · dsimp only [c]
    simp [Nat.mul_div_cancel_left m two_pos, pow_mul]

private lemma dslope_zero_ne_zero_of_isSchlicht' {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := by
  intro hqz
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [dslope_same, hf.deriv_zero] at hqz; exact one_ne_zero hqz
  · rw [hf.isNormalizedAnalytic.dslope_eq_div hz0, div_eq_zero_iff] at hqz
    exact hz0 (hqz.elim (fun hfz ↦ hf.injOn hz (mem_ball_self one_pos)
      (hfz.trans hf.map_zero.symm)) id)

private lemma hasExteriorSchlichtExpansion_inv_comp_inv {f : ℂ → ℂ} (hf : IsSchlicht f) :
    let q : ℂ → ℂ := fun z ↦ (dslope f 0 z)⁻¹
    HasExteriorSchlichtExpansion (fun ζ ↦ (f ζ⁻¹)⁻¹)
      (taylorCoeffZero q 1) (fun k ↦ taylorCoeffZero q (k + 1)) := by
  intro q
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf_ne : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → z ≠ 0 → f z ≠ 0 := fun hz hz0 hfz ↦
    hz0 (hf.injOn hz h0_mem (hfz.trans hf.map_zero.symm))
  have hinv_mem : ∀ {ζ : ℂ}, 1 < ‖ζ‖ → ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := fun hζ ↦ by
    rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hζ
  let g : ℂ → ℂ := fun ζ ↦ (f ζ⁻¹)⁻¹
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖} := fun ζ hζ ↦ by
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ)
    exact ((hf.differentiableOn ζ⁻¹ (hinv_mem hζ)).comp ζ
      (differentiableWithinAt_inv hζ0 {z : ℂ | 1 < ‖z‖})
      fun _ hw ↦ hinv_mem hw).inv (hf_ne (hinv_mem hζ) (inv_ne_zero hζ0))
  have hg_inj : InjOn g {z : ℂ | 1 < ‖z‖} := fun ζ₁ hζ₁ ζ₂ hζ₂ heq ↦
    inv_inj.mp (hf.injOn (hinv_mem hζ₁) (hinv_mem hζ₂) (inv_inj.mp heq))
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn_dslope.inv
      fun z hz ↦ dslope_zero_ne_zero_of_isSchlicht' hf hz
  have hq0 : taylorCoeffZero q 0 = 1 := by
    rw [taylorCoeffZero_zero]; dsimp only [q]; rw [hf.isNormalizedAnalytic.dslope_zero, inv_one]
  refine hasExteriorSchlichtExpansion_iff.mpr ⟨hg_diff, hg_inj, fun ζ hζ ↦ ?_⟩
  have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ)
  have hsum_q := hasSum_taylorCoeffZero_mul_pow hq_diff (hinv_mem hζ)
  have hshift : HasSum (fun n : ℕ ↦ taylorCoeffZero q (n + 2) * (ζ⁻¹) ^ (n + 2))
      (q ζ⁻¹ - 1 - taylorCoeffZero q 1 * ζ⁻¹) := by
    have hs := (hasSum_nat_add_iff' 2).mpr hsum_q
    simpa [Finset.sum_range_succ, hq0, sub_sub] using hs
  have hg_eq : g ζ - ζ - taylorCoeffZero q 1 = ζ * (q ζ⁻¹ - 1 - taylorCoeffZero q 1 * ζ⁻¹) := by
    have hinv_ne : ζ⁻¹ ≠ 0 := inv_ne_zero hζ0
    have hfz_ne : f ζ⁻¹ ≠ 0 := hf_ne (hinv_mem hζ) hinv_ne
    dsimp only [g, q]
    rw [hf.isNormalizedAnalytic.dslope_eq_div hinv_ne]
    field_simp [hζ0, hfz_ne]
  rw [hg_eq]
  refine (hshift.mul_left ζ).congr_fun fun n ↦ ?_
  have hexp : ζ * (ζ⁻¹) ^ (n + 2) = ζ ^ (-((n + 1 : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow, show n + 2 = (n + 1) + 1 by omega, pow_succ ζ (n + 1)]
    field_simp [hζ0]
  rw [show taylorCoeffZero q (n + 1 + 1) = taylorCoeffZero q (n + 2) by rfl, ← hexp]; ring

/-- **Three-term direct exterior inversion area inequality on $\mathcal{S}$:** applying Gronwall's
area theorem to $g(\zeta) = 1 / f(1 / \zeta) = \zeta - a_2 + \sum_{k=1}^\infty c_k \zeta^{-k}$
bounds $|c_1|^2 + 2 |c_2|^2 + 3 |c_3|^2 \le 1$ in terms of $a_2, a_3, a_4, a_5$. -/
theorem IsSchlicht.inversion_area_three_sum_le {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2‖ ^ 2 +
      2 * ‖taylorCoeffZero f 4 - 2 * taylorCoeffZero f 2 * taylorCoeffZero f 3 +
        taylorCoeffZero f 2 ^ 3‖ ^ 2 +
      3 * ‖taylorCoeffZero f 5 - 2 * taylorCoeffZero f 2 * taylorCoeffZero f 4 -
        taylorCoeffZero f 3 ^ 2 + 3 * taylorCoeffZero f 2 ^ 2 * taylorCoeffZero f 3 -
        taylorCoeffZero f 2 ^ 4‖ ^ 2 ≤ 1 := by
  let p : ℂ → ℂ := dslope f 0
  let q : ℂ → ℂ := fun z ↦ (dslope f 0 z)⁻¹
  have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn_dslope
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    hp_diff.inv fun z hz ↦ dslope_zero_ne_zero_of_isSchlicht' hf hz
  have hpq_one : Set.EqOn (fun z ↦ q z * p z) (fun _ ↦ 1) (Metric.ball 0 1) := fun z hz ↦
    inv_mul_cancel₀ (dslope_zero_ne_zero_of_isSchlicht' hf hz)
  have hid : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), taylorCoeffZero q k * taylorCoeffZero f (n - k + 1)) =
        if n = 0 then 1 else 0 := fun n ↦ by
    have h1 := (taylorCoeffZero_mul hq_diff hp_diff n).symm.trans
      ((taylorCoeffZero_congr hpq_one n).trans (taylorCoeffZero_const_one n))
    simpa only [p, taylorCoeffZero_dslope_zero hf.isNormalizedAnalytic] using h1
  have hp0 : taylorCoeffZero f 1 = 1 := by rw [taylorCoeffZero_one, hf.deriv_zero]
  have hq0 : taylorCoeffZero q 0 = 1 := by
    have h := hid 0; simp only [Finset.sum_range_one, Nat.sub_zero, zero_add, hp0, mul_one,
      ite_true] at h; exact h
  have hq1 : taylorCoeffZero q 1 = -taylorCoeffZero f 2 := by
    have h := hid 1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hq0, hp0, one_mul, mul_one,
      Nat.reduceSub, Nat.reduceAdd, one_ne_zero, ite_false] at h
    linear_combination h
  have hq2 : taylorCoeffZero q 2 = -(taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2) := by
    have h := hid 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hq0, hq1, hp0, one_mul,
      mul_one, Nat.reduceSub, Nat.reduceAdd, OfNat.ofNat_ne_zero, ite_false] at h
    linear_combination h
  have hq3 : taylorCoeffZero q 3 =
      -(taylorCoeffZero f 4 - 2 * taylorCoeffZero f 2 * taylorCoeffZero f 3 +
        taylorCoeffZero f 2 ^ 3) := by
    have h := hid 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hq0, hq1, hq2, hp0, one_mul,
      mul_one, Nat.reduceSub, Nat.reduceAdd, OfNat.ofNat_ne_zero, ite_false] at h
    linear_combination h
  have hq4 : taylorCoeffZero q 4 =
      -(taylorCoeffZero f 5 - 2 * taylorCoeffZero f 2 * taylorCoeffZero f 4 -
        taylorCoeffZero f 3 ^ 2 + 3 * taylorCoeffZero f 2 ^ 2 * taylorCoeffZero f 3 -
        taylorCoeffZero f 2 ^ 4) := by
    have h := hid 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hq0, hq1, hq2, hq3, hp0,
      one_mul, mul_one, Nat.reduceSub, Nat.reduceAdd, OfNat.ofNat_ne_zero, ite_false] at h
    linear_combination h
  have hexp := hasExteriorSchlichtExpansion_inv_comp_inv hf
  have hfin := (summable_mul_norm_sq_of_hasExteriorSchlichtExpansion hexp).sum_le_tsum
    (Finset.range 3) (fun _ _ ↦ by positivity)
  have hle := hfin.trans (tsum_mul_norm_sq_le_one_of_hasExteriorSchlichtExpansion hexp)
  dsimp only [q] at hq2 hq3 hq4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_one,
    one_mul, Nat.cast_ofNat, hq2, hq3, hq4, norm_neg] at hle
  exact hle

private lemma odd_lift_taylorCoeff_relations {f h : ℂ → ℂ} (hf : IsSchlicht f) (hh : IsSchlicht h)
    (hodd : ∀ z ∈ Metric.ball (0 : ℂ) 1, h (-z) = -h z)
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, h z ^ 2 = f (z ^ 2)) :
    let q : ℂ → ℂ := fun z ↦ (dslope h 0 z)⁻¹
    taylorCoeffZero q 2 = -taylorCoeffZero f 2 / 2 ∧
      taylorCoeffZero q 4 = -(taylorCoeffZero f 3 / 2 - (3 / 8 : ℂ) * taylorCoeffZero f 2 ^ 2) ∧
      taylorCoeffZero q 6 =
        -(taylorCoeffZero f 4 / 2 - (3 / 4 : ℂ) * taylorCoeffZero f 2 * taylorCoeffZero f 3 +
          (5 / 16 : ℂ) * taylorCoeffZero f 2 ^ 3) ∧
      (taylorCoeffZero f 2 = 0 →
        taylorCoeffZero q 8 =
          -(taylorCoeffZero f 5 / 2 - (3 / 8 : ℂ) * taylorCoeffZero f 3 ^ 2)) := by
  intro q
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    hh.isNormalizedAnalytic.differentiableOn_dslope.inv
      fun z hz ↦ dslope_zero_ne_zero_of_isSchlicht' hh hz
  have hq_even : ∀ z ∈ Metric.ball (0 : ℂ) 1, q (-z) = q z := fun z hz ↦ by
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · dsimp only [q]
      rw [hh.isNormalizedAnalytic.dslope_eq_div (neg_ne_zero.mpr hz0),
        hh.isNormalizedAnalytic.dslope_eq_div hz0, hodd z hz, neg_div_neg_eq]
  have hq_odd : ∀ k : ℕ, taylorCoeffZero q (2 * k + 1) = 0 :=
    taylorCoeffZero_odd_eq_zero_of_even hq_even
  have hq0 : taylorCoeffZero q 0 = 1 := by
    rw [taylorCoeffZero_zero]; dsimp only [q]; rw [hh.isNormalizedAnalytic.dslope_zero, inv_one]
  let Q2 : ℂ → ℂ := fun z ↦ q z * q z
  let F : ℂ → ℂ := fun z ↦ dslope f 0 (z ^ 2)
  have hQ2_diff : DifferentiableOn ℂ Q2 (Metric.ball 0 1) := hq_diff.mul hq_diff
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn_dslope.comp (differentiableOn_id.pow 2) fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz ⊢
      simpa [norm_pow] using pow_lt_one₀ (norm_nonneg z) hz two_ne_zero
  have hprod_one : Set.EqOn (fun z ↦ Q2 z * F z) (fun _ ↦ 1) (Metric.ball 0 1) := fun z hz ↦ by
    rcases eq_or_ne z 0 with rfl | hz0
    · dsimp only [Q2, F, q]
      simp [hh.deriv_zero, hf.deriv_zero]
    · have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
      have hhz : h z ≠ 0 := fun h0 ↦ hz0 (hh.injOn hz h0_mem (h0.trans hh.map_zero.symm))
      dsimp only [Q2, F, q]
      rw [hh.isNormalizedAnalytic.dslope_eq_div hz0, hf.isNormalizedAnalytic.dslope_eq_div hz2,
        ← hsq z hz]
      field_simp [hz0, hhz]
  have hQ2_coeff : ∀ m : ℕ, taylorCoeffZero Q2 m =
      ∑ j ∈ Finset.range (m + 1), taylorCoeffZero q j * taylorCoeffZero q (m - j) :=
    taylorCoeffZero_mul hq_diff hq_diff
  have hF_coeff : ∀ m : ℕ, taylorCoeffZero F m =
      if 2 ∣ m then taylorCoeffZero f (m / 2 + 1) else 0 := fun m ↦ by
    rw [taylorCoeffZero_comp_sq hf.isNormalizedAnalytic.differentiableOn_dslope m]
    split_ifs with hm
    · exact taylorCoeffZero_dslope_zero hf.isNormalizedAnalytic (m / 2)
    · rfl
  have hid : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), taylorCoeffZero Q2 k * taylorCoeffZero F (n - k))
      = if n = 0 then 1 else 0 := fun n ↦
    (taylorCoeffZero_mul hQ2_diff hF_diff n).symm.trans
      ((taylorCoeffZero_congr hprod_one n).trans (taylorCoeffZero_const_one n))
  have hf1 : taylorCoeffZero f 1 = 1 := by rw [taylorCoeffZero_one, hf.deriv_zero]
  have hq1 : taylorCoeffZero q 1 = 0 := hq_odd 0
  have hq3 : taylorCoeffZero q 3 = 0 := hq_odd 1
  have hq5 : taylorCoeffZero q 5 = 0 := hq_odd 2
  have hq7 : taylorCoeffZero q 7 = 0 := hq_odd 3
  have hQ2_0 : taylorCoeffZero Q2 0 = 1 := by simp [hQ2_coeff 0, hq0]
  have hQ2_1 : taylorCoeffZero Q2 1 = 0 := by
    simp [hQ2_coeff 1, Finset.sum_range_succ, hq0, hq1]
  have hQ2_2 : taylorCoeffZero Q2 2 = 2 * taylorCoeffZero q 2 := by
    simp only [hQ2_coeff 2, Finset.sum_range_succ, Finset.sum_range_zero, hq0, hq1,
      Nat.reduceSub]; ring
  have hQ2_3 : taylorCoeffZero Q2 3 = 0 := by
    simp only [hQ2_coeff 3, Finset.sum_range_succ, Finset.sum_range_zero, hq0, hq1, hq3,
      Nat.reduceSub]; ring
  have hQ2_4 : taylorCoeffZero Q2 4 = 2 * taylorCoeffZero q 4 + taylorCoeffZero q 2 ^ 2 := by
    simp only [hQ2_coeff 4, Finset.sum_range_succ, Finset.sum_range_zero, hq0, hq1, hq3,
      Nat.reduceSub]; ring
  have hQ2_5 : taylorCoeffZero Q2 5 = 0 := by
    simp only [hQ2_coeff 5, Finset.sum_range_succ, Finset.sum_range_zero, hq0, hq1, hq3, hq5,
      Nat.reduceSub]; ring
  have hQ2_6 : taylorCoeffZero Q2 6 =
      2 * taylorCoeffZero q 6 + 2 * taylorCoeffZero q 2 * taylorCoeffZero q 4 := by
    simp only [hQ2_coeff 6, Finset.sum_range_succ, Finset.sum_range_zero, hq0, hq1, hq3, hq5,
      Nat.reduceSub]; ring
  have hQ2_7 : taylorCoeffZero Q2 7 = 0 := by
    simp only [hQ2_coeff 7, Finset.sum_range_succ, Finset.sum_range_zero, hq0, hq1, hq3, hq5, hq7,
      Nat.reduceSub]; ring
  have hQ2_8 : taylorCoeffZero Q2 8 =
      2 * taylorCoeffZero q 8 + 2 * taylorCoeffZero q 2 * taylorCoeffZero q 6 +
        taylorCoeffZero q 4 ^ 2 := by
    simp only [hQ2_coeff 8, Finset.sum_range_succ, Finset.sum_range_zero, hq0, hq1, hq3, hq5, hq7,
      Nat.reduceSub]; ring
  have hq2 : taylorCoeffZero q 2 = -taylorCoeffZero f 2 / 2 := by
    have h := hid 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hQ2_0, hQ2_1, hQ2_2, hF_coeff,
      Nat.reduceSub, zero_add, hf1, OfNat.ofNat_ne_zero, ite_false, ite_true,
      show (2 ∣ 2) by decide, show ¬ (2 ∣ 1) by decide, show (2 ∣ 0) by decide] at h
    norm_num at h
    linear_combination h / 2
  have hq4 : taylorCoeffZero q 4 =
      -(taylorCoeffZero f 3 / 2 - (3 / 8 : ℂ) * taylorCoeffZero f 2 ^ 2) := by
    have h := hid 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hQ2_0, hQ2_1, hQ2_2, hQ2_3, hQ2_4,
      hq2, hF_coeff, Nat.reduceSub, zero_add, hf1, OfNat.ofNat_ne_zero, ite_false,
      show (2 ∣ 4) by decide, show ¬ (2 ∣ 3) by decide, show (2 ∣ 2) by decide,
      show ¬ (2 ∣ 1) by decide, show (2 ∣ 0) by decide, ite_true] at h
    norm_num at h
    linear_combination h / 2
  have hq6 : taylorCoeffZero q 6 =
      -(taylorCoeffZero f 4 / 2 - (3 / 4 : ℂ) * taylorCoeffZero f 2 * taylorCoeffZero f 3 +
        (5 / 16 : ℂ) * taylorCoeffZero f 2 ^ 3) := by
    have h := hid 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hQ2_0, hQ2_1, hQ2_2, hQ2_3, hQ2_4,
      hQ2_5, hQ2_6, hq2, hq4, hF_coeff, Nat.reduceSub, zero_add, hf1, OfNat.ofNat_ne_zero,
      ite_false, show (2 ∣ 6) by decide, show ¬ (2 ∣ 5) by decide, show (2 ∣ 4) by decide,
      show ¬ (2 ∣ 3) by decide, show (2 ∣ 2) by decide, show ¬ (2 ∣ 1) by decide,
      show (2 ∣ 0) by decide, ite_true] at h
    norm_num at h
    linear_combination h / 2
  refine ⟨hq2, hq4, hq6, fun ha₂ ↦ ?_⟩
  have h := hid 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hQ2_0, hQ2_1, hQ2_2, hQ2_3, hQ2_4,
    hQ2_5, hQ2_6, hQ2_7, hQ2_8, hq2, hq4, hq6, ha₂, hF_coeff, Nat.reduceSub, zero_add, hf1,
    OfNat.ofNat_ne_zero, ite_false, show (2 ∣ 8) by decide, show ¬ (2 ∣ 7) by decide,
    show (2 ∣ 6) by decide, show ¬ (2 ∣ 5) by decide, show (2 ∣ 4) by decide,
    show ¬ (2 ∣ 3) by decide, show (2 ∣ 2) by decide, show ¬ (2 ∣ 1) by decide,
    show (2 ∣ 0) by decide, ite_true] at h
  norm_num [ha₂] at h
  linear_combination h / 2

/-- **Odd square-root lift three-term area inequality on $\mathcal{S}$:** applying Gronwall's area
theorem at odd indices $k \in \{1, 3, 5\}$ to $1 / h(1 / \zeta)$, where $h \in \mathcal{S}$ is the
odd square-root lift $h(z)^2 = f(z^2)$, bounds $|b_1|^2 + 3 |b_3|^2 + 5 |b_5|^2 \le 1$ in terms of
$a_2, a_3, a_4$. -/
theorem IsSchlicht.odd_lift_area_three_sum_le {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorCoeffZero f 2 / 2‖ ^ 2 +
      3 * ‖taylorCoeffZero f 3 / 2 - (3 / 8 : ℂ) * taylorCoeffZero f 2 ^ 2‖ ^ 2 +
      5 * ‖taylorCoeffZero f 4 / 2 - (3 / 4 : ℂ) * taylorCoeffZero f 2 * taylorCoeffZero f 3 +
        (5 / 16 : ℂ) * taylorCoeffZero f 2 ^ 3‖ ^ 2 ≤ 1 := by
  obtain ⟨h, hh, hodd, hsq, -, -⟩ := exists_odd_isSchlicht_sq_eq hf
  obtain ⟨hq2, hq4, hq6, -⟩ := odd_lift_taylorCoeff_relations hf hh hodd hsq
  have hexp := hasExteriorSchlichtExpansion_inv_comp_inv hh
  have hfin := (summable_mul_norm_sq_of_hasExteriorSchlichtExpansion hexp).sum_le_tsum
    ({0, 2, 4} : Finset ℕ) (fun _ _ ↦ by positivity)
  have hle := hfin.trans (tsum_mul_norm_sq_le_one_of_hasExteriorSchlichtExpansion hexp)
  simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, show (2 : ℕ) ≠ 4 by decide,
    zero_add, Nat.reduceAdd, Nat.cast_one, one_mul, Nat.cast_ofNat, hq2, hq4, hq6, neg_div,
    norm_neg] at hle
  linarith

/-- **Odd square-root lift area inequality on $\mathcal{S}$ when $a_2 = 0$:** applying Gronwall's
area theorem at odd indices $k \in \{3, 5, 7\}$ to the odd square-root lift of $f \in \mathcal{S}$
with $a_2(f) = 0$ yields $\frac{3}{4} |a_3|^2 + \frac{5}{4} |a_4|^2 + 7 |a_5 / 2 - \frac{3}{8}
a_3^2|^2 \le 1$. -/
theorem IsSchlicht.odd_lift_area_sum_of_two_eq_zero {f : ℂ → ℂ} (hf : IsSchlicht f)
    (ha₂ : taylorCoeffZero f 2 = 0) :
    (3 / 4 : ℝ) * ‖taylorCoeffZero f 3‖ ^ 2 + (5 / 4 : ℝ) * ‖taylorCoeffZero f 4‖ ^ 2 +
      7 * ‖taylorCoeffZero f 5 / 2 - (3 / 8 : ℂ) * taylorCoeffZero f 3 ^ 2‖ ^ 2 ≤ 1 := by
  obtain ⟨h, hh, hodd, hsq, -, -⟩ := exists_odd_isSchlicht_sq_eq hf
  obtain ⟨-, hq4, hq6, hq8_imp⟩ := odd_lift_taylorCoeff_relations hf hh hodd hsq
  have hq8 := hq8_imp ha₂
  have hexp := hasExteriorSchlichtExpansion_inv_comp_inv hh
  have hfin := (summable_mul_norm_sq_of_hasExteriorSchlichtExpansion hexp).sum_le_tsum
    ({2, 4, 6} : Finset ℕ) (fun _ _ ↦ by positivity)
  have hle := hfin.trans (tsum_mul_norm_sq_le_one_of_hasExteriorSchlichtExpansion hexp)
  simp only [Finset.mem_insert, Finset.mem_singleton, show (2 : ℕ) ≠ 4 by decide,
    show (2 : ℕ) ≠ 6 by decide, show (4 : ℕ) ≠ 6 by decide, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, Nat.reduceAdd, Nat.cast_ofNat, hq4, hq6, hq8, ha₂,
    norm_neg] at hle
  norm_num [norm_div] at hle
  linarith

/-- Joint quadratic bound $|a_3|^2 + 2 |a_4|^2 \le 1$ for $f \in \mathcal{S}$ with $a_2(f) = 0$. -/
theorem IsSchlicht.norm_sq_three_add_two_mul_norm_sq_four_le_one_of_two_eq_zero {f : ℂ → ℂ}
    (hf : IsSchlicht f) (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorCoeffZero f 3‖ ^ 2 + 2 * ‖taylorCoeffZero f 4‖ ^ 2 ≤ 1 := by
  have h := IsSchlicht.inversion_area_three_sum_le hf
  simp only [ha₂] at h
  norm_num at h
  nlinarith [sq_nonneg ‖taylorCoeffZero f 5 - taylorCoeffZero f 3 ^ 2‖]

/-- For every $f \in \mathcal{S}$ with $a_2(f) = 0$, we have $|a_3(f)| \le 1$. -/
theorem IsSchlicht.norm_taylorCoeffZero_three_le_one_of_two_eq_zero {f : ℂ → ℂ} (hf : IsSchlicht f)
    (ha₂ : taylorCoeffZero f 2 = 0) : ‖taylorCoeffZero f 3‖ ≤ 1 := by
  have h := IsSchlicht.norm_sq_three_add_two_mul_norm_sq_four_le_one_of_two_eq_zero hf ha₂
  nlinarith [norm_nonneg (taylorCoeffZero f 3), sq_nonneg ‖taylorCoeffZero f 4‖]

/-- For every $f \in \mathcal{S}$ with $a_2(f) = 0$, we have $|a_4(f)| \le 1 / \sqrt{2}$. -/
theorem IsSchlicht.norm_taylorCoeffZero_four_le_inv_sqrt_two_of_two_eq_zero {f : ℂ → ℂ}
    (hf : IsSchlicht f) (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorCoeffZero f 4‖ ≤ 1 / Real.sqrt 2 := by
  have h := IsSchlicht.norm_sq_three_add_two_mul_norm_sq_four_le_one_of_two_eq_zero hf ha₂
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  rw [le_div_iff₀ hs2]
  have hsq : (‖taylorCoeffZero f 4‖ * Real.sqrt 2) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [sq_nonneg ‖taylorCoeffZero f 3‖]
  nlinarith [mul_nonneg (norm_nonneg (taylorCoeffZero f 4)) hs2.le]

/-- Second Hankel determinant bound $|a_2 a_4 - a_3^2| \le 1$ when $a_2(f) = 0$. -/
theorem IsSchlicht.norm_hankel_two_two_le_one_of_two_eq_zero {f : ℂ → ℂ} (hf : IsSchlicht f)
    (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 3 ^ 2‖ ≤ 1 := by
  have h3 := IsSchlicht.norm_taylorCoeffZero_three_le_one_of_two_eq_zero hf ha₂
  rw [ha₂, zero_mul, zero_sub, norm_neg, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) h3

/-- Fifth-coefficient bound $|a_5(f)| \le \frac{3}{4} + \frac{1}{\sqrt{7}}$ for $f \in \mathcal{S}$
with $a_2(f) = 0$. -/
theorem IsSchlicht.norm_taylorCoeffZero_five_le_of_two_eq_zero {f : ℂ → ℂ} (hf : IsSchlicht f)
    (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorCoeffZero f 5‖ ≤ 3 / 4 + 1 / Real.sqrt 7 := by
  let x : ℝ := ‖taylorCoeffZero f 3‖
  have hx1 : x ≤ 1 := IsSchlicht.norm_taylorCoeffZero_three_le_one_of_two_eq_zero hf ha₂
  have hx0 : 0 ≤ x := norm_nonneg _
  have harea := IsSchlicht.odd_lift_area_sum_of_two_eq_zero hf ha₂
  have hsub_ge : 1 / 4 ≤ 1 - (3 / 4 : ℝ) * x ^ 2 := by nlinarith
  let s : ℝ := Real.sqrt (1 - (3 / 4 : ℝ) * x ^ 2)
  have hs_sq : s ^ 2 = 1 - (3 / 4 : ℝ) * x ^ 2 := Real.sq_sqrt (by linarith)
  have hs_half : 1 / 2 ≤ s := by
    have h0 : 0 ≤ s := Real.sqrt_nonneg _
    nlinarith
  let d : ℂ := taylorCoeffZero f 5 / 2 - (3 / 8 : ℂ) * taylorCoeffZero f 3 ^ 2
  have hd_sq : 7 * ‖d‖ ^ 2 ≤ s ^ 2 := by
    rw [hs_sq]; linarith [sq_nonneg ‖taylorCoeffZero f 4‖]
  have hs7_pos : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have hd_le : ‖d‖ * Real.sqrt 7 ≤ s := by
    have h1 : (‖d‖ * Real.sqrt 7) ^ 2 ≤ s ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith
    nlinarith [mul_nonneg (norm_nonneg d) hs7_pos.le, Real.sqrt_nonneg (1 - (3 / 4 : ℝ) * x ^ 2)]
  have ha5_id : taylorCoeffZero f 5 = (3 / 4 : ℂ) * taylorCoeffZero f 3 ^ 2 + 2 * d := by
    dsimp only [d]; ring
  have ha5_tri : ‖taylorCoeffZero f 5‖ ≤ (3 / 4 : ℝ) * x ^ 2 + 2 * ‖d‖ := by
    rw [ha5_id]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow, norm_mul, Complex.norm_ofNat]
    have h34 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
    rw [h34]
  have h2_lt_s7 : 2 < Real.sqrt 7 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  suffices hgoal : ‖taylorCoeffZero f 5‖ * Real.sqrt 7 ≤
      (3 / 4 + 1 / Real.sqrt 7) * Real.sqrt 7 by
    exact le_of_mul_le_mul_right hgoal hs7_pos
  have hrhs : (3 / 4 + 1 / Real.sqrt 7) * Real.sqrt 7 = (3 / 4) * Real.sqrt 7 + 1 := by
    field_simp [hs7_pos.ne']
  rw [hrhs]
  have hlhs : ‖taylorCoeffZero f 5‖ * Real.sqrt 7 ≤ (1 - s ^ 2) * Real.sqrt 7 + 2 * s := by
    have hm := mul_le_mul_of_nonneg_right ha5_tri hs7_pos.le
    nlinarith
  have hgap : 0 ≤ (s - 1 / 2) * ((s + 1 / 2) * Real.sqrt 7 - 2) :=
    mul_nonneg (by linarith) (by nlinarith)
  nlinarith

/-- Quantitative second Hankel determinant bound $|a_2 a_4 - a_3^2| \le \frac{15}{11}$
across all $f \in \mathcal{S}$, proved via the odd square-root lift area inequality and a rational
sum-of-squares certificate. -/
theorem IsSchlicht.norm_hankel_two_two_le {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorCoeffZero f 2 * taylorCoeffZero f 4 - taylorCoeffZero f 3 ^ 2‖ ≤ 15 / 11 := by
  let a₂ : ℂ := taylorCoeffZero f 2
  let a₃ : ℂ := taylorCoeffZero f 3
  let a₄ : ℂ := taylorCoeffZero f 4
  let u : ℂ := a₃ - (3 / 4 : ℂ) * a₂ ^ 2
  let w : ℂ := -(a₄ / 2 - (3 / 4 : ℂ) * a₂ * a₃ + (5 / 16 : ℂ) * a₂ ^ 3)
  have hid : a₂ * a₄ - a₃ ^ 2 = -(u ^ 2 + (1 / 16 : ℂ) * a₂ ^ 4 + 2 * a₂ * w) := by
    dsimp only [u, w]; ring
  let a : ℝ := ‖a₂‖
  let U : ℝ := ‖u‖
  let W : ℝ := ‖w‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hU0 : 0 ≤ U := norm_nonneg _
  have hW0 : 0 ≤ W := norm_nonneg _
  have htri : ‖a₂ * a₄ - a₃ ^ 2‖ ≤ U ^ 2 + (1 / 16 : ℝ) * a ^ 4 + 2 * a * W := by
    rw [hid, norm_neg]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖u ^ 2 + (1 / 16 : ℂ) * a₂ ^ 4‖ ≤ U ^ 2 + (1 / 16 : ℝ) * a ^ 4 := by
      refine (norm_add_le _ _).trans ?_
      have h16 : ‖(1 / 16 : ℂ)‖ = 1 / 16 := by norm_num
      rw [norm_pow, norm_mul, norm_pow, h16]
    have h2 : ‖2 * a₂ * w‖ = 2 * a * W := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
    linarith
  have harea : (1 / 4 : ℝ) * a ^ 2 + (3 / 4 : ℝ) * U ^ 2 + 5 * W ^ 2 ≤ 1 := by
    have h := IsSchlicht.odd_lift_area_three_sum_le hf
    have hu_half : ‖a₃ / 2 - (3 / 8 : ℂ) * a₂ ^ 2‖ = U / 2 := by
      have heq : a₃ / 2 - (3 / 8 : ℂ) * a₂ ^ 2 = u / 2 := by dsimp only [u]; ring
      rw [heq, norm_div, Complex.norm_ofNat]
    have hw_eq : ‖a₄ / 2 - (3 / 4 : ℂ) * a₂ * a₃ + (5 / 16 : ℂ) * a₂ ^ 3‖ = W := by
      dsimp only [W, w]; rw [norm_neg]
    have ha_half : ‖a₂ / 2‖ = a / 2 := by rw [norm_div, Complex.norm_ofNat]
    change ‖a₂ / 2‖ ^ 2 + 3 * ‖a₃ / 2 - (3 / 8 : ℂ) * a₂ ^ 2‖ ^ 2 +
      5 * ‖a₄ / 2 - (3 / 4 : ℂ) * a₂ * a₃ + (5 / 16 : ℂ) * a₂ ^ 3‖ ^ 2 ≤ 1 at h
    rw [ha_half, hu_half, hw_eq] at h
    linarith
  by_cases hcase : a ^ 2 ≤ 80 / 29
  · have hquad : U ^ 2 + (1 / 16 : ℝ) * a ^ 4 + 2 * a * W ≤
        4 / 3 - (11 / 60 : ℝ) * a ^ 2 + (1 / 16 : ℝ) * a ^ 4 := by
      nlinarith [sq_nonneg (W - (3 / 20 : ℝ) * a)]
    have h43 : 4 / 3 - (11 / 60 : ℝ) * a ^ 2 + (1 / 16 : ℝ) * a ^ 4 ≤ 4 / 3 := by
      have hx0 : 0 ≤ a ^ 2 := sq_nonneg a
      nlinarith
    linarith
  · push Not at hcase
    have ha_sq_le : a ^ 2 ≤ 4 := by nlinarith [sq_nonneg U, sq_nonneg W]
    let x : ℝ := a ^ 2
    let t : ℝ := Real.sqrt (4 - x)
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have ht_sq : t ^ 2 = 4 - x := Real.sq_sqrt (by linarith)
    let S : ℝ := Real.sqrt 5 * W
    have hs5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hS0 : 0 ≤ S := mul_nonneg hs5_pos.le hW0
    have hS_sq : S ^ 2 = 5 * W ^ 2 := by
      dsimp only [S]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hU_le : 3 * U ^ 2 ≤ t ^ 2 - 4 * S ^ 2 := by rw [ht_sq, hS_sq]; linarith
    have h2S_le_t : 2 * S ≤ t := by
      have hsq : (2 * S) ^ 2 ≤ t ^ 2 := by nlinarith [sq_nonneg U]
      nlinarith
    have hslope : (2 / 3 : ℝ) * (t + 2 * S) * Real.sqrt 5 ≤ 2 * a := by
      have h1 : (2 / 3 : ℝ) * (t + 2 * S) ≤ (4 / 3 : ℝ) * t := by linarith
      have h2 : ((4 / 3 : ℝ) * t * Real.sqrt 5) ^ 2 ≤ (2 * a) ^ 2 := by
        have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        have hlhs_sq : ((4 / 3 : ℝ) * t * Real.sqrt 5) ^ 2 = (16 / 9 : ℝ) * t ^ 2 * 5 := by
          linear_combination (16 / 9 : ℝ) * t ^ 2 * hs5_sq
        rw [hlhs_sq, ht_sq]
        have hx_def : a ^ 2 = x := rfl
        nlinarith [hcase]
      have h3 : (4 / 3 : ℝ) * t * Real.sqrt 5 ≤ 2 * a := by
        nlinarith [mul_nonneg (show 0 ≤ (4 / 3 : ℝ) * t by positivity) hs5_pos.le]
      nlinarith [mul_le_mul_of_nonneg_right h1 hs5_pos.le]
    have hUW_le : (U ^ 2 + 2 * a * W) * Real.sqrt 5 ≤ a * t := by
      have hWS : W * Real.sqrt 5 = S := mul_comm W (Real.sqrt 5)
      have hstep : 3 * (U ^ 2 + 2 * a * W) * Real.sqrt 5 ≤ 3 * a * t := by
        have hgap : 0 ≤ (t - 2 * S) * (3 * a - (t + 2 * S) * Real.sqrt 5) :=
          mul_nonneg (by linarith) (by linarith)
        have hmul_u := mul_le_mul_of_nonneg_right hU_le hs5_pos.le
        nlinarith
      linarith
    have hsos : 0 ≤ 5 * (15 / 11 - (1 / 16 : ℝ) * x ^ 2) ^ 2 - x * (4 - x) := by
      have hid_sos : 5 * (15 / 11 - (1 / 16 : ℝ) * x ^ 2) ^ 2 - x * (4 - x) =
          (5 / 256 : ℝ) * (x ^ 2 - 11) ^ 2 +
            (813 / 1408 : ℝ) * (x - 2816 / 813) ^ 2 +
            171503 / 25183488 := by ring
      rw [hid_sos]; positivity
    have hrem_pos : 0 ≤ 15 / 11 - (1 / 16 : ℝ) * x ^ 2 := by
      nlinarith [sq_nonneg x]
    have hat_le : a * t ≤ (15 / 11 - (1 / 16 : ℝ) * x ^ 2) * Real.sqrt 5 := by
      have hsq : (a * t) ^ 2 ≤
          ((15 / 11 - (1 / 16 : ℝ) * x ^ 2) * Real.sqrt 5) ^ 2 := by
        have hs5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
        have hr : ((15 / 11 - (1 / 16 : ℝ) * x ^ 2) * Real.sqrt 5) ^ 2 =
            5 * (15 / 11 - (1 / 16 : ℝ) * x ^ 2) ^ 2 := by
          linear_combination (15 / 11 - (1 / 16 : ℝ) * x ^ 2) ^ 2 * hs5_sq
        have hl : (a * t) ^ 2 = x * (4 - x) := by rw [mul_pow, ht_sq]
        linarith
      nlinarith [mul_nonneg ha0 ht0, mul_nonneg hrem_pos hs5_pos.le]
    have htot_s5 : (U ^ 2 + (1 / 16 : ℝ) * a ^ 4 + 2 * a * W) * Real.sqrt 5 ≤
        (15 / 11 : ℝ) * Real.sqrt 5 := by
      have hx2 : a ^ 4 = x ^ 2 := by dsimp only [x]; ring
      rw [hx2]; linarith
    exact htri.trans (le_of_mul_le_mul_right htot_s5 hs5_pos)

/-- **Second Hankel determinant $H_{2,3}(f) = a_3 a_5 - a_4^2$ bound on $\mathcal{S}$:** every
$f \in \mathcal{S}$ satisfies $|a_3 a_5 - a_4^2| \le 3$, proved directly from Bieberbach's bound
$|a_2| \le 2$ and `PaperLib.Complex.IsSchlicht.inversion_area_three_sum_le`. -/
theorem IsSchlicht.norm_hankel_two_three_le_three {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ‖taylorCoeffZero f 3 * taylorCoeffZero f 5 - taylorCoeffZero f 4 ^ 2‖ ≤ 3 := by
  let a₂ : ℂ := taylorCoeffZero f 2
  let a₃ : ℂ := taylorCoeffZero f 3
  let a₄ : ℂ := taylorCoeffZero f 4
  let a₅ : ℂ := taylorCoeffZero f 5
  let c₁ : ℂ := a₃ - a₂ ^ 2
  let c₂ : ℂ := a₄ - 2 * a₂ * a₃ + a₂ ^ 3
  let c₃ : ℂ := a₅ - 2 * a₂ * a₄ - a₃ ^ 2 + 3 * a₂ ^ 2 * a₃ - a₂ ^ 4
  have hid : a₃ * a₅ - a₄ ^ 2 = (a₂ ^ 2 + c₁) * c₃ - 2 * a₂ * c₁ * c₂ - c₂ ^ 2 + c₁ ^ 3 := by
    dsimp only [c₁, c₂, c₃]; ring
  let x : ℝ := ‖c₁‖
  let y : ℝ := ‖c₂‖
  let z : ℝ := ‖c₃‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hy0 : 0 ≤ y := norm_nonneg _
  have hz0 : 0 ≤ z := norm_nonneg _
  have ha₂_le : ‖a₂‖ ≤ 2 := IsSchlicht.norm_taylorCoeffZero_two_le hf
  have harea : x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 ≤ 1 := IsSchlicht.inversion_area_three_sum_le hf
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg z]
  have htri : ‖a₃ * a₅ - a₄ ^ 2‖ ≤ (4 + x) * z + 4 * x * y + y ^ 2 + x ^ 3 := by
    rw [hid]
    have h1 := norm_add_le ((a₂ ^ 2 + c₁) * c₃ - 2 * a₂ * c₁ * c₂ - c₂ ^ 2) (c₁ ^ 3)
    have h2 := norm_sub_le ((a₂ ^ 2 + c₁) * c₃ - 2 * a₂ * c₁ * c₂) (c₂ ^ 2)
    have h3 := norm_sub_le ((a₂ ^ 2 + c₁) * c₃) (2 * a₂ * c₁ * c₂)
    have ha₂_sq : ‖a₂ ^ 2 + c₁‖ ≤ 4 + x := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow]
      nlinarith [norm_nonneg a₂]
    have ht1 : ‖(a₂ ^ 2 + c₁) * c₃‖ ≤ (4 + x) * z := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right ha₂_sq hz0
    have ht2 : ‖2 * a₂ * c₁ * c₂‖ ≤ 4 * x * y := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
      nlinarith [mul_nonneg hx0 hy0]
    have ht3 : ‖c₂ ^ 2‖ = y ^ 2 := norm_pow c₂ 2
    have ht4 : ‖c₁ ^ 3‖ = x ^ 3 := norm_pow c₁ 3
    linarith
  have hsos : 3 - ((4 + x) * z + 4 * x * y + y ^ 2 + x ^ 3) =
      (7 / 3 : ℝ) * (1 - x ^ 2 - 2 * y ^ 2 - 3 * z ^ 2) +
        (11 / 3 : ℝ) * (y - (6 / 11 : ℝ) * x) ^ 2 +
        7 * (z - (4 + x) / 14) ^ 2 +
        (1 - x) * (x - 1 / 12) ^ 2 +
        (37 / 924 : ℝ) * (x - 1243 / 888) ^ 2 +
        2515 / 255744 := by ring
  have h1mx : 0 ≤ (1 - x) * (x - 1 / 12) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith [sq_nonneg (y - (6 / 11 : ℝ) * x), sq_nonneg (z - (4 + x) / 14),
    sq_nonneg (x - 1243 / 888)]

/-- **Second Hankel determinant $H_{2,3}(f) = a_3 a_5 - a_4^2$ bound when $a_2 = 0$:** every
$f \in \mathcal{S}$ with $a_2(f) = 0$ satisfies $|a_3 a_5 - a_4^2| \le 2$. -/
theorem IsSchlicht.norm_hankel_two_three_le_two_of_two_eq_zero {f : ℂ → ℂ} (hf : IsSchlicht f)
    (ha₂ : taylorCoeffZero f 2 = 0) :
    ‖taylorCoeffZero f 3 * taylorCoeffZero f 5 - taylorCoeffZero f 4 ^ 2‖ ≤ 2 := by
  let a₃ : ℂ := taylorCoeffZero f 3
  let a₄ : ℂ := taylorCoeffZero f 4
  let a₅ : ℂ := taylorCoeffZero f 5
  let c₃ : ℂ := a₅ - a₃ ^ 2
  have hid : a₃ * a₅ - a₄ ^ 2 = a₃ * c₃ - a₄ ^ 2 + a₃ ^ 3 := by dsimp only [c₃]; ring
  let x : ℝ := ‖a₃‖
  let y : ℝ := ‖a₄‖
  let z : ℝ := ‖c₃‖
  have hx0 : 0 ≤ x := norm_nonneg _
  have hz0 : 0 ≤ z := norm_nonneg _
  have harea : x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 ≤ 1 := by
    have h := IsSchlicht.inversion_area_three_sum_le hf
    simp only [ha₂] at h; norm_num at h; exact h
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg z]
  have hz1 : z ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have htri : ‖a₃ * a₅ - a₄ ^ 2‖ ≤ x * z + y ^ 2 + x ^ 3 := by
    rw [hid]
    have h1 := norm_add_le (a₃ * c₃ - a₄ ^ 2) (a₃ ^ 3)
    have h2 := norm_sub_le (a₃ * c₃) (a₄ ^ 2)
    rw [norm_pow] at h1
    rw [norm_mul, norm_pow] at h2
    linarith
  have hxz : x * z ≤ 1 := by nlinarith
  have hx3 : x ^ 3 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
  nlinarith

end AreaAndHankelBounds

/-! ### 2. `taylorCoeffZero` form of de Branges's theorem -/

section DeBrangesCoefficients

/-- `Complex.taylorCoeffZero` form of de Branges's theorem
(`Complex.IsSchlicht.norm_iteratedDeriv_zero_div_factorial_le`): $|a_n(f)| \le n$ for every
$f \in \mathcal{S}$ and $n \in \mathbb{N}$. -/
theorem IsSchlicht.norm_taylorCoeffZero_le {f : ℂ → ℂ} (hf : IsSchlicht f) (n : ℕ) :
    ‖taylorCoeffZero f n‖ ≤ (n : ℝ) := by
  rw [taylorCoeffZero_def]
  exact hf.norm_iteratedDeriv_zero_div_factorial_le n

end DeBrangesCoefficients

end PaperLib.Complex
