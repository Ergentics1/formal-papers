module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.LaplaceTransform.WienerIkehara.Basic
import PaperLib.Analysis.LaplaceTransform.WienerIkehara.BoundaryBridge

/-!
# Ikehara–Delange Laplace Tauberian Theorem and Cumulative Exponentially Weighted Limit

This module establishes the Ikehara–Delange Laplace Tauberian theorem for non-decreasing functions
whose Laplace transform has an algebraic boundary singularity $(s - a)^{-(l + 1)}$ of arbitrary real
order $l > -1$, together with the cumulative exponentially weighted Tauberian limit for general
non-negative densities with shifted algebraic singularity $(\vartheta_0 + \lambda)^{-(l + 1)}$.

## Main declarations

- `LaplaceTransform.im_eq_zero_of_laplace_algebraic_singularity`,
  `LaplaceTransform.re_nonneg_of_laplace_algebraic_singularity`: residue reality and non-negativity
  at an algebraic Laplace singularity $(s - a)^{-(l + 1)}$.
- `LaplaceTransform.ikehara_delange_monotoneOn`,
  `LaplaceTransform.ikehara_delange_monotoneOn_complex`,
  `LaplaceTransform.ikehara_delange_monotoneOn_halfPlane`: Ikehara–Delange Laplace Tauberian
  theorem for non-decreasing functions and algebraic singularities $(s - a)^{-(l + 1)}$ ($l > -1$).
- `LaplaceTransform.im_eq_zero_of_shifted_laplace_algebraic_singularity`,
  `LaplaceTransform.re_nonneg_of_shifted_laplace_algebraic_singularity`,
  `LaplaceTransform.tendsto_weighted_integral_of_laplace_algebraic_singularity`: cumulative
  exponentially weighted Tauberian limit for non-negative densities.
-/

@[expose] public section

section IkeharaDelange

open Filter MeasureTheory Set
open scoped Topology

namespace LaplaceTransform

private lemma continuousOn_cpow_ofReal_nonneg {γ : ℝ} (hγ : 0 ≤ γ) :
    ContinuousOn (fun z : ℂ ↦ z ^ (γ : ℂ)) {z : ℂ | 0 ≤ z.re} := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · simp only [Complex.ofReal_zero, Complex.cpow_zero]
    exact continuousOn_const
  · intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      refine ContinuousAt.continuousWithinAt ?_
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hcont : ContinuousAt (fun x : ℝ ↦ x ^ γ) 0 :=
        continuousAt_id.rpow_const (Or.inr hγ_pos.le)
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont ε hε
      refine ⟨δ₀, hδ₀_pos, fun w hw ↦ ?_⟩
      rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hγ_pos.ne'), dist_zero_right]
      by_cases hw0 : w = 0
      · subst hw0; simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hγ_pos.ne'), hε]
      · rw [norm_cpow_ofReal_of_ne_zero hw0 γ]
        have hlt := hδ₀ (x := ‖w‖) (by simpa [dist_zero_right] using hw)
        simpa [Real.zero_rpow hγ_pos.ne', abs_of_nonneg (Real.rpow_nonneg (norm_nonneg w) γ)]
          using hlt
    · have hslit : z ∈ Complex.slitPlane := by
        rcases eq_or_lt_of_le (show 0 ≤ z.re from hz) with hre0 | hre_pos
        · exact Or.inr fun him0 ↦ hz0 (Complex.ext hre0.symm him0)
        · exact Or.inl hre_pos
      exact (ContinuousAt.cpow continuousAt_id continuousAt_const hslit).continuousWithinAt

private lemma tendsto_real_seq_laplace_algebraic_singularity {S : ℝ → ℝ} {a l δ : ℝ} {G : ℂ → ℂ}
    (hδ : 0 < δ)
    (hS_int : ∀ σ ∈ Ioo a (a + δ), IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * S x) (Ioi 0))
    (hG_anal : AnalyticOnNhd ℂ G {s : ℂ | a ≤ s.re ∧ s.re < a + δ})
    (hG_eq : ∀ s : ℂ, a < s.re → s.re < a + δ →
      (∫ x : ℝ in Ioi 0, (S x : ℂ) * Complex.exp (-s * x)) =
        G s / (s - a) ^ ((l + 1 : ℝ) : ℂ)) :
    Tendsto (fun n : ℕ ↦
      (((δ / 2 / ((n : ℝ) + 2)) ^ (l + 1) *
        ∫ x in Ioi 0, Real.exp (-(a + δ / 2 / ((n : ℝ) + 2)) * x) * S x : ℝ) : ℂ))
      atTop (𝓝 (G a)) := by
  have hδ₀ : 0 < δ / 2 := half_pos hδ
  let σ : ℕ → ℝ := fun n ↦ δ / 2 / ((n : ℝ) + 2)
  have hσ_mem : ∀ n : ℕ, σ n ∈ Ioo 0 (δ / 2) := fun n ↦
    ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hσ_lim : Tendsto σ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa only [σ, Function.comp_def, div_eq_mul_inv, mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h1)
  have hG_seq : Tendsto (fun n : ℕ ↦ G (a + σ n)) atTop (𝓝 (G a)) := by
    have ha_mem : (a : ℂ) ∈ {s : ℂ | a ≤ s.re ∧ s.re < a + δ} := ⟨by simp, by simp [hδ]⟩
    have hseq : Tendsto (fun n : ℕ ↦ (a : ℂ) + σ n) atTop (𝓝 (a : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_zero, add_zero] using
        tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp hσ_lim)
    exact (hG_anal a ha_mem).continuousAt.tendsto.comp hseq
  refine hG_seq.congr fun n ↦ ?_
  have hsn := hσ_mem n
  have ha_lt : a < a + σ n := by linarith [hsn.1]
  have ha_ub : a + σ n < a + δ := by linarith [hsn.2]
  have heq_n := hG_eq (a + σ n) (by simp [hsn.1]) (by simp; linarith [hsn.2])
  have hsub : (a : ℂ) + (σ n : ℂ) - a = (σ n : ℂ) := by ring
  rw [hsub, ← Complex.ofReal_cpow hsn.1.le] at heq_n
  have hpow_ne : ((σ n ^ (l + 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hsn.1 _).ne'
  have hint_real : (∫ x : ℝ in Ioi 0, (S x : ℂ) * Complex.exp (-((a : ℂ) + σ n) * x)) =
      ((∫ x in Ioi 0, Real.exp (-(a + σ n) * x) * S x : ℝ) : ℂ) := by
    have hcomm := (Complex.ofRealCLM.integral_comp_comm (hS_int (a + σ n) ⟨ha_lt, ha_ub⟩)).symm
    simp_rw [Complex.ofRealCLM_apply] at hcomm
    rw [hcomm]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, mul_comm (S x : ℂ)]
    congr 2; push_cast; ring
  rw [hint_real, eq_div_iff hpow_ne] at heq_n
  rw [← heq_n, Complex.ofReal_mul, mul_comm]

/-- If the Laplace transform of a real-valued function $S$ on $(0, \infty)$ equals
$G(s) / (s - a)^{l + 1}$ on $a < \mathrm{Re}\,s < a + \delta$ ($\delta > 0$) with $G$ analytic on a
neighborhood of $\{a \le \mathrm{Re}\,s < a + \delta\}$, then $\mathrm{Im}\,G(a) = 0$. -/
theorem im_eq_zero_of_laplace_algebraic_singularity {S : ℝ → ℝ} {a l δ : ℝ} {G : ℂ → ℂ}
    (hδ : 0 < δ)
    (hS_int : ∀ σ ∈ Ioo a (a + δ), IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * S x) (Ioi 0))
    (hG_anal : AnalyticOnNhd ℂ G {s : ℂ | a ≤ s.re ∧ s.re < a + δ})
    (hG_eq : ∀ s : ℂ, a < s.re → s.re < a + δ →
      (∫ x : ℝ in Ioi 0, (S x : ℂ) * Complex.exp (-s * x)) =
        G s / (s - a) ^ ((l + 1 : ℝ) : ℂ)) :
    (G a).im = 0 := by
  have hseq := tendsto_real_seq_laplace_algebraic_singularity hδ hS_int hG_anal hG_eq
  have him : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (G a).im) := by
    simpa only [Function.comp_def, Complex.ofReal_im] using
      (Complex.continuous_im.tendsto (G a)).comp hseq
  exact (tendsto_nhds_unique tendsto_const_nhds him).symm

/-- If the Laplace transform of a non-negative function $S \ge 0$ on $(0, \infty)$ equals
$G(s) / (s - a)^{l + 1}$ on $a < \mathrm{Re}\,s < a + \delta$ ($\delta > 0$) with $G$ analytic on a
neighborhood of $\{a \le \mathrm{Re}\,s < a + \delta\}$, then $\mathrm{Re}\,G(a) \ge 0$. -/
theorem re_nonneg_of_laplace_algebraic_singularity {S : ℝ → ℝ} {a l δ : ℝ} {G : ℂ → ℂ}
    (hδ : 0 < δ) (hS_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ S x)
    (hS_int : ∀ σ ∈ Ioo a (a + δ), IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * S x) (Ioi 0))
    (hG_anal : AnalyticOnNhd ℂ G {s : ℂ | a ≤ s.re ∧ s.re < a + δ})
    (hG_eq : ∀ s : ℂ, a < s.re → s.re < a + δ →
      (∫ x : ℝ in Ioi 0, (S x : ℂ) * Complex.exp (-s * x)) =
        G s / (s - a) ^ ((l + 1 : ℝ) : ℂ)) :
    0 ≤ (G a).re := by
  have hseq := tendsto_real_seq_laplace_algebraic_singularity hδ hS_int hG_anal hG_eq
  have hre : Tendsto (fun n : ℕ ↦ (δ / 2 / ((n : ℝ) + 2)) ^ (l + 1) *
      ∫ x in Ioi 0, Real.exp (-(a + δ / 2 / ((n : ℝ) + 2)) * x) * S x) atTop (𝓝 (G a).re) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto (G a)).comp hseq
  refine ge_of_tendsto' hre fun n ↦ mul_nonneg
    (Real.rpow_pos_of_pos (div_pos (half_pos hδ) (by positivity)) _).le
    (setIntegral_nonneg measurableSet_Ioi fun x hx ↦
      mul_nonneg (Real.exp_pos _).le (hS_nonneg x hx))

private lemma tendsto_sum_gamma_poles_tauberianKernelScale_div_rpow
    {l R : ℝ} {m : ℕ} {d : ℕ → ℂ} (hl : -1 < l) (hR : 0 < R) (hm_pos : 0 < m)
    (hα_pos : ∀ k < m, 0 < l + 1 - (k : ℝ)) :
    Tendsto (fun T : ℝ ↦ ∑ k ∈ Finset.range m, d k *
      (((∫ x in Ioi 0, x ^ ((l + 1 - (k : ℝ)) - 1) * tauberianKernelScale R (T - x)) /
        T ^ l : ℝ) : ℂ)) atTop (𝓝 (d 0)) := by
  have hsum_lim : Tendsto (fun T : ℝ ↦ ∑ k ∈ Finset.range m, d k *
      (((∫ x in Ioi 0, x ^ ((l + 1 - (k : ℝ)) - 1) * tauberianKernelScale R (T - x)) /
        T ^ l : ℝ) : ℂ))
      atTop (𝓝 (∑ k ∈ Finset.range m, if k = 0 then d 0 else 0)) := by
    refine tendsto_finsetSum _ fun k hk ↦ ?_
    have hk_lt := Finset.mem_range.mp hk
    have hβk : -1 < (l + 1 - (k : ℝ)) - 1 := by linarith [hα_pos k hk_lt]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, Nat.cast_zero, sub_zero, add_sub_cancel_right]
      simpa only [Function.comp_def, Complex.ofReal_one, mul_one] using
        ((Complex.continuous_ofReal.tendsto 1).comp
          (tendsto_rpow_tauberianKernelScale_div_rpow hl hR)).const_mul (d 0)
    · simp only [hk0, ↓reduceIte]
      have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hprod : Tendsto (fun T : ℝ ↦
          ((∫ x in Ioi 0, x ^ ((l + 1 - (k : ℝ)) - 1) * tauberianKernelScale R (T - x)) /
            T ^ ((l + 1 - (k : ℝ)) - 1)) * T ^ (-(k : ℝ))) atTop (𝓝 (1 * 0)) :=
        (tendsto_rpow_tauberianKernelScale_div_rpow hβk hR).mul (tendsto_rpow_neg_atTop hk_pos)
      rw [mul_zero] at hprod
      have hreal0 : Tendsto (fun T : ℝ ↦
          (∫ x in Ioi 0, x ^ ((l + 1 - (k : ℝ)) - 1) * tauberianKernelScale R (T - x)) / T ^ l)
          atTop (𝓝 0) := by
        refine hprod.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
        have hpow_eq : T ^ l = T ^ ((l + 1 - (k : ℝ)) - 1) * T ^ (k : ℝ) := by
          rw [← Real.rpow_add hT]; congr 1; ring
        rw [hpow_eq, Real.rpow_neg hT.le]; ring
      simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero] using
        ((Complex.continuous_ofReal.tendsto 0).comp hreal0).const_mul (d k)
  simpa [Finset.mem_range.mpr hm_pos] using hsum_lim

/-- **Ikehara–Delange Laplace Tauberian Theorem** (strip version): let $S : \mathbb{R} \to
\mathbb{R}$ be non-negative and non-decreasing on $[0, \infty)$, and let $a > 0$, $l > -1$, and
$\delta > 0$. Suppose $x \mapsto \mathrm{e}^{-\sigma x} S(x)$ is integrable on $(0, \infty)$ for all
$\sigma \in (a, a + \delta)$, and $G : \mathbb{C} \to \mathbb{C}$ is analytic on a neighborhood of
$\{s \in \mathbb{C} \mid a \le \mathrm{Re}\,s < a + \delta\}$ with
$\int_0^\infty S(x) \mathrm{e}^{-s x}\,\mathrm{d}x = \frac{G(s)}{(s - a)^{l + 1}}$ for all
$a < \mathrm{Re}\,s < a + \delta$. Then
$\lim_{T \to +\infty} \frac{S(T)}{T^l \mathrm{e}^{a T}} = \frac{\mathrm{Re}\,G(a)}{\Gamma(l + 1)}$.
-/
theorem ikehara_delange_monotoneOn {S : ℝ → ℝ} {a l δ : ℝ} {G : ℂ → ℂ}
    (ha : 0 < a) (hl : -1 < l) (hδ : 0 < δ)
    (hS_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ S x) (hS_mono : MonotoneOn S (Ici 0))
    (hS_int : ∀ σ ∈ Ioo a (a + δ), IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * S x) (Ioi 0))
    (hG_anal : AnalyticOnNhd ℂ G {s : ℂ | a ≤ s.re ∧ s.re < a + δ})
    (hG_eq : ∀ s : ℂ, a < s.re → s.re < a + δ →
      (∫ x : ℝ in Ioi 0, (S x : ℂ) * Complex.exp (-s * x)) =
        G s / (s - a) ^ ((l + 1 : ℝ) : ℂ)) :
    Tendsto (fun T : ℝ ↦ S T / (T ^ l * Real.exp (a * T))) atTop
      (𝓝 ((G a).re / Real.Gamma (l + 1))) := by
  have hδ₀ : 0 < δ / 2 := half_pos hδ
  have hl1 : 0 < l + 1 := by linarith
  have hGa_im : (G a).im = 0 :=
    im_eq_zero_of_laplace_algebraic_singularity hδ hS_int hG_anal hG_eq
  have hGa_re : 0 ≤ (G a).re := re_nonneg_of_laplace_algebraic_singularity hδ
    (fun x hx ↦ hS_nonneg x (mem_Ici.mpr hx.le)) hS_int hG_anal hG_eq
  let f : ℝ → ℝ := fun x ↦ Real.exp (-a * x) * S x
  have hf_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x := fun x hx ↦
    mul_nonneg (Real.exp_pos _).le (hS_nonneg x (mem_Ici.mpr hx.le))
  have hf_int : ∀ σ ∈ Ioo 0 (δ / 2),
      IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * f x) (Ioi 0) := by
    intro σ hσ
    refine (hS_int (a + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).congr_fun (fun x _ ↦ ?_)
      measurableSet_Ioi
    dsimp only [f]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  let G₀ : ℂ → ℂ := fun z ↦ G (a + z)
  have hG₀_anal : AnalyticOnNhd ℂ G₀ {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ / 2} := fun z hz ↦ by
    have hmem : (a : ℂ) + z ∈ {s : ℂ | a ≤ s.re ∧ s.re < a + δ} :=
      ⟨by simp [hz.1], by simp; linarith [hz.2]⟩
    exact (hG_anal _ hmem).comp (analyticAt_const.add analyticAt_id)
  let m : ℕ := Nat.ceil (l + 1)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr hl1
  have hm_ge : l + 1 ≤ (m : ℝ) := Nat.le_ceil (l + 1)
  have hm_lt : (m : ℝ) < l + 1 + 1 := Nat.ceil_lt_add_one hl1.le
  let γ : ℝ := (m : ℝ) - (l + 1)
  have hγ0 : 0 ≤ γ := sub_nonneg.mpr hm_ge
  have hlγ : l < 0 → 0 < γ := fun hl_neg ↦ by
    have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm_pos
    dsimp only [γ]; linarith
  let Gm : ℂ → ℂ := dslopeIter G₀ m
  have hGm : AnalyticOnNhd ℂ Gm {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ / 2} :=
    analyticOnNhd_dslopeIter (s := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ / 2})
      ⟨by simp, by simp [hδ₀.le]⟩ hG₀_anal m
  let α : ℕ → ℝ := fun k ↦ l + 1 - k
  have hα_pos : ∀ k < m, 0 < α k := fun k hk ↦ by
    have hk1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show k + 1 ≤ m from hk)
    dsimp only [α]; linarith
  let d : ℕ → ℂ := fun k ↦ dslopeIter G₀ k 0 / Complex.Gamma (α k)
  let Q : ℂ → ℂ := fun z ↦ z ^ (γ : ℂ) * Gm z
  have hQ_cont : ContinuousOn Q {z : ℂ | 0 ≤ z.re ∧ z.re ≤ δ / 2} :=
    ((continuousOn_cpow_ofReal_nonneg hγ0).mono fun _ hz ↦ And.left hz).mul hGm.continuousOn
  have heq_f : ∀ z : ℂ, 0 < z.re → z.re ≤ δ / 2 →
      (∫ x : ℝ in Ioi 0, (f x : ℂ) * Complex.exp (-z * x)) =
        (∑ k ∈ Finset.range m, d k * Complex.Gamma (α k) * z ^ (-(α k : ℂ))) + Q z := by
    intro z hz0 hzδ₀
    have hz_ne : z ≠ 0 := fun h0 ↦ by simp [h0] at hz0
    have hlap_f : (∫ x : ℝ in Ioi 0, (f x : ℂ) * Complex.exp (-z * x)) =
        ∫ x : ℝ in Ioi 0, (S x : ℂ) * Complex.exp (-((a : ℂ) + z) * x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [f]
      rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_comm _ (S x : ℂ), mul_assoc,
        ← Complex.exp_add]
      congr 2; push_cast; ring
    have hg_z := hG_eq (a + z) (by simp [hz0]) (by simp; linarith [hzδ₀])
    have hsub : (a : ℂ) + z - a = z := by ring
    rw [hlap_f, hg_z, hsub, show G (a + z) = G₀ z from rfl,
      eq_sum_dslopeIter_add_pow_mul G₀ m z, add_div, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hαk := hα_pos k (Finset.mem_range.mp hk)
      have hG_ne : Complex.Gamma (α k) ≠ 0 := by
        rw [Complex.Gamma_ofReal]
        exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hαk).ne'
      dsimp only [d]
      rw [div_mul_cancel₀ _ hG_ne, mul_div_assoc]
      congr 1
      rw [← Complex.cpow_natCast z k, ← Complex.cpow_sub _ _ hz_ne]
      congr 1; dsimp only [α]; push_cast; ring
    · dsimp only [Q, Gm]
      rw [mul_div_right_comm, ← Complex.cpow_natCast z m, ← Complex.cpow_sub _ _ hz_ne]
      congr 2; dsimp only [γ]; push_cast; ring
  have hc_nonneg : 0 ≤ (G a).re / Real.Gamma (l + 1) :=
    div_nonneg hGa_re (Real.Gamma_pos_of_pos hl1).le
  refine tendsto_div_rpow_of_tauberianKernelScale_tendsto ha hl hS_nonneg hS_mono hc_nonneg
    (fun R hR T ↦ integrableOn_tauberianKernelScale_of_sum_rpow_add_boundary
      hδ₀ hf_nn hf_int hα_pos hQ_cont heq_f hR T) fun R hR ↦ ?_
  have hc_lim : Tendsto (fun T : ℝ ↦
      (((∫ x in Ioi 0, f x * tauberianKernelScale R (T - x) : ℝ) / T ^ l : ℝ) : ℂ))
      atTop (𝓝 (d 0)) := by
    have hsum_lim :=
      tendsto_sum_gamma_poles_tauberianKernelScale_div_rpow (d := d) hl hR hm_pos hα_pos
    have hrem_lim := tendsto_oscillatory_cpow_remainder_div_rpow hR hl hδ₀ (by linarith) hlγ hGm
    have htot := hsum_lim.add hrem_lim
    rw [add_zero] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T _
    rw [Complex.ofReal_div,
      tauberianKernelScale_eq_sum_rpow_add_boundary hδ₀ hf_nn hf_int hα_pos hQ_cont heq_f hR T,
      add_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.ofReal_div, mul_div_assoc]
  have hd0_re : (d 0).re = (G a).re / Real.Gamma (l + 1) := by
    have hα0 : α 0 = l + 1 := by dsimp only [α]; simp
    have hG0 : dslopeIter G₀ 0 0 = ((G a).re : ℂ) := by
      rw [dslopeIter_zero]
      dsimp only [G₀]
      rw [add_zero]
      apply Complex.ext <;> simp [hGa_im]
    dsimp only [d]
    rw [hα0, hG0, Complex.Gamma_ofReal, ← Complex.ofReal_div, Complex.ofReal_re]
  simpa only [Function.comp_def, Complex.ofReal_re, hd0_re] using
    (Complex.continuous_re.tendsto (d 0)).comp hc_lim

/-- **Ikehara–Delange Laplace Tauberian Theorem** (complex-valued limit): let $S : \mathbb{R} \to
\mathbb{R}$ be non-negative and non-decreasing on $[0, \infty)$, and let $a > 0$, $l > -1$, and
$\delta > 0$. If $x \mapsto \mathrm{e}^{-\sigma x} S(x)$ is integrable on $(0, \infty)$ for all
$\sigma \in (a, a + \delta)$ and $G : \mathbb{C} \to \mathbb{C}$ is analytic on a neighborhood of
$\{s \in \mathbb{C} \mid a \le \mathrm{Re}\,s < a + \delta\}$ with
$\int_0^\infty S(x) \mathrm{e}^{-s x}\,\mathrm{d}x = \frac{G(s)}{(s - a)^{l + 1}}$ for
$a < \mathrm{Re}\,s < a + \delta$, then $\frac{S(T)}{T^l \mathrm{e}^{a T}} \to
\frac{G(a)}{\Gamma(l + 1)}$ in $\mathbb{C}$ as $T \to +\infty$. -/
theorem ikehara_delange_monotoneOn_complex {S : ℝ → ℝ} {a l δ : ℝ} {G : ℂ → ℂ}
    (ha : 0 < a) (hl : -1 < l) (hδ : 0 < δ)
    (hS_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ S x) (hS_mono : MonotoneOn S (Ici 0))
    (hS_int : ∀ σ ∈ Ioo a (a + δ), IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * S x) (Ioi 0))
    (hG_anal : AnalyticOnNhd ℂ G {s : ℂ | a ≤ s.re ∧ s.re < a + δ})
    (hG_eq : ∀ s : ℂ, a < s.re → s.re < a + δ →
      (∫ x : ℝ in Ioi 0, (S x : ℂ) * Complex.exp (-s * x)) =
        G s / (s - a) ^ ((l + 1 : ℝ) : ℂ)) :
    Tendsto (fun T : ℝ ↦ ((S T / (T ^ l * Real.exp (a * T)) : ℝ) : ℂ)) atTop
      (𝓝 (G a / Complex.Gamma ((l + 1 : ℝ) : ℂ))) := by
  have him0 := im_eq_zero_of_laplace_algebraic_singularity hδ hS_int hG_anal hG_eq
  have hlim := ikehara_delange_monotoneOn ha hl hδ hS_nonneg hS_mono hS_int hG_anal hG_eq
  have hrhs : (((G a).re / Real.Gamma (l + 1) : ℝ) : ℂ) =
      G a / Complex.Gamma ((l + 1 : ℝ) : ℂ) := by
    have hGa : ((G a).re : ℂ) = G a := by apply Complex.ext <;> simp [him0]
    rw [Complex.ofReal_div, hGa, Complex.Gamma_ofReal]
  rw [← hrhs]
  exact (Complex.continuous_ofReal.tendsto _).comp hlim

/-- **Ikehara–Delange Laplace Tauberian Theorem** (closed half-plane version): if $S \ge 0$ is
non-decreasing on $[0, \infty)$, $a > 0$, $l > -1$, $x \mapsto \mathrm{e}^{-\sigma x} S(x)$ is
integrable on $(0, \infty)$ for all $\sigma > a$, and $G$ is analytic on a neighborhood of
$\{s \in \mathbb{C} \mid \mathrm{Re}\,s \ge a\}$ with
$\int_0^\infty S(x) \mathrm{e}^{-s x}\,\mathrm{d}x = G(s) / (s - a)^{l + 1}$ for
$\mathrm{Re}\,s > a$, then $\lim_{T \to +\infty} \frac{S(T)}{T^l \mathrm{e}^{a T}} =
\frac{\mathrm{Re}\,G(a)}{\Gamma(l + 1)}$. -/
theorem ikehara_delange_monotoneOn_halfPlane {S : ℝ → ℝ} {a l : ℝ} {G : ℂ → ℂ}
    (ha : 0 < a) (hl : -1 < l)
    (hS_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ S x) (hS_mono : MonotoneOn S (Ici 0))
    (hS_int : ∀ σ > a, IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * S x) (Ioi 0))
    (hG_anal : AnalyticOnNhd ℂ G {s : ℂ | a ≤ s.re})
    (hG_eq : ∀ s : ℂ, a < s.re →
      (∫ x : ℝ in Ioi 0, (S x : ℂ) * Complex.exp (-s * x)) =
        G s / (s - a) ^ ((l + 1 : ℝ) : ℂ)) :
    Tendsto (fun T : ℝ ↦ S T / (T ^ l * Real.exp (a * T))) atTop
      (𝓝 ((G a).re / Real.Gamma (l + 1))) :=
  ikehara_delange_monotoneOn ha hl one_pos hS_nonneg hS_mono (fun σ hσ ↦ hS_int σ hσ.1)
    (hG_anal.mono fun _ hs ↦ And.left hs) (fun s hs _ ↦ hG_eq s hs)

/-- If the Laplace transform of a real-valued function $\varphi$ on $(0, \infty)$ equals
$\mathcal{H}(\lambda) / (\vartheta_0 + \lambda)^{l + 1}$ on $-\vartheta_0 < \mathrm{Re}\,\lambda <
-\vartheta_0 + \delta$ ($\delta > 0$) with $\mathcal{H}$ analytic on a neighborhood of
$\{-\vartheta_0 \le \mathrm{Re}\,\lambda < -\vartheta_0 + \delta\}$, then
$\mathrm{Im}\,\mathcal{H}(-\vartheta_0) = 0$. -/
theorem im_eq_zero_of_shifted_laplace_algebraic_singularity {φ : ℝ → ℝ} {l ϑ₀ δ : ℝ} {ℋ : ℂ → ℂ}
    (hδ : 0 < δ)
    (hφ_int : ∀ σ ∈ Ioo (-ϑ₀) (-ϑ₀ + δ),
      IntegrableOn (fun ξ : ℝ ↦ Real.exp (-σ * ξ) * φ ξ) (Ioi 0))
    (hℋ_anal : AnalyticOnNhd ℂ ℋ {z : ℂ | -ϑ₀ ≤ z.re ∧ z.re < -ϑ₀ + δ})
    (hℋ_eq : ∀ z : ℂ, -ϑ₀ < z.re → z.re < -ϑ₀ + δ →
      (∫ ξ : ℝ in Ioi 0, (φ ξ : ℂ) * Complex.exp (-z * ξ)) =
        ℋ z / ((ϑ₀ : ℂ) + z) ^ ((l + 1 : ℝ) : ℂ)) :
    (ℋ (-ϑ₀)).im = 0 := by
  simpa only [Complex.ofReal_neg] using
    im_eq_zero_of_laplace_algebraic_singularity (a := -ϑ₀) hδ hφ_int hℋ_anal fun z hz1 hz2 ↦ by
      rw [hℋ_eq z hz1 hz2]; congr 2; push_cast; ring

/-- If the Laplace transform of a non-negative function $\varphi \ge 0$ on $(0, \infty)$ equals
$\mathcal{H}(\lambda) / (\vartheta_0 + \lambda)^{l + 1}$ on $-\vartheta_0 < \mathrm{Re}\,\lambda <
-\vartheta_0 + \delta$ ($\delta > 0$) with $\mathcal{H}$ analytic on a neighborhood of
$\{-\vartheta_0 \le \mathrm{Re}\,\lambda < -\vartheta_0 + \delta\}$, then
$\mathrm{Re}\,\mathcal{H}(-\vartheta_0) \ge 0$. -/
theorem re_nonneg_of_shifted_laplace_algebraic_singularity {φ : ℝ → ℝ} {l ϑ₀ δ : ℝ} {ℋ : ℂ → ℂ}
    (hδ : 0 < δ) (hφ_nonneg : ∀ ξ ∈ Ioi (0 : ℝ), 0 ≤ φ ξ)
    (hφ_int : ∀ σ ∈ Ioo (-ϑ₀) (-ϑ₀ + δ),
      IntegrableOn (fun ξ : ℝ ↦ Real.exp (-σ * ξ) * φ ξ) (Ioi 0))
    (hℋ_anal : AnalyticOnNhd ℂ ℋ {z : ℂ | -ϑ₀ ≤ z.re ∧ z.re < -ϑ₀ + δ})
    (hℋ_eq : ∀ z : ℂ, -ϑ₀ < z.re → z.re < -ϑ₀ + δ →
      (∫ ξ : ℝ in Ioi 0, (φ ξ : ℂ) * Complex.exp (-z * ξ)) =
        ℋ z / ((ϑ₀ : ℂ) + z) ^ ((l + 1 : ℝ) : ℂ)) :
    0 ≤ (ℋ (-ϑ₀)).re := by
  simpa only [Complex.ofReal_neg] using
    re_nonneg_of_laplace_algebraic_singularity (a := -ϑ₀) hδ hφ_nonneg hφ_int hℋ_anal
      fun z hz1 hz2 ↦ by rw [hℋ_eq z hz1 hz2]; congr 2; push_cast; ring

/-- Local integrability of $t \mapsto \mathrm{e}^{\kappa t} \varphi(t)$ on $(a, b] \subseteq
(0, \infty)$ from half-line damped integrability of $\varphi \ge 0$. -/
lemma integrableOn_exp_mul_Ioc_of_integrableOn_Ioi {φ : ℝ → ℝ} {σ₀ : ℝ}
    (hφ_nonneg : ∀ ξ ∈ Ioi (0 : ℝ), 0 ≤ φ ξ)
    (hφ_int : IntegrableOn (fun ξ : ℝ ↦ Real.exp (-σ₀ * ξ) * φ ξ) (Ioi 0))
    (κ : ℝ) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (κ * t) * φ t) (Ioc a b) := by
  have hsub : Ioc a b ⊆ Ioi 0 := fun t ht ↦ lt_of_le_of_lt ha ht.1
  have hbase := hφ_int.mono_set hsub
  let M : ℝ := max (Real.exp 0) (Real.exp ((κ + σ₀) * b))
  refine (hbase.const_mul M).mono' ?_ ?_
  · have heq : (fun t : ℝ ↦ Real.exp (κ * t) * φ t) =
        fun t : ℝ ↦ Real.exp ((κ + σ₀) * t) * (Real.exp (-σ₀ * t) * φ t) := by
      ext t; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [heq]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hbase.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_pos : 0 < t := mem_Ioi.mp (hsub ht)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hφ_nonneg t ht_pos))]
    have hexp_le : Real.exp ((κ + σ₀) * t) ≤ M := by
      rcases le_or_gt 0 (κ + σ₀) with hc | hc
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hc)).trans (le_max_right _ _)
      · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_max_left _ _)
    calc
      Real.exp (κ * t) * φ t =
          Real.exp ((κ + σ₀) * t) * (Real.exp (-σ₀ * t) * φ t) := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ M * (Real.exp (-σ₀ * t) * φ t) :=
          mul_le_mul_of_nonneg_right hexp_le
            (mul_nonneg (Real.exp_pos _).le (hφ_nonneg t ht_pos))

private lemma integrableOn_exp_neg_mul_Ici {r : ℝ} (hr : 0 < r) (t : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-r * x)) (Ici t) := by
  rw [IntegrableOn, ← restrict_Ioi_eq_restrict_Ici]
  exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) t

private lemma integral_exp_neg_mul_Ici {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (∫ x in Ici t, Real.exp (-r * x)) = Real.exp (-r * t) / r := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (neg_lt_zero.mpr hr) t]
  ring

private lemma integral_cexp_neg_mul_Ici {s : ℂ} (hs : 0 < s.re) (t : ℝ) :
    (∫ x : ℝ in Ici t, Complex.exp (-s * x)) = Complex.exp (-s * t) / s := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi,
    integral_exp_mul_complex_Ioi (by simp [hs]) t]
  ring

private lemma integral_indicator_le_left_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × ℝ → E) (x : ℝ) :
    (∫ t in Ioi (0 : ℝ), indicator {q : ℝ × ℝ | q.1 ≤ q.2} F (t, x)) =
      ∫ t in Ioc 0 x, F (t, x) := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  congr 1 with t
  by_cases htx : t ∈ Ioc 0 x
  · have hm1 : (t, x) ∈ {q : ℝ × ℝ | q.1 ≤ q.2} := htx.2
    rw [indicator_of_mem (mem_Ioi.mpr htx.1), indicator_of_mem hm1, indicator_of_mem htx]
  · by_cases ht0 : t ∈ Ioi (0 : ℝ)
    · have hnot : ¬ t ≤ x := fun hle ↦ htx ⟨ht0, hle⟩
      rw [indicator_of_mem ht0, indicator_of_notMem htx,
        indicator_of_notMem (show (t, x) ∉ {q : ℝ × ℝ | q.1 ≤ q.2} from hnot)]
    · simp [ht0, htx]

private lemma integral_indicator_le_right_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × ℝ → E) {t : ℝ} (ht : 0 < t) :
    (∫ x in Ioi (0 : ℝ), indicator {q : ℝ × ℝ | q.1 ≤ q.2} F (t, x)) =
      ∫ x in Ici t, F (t, x) := by
  have hsub_t : Ici t ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le ht hx
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ici]
  congr 1 with x
  by_cases htx : t ≤ x
  · have hm1 : (t, x) ∈ {q : ℝ × ℝ | q.1 ≤ q.2} := htx
    rw [indicator_of_mem (hsub_t htx), indicator_of_mem hm1, indicator_of_mem (mem_Ici.mpr htx)]
  · by_cases hx0 : x ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hx0, indicator_of_notMem (show x ∉ Ici t from htx),
        indicator_of_notMem (show (t, x) ∉ {q : ℝ × ℝ | q.1 ≤ q.2} from htx)]
    · simp [hx0, show x ∉ Ici t from htx]

private lemma integrable_indicator_exp_mul_prod {φ : ℝ → ℝ} {ϑ₀ δ : ℝ}
    (hφ_nonneg : ∀ ξ ∈ Ioi (0 : ℝ), 0 ≤ φ ξ)
    (hφ_int : ∀ σ ∈ Ioo (-ϑ₀) (-ϑ₀ + δ),
      IntegrableOn (fun ξ : ℝ ↦ Real.exp (-σ * ξ) * φ ξ) (Ioi 0))
    {s : ℂ} (hs1 : 1 < s.re) (hs2 : s.re < 1 + δ) :
    Integrable (fun p : ℝ × ℝ ↦ indicator {q : ℝ × ℝ | q.1 ≤ q.2}
      (fun q ↦ ((Real.exp ((1 + ϑ₀) * q.1) * φ q.1 : ℝ) : ℂ) * Complex.exp (-s * q.2)) p)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let σ₀ : ℝ := -ϑ₀ + δ / 2
  have hσ₀ : σ₀ ∈ Ioo (-ϑ₀) (-ϑ₀ + δ) := ⟨by dsimp [σ₀]; linarith, by dsimp [σ₀]; linarith⟩
  have hφ_meas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp ((1 + ϑ₀) * t) * φ t) μ := by
    have heq : (fun t : ℝ ↦ Real.exp ((1 + ϑ₀) * t) * φ t) =
        fun t : ℝ ↦ Real.exp ((1 + ϑ₀ + σ₀) * t) * (Real.exp (-σ₀ * t) * φ t) := by
      ext t; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [heq]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (hφ_int σ₀ hσ₀).aestronglyMeasurable
  have hre_pos : 0 < s.re := lt_trans zero_lt_one hs1
  let K : ℝ × ℝ → ℂ := indicator {q : ℝ × ℝ | q.1 ≤ q.2}
    (fun q ↦ ((Real.exp ((1 + ϑ₀) * q.1) * φ q.1 : ℝ) : ℂ) * Complex.exp (-s * q.2))
  have hK_meas : AEStronglyMeasurable K (μ.prod μ) := by
    refine AEStronglyMeasurable.indicator ?_ (measurableSet_le measurable_fst measurable_snd)
    have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦
        ((Real.exp ((1 + ϑ₀) * q.1) * φ q.1 : ℝ) : ℂ)) (μ.prod μ) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ_meas).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    exact h1.mul (Continuous.aestronglyMeasurable (by fun_prop))
  rw [integrable_prod_iff hK_meas]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hdom : IntegrableOn (indicator (Ici t) (fun x : ℝ ↦
        (Real.exp ((1 + ϑ₀) * t) * φ t) * Real.exp (-s.re * x))) (Ioi 0) :=
      (IntegrableOn.integrable_indicator
        ((integrableOn_exp_neg_mul_Ici hre_pos t).const_mul (Real.exp ((1 + ϑ₀) * t) * φ t))
        measurableSet_Ici).integrableOn
    refine hdom.mono'
      (AEStronglyMeasurable.indicator (Continuous.aestronglyMeasurable (by dsimp only; fun_prop))
        measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    dsimp only [K]
    by_cases htx : t ≤ x
    · have hm1 : (t, x) ∈ {q : ℝ × ℝ | q.1 ≤ q.2} := htx
      rw [indicator_of_mem hm1, indicator_of_mem (mem_Ici.mpr htx), norm_mul,
        Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hφ_nonneg t ht)),
        Complex.norm_exp]
      simp
    · simp [show (t, x) ∉ {q : ℝ × ℝ | q.1 ≤ q.2} from htx, show x ∉ Ici t from htx]
  · have hσ_s : s.re - 1 - ϑ₀ ∈ Ioo (-ϑ₀) (-ϑ₀ + δ) := ⟨by linarith, by linarith⟩
    have hdiv_int : IntegrableOn (fun t ↦ Real.exp (-(s.re - 1 - ϑ₀) * t) * φ t / s.re)
        (Ioi 0) := (hφ_int (s.re - 1 - ϑ₀) hσ_s).div_const s.re
    refine hdiv_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have heq_norm : (∫ x, ‖K (t, x)‖ ∂μ) =
        ∫ x in Ici t, (Real.exp ((1 + ϑ₀) * t) * φ t) * Real.exp (-s.re * x) := by
      rw [← integral_indicator_le_right_Ioi
        (fun q ↦ (Real.exp ((1 + ϑ₀) * t) * φ t) * Real.exp (-s.re * q.2)) ht]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [K]; rw [norm_indicator_eq_indicator_norm]
      by_cases htx : t ≤ x
      · have hm1 : (t, x) ∈ {q : ℝ × ℝ | q.1 ≤ q.2} := htx
        rw [indicator_of_mem hm1, indicator_of_mem hm1, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hφ_nonneg t ht)),
          Complex.norm_exp]
        simp
      · simp [show (t, x) ∉ {q : ℝ × ℝ | q.1 ≤ q.2} from htx]
    rw [heq_norm, integral_const_mul, integral_exp_neg_mul_Ici hre_pos t]
    calc
      Real.exp (-(s.re - 1 - ϑ₀) * t) * φ t / s.re =
          (Real.exp ((1 + ϑ₀) * t) * Real.exp (-s.re * t)) * φ t / s.re := by
          rw [← Real.exp_add]; congr 3; ring
      _ = Real.exp ((1 + ϑ₀) * t) * φ t * (Real.exp (-s.re * t) / s.re) := by ring

/-- Cumulative exponentially weighted Tauberian limit for non-negative densities with an algebraic
Laplace singularity at $-\vartheta_0$: if $\varphi \ge 0$ on $(0, \infty)$, $l > -1$, $\vartheta_0
\in \mathbb{R}$, $\delta > 0$, and $\int_0^\infty \varphi(\xi) \mathrm{e}^{-\lambda \xi}\,
\mathrm{d}\xi = \mathcal{H}(\lambda) / (\vartheta_0 + \lambda)^{l + 1}$ on
$-\vartheta_0 < \mathrm{Re}\,\lambda < -\vartheta_0 + \delta$ with $\mathcal{H}$ analytic on a
neighborhood of $\{-\vartheta_0 \le \mathrm{Re}\,\lambda < -\vartheta_0 + \delta\}$, then
$\lim_{T \to +\infty} \frac{1}{T^l \mathrm{e}^T} \int_0^T \mathrm{e}^{(1 + \vartheta_0) t}
\varphi(t)\,\mathrm{d}t = \frac{\mathrm{Re}\,\mathcal{H}(-\vartheta_0)}{\Gamma(l + 1)}.$ -/
theorem tendsto_weighted_integral_of_laplace_algebraic_singularity {φ : ℝ → ℝ}
    {l ϑ₀ δ : ℝ} {ℋ : ℂ → ℂ}
    (hl : -1 < l) (hδ : 0 < δ)
    (hφ_nonneg : ∀ ξ ∈ Ioi (0 : ℝ), 0 ≤ φ ξ)
    (hφ_int : ∀ σ ∈ Ioo (-ϑ₀) (-ϑ₀ + δ),
      IntegrableOn (fun ξ : ℝ ↦ Real.exp (-σ * ξ) * φ ξ) (Ioi 0))
    (hℋ_anal : AnalyticOnNhd ℂ ℋ {z : ℂ | -ϑ₀ ≤ z.re ∧ z.re < -ϑ₀ + δ})
    (hℋ_eq : ∀ z : ℂ, -ϑ₀ < z.re → z.re < -ϑ₀ + δ →
      (∫ ξ : ℝ in Ioi 0, (φ ξ : ℂ) * Complex.exp (-z * ξ)) =
        ℋ z / ((ϑ₀ : ℂ) + z) ^ ((l + 1 : ℝ) : ℂ)) :
    Tendsto (fun T : ℝ ↦
      (∫ t in Ioc 0 T, Real.exp ((1 + ϑ₀) * t) * φ t) / (T ^ l * Real.exp T))
      atTop (𝓝 ((ℋ (-ϑ₀)).re / Real.Gamma (l + 1))) := by
  let S : ℝ → ℝ := fun x ↦ ∫ t in Ioc 0 x, Real.exp ((1 + ϑ₀) * t) * φ t
  let σ₀ : ℝ := -ϑ₀ + δ / 2
  have hσ₀ : σ₀ ∈ Ioo (-ϑ₀) (-ϑ₀ + δ) := ⟨by dsimp [σ₀]; linarith, by dsimp [σ₀]; linarith⟩
  have hφ_loc : ∀ x : ℝ,
      IntegrableOn (fun t : ℝ ↦ Real.exp ((1 + ϑ₀) * t) * φ t) (Ioc 0 x) := fun x ↦
    integrableOn_exp_mul_Ioc_of_integrableOn_Ioi hφ_nonneg (hφ_int σ₀ hσ₀) (1 + ϑ₀) le_rfl
  have hS_nonneg : ∀ x ∈ Ici (0 : ℝ), 0 ≤ S x := fun x _ ↦
    setIntegral_nonneg measurableSet_Ioc fun t ht ↦
      mul_nonneg (Real.exp_pos _).le (hφ_nonneg t ht.1)
  have hS_mono : MonotoneOn S (Ici 0) := fun x _ y _ hxy ↦
    setIntegral_mono_set (hφ_loc y)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        mul_nonneg (Real.exp_pos _).le (hφ_nonneg t ht.1))
      (Ioc_subset_Ioc_right hxy).eventuallySubset
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hS_int : ∀ σ ∈ Ioo 1 (1 + δ),
      IntegrableOn (fun x : ℝ ↦ Real.exp (-σ * x) * S x) (Ioi 0) := by
    intro σ hσ
    have hprod := integrable_indicator_exp_mul_prod hφ_nonneg hφ_int (s := (σ : ℂ))
      (by simp [hσ.1]) (by simp [hσ.2])
    have hright : IntegrableOn (fun x ↦ (∫ t, indicator {q : ℝ × ℝ | q.1 ≤ q.2}
        (fun q ↦ ((Real.exp ((1 + ϑ₀) * q.1) * φ q.1 : ℝ) : ℂ) *
          Complex.exp (-(σ : ℂ) * q.2)) (t, x) ∂μ).re) (Ioi 0) :=
      Complex.reCLM.integrable_comp hprod.integral_prod_right
    refine hright.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only
    have hinner : (∫ t, indicator {q : ℝ × ℝ | q.1 ≤ q.2}
        (fun q ↦ ((Real.exp ((1 + ϑ₀) * q.1) * φ q.1 : ℝ) : ℂ) *
          Complex.exp (-(σ : ℂ) * q.2)) (t, x) ∂μ) =
        ((Real.exp (-σ * x) * S x : ℝ) : ℂ) := by
      have hcomm := (Complex.ofRealCLM.integral_comp_comm
        ((hφ_loc x).const_mul (Real.exp (-σ * x)))).symm
      simp_rw [Complex.ofRealCLM_apply] at hcomm
      rw [integral_const_mul] at hcomm
      dsimp only [S, μ]
      rw [hcomm, integral_indicator_le_left_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      simp only [Complex.ofReal_mul, Complex.ofReal_exp]
      rw [mul_comm _ (Complex.exp _)]; congr 2; push_cast; ring
    rw [hinner, Complex.ofReal_re]
  let G : ℂ → ℂ := fun s ↦ ℋ (s - 1 - ϑ₀) / s
  have hG_anal : AnalyticOnNhd ℂ G {s : ℂ | 1 ≤ s.re ∧ s.re < 1 + δ} := fun s hs ↦ by
    have hmem : s - 1 - ϑ₀ ∈ {z : ℂ | -ϑ₀ ≤ z.re ∧ z.re < -ϑ₀ + δ} :=
      ⟨by simp; linarith [hs.1], by simp; linarith [hs.2]⟩
    have hs_ne : s ≠ 0 := by rintro rfl; simp at hs; linarith
    have hshift : AnalyticAt ℂ (fun w : ℂ ↦ w - 1 - ϑ₀) s :=
      (analyticAt_id.sub analyticAt_const).sub analyticAt_const
    change AnalyticAt ℂ ((ℋ ∘ fun w : ℂ ↦ w - 1 - ϑ₀) / id) s
    exact (AnalyticAt.comp (f := fun w : ℂ ↦ w - 1 - ϑ₀) (hℋ_anal _ hmem) hshift).div
      analyticAt_id hs_ne
  have hG_eq : ∀ s : ℂ, 1 < s.re → s.re < 1 + δ →
      (∫ x : ℝ in Ioi 0, (S x : ℂ) * Complex.exp (-s * x)) =
        G s / (s - 1) ^ ((l + 1 : ℝ) : ℂ) := by
    intro s hs1 hs2
    have hre_pos : 0 < s.re := lt_trans zero_lt_one hs1
    have hprod := integrable_indicator_exp_mul_prod hφ_nonneg hφ_int hs1 hs2
    have hswap := integral_prod_symm _ hprod
    rw [integral_prod _ hprod] at hswap
    have hlhs : (∫ x, ∫ t, indicator {q : ℝ × ℝ | q.1 ≤ q.2}
        (fun q ↦ ((Real.exp ((1 + ϑ₀) * q.1) * φ q.1 : ℝ) : ℂ) * Complex.exp (-s * q.2)) (t, x)
        ∂μ ∂μ) = ∫ x : ℝ in Ioi 0, (S x : ℂ) * Complex.exp (-s * x) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      have hcomm := (Complex.ofRealCLM.integral_comp_comm (hφ_loc x)).symm
      simp_rw [Complex.ofRealCLM_apply] at hcomm
      have hm : (S x : ℂ) * Complex.exp (-s * x) =
          ∫ t in Ioc 0 x, ((Real.exp ((1 + ϑ₀) * t) * φ t : ℝ) : ℂ) * Complex.exp (-s * x) := by
        rw [integral_mul_const, ← hcomm]
      dsimp only [μ]
      rw [hm, integral_indicator_le_left_Ioi]
    have hrhs : (∫ t, ∫ x, indicator {q : ℝ × ℝ | q.1 ≤ q.2}
        (fun q ↦ ((Real.exp ((1 + ϑ₀) * q.1) * φ q.1 : ℝ) : ℂ) * Complex.exp (-s * q.2)) (t, x)
        ∂μ ∂μ) = (∫ t : ℝ in Ioi 0, (φ t : ℂ) * Complex.exp (-(s - 1 - ϑ₀) * t)) / s := by
      rw [← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have hint_x : (∫ x, indicator {q : ℝ × ℝ | q.1 ≤ q.2}
          (fun q ↦ ((Real.exp ((1 + ϑ₀) * q.1) * φ q.1 : ℝ) : ℂ) * Complex.exp (-s * q.2)) (t, x)
          ∂μ) = ((Real.exp ((1 + ϑ₀) * t) * φ t : ℝ) : ℂ) *
            ∫ x : ℝ in Ici t, Complex.exp (-s * x) := by
        dsimp only [μ]
        rw [integral_indicator_le_right_Ioi _ ht, ← integral_const_mul]
      rw [hint_x, integral_cexp_neg_mul_Ici hre_pos t, Complex.ofReal_mul, Complex.ofReal_exp,
        ← mul_div_assoc]
      congr 1
      rw [mul_comm _ (φ t : ℂ), mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [← hlhs, ← hswap, hrhs, hℋ_eq (s - 1 - ϑ₀) (by simp; linarith) (by simp; linarith)]
    dsimp only [G]
    have hden : (ϑ₀ : ℂ) + (s - 1 - ϑ₀) = s - 1 := by ring
    rw [hden, div_right_comm]
  have hike := ikehara_delange_monotoneOn one_pos hl hδ hS_nonneg hS_mono hS_int hG_anal
    (fun s hs1 hs2 ↦ by simpa only [Complex.ofReal_one] using hG_eq s hs1 hs2)
  have hG1 : G 1 = ℋ (-ϑ₀) := by dsimp only [G]; simp
  rw [Complex.ofReal_one, hG1] at hike
  simpa only [one_mul, S] using hike

end LaplaceTransform

end IkeharaDelange
