module

public import PaperLib.Probability.SpinGlassConformalKPZ.GuerraInterpolation
public import PaperLib.Probability.SpinGlassConformalKPZ.SpinOverlap
public import PaperLib.Probability.StatisticalMechanics.IsingModel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Nested Parisi Cascades and Multi-Replica Gibbs Expectations

Foundations for `r`-level nested Parisi log-moment cascades `nestedParisi`, their multi-replica
Gibbs expectations `nestedExpect`, `nestedExpectPair`, and `nestedExpect2`, and the derivative
functional `zDerivTerm`, together with Lipschitz bounds, integrability, continuity, and
factorization (`nestedExpectPair_mul`).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology

namespace PaperLib.Probability.SpinGlassConformalKPZ

lemma abs_exp_sub_one_sub_le (u : ℝ) : |Real.exp u - 1 - u| ≤ u ^ 2 * Real.exp |u| := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (t * u) - 1 - t * u
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt f (u * (Real.exp (t * u) - 1)) (Set.Icc 0 1) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s * u) u t := by simpa using (hasDerivAt_id t).mul_const u
    exact (((h1.exp.sub (hasDerivAt_const t 1)).sub h1).congr_deriv (by ring)).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖u * (Real.exp (t * u) - 1)‖ ≤ u ^ 2 * Real.exp |u| := by
    intro t ht
    have hMV : ‖Real.exp (t * u) - Real.exp 0‖ ≤ Real.exp |u| * ‖t * u - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f' := Real.exp) (fun s _ ↦ (Real.hasDerivAt_exp s).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
          exact Real.exp_le_exp.mpr hs.2)
        (convex_Icc (-|u|) |u|)
        (by simp [abs_nonneg])
        ⟨by nlinarith [ht.1, ht.2, neg_le_abs u, le_abs_self u],
         by nlinarith [ht.1, ht.2, neg_le_abs u, le_abs_self u]⟩
    rw [Real.exp_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hMV
    rw [Real.norm_eq_abs, abs_mul]
    have htu : |t * u| ≤ |u| := by
      rw [abs_mul, abs_of_nonneg ht.1]; exact mul_le_of_le_one_left (abs_nonneg u) ht.2
    calc |u| * |Real.exp (t * u) - 1|
        ≤ |u| * (Real.exp |u| * |t * u|) :=
          mul_le_mul_of_nonneg_left hMV (abs_nonneg u)
      _ ≤ |u| * (Real.exp |u| * |u|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htu (Real.exp_pos _).le)
            (abs_nonneg u)
      _ = |u| ^ 2 * Real.exp |u| := by ring
      _ = u ^ 2 * Real.exp |u| := by rw [sq_abs]
  have hres := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (x := 0) (y := 1)
    hderiv hbound (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  simpa [f, Real.norm_eq_abs] using hres

end PaperLib.Probability.SpinGlassConformalKPZ

namespace ProbabilityTheory

section GuerraUtilities

lemma integrable_exp_abs_mul_gaussianReal (c : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (c * |z|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))).mono'
    (Real.continuous_exp.comp (continuous_const.mul continuous_abs)).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  dsimp only [Pi.add_apply]
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz]; linarith [Real.exp_pos (-c * z)]
  · rw [abs_of_neg hz, mul_neg, ← neg_mul]; linarith [Real.exp_pos (c * z)]

lemma integrable_sq_mul_exp_abs_gaussianReal (c : ℝ) :
    Integrable (fun z : ℝ ↦ z ^ 2 * Real.exp (c * |z|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_abs_mul_gaussianReal (|c| + 1)).const_mul 2).mono'
    ((continuous_pow 2).mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
      ).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg z), abs_of_pos (Real.exp_pos _)]
  have hz2 : z ^ 2 ≤ 2 * Real.exp |z| := by
    have h := Real.sum_le_exp_of_nonneg (abs_nonneg z) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
      sq_abs] at h
    linarith [abs_nonneg z]
  have hc : c * |z| ≤ |c| * |z| := mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg z)
  calc z ^ 2 * Real.exp (c * |z|)
      ≤ (2 * Real.exp |z|) * Real.exp (|c| * |z|) :=
        mul_le_mul hz2 (Real.exp_le_exp.mpr hc) (Real.exp_pos _).le (by positivity)
    _ = 2 * Real.exp ((|c| + 1) * |z|) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

lemma integrable_abs_mul_exp_abs_gaussianReal (c : ℝ) :
    Integrable (fun z : ℝ ↦ |z| * Real.exp (c * |z|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_abs_mul_gaussianReal (|c| + 1)).const_mul 1).mono'
    (continuous_abs.mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
      ).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _), one_mul]
  have hz1 : |z| ≤ Real.exp |z| := by linarith [Real.add_one_le_exp |z|]
  have hc : c * |z| ≤ |c| * |z| := mul_le_mul_of_nonneg_right (le_abs_self c) (abs_nonneg z)
  calc |z| * Real.exp (c * |z|)
      ≤ Real.exp |z| * Real.exp (|c| * |z|) :=
        mul_le_mul hz1 (Real.exp_le_exp.mpr hc) (Real.exp_pos _).le (by positivity)
    _ = Real.exp ((|c| + 1) * |z|) := by rw [← Real.exp_add]; ring_nf

lemma abs_logSumExp_sub_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} {C : ℝ} (hfg : ∀ i ∈ s, |f i - g i| ≤ C) :
    |s.logSumExp f - s.logSumExp g| ≤ C := by
  have h1 : s.logSumExp f ≤ s.logSumExp (fun i ↦ g i + C) :=
    Finset.logSumExp_mono hs fun i hi ↦ by linarith [(abs_le.mp (hfg i hi)).2]
  have h2 : s.logSumExp g ≤ s.logSumExp (fun i ↦ f i + C) :=
    Finset.logSumExp_mono hs fun i hi ↦ by linarith [(abs_le.mp (hfg i hi)).1]
  rw [Finset.logSumExp_add_const hs] at h1 h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end GuerraUtilities

section NestedParisiCascade

/-- Standard i.i.d. Gaussian measure on `Fin N → ℝ`. -/
noncomputable def gaussVec (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N ↦ gaussianReal 0 1

lemma gaussVec_def (N : ℕ) : gaussVec N = Measure.pi fun _ : Fin N ↦ gaussianReal 0 1 := rfl

instance instIsProbabilityMeasureGaussVec (N : ℕ) : IsProbabilityMeasure (gaussVec N) := by
  rw [gaussVec_def]; infer_instance

/-- Sum of coordinate absolute values on `Fin N → ℝ`. -/
noncomputable def vecAbsSum {N : ℕ} (z : Fin N → ℝ) : ℝ := ∑ i : Fin N, |z i|

lemma vecAbsSum_nonneg {N : ℕ} (z : Fin N → ℝ) : 0 ≤ vecAbsSum z :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma vecAbsSum_update_le {N : ℕ} (z : Fin N → ℝ) (i : Fin N) (y : ℝ) :
    vecAbsSum (Function.update z i y) ≤ vecAbsSum z + |y| := by
  rw [vecAbsSum, vecAbsSum,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ |Function.update z i y j|) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j ↦ |z j|) (Finset.mem_univ i)]
  have hsum : ∑ j ∈ Finset.univ.erase i, |Function.update z i y j| =
      ∑ j ∈ Finset.univ.erase i, |z j| :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [Function.update_self, hsum]
  linarith [abs_nonneg (z i)]

/-- Product of coordinate exponentials `∏ i, exp (c * |z i|)` on `Fin N → ℝ`. -/
noncomputable def prodExpAbs {N : ℕ} (c : ℝ) (z : Fin N → ℝ) : ℝ :=
  ∏ i : Fin N, Real.exp (c * |z i|)

lemma prodExpAbs_eq_exp {N : ℕ} (c : ℝ) (z : Fin N → ℝ) :
    prodExpAbs c z = Real.exp (c * vecAbsSum z) := by
  rw [prodExpAbs, vecAbsSum, Finset.mul_sum, Real.exp_sum]

lemma prodExpAbs_pos {N : ℕ} (c : ℝ) (z : Fin N → ℝ) : 0 < prodExpAbs c z := by
  rw [prodExpAbs_eq_exp]; exact Real.exp_pos _

lemma prodExpAbs_mono {N : ℕ} {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (z : Fin N → ℝ) :
    prodExpAbs c₁ z ≤ prodExpAbs c₂ z := by
  rw [prodExpAbs_eq_exp, prodExpAbs_eq_exp]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (vecAbsSum_nonneg z))

lemma integrable_prodExpAbs {N : ℕ} (c : ℝ) :
    Integrable (prodExpAbs c : (Fin N → ℝ) → ℝ) (gaussVec N) := by
  rw [gaussVec_def]
  exact Integrable.fintype_prod (μ := fun _ : Fin N ↦ gaussianReal 0 1)
    fun _ ↦ integrable_exp_abs_mul_gaussianReal c

lemma integral_prodExpAbs_pos {N : ℕ} (c : ℝ) :
    0 < ∫ z : Fin N → ℝ, prodExpAbs c z ∂gaussVec N := by
  rw [gaussVec_def]
  simp only [prodExpAbs]
  rw [integral_fintype_prod_eq_pow (fun x : ℝ ↦ Real.exp (c * |x|))]
  refine pow_pos ?_ _
  have hpos := mgf_pos (integrable_exp_abs_mul_gaussianReal c)
  simpa [mgf] using hpos

lemma integrable_abs_eval_mul_prodExpAbs {N : ℕ} (c : ℝ) (i : Fin N) :
    Integrable (fun z : Fin N → ℝ ↦ |z i| * prodExpAbs c z) (gaussVec N) := by
  have heq : (fun z : Fin N → ℝ ↦ |z i| * prodExpAbs c z) =
      fun z ↦ ∏ j : Fin N, (if j = i then |z j| * Real.exp (c * |z j|)
        else Real.exp (c * |z j|)) := by
    ext z
    have hsplit : (∏ j : Fin N, (if j = i then |z j| * Real.exp (c * |z j|)
        else Real.exp (c * |z j|))) =
        (∏ j : Fin N, if j = i then |z j| else 1) * ∏ j : Fin N, Real.exp (c * |z j|) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    rw [hsplit, Finset.prod_ite_eq']
    simp [prodExpAbs]
  rw [heq, gaussVec_def]
  refine Integrable.fintype_prod (f := fun j x ↦
      if j = i then |x| * Real.exp (c * |x|) else Real.exp (c * |x|))
    (μ := fun _ : Fin N ↦ gaussianReal 0 1) fun j ↦ ?_
  split_ifs
  · exact integrable_abs_mul_exp_abs_gaussianReal c
  · exact integrable_exp_abs_mul_gaussianReal c

lemma integrable_vecAbsSum_mul_prodExpAbs {N : ℕ} (c : ℝ) :
    Integrable (fun z : Fin N → ℝ ↦ vecAbsSum z * prodExpAbs c z) (gaussVec N) := by
  have heq : (fun z : Fin N → ℝ ↦ vecAbsSum z * prodExpAbs c z) =
      fun z ↦ ∑ i : Fin N, |z i| * prodExpAbs c z := by
    ext z; rw [vecAbsSum, Finset.sum_mul]
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦ integrable_abs_eval_mul_prodExpAbs c i

/-- Linear Ising spin coupling `∑ i, z i * isingSpin (σ i)`. -/
noncomputable def spinLin {N : ℕ} (z : Fin N → ℝ) (σ : Fin N → Bool) : ℝ :=
  ∑ i : Fin N, z i * isingSpin (σ i)

lemma abs_spinLin_le {N : ℕ} (z : Fin N → ℝ) (σ : Fin N → Bool) :
    |spinLin z σ| ≤ vecAbsSum z := by
  rw [spinLin, vecAbsSum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [abs_mul, abs_isingSpin, mul_one]

@[fun_prop] lemma continuous_spinLin {N : ℕ} (σ : Fin N → Bool) :
    Continuous (fun z : Fin N → ℝ ↦ spinLin z σ) := by
  simp only [spinLin]; fun_prop

/-- `r`-level nested Parisi free energy functional on Hamiltonian `F : (Fin N → Bool) → ℝ`. -/
noncomputable def nestedParisi (N : ℕ) :
    (r : ℕ) → (Fin r → ℝ) → (Fin r → ℝ) → ((Fin N → Bool) → ℝ) → ℝ
  | 0, _, _, F => Finset.univ.logSumExp F
  | r + 1, m, a, F => (m 0)⁻¹ * Real.log (∫ z : Fin N → ℝ,
      Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
        (fun σ ↦ F σ + a 0 * spinLin z σ)) ∂gaussVec N)

/-- `r`-level single-replica nested Gibbs expectation of `Φ`. -/
noncomputable def nestedExpect (N : ℕ) :
    (r : ℕ) → (Fin r → ℝ) → (Fin r → ℝ) → ((Fin N → Bool) → ℝ) → ((Fin N → Bool) → ℝ) → ℝ
  | 0, _, _, F, Φ => ∑ σ : Fin N → Bool, Finset.univ.softmax F σ * Φ σ
  | r + 1, m, a, F, Φ =>
      (∫ z : Fin N → ℝ,
        Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ)) *
        nestedExpect N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ) Φ ∂gaussVec N) /
      (∫ z : Fin N → ℝ,
        Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ)) ∂gaussVec N)

/-- Two-replica independent-branch nested Gibbs expectation with Hamiltonians `F₁` and `F₂`. -/
noncomputable def nestedExpectPair (N : ℕ) :
    (r : ℕ) → (Fin r → ℝ) → (Fin r → ℝ) → ((Fin N → Bool) → ℝ) → ((Fin N → Bool) → ℝ) →
      ((Fin N → Bool) → (Fin N → Bool) → ℝ) → ℝ
  | 0, _, _, F₁, F₂, Φ₂ =>
      ∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool,
        Finset.univ.softmax F₁ σ * Finset.univ.softmax F₂ τ * Φ₂ σ τ
  | r + 1, m, a, F₁, F₂, Φ₂ =>
      ((∫ z₁ : Fin N → ℝ,
        Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
          (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)) *
        (∫ z₂ : Fin N → ℝ,
          Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
            (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) *
          nestedExpectPair N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
            (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)
            (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ) Φ₂ ∂gaussVec N) ∂gaussVec N)) /
      ((∫ z₁ : Fin N → ℝ,
        Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
          (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)) ∂gaussVec N) *
       (∫ z₂ : Fin N → ℝ,
        Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
          (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) ∂gaussVec N))

/-- Two-replica nested Gibbs expectation branching at level `c` (`0 ≤ c ≤ r`). -/
noncomputable def nestedExpect2 (N : ℕ) :
    (r : ℕ) → ℕ → (Fin r → ℝ) → (Fin r → ℝ) → ((Fin N → Bool) → ℝ) →
      ((Fin N → Bool) → (Fin N → Bool) → ℝ) → ℝ
  | r, 0, m, a, F, Φ₂ => nestedExpectPair N r m a F F Φ₂
  | 0, _ + 1, _, _, F, Φ₂ => ∑ σ : Fin N → Bool, Finset.univ.softmax F σ * Φ₂ σ σ
  | r + 1, c + 1, m, a, F, Φ₂ =>
      (∫ z : Fin N → ℝ,
        Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ)) *
        nestedExpect2 N r c (fun i ↦ m i.succ) (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ) Φ₂ ∂gaussVec N) /
      (∫ z : Fin N → ℝ,
        Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ)) ∂gaussVec N)

/-- Derivative of `nestedParisi N r m a F` with respect to `a p`. -/
noncomputable def zDerivTerm (N : ℕ) :
    (r : ℕ) → (Fin r → ℝ) → (Fin r → ℝ) → ((Fin N → Bool) → ℝ) → Fin r → ℝ
  | 0, _, _, _, p => Fin.elim0 p
  | r + 1, m, a, F, p => Fin.cases
      ((∫ z : Fin N → ℝ,
        Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ)) *
        (∑ i : Fin N, z i * nestedExpect N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ) (fun σ ↦ isingSpin (σ i))) ∂gaussVec N) /
      (∫ z : Fin N → ℝ,
        Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ)) ∂gaussVec N))
      (fun q ↦
        (∫ z : Fin N → ℝ,
          Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
            (fun σ ↦ F σ + a 0 * spinLin z σ)) *
          zDerivTerm N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
            (fun σ ↦ F σ + a 0 * spinLin z σ) q ∂gaussVec N) /
        (∫ z : Fin N → ℝ,
          Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
            (fun σ ↦ F σ + a 0 * spinLin z σ)) ∂gaussVec N)) p

@[simp] lemma nestedParisi_zero {N : ℕ} (m a : Fin 0 → ℝ) (F : (Fin N → Bool) → ℝ) :
    nestedParisi N 0 m a F = Finset.univ.logSumExp F := rfl

@[simp] lemma nestedExpect_zero {N : ℕ} (m a : Fin 0 → ℝ) (F Φ : (Fin N → Bool) → ℝ) :
    nestedExpect N 0 m a F Φ = ∑ σ : Fin N → Bool, Finset.univ.softmax F σ * Φ σ := rfl

@[simp] lemma nestedExpectPair_zero {N : ℕ} (m a : Fin 0 → ℝ) (F₁ F₂ : (Fin N → Bool) → ℝ)
    (Φ₂ : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
    nestedExpectPair N 0 m a F₁ F₂ Φ₂ =
      ∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool,
        Finset.univ.softmax F₁ σ * Finset.univ.softmax F₂ τ * Φ₂ σ τ := rfl

@[simp] lemma nestedExpect2_zero {N r : ℕ} (m a : Fin r → ℝ) (F : (Fin N → Bool) → ℝ)
    (Φ₂ : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
    nestedExpect2 N r 0 m a F Φ₂ = nestedExpectPair N r m a F F Φ₂ := by
  cases r <;> rfl

lemma spinLin_def {N : ℕ} (z : Fin N → ℝ) (σ : Fin N → Bool) :
    spinLin z σ = ∑ i : Fin N, z i * isingSpin (σ i) := rfl

lemma nestedParisi_succ {N r : ℕ} (m a : Fin (r + 1) → ℝ) (F : (Fin N → Bool) → ℝ) :
    nestedParisi N (r + 1) m a F = (m 0)⁻¹ * Real.log (∫ z : Fin N → ℝ,
      Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
        (fun σ ↦ F σ + a 0 * spinLin z σ)) ∂gaussVec N) := rfl

lemma nestedExpect_succ {N r : ℕ} (m a : Fin (r + 1) → ℝ) (F Φ : (Fin N → Bool) → ℝ) :
    nestedExpect N (r + 1) m a F Φ =
      (∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
        (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) *
        nestedExpect N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ) Φ ∂gaussVec N) /
      (∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
        (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) ∂gaussVec N) := rfl

lemma nestedExpectPair_succ {N r : ℕ} (m a : Fin (r + 1) → ℝ) (F₁ F₂ : (Fin N → Bool) → ℝ)
    (Φ₂ : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
    nestedExpectPair N (r + 1) m a F₁ F₂ Φ₂ =
      ((∫ z₁ : Fin N → ℝ,
        Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
          (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)) *
        (∫ z₂ : Fin N → ℝ,
          Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
            (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) *
          nestedExpectPair N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
            (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)
            (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ) Φ₂ ∂gaussVec N) ∂gaussVec N)) /
      ((∫ z₁ : Fin N → ℝ,
        Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
          (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)) ∂gaussVec N) *
       (∫ z₂ : Fin N → ℝ,
        Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
          (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) ∂gaussVec N)) := rfl

lemma nestedExpect2_zero_succ {N c : ℕ} (m a : Fin 0 → ℝ) (F : (Fin N → Bool) → ℝ)
    (Φ₂ : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
    nestedExpect2 N 0 (c + 1) m a F Φ₂ = ∑ σ : Fin N → Bool, Finset.univ.softmax F σ * Φ₂ σ σ := rfl

lemma nestedExpect2_succ_succ {N r c : ℕ} (m a : Fin (r + 1) → ℝ) (F : (Fin N → Bool) → ℝ)
    (Φ₂ : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
    nestedExpect2 N (r + 1) (c + 1) m a F Φ₂ =
      (∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
        (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) *
        nestedExpect2 N r c (fun i ↦ m i.succ) (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ) Φ₂ ∂gaussVec N) /
      (∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
        (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) ∂gaussVec N) := rfl

lemma zDerivTerm_succ {N r : ℕ} (m a : Fin (r + 1) → ℝ) (F : (Fin N → Bool) → ℝ)
    (p : Fin (r + 1)) :
    zDerivTerm N (r + 1) m a F p = Fin.cases
      ((∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
        (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) *
        (∑ i : Fin N, z i * nestedExpect N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ) (fun σ ↦ isingSpin (σ i))) ∂gaussVec N) /
      (∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
        (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) ∂gaussVec N))
      (fun q ↦ (∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
        (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) *
        zDerivTerm N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ) q ∂gaussVec N) /
      (∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
        (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) ∂gaussVec N)) p := rfl

private lemma prod_ball_norm_le {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] {p p₀ : E₁ × E₂} (hp : p ∈ Metric.ball p₀ 1) :
    ‖p.1‖ ≤ ‖p₀.1‖ + 1 ∧ ‖p.2‖ ≤ ‖p₀.2‖ + 1 := by
  rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff] at hp
  have hp1 : ‖p.1 - p₀.1‖ < 1 := hp.1
  have hp2 : ‖p.2 - p₀.2‖ < 1 := hp.2
  exact ⟨(norm_le_norm_sub_add p.1 p₀.1).trans (by linarith),
    (norm_le_norm_sub_add p.2 p₀.2).trans (by linarith)⟩

lemma abs_logSumExp_le_add_norm {N : ℕ} (F : (Fin N → Bool) → ℝ) :
    |Finset.univ.logSumExp F| ≤ (N : ℝ) * Real.log 2 + ‖F‖ := by
  have h0 : Finset.univ.logSumExp (0 : (Fin N → Bool) → ℝ) = (N : ℝ) * Real.log 2 := by
    rw [Finset.logSumExp_def]
    simp [Real.log_pow]
  have h1 := abs_logSumExp_sub_le (s := (Finset.univ : Finset (Fin N → Bool)))
    Finset.univ_nonempty (f := F) (g := 0) (C := ‖F‖) fun σ _ ↦ by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm F σ
  have h2 : |Finset.univ.logSumExp F| - |Finset.univ.logSumExp (0 : (Fin N → Bool) → ℝ)| ≤ ‖F‖ :=
    (abs_sub_abs_le_abs_sub _ _).trans h1
  rw [h0, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N) (Real.log_nonneg (by norm_num)))] at h2
  linarith

private lemma nestedParisi_properties (N r : ℕ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i) :
    (∀ a F G, |nestedParisi N r m a F - nestedParisi N r m a G| ≤ ‖F - G‖) ∧
    (∀ M ≥ 0, ∃ K ≥ 0, ∀ a F, ‖a‖ ≤ M →
      |nestedParisi N r m a F - Finset.univ.logSumExp F| ≤ K) ∧
    Continuous (fun p : (Fin r → ℝ) × ((Fin N → Bool) → ℝ) ↦ nestedParisi N r m p.1 p.2) := by
  induction r with
  | zero =>
    refine ⟨fun a F G ↦ abs_logSumExp_sub_le Finset.univ_nonempty fun σ _ ↦ ?_,
      fun M _ ↦ ⟨0, le_rfl, fun a F _ ↦ by simp [nestedParisi]⟩, ?_⟩
    · simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (F - G) σ
    · simp only [nestedParisi, Finset.logSumExp_def]
      refine Continuous.log (continuous_finsetSum _ fun σ _ ↦
        Real.continuous_exp.comp ((continuous_apply σ).comp continuous_snd)) fun p ↦
          (Finset.sum_exp_pos Finset.univ_nonempty _).ne'
  | succ r ih =>
    rcases ih (fun i ↦ hm i.succ) with ⟨hLip, hRad, hCont⟩
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    have hm0 : 0 < m 0 := hm 0
    have hX_cont : Continuous (fun p : ((Fin (r + 1) → ℝ) × ((Fin N → Bool) → ℝ)) × (Fin N → ℝ) ↦
        nestedParisi N r m' (fun i ↦ p.1.1 i.succ)
          (fun σ ↦ p.1.2 σ + p.1.1 0 * spinLin p.2 σ)) := by
      refine hCont.comp (Continuous.prodMk
        (continuous_pi fun i ↦ (continuous_apply i.succ).comp (continuous_fst.comp continuous_fst))
        (continuous_pi fun σ ↦ ((continuous_apply σ).comp (continuous_snd.comp continuous_fst)).add
          (((continuous_apply 0).comp (continuous_fst.comp continuous_fst)).mul
            ((continuous_spinLin σ).comp continuous_snd))))
    have hBound (M : ℝ) (hM : 0 ≤ M) :
        ∃ K ≥ 0, ∀ (a : Fin (r + 1) → ℝ) (F : (Fin N → Bool) → ℝ), ‖a‖ ≤ M → ∀ z : Fin N → ℝ,
          |nestedParisi N r m' (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ) -
            Finset.univ.logSumExp F| ≤ K + M * vecAbsSum z := by
      obtain ⟨K, hK, hK_spec⟩ := hRad M hM
      refine ⟨K, hK, fun a F ha z ↦ ?_⟩
      have ha' : ‖fun i : Fin r ↦ a i.succ‖ ≤ M :=
        (pi_norm_le_iff_of_nonneg hM).mpr fun i ↦ (norm_le_pi_norm a i.succ).trans ha
      have ha0 : |a 0| ≤ M := (Real.norm_eq_abs (a 0)) ▸ (norm_le_pi_norm a 0).trans ha
      have h1 := hK_spec (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ) ha'
      have h2 : |Finset.univ.logSumExp (fun σ ↦ F σ + a 0 * spinLin z σ) -
          Finset.univ.logSumExp F| ≤ M * vecAbsSum z := by
        refine abs_logSumExp_sub_le Finset.univ_nonempty fun σ _ ↦ ?_
        rw [add_sub_cancel_left, abs_mul]
        exact mul_le_mul ha0 (abs_spinLin_le z σ) (abs_nonneg _) hM
      exact (abs_sub_le _ (Finset.univ.logSumExp (fun σ ↦ F σ + a 0 * spinLin z σ)) _).trans
        (add_le_add h1 h2)
    have hExpInt (a : Fin (r + 1) → ℝ) (F : (Fin N → Bool) → ℝ) :
        Integrable (fun z ↦ Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ))) (gaussVec N) := by
      obtain ⟨K, _, hK⟩ := hBound ‖a‖ (norm_nonneg a)
      set C := Finset.univ.logSumExp F
      have hcont_z : Continuous (fun z ↦ Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ))) :=
        Real.continuous_exp.comp (continuous_const.mul
          (hX_cont.comp ((continuous_const (y := (a, F))).prodMk continuous_id)))
      refine ((integrable_prodExpAbs (m 0 * ‖a‖)).const_mul
        (Real.exp (m 0 * (C + K)))).mono' hcont_z.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), prodExpAbs_eq_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hle := (le_abs_self _).trans (hK a F le_rfl z)
      nlinarith [hm0]
    have hExpPos (a : Fin (r + 1) → ℝ) (F : (Fin N → Bool) → ℝ) :
        0 < ∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ)) ∂gaussVec N := by
      obtain ⟨K, _, hK⟩ := hBound ‖a‖ (norm_nonneg a)
      set C := Finset.univ.logSumExp F
      have hlo : Real.exp (m 0 * (C - K)) *
          ∫ z : Fin N → ℝ, prodExpAbs (-(m 0 * ‖a‖)) z ∂gaussVec N ≤
          ∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
            (fun σ ↦ F σ + a 0 * spinLin z σ)) ∂gaussVec N := by
        rw [← integral_const_mul]
        refine integral_mono ((integrable_prodExpAbs _).const_mul _) (hExpInt a F) fun z ↦ ?_
        rw [prodExpAbs_eq_exp, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hge := neg_le_of_abs_le (hK a F le_rfl z)
        nlinarith [hm0]
      exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (integral_prodExpAbs_pos _)) hlo
    have hLip_succ : ∀ a F G,
        |nestedParisi N (r + 1) m a F - nestedParisi N (r + 1) m a G| ≤ ‖F - G‖ := by
      have hsub (a F G) :
          nestedParisi N (r + 1) m a F - nestedParisi N (r + 1) m a G ≤ ‖F - G‖ := by
        simp only [nestedParisi]
        have hint_le : ∫ z, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
            (fun σ ↦ F σ + a 0 * spinLin z σ)) ∂gaussVec N ≤
            Real.exp (m 0 * ‖F - G‖) * ∫ z, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
              (fun σ ↦ G σ + a 0 * spinLin z σ)) ∂gaussVec N := by
          rw [← integral_const_mul]
          refine integral_mono (hExpInt a F) ((hExpInt a G).const_mul _) fun z ↦ ?_
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 := hLip (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)
            (fun σ ↦ G σ + a 0 * spinLin z σ)
          have heq : (fun σ ↦ F σ + a 0 * spinLin z σ) - (fun σ ↦ G σ + a 0 * spinLin z σ) =
              F - G := by ext σ; simp
          rw [heq] at h1
          nlinarith [(le_abs_self _).trans h1, hm0]
        have hlog := Real.log_le_log (hExpPos a F) hint_le
        rw [Real.log_mul (Real.exp_ne_zero _) (hExpPos a G).ne', Real.log_exp] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hm0.le)
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hm0.ne', one_mul] at hmul
        linarith
      intro a F G
      exact abs_sub_le_iff.mpr ⟨hsub a F G, by simpa [norm_sub_rev] using hsub a G F⟩
    have hRad_succ : ∀ M ≥ 0, ∃ K ≥ 0, ∀ a F, ‖a‖ ≤ M →
        |nestedParisi N (r + 1) m a F - Finset.univ.logSumExp F| ≤ K := by
      intro M hM
      obtain ⟨K, hK, hKbnd⟩ := hBound M hM
      set L_lo : ℝ := Real.exp (-(m 0 * K)) * ∫ z : Fin N → ℝ, prodExpAbs (-(m 0 * M)) z ∂gaussVec N
      set L_hi : ℝ := Real.exp (m 0 * K) * ∫ z : Fin N → ℝ, prodExpAbs (m 0 * M) z ∂gaussVec N
      have hL_lo_pos : 0 < L_lo := mul_pos (Real.exp_pos _) (integral_prodExpAbs_pos _)
      have hL_hi_pos : 0 < L_hi := mul_pos (Real.exp_pos _) (integral_prodExpAbs_pos _)
      refine ⟨(m 0)⁻¹ * max |Real.log L_lo| |Real.log L_hi|, by positivity, fun a F ha ↦ ?_⟩
      set C := Finset.univ.logSumExp F
      have hintC : ∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ)) ∂gaussVec N =
          Real.exp (m 0 * C) * ∫ z : Fin N → ℝ, Real.exp (m 0 * (nestedParisi N r m'
            (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ) - C)) ∂gaussVec N := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun z ↦ by
          dsimp only; rw [← Real.exp_add]; congr 1; ring)
      have hInt_C : Integrable (fun z ↦ Real.exp (m 0 * (nestedParisi N r m' (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ) - C))) (gaussVec N) := by
        have heq : (fun z ↦ Real.exp (m 0 * (nestedParisi N r m' (fun i ↦ a i.succ)
            (fun σ ↦ F σ + a 0 * spinLin z σ) - C))) =
            fun z ↦ Real.exp (-(m 0 * C)) * Real.exp (m 0 * nestedParisi N r m'
              (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) := by
          ext z; rw [← Real.exp_add]; congr 1; ring
        rw [heq]; exact (hExpInt a F).const_mul _
      have hpos_C : 0 < ∫ z, Real.exp (m 0 * (nestedParisi N r m' (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ) - C)) ∂gaussVec N := by
        have hmul_pos := hExpPos a F
        rw [hintC] at hmul_pos
        exact pos_of_mul_pos_right hmul_pos (Real.exp_pos _).le
      have hsplit : nestedParisi N (r + 1) m a F - C = (m 0)⁻¹ * Real.log (∫ z : Fin N → ℝ,
          Real.exp (m 0 * (nestedParisi N r m' (fun i ↦ a i.succ)
            (fun σ ↦ F σ + a 0 * spinLin z σ) - C)) ∂gaussVec N) := by
        rw [nestedParisi, hintC, Real.log_mul (Real.exp_ne_zero _) hpos_C.ne', Real.log_exp,
          mul_add, ← mul_assoc, inv_mul_cancel₀ hm0.ne', one_mul]
        ring
      have hlo : L_lo ≤ ∫ z, Real.exp (m 0 * (nestedParisi N r m' (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ) - C)) ∂gaussVec N := by
        dsimp only [L_lo]
        rw [← integral_const_mul]
        refine integral_mono ((integrable_prodExpAbs _).const_mul _) hInt_C fun z ↦ ?_
        rw [prodExpAbs_eq_exp, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [neg_le_of_abs_le (hKbnd a F ha z), hm0])
      have hhi : ∫ z, Real.exp (m 0 * (nestedParisi N r m' (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ) - C)) ∂gaussVec N ≤ L_hi := by
        dsimp only [L_hi]
        rw [← integral_const_mul]
        refine integral_mono hInt_C ((integrable_prodExpAbs _).const_mul _) fun z ↦ ?_
        rw [prodExpAbs_eq_exp, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [(le_abs_self _).trans (hKbnd a F ha z), hm0])
      have hlog_bnd : |Real.log (∫ z, Real.exp (m 0 * (nestedParisi N r m' (fun i ↦ a i.succ)
          (fun σ ↦ F σ + a 0 * spinLin z σ) - C)) ∂gaussVec N)| ≤
          max |Real.log L_lo| |Real.log L_hi| :=
        abs_le.mpr ⟨by linarith [Real.log_le_log hL_lo_pos hlo, neg_abs_le (Real.log L_lo),
            le_max_left |Real.log L_lo| |Real.log L_hi|],
          by linarith [Real.log_le_log hpos_C hhi, le_abs_self (Real.log L_hi),
            le_max_right |Real.log L_lo| |Real.log L_hi|]⟩
      rw [hsplit, abs_mul, abs_of_pos (inv_pos.mpr hm0)]
      exact mul_le_mul_of_nonneg_left hlog_bnd (inv_nonneg.mpr hm0.le)
    have hCont_succ :
        Continuous (fun p : (Fin (r + 1) → ℝ) × ((Fin N → Bool) → ℝ) ↦
          nestedParisi N (r + 1) m p.1 p.2) := by
      rw [continuous_iff_continuousAt]
      intro p₀
      set M : ℝ := ‖p₀.1‖ + 1
      obtain ⟨K, _, hKbnd⟩ := hBound M (by positivity)
      set B : ℝ := (N : ℝ) * Real.log 2 + ‖p₀.2‖ + 1 + K
      have hcont_int : ContinuousAt (fun p : (Fin (r + 1) → ℝ) × ((Fin N → Bool) → ℝ) ↦
          ∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ p.1 i.succ)
            (fun σ ↦ p.2 σ + p.1 0 * spinLin z σ)) ∂gaussVec N) p₀ := by
        refine continuousAt_of_dominated
          (bound := fun z ↦ Real.exp (m 0 * B) * prodExpAbs (m 0 * M) z)
          (Eventually.of_forall fun p ↦ (Real.continuous_exp.comp (continuous_const.mul
            (hX_cont.comp ((continuous_const (y := p)).prodMk continuous_id)))
            ).aestronglyMeasurable)
          ?_ ((integrable_prodExpAbs _).const_mul _) (ae_of_all _ fun z ↦ ?_)
        · filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
          obtain ⟨ha, hF⟩ := prod_ball_norm_le hp
          refine ae_of_all _ fun z ↦ ?_
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), prodExpAbs_eq_exp, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hX1 := (le_abs_self _).trans (hKbnd p.1 p.2 ha z)
          have hC1 := (le_abs_self _).trans (abs_logSumExp_le_add_norm p.2)
          nlinarith [hm0]
        · exact (Real.continuous_exp.comp (continuous_const.mul
            (hX_cont.comp (continuous_id.prodMk continuous_const)))).continuousAt
      refine ContinuousAt.mul continuousAt_const
        (ContinuousAt.log hcont_int (hExpPos p₀.1 p₀.2).ne')
    exact ⟨hLip_succ, hRad_succ, hCont_succ⟩

lemma abs_nestedParisi_sub_le {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F G : (Fin N → Bool) → ℝ) :
    |nestedParisi N r m a F - nestedParisi N r m a G| ≤ ‖F - G‖ :=
  (nestedParisi_properties N r hm).1 a F G

lemma exists_bound_nestedParisi_sub_logSumExp {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ K ≥ 0, ∀ (a : Fin r → ℝ) (F : (Fin N → Bool) → ℝ), ‖a‖ ≤ M →
      |nestedParisi N r m a F - Finset.univ.logSumExp F| ≤ K :=
  (nestedParisi_properties N r hm).2.1 M hM

lemma continuous_nestedParisi {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i) :
    Continuous (fun p : (Fin r → ℝ) × ((Fin N → Bool) → ℝ) ↦ nestedParisi N r m p.1 p.2) :=
  (nestedParisi_properties N r hm).2.2

private lemma continuous_nestedParisi_shift {N r : ℕ} {m : Fin (r + 1) → ℝ}
    (hm : ∀ i, 0 < m i) :
    Continuous (fun p : ((Fin (r + 1) → ℝ) × ((Fin N → Bool) → ℝ)) × (Fin N → ℝ) ↦
      nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ p.1.1 i.succ)
        (fun σ ↦ p.1.2 σ + p.1.1 0 * spinLin p.2 σ)) :=
  (continuous_nestedParisi (fun i ↦ hm i.succ)).comp (Continuous.prodMk
    (continuous_pi fun i ↦ (continuous_apply i.succ).comp (continuous_fst.comp continuous_fst))
    (continuous_pi fun σ ↦ ((continuous_apply σ).comp (continuous_snd.comp continuous_fst)).add
      (((continuous_apply 0).comp (continuous_fst.comp continuous_fst)).mul
        ((continuous_spinLin σ).comp continuous_snd))))

lemma integrable_exp_nestedParisi {N r : ℕ} {m : Fin (r + 1) → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin (r + 1) → ℝ) (F : (Fin N → Bool) → ℝ) :
    Integrable (fun z : Fin N → ℝ ↦ Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
      (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ))) (gaussVec N) := by
  set m' : Fin r → ℝ := fun i ↦ m i.succ
  have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
  obtain ⟨K, _, hK⟩ := exists_bound_nestedParisi_sub_logSumExp (N := N) hm' (norm_nonneg a)
  set C := Finset.univ.logSumExp F
  have hcont : Continuous (fun z : Fin N → ℝ ↦ Real.exp (m 0 * nestedParisi N r m'
      (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ))) :=
    Real.continuous_exp.comp (continuous_const.mul ((continuous_nestedParisi hm').comp
      (Continuous.prodMk continuous_const
        (continuous_pi fun σ ↦
          continuous_const.add (continuous_const.mul (continuous_spinLin σ))))))
  refine ((integrable_prodExpAbs (m 0 * ‖a‖)).const_mul
    (Real.exp (m 0 * (C + K)))).mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), prodExpAbs_eq_exp, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 := (le_abs_self _).trans (hK (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr fun i ↦ norm_le_pi_norm a i.succ))
  have h2 : |Finset.univ.logSumExp (fun σ ↦ F σ + a 0 * spinLin z σ) - C| ≤ ‖a‖ * vecAbsSum z := by
    refine abs_logSumExp_sub_le Finset.univ_nonempty fun σ _ ↦ ?_
    rw [add_sub_cancel_left, abs_mul]
    have ha0 : |a 0| ≤ ‖a‖ := (Real.norm_eq_abs (a 0)) ▸ norm_le_pi_norm a 0
    exact mul_le_mul ha0 (abs_spinLin_le z σ) (abs_nonneg _) (norm_nonneg a)
  have h3 := (le_abs_self _).trans h2
  nlinarith [hm 0]

lemma integral_exp_nestedParisi_pos {N r : ℕ} {m : Fin (r + 1) → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin (r + 1) → ℝ) (F : (Fin N → Bool) → ℝ) :
    0 < ∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
      (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)) ∂gaussVec N := by
  set m' : Fin r → ℝ := fun i ↦ m i.succ
  have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
  obtain ⟨K, _, hK⟩ := exists_bound_nestedParisi_sub_logSumExp (N := N) hm' (norm_nonneg a)
  set C := Finset.univ.logSumExp F
  have hlo : Real.exp (m 0 * (C - K)) * ∫ z : Fin N → ℝ, prodExpAbs (-(m 0 * ‖a‖)) z ∂gaussVec N ≤
      ∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
        (fun σ ↦ F σ + a 0 * spinLin z σ)) ∂gaussVec N := by
    rw [← integral_const_mul]
    refine integral_mono ((integrable_prodExpAbs _).const_mul _)
      (integrable_exp_nestedParisi hm a F) fun z ↦ ?_
    rw [prodExpAbs_eq_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := neg_le_of_abs_le (hK (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg a)).mpr fun i ↦ norm_le_pi_norm a i.succ))
    have h2 :
        |Finset.univ.logSumExp (fun σ ↦ F σ + a 0 * spinLin z σ) - C| ≤ ‖a‖ * vecAbsSum z := by
      refine abs_logSumExp_sub_le Finset.univ_nonempty fun σ _ ↦ ?_
      rw [add_sub_cancel_left, abs_mul]
      have ha0 : |a 0| ≤ ‖a‖ := (Real.norm_eq_abs (a 0)) ▸ norm_le_pi_norm a 0
      exact mul_le_mul ha0 (abs_spinLin_le z σ) (abs_nonneg _) (norm_nonneg a)
    have h3 := neg_le_of_abs_le h2
    nlinarith [hm 0]
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (integral_prodExpAbs_pos _)) hlo

lemma abs_logSumExp_shift_le {N : ℕ} {a₀ M : ℝ} (hM : 0 ≤ M) (ha₀ : |a₀| ≤ M)
    (F : (Fin N → Bool) → ℝ) (z : Fin N → ℝ) :
    |Finset.univ.logSumExp (fun σ ↦ F σ + a₀ * spinLin z σ) - Finset.univ.logSumExp F| ≤
      M * vecAbsSum z := by
  refine abs_logSumExp_sub_le Finset.univ_nonempty fun σ _ ↦ ?_
  rw [add_sub_cancel_left, abs_mul]
  exact mul_le_mul ha₀ (abs_spinLin_le z σ) (abs_nonneg _) hM

lemma exp_nestedParisi_shift_le {N r : ℕ} {m : Fin (r + 1) → ℝ} (hm0 : 0 < m 0)
    {M R K : ℝ} (hM : 0 ≤ M)
    (hK : ∀ (a' : Fin r → ℝ) (F' : (Fin N → Bool) → ℝ), ‖a'‖ ≤ M →
      |nestedParisi N r (fun i ↦ m i.succ) a' F' - Finset.univ.logSumExp F'| ≤ K)
    {a : Fin (r + 1) → ℝ} {F : (Fin N → Bool) → ℝ} (ha : ‖a‖ ≤ M) (hF : ‖F‖ ≤ R)
    (z : Fin N → ℝ) :
    Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ) (fun i ↦ a i.succ)
      (fun σ ↦ F σ + a 0 * spinLin z σ)) ≤
      Real.exp (m 0 * ((N : ℝ) * Real.log 2 + R + K)) * prodExpAbs (m 0 * M) z := by
  rw [prodExpAbs_eq_exp, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 := (le_abs_self _).trans (hK (fun i ↦ a i.succ)
    (fun σ ↦ F σ + a 0 * spinLin z σ)
    ((pi_norm_le_iff_of_nonneg hM).mpr fun i ↦ (norm_le_pi_norm a i.succ).trans ha))
  have ha0 : |a 0| ≤ M := (Real.norm_eq_abs (a 0)) ▸ (norm_le_pi_norm a 0).trans ha
  have h2 := (le_abs_self _).trans (abs_logSumExp_shift_le hM ha0 F z)
  have h3 := (le_abs_self _).trans (abs_logSumExp_le_add_norm F)
  nlinarith [hm0]

private lemma continuous_integral_exp_nestedParisi {N r : ℕ} {m : Fin (r + 1) → ℝ}
    (hm : ∀ i, 0 < m i) :
    Continuous (fun p : (Fin (r + 1) → ℝ) × ((Fin N → Bool) → ℝ) ↦
      ∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r (fun i ↦ m i.succ)
        (fun i ↦ p.1 i.succ) (fun σ ↦ p.2 σ + p.1 0 * spinLin z σ)) ∂gaussVec N) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  set M : ℝ := ‖p₀.1‖ + 1
  have hM : 0 ≤ M := by positivity
  obtain ⟨K, _, hK⟩ := exists_bound_nestedParisi_sub_logSumExp (N := N) (fun i ↦ hm i.succ) hM
  have hX_cont := continuous_nestedParisi_shift (N := N) hm
  refine continuousAt_of_dominated
    (bound := fun z ↦
      Real.exp (m 0 * ((N : ℝ) * Real.log 2 + (‖p₀.2‖ + 1) + K)) * prodExpAbs (m 0 * M) z)
    (Eventually.of_forall fun p ↦ (Real.continuous_exp.comp (continuous_const.mul
      (hX_cont.comp ((continuous_const (y := p)).prodMk continuous_id)))
      ).aestronglyMeasurable)
    ?_ ((integrable_prodExpAbs _).const_mul _) (ae_of_all _ fun z ↦
      (Real.continuous_exp.comp (continuous_const.mul
        (hX_cont.comp (continuous_id.prodMk continuous_const)))).continuousAt)
  filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
  obtain ⟨ha, hF⟩ := prod_ball_norm_le hp
  refine ae_of_all _ fun z ↦ ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_nestedParisi_shift_le (hm 0) hM hK ha hF z

lemma nestedExpect_bounds_and_cont (N r : ℕ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (Φ : (Fin N → Bool) → ℝ) :
    (∀ a F, |nestedExpect N r m a F Φ| ≤ ‖Φ‖) ∧
    Continuous (fun p : (Fin r → ℝ) × ((Fin N → Bool) → ℝ) ↦ nestedExpect N r m p.1 p.2 Φ) := by
  induction r with
  | zero =>
    refine ⟨fun a F ↦ ?_, ?_⟩
    · rw [nestedExpect]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∑ σ : Fin N → Bool, |Finset.univ.softmax F σ * Φ σ| ≤
          ∑ σ : Fin N → Bool, Finset.univ.softmax F σ * ‖Φ‖ :=
        Finset.sum_le_sum fun σ _ ↦ by
          rw [abs_mul, abs_of_nonneg (Finset.softmax_nonneg Finset.univ F σ)]
          exact mul_le_mul_of_nonneg_left
            ((Real.norm_eq_abs (Φ σ)) ▸ norm_le_pi_norm Φ σ) (Finset.softmax_nonneg Finset.univ F σ)
      refine hle.trans_eq ?_
      rw [← Finset.sum_mul, Finset.sum_softmax Finset.univ_nonempty, one_mul]
    · simp only [nestedExpect, Finset.softmax_apply]
      refine continuous_finsetSum _ fun σ _ ↦ Continuous.mul ?_ continuous_const
      refine Continuous.div (Real.continuous_exp.comp ((continuous_apply σ).comp continuous_snd))
        (continuous_finsetSum _ fun τ _ ↦
          Real.continuous_exp.comp ((continuous_apply τ).comp continuous_snd))
        fun p ↦ (Finset.sum_exp_pos Finset.univ_nonempty _).ne'
  | succ r ih =>
    rcases ih (fun i ↦ hm i.succ) with ⟨hBnd, hCont⟩
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
    have hX_cont := continuous_nestedParisi_shift (N := N) hm
    have hY_cont : Continuous (fun p : ((Fin (r + 1) → ℝ) × ((Fin N → Bool) → ℝ)) × (Fin N → ℝ) ↦
        nestedExpect N r m' (fun i ↦ p.1.1 i.succ)
          (fun σ ↦ p.1.2 σ + p.1.1 0 * spinLin p.2 σ) Φ) :=
      hCont.comp (Continuous.prodMk
        (continuous_pi fun i ↦ (continuous_apply i.succ).comp (continuous_fst.comp continuous_fst))
        (continuous_pi fun σ ↦ ((continuous_apply σ).comp (continuous_snd.comp continuous_fst)).add
          (((continuous_apply 0).comp (continuous_fst.comp continuous_fst)).mul
            ((continuous_spinLin σ).comp continuous_snd))))
    have hExp_cont := continuous_integral_exp_nestedParisi (N := N) hm
    refine ⟨fun a F ↦ ?_, ?_⟩
    · rw [nestedExpect]
      set E : (Fin N → ℝ) → ℝ := fun z ↦
        Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ))
      set Y : (Fin N → ℝ) → ℝ := fun z ↦
        nestedExpect N r m' (fun i ↦ a i.succ) (fun σ ↦ F σ + a 0 * spinLin z σ) Φ
      have hE_int : Integrable E (gaussVec N) := integrable_exp_nestedParisi hm a F
      have hD_pos : 0 < ∫ z, E z ∂gaussVec N := integral_exp_nestedParisi_pos hm a F
      have hEY_cont : Continuous (fun z ↦ E z * Y z) :=
        (Real.continuous_exp.comp (continuous_const.mul
          (hX_cont.comp ((continuous_const (y := (a, F))).prodMk continuous_id)))).mul
          (hY_cont.comp ((continuous_const (y := (a, F))).prodMk continuous_id))
      have hEY_int : Integrable (fun z ↦ E z * Y z) (gaussVec N) := by
        refine (hE_int.mul_const ‖Φ‖).mono' hEY_cont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hBnd _ _) (Real.exp_pos _).le
      rw [abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos, ← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono hEY_int.norm (hE_int.const_mul _) fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (hBnd _ _) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
    · rw [funext fun p ↦ nestedExpect.eq_def ..]
      have hNum_cont : Continuous (fun p : (Fin (r + 1) → ℝ) × ((Fin N → Bool) → ℝ) ↦
          ∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ p.1 i.succ)
            (fun σ ↦ p.2 σ + p.1 0 * spinLin z σ)) *
          nestedExpect N r m' (fun i ↦ p.1 i.succ)
            (fun σ ↦ p.2 σ + p.1 0 * spinLin z σ) Φ ∂gaussVec N) := by
        rw [continuous_iff_continuousAt]
        intro p₀
        set M : ℝ := ‖p₀.1‖ + 1
        have hM : 0 ≤ M := by positivity
        obtain ⟨K, _, hK⟩ := exists_bound_nestedParisi_sub_logSumExp (N := N) hm' hM
        set B : ℝ := (N : ℝ) * Real.log 2 + ‖p₀.2‖ + 1 + K
        refine continuousAt_of_dominated
          (bound := fun z ↦ Real.exp (m 0 * B) * ‖Φ‖ * prodExpAbs (m 0 * M) z)
          (Eventually.of_forall fun p ↦ ((Real.continuous_exp.comp (continuous_const.mul
            (hX_cont.comp ((continuous_const (y := p)).prodMk continuous_id)))).mul
            (hY_cont.comp ((continuous_const (y := p)).prodMk continuous_id))).aestronglyMeasurable)
          ?_ (((integrable_prodExpAbs _).const_mul _)) (ae_of_all _ fun z ↦
            ((Real.continuous_exp.comp (continuous_const.mul
              (hX_cont.comp (continuous_id.prodMk continuous_const)))).mul
              (hY_cont.comp (continuous_id.prodMk continuous_const))).continuousAt)
        filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
        obtain ⟨ha, hF⟩ := prod_ball_norm_le hp
        refine ae_of_all _ fun z ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hY := hBnd (fun i ↦ p.1 i.succ) (fun σ ↦ p.2 σ + p.1 0 * spinLin z σ)
        have hE : Real.exp (m 0 * nestedParisi N r m' (fun i ↦ p.1 i.succ)
            (fun σ ↦ p.2 σ + p.1 0 * spinLin z σ)) ≤
            Real.exp (m 0 * B) * prodExpAbs (m 0 * M) z := by
          rw [prodExpAbs_eq_exp, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 := (le_abs_self _).trans (hK (fun i ↦ p.1 i.succ)
            (fun σ ↦ p.2 σ + p.1 0 * spinLin z σ)
            ((pi_norm_le_iff_of_nonneg hM).mpr fun i ↦ (norm_le_pi_norm p.1 i.succ).trans ha))
          have hdiff : |Finset.univ.logSumExp (fun σ ↦ p.2 σ + p.1 0 * spinLin z σ) -
              Finset.univ.logSumExp p.2| ≤ M * vecAbsSum z := by
            refine abs_logSumExp_sub_le Finset.univ_nonempty fun σ _ ↦ ?_
            rw [add_sub_cancel_left, abs_mul]
            have ha0 : |p.1 0| ≤ M :=
              (Real.norm_eq_abs (p.1 0)) ▸ (norm_le_pi_norm p.1 0).trans ha
            exact mul_le_mul ha0 (abs_spinLin_le z σ) (abs_nonneg _) hM
          have h2 := (le_abs_self _).trans hdiff
          have h3 := (le_abs_self _).trans (abs_logSumExp_le_add_norm p.2)
          nlinarith [hm 0]
        calc Real.exp (m 0 * nestedParisi N r m' (fun i ↦ p.1 i.succ)
              (fun σ ↦ p.2 σ + p.1 0 * spinLin z σ)) *
            |nestedExpect N r m' (fun i ↦ p.1 i.succ) (fun σ ↦ p.2 σ + p.1 0 * spinLin z σ) Φ|
            ≤ (Real.exp (m 0 * B) * prodExpAbs (m 0 * M) z) * ‖Φ‖ :=
              mul_le_mul hE hY (abs_nonneg _) (mul_pos (Real.exp_pos _) (prodExpAbs_pos _ z)).le
          _ = Real.exp (m 0 * B) * ‖Φ‖ * prodExpAbs (m 0 * M) z := by ring
      exact hNum_cont.div hExp_cont fun p ↦ (integral_exp_nestedParisi_pos hm p.1 p.2).ne'

lemma abs_nestedExpect_le {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F Φ : (Fin N → Bool) → ℝ) :
    |nestedExpect N r m a F Φ| ≤ ‖Φ‖ :=
  (nestedExpect_bounds_and_cont N r hm Φ).1 a F

@[fun_prop] lemma continuous_nestedExpect {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (Φ : (Fin N → Bool) → ℝ) :
    Continuous (fun p : (Fin r → ℝ) × ((Fin N → Bool) → ℝ) ↦ nestedExpect N r m p.1 p.2 Φ) :=
  (nestedExpect_bounds_and_cont N r hm Φ).2

lemma nestedExpectPair_bounds_and_cont (N r : ℕ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (Φ₂ : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
    (∀ a F₁ F₂, |nestedExpectPair N r m a F₁ F₂ Φ₂| ≤ ‖Φ₂‖) ∧
    Continuous (fun p : (Fin r → ℝ) × ((Fin N → Bool) → ℝ) × ((Fin N → Bool) → ℝ) ↦
      nestedExpectPair N r m p.1 p.2.1 p.2.2 Φ₂) := by
  induction r with
  | zero =>
    refine ⟨fun a F₁ F₂ ↦ ?_, ?_⟩
    · rw [nestedExpectPair]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∑ σ : Fin N → Bool, |∑ τ : Fin N → Bool,
          Finset.univ.softmax F₁ σ * Finset.univ.softmax F₂ τ * Φ₂ σ τ| ≤
          ∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool,
            Finset.univ.softmax F₁ σ * Finset.univ.softmax F₂ τ * ‖Φ₂‖ :=
        Finset.sum_le_sum fun σ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun τ _ ↦ by
            have hnn := mul_nonneg (Finset.softmax_nonneg Finset.univ F₁ σ)
              (Finset.softmax_nonneg Finset.univ F₂ τ)
            rw [abs_mul, abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_left
              ((Real.norm_eq_abs (Φ₂ σ τ)) ▸
                (norm_le_pi_norm (Φ₂ σ) τ).trans (norm_le_pi_norm Φ₂ σ)) hnn)
      refine hle.trans_eq ?_
      have hinner : ∀ σ : Fin N → Bool,
          ∑ τ : Fin N → Bool, Finset.univ.softmax F₁ σ * Finset.univ.softmax F₂ τ * ‖Φ₂‖ =
            Finset.univ.softmax F₁ σ * ‖Φ₂‖ := fun σ ↦ by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_softmax Finset.univ_nonempty, one_mul]
      rw [Finset.sum_congr rfl fun σ _ ↦ hinner σ, ← Finset.sum_mul,
        Finset.sum_softmax Finset.univ_nonempty, one_mul]
    · simp only [nestedExpectPair, Finset.softmax_apply]
      refine continuous_finsetSum _ fun σ _ ↦ continuous_finsetSum _ fun τ _ ↦
        Continuous.mul (Continuous.mul ?_ ?_) continuous_const
      · exact Continuous.div
          (Real.continuous_exp.comp
            ((continuous_apply σ).comp (continuous_fst.comp continuous_snd)))
          (continuous_finsetSum _ fun ρ _ ↦
            Real.continuous_exp.comp
              ((continuous_apply ρ).comp (continuous_fst.comp continuous_snd)))
          fun p ↦ (Finset.sum_exp_pos Finset.univ_nonempty _).ne'
      · exact Continuous.div
          (Real.continuous_exp.comp
            ((continuous_apply τ).comp (continuous_snd.comp continuous_snd)))
          (continuous_finsetSum _ fun ρ _ ↦
            Real.continuous_exp.comp
              ((continuous_apply ρ).comp (continuous_snd.comp continuous_snd)))
          fun p ↦ (Finset.sum_exp_pos Finset.univ_nonempty _).ne'
  | succ r ih =>
    rcases ih (fun i ↦ hm i.succ) with ⟨hBnd, hCont⟩
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
    have hX_cont := continuous_nestedParisi_shift (N := N) hm
    have hE_cont := continuous_integral_exp_nestedParisi (N := N) hm
    have hY2_cont : Continuous (fun p :
        ((Fin (r + 1) → ℝ) × ((Fin N → Bool) → ℝ) × ((Fin N → Bool) → ℝ)) ×
          ((Fin N → ℝ) × (Fin N → ℝ)) ↦
        nestedExpectPair N r m' (fun i ↦ p.1.1 i.succ)
          (fun σ ↦ p.1.2.1 σ + p.1.1 0 * spinLin p.2.1 σ)
          (fun τ ↦ p.1.2.2 τ + p.1.1 0 * spinLin p.2.2 τ) Φ₂) :=
      hCont.comp (Continuous.prodMk
        (continuous_pi fun i ↦ (continuous_apply i.succ).comp (continuous_fst.comp continuous_fst))
        (Continuous.prodMk
          (continuous_pi fun σ ↦
            ((continuous_apply σ).comp
              (continuous_fst.comp (continuous_snd.comp continuous_fst))).add
              (((continuous_apply 0).comp (continuous_fst.comp continuous_fst)).mul
                ((continuous_spinLin σ).comp (continuous_fst.comp continuous_snd))))
          (continuous_pi fun τ ↦
            ((continuous_apply τ).comp
              (continuous_snd.comp (continuous_snd.comp continuous_fst))).add
              (((continuous_apply 0).comp (continuous_fst.comp continuous_fst)).mul
                ((continuous_spinLin τ).comp (continuous_snd.comp continuous_snd))))))
    have hI2_cont : Continuous (fun q :
        ((Fin (r + 1) → ℝ) × ((Fin N → Bool) → ℝ) × ((Fin N → Bool) → ℝ)) × (Fin N → ℝ) ↦
        ∫ z₂ : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ q.1.1 i.succ)
          (fun τ ↦ q.1.2.2 τ + q.1.1 0 * spinLin z₂ τ)) *
          nestedExpectPair N r m' (fun i ↦ q.1.1 i.succ)
            (fun σ ↦ q.1.2.1 σ + q.1.1 0 * spinLin q.2 σ)
            (fun τ ↦ q.1.2.2 τ + q.1.1 0 * spinLin z₂ τ) Φ₂ ∂gaussVec N) := by
      rw [continuous_iff_continuousAt]
      intro q₀
      set M : ℝ := ‖q₀.1.1‖ + 1
      have hM : 0 ≤ M := by positivity
      obtain ⟨K, _, hK⟩ := exists_bound_nestedParisi_sub_logSumExp (N := N) hm' hM
      refine continuousAt_of_dominated
        (bound := fun z₂ ↦ Real.exp (m 0 * ((N : ℝ) * Real.log 2 + (‖q₀.1.2.2‖ + 1) + K)) *
          ‖Φ₂‖ * prodExpAbs (m 0 * M) z₂)
        (Eventually.of_forall fun q ↦
          ((Real.continuous_exp.comp (continuous_const.mul
            (hX_cont.comp ((continuous_const (y := (q.1.1, q.1.2.2))).prodMk continuous_id)))).mul
            (hY2_cont.comp ((continuous_const (y := q.1)).prodMk
              ((continuous_const (y := q.2)).prodMk continuous_id)))).aestronglyMeasurable)
        ?_ ((integrable_prodExpAbs _).const_mul _) (ae_of_all _ fun z₂ ↦
          ((Real.continuous_exp.comp (continuous_const.mul
            (hX_cont.comp ((Continuous.prodMk (continuous_fst.comp continuous_fst)
              (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk
              continuous_const)))).mul
            (hY2_cont.comp (continuous_fst.prodMk
              (continuous_snd.prodMk continuous_const)))).continuousAt)
      filter_upwards [Metric.ball_mem_nhds q₀ zero_lt_one] with q hq
      rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff] at hq
      have hq1 : ‖q.1 - q₀.1‖ < 1 := hq.1
      rw [Prod.norm_def, max_lt_iff, Prod.norm_def, max_lt_iff] at hq1
      have ha1 : ‖q.1.1 - q₀.1.1‖ < 1 := hq1.1
      have hF2 : ‖q.1.2.2 - q₀.1.2.2‖ < 1 := hq1.2.2
      have ha : ‖q.1.1‖ ≤ M := (norm_le_norm_sub_add q.1.1 q₀.1.1).trans (by linarith)
      have hF₂ : ‖q.1.2.2‖ ≤ ‖q₀.1.2.2‖ + 1 :=
        (norm_le_norm_sub_add q.1.2.2 q₀.1.2.2).trans (by linarith)
      refine ae_of_all _ fun z₂ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (m 0 * nestedParisi N r m' (fun i ↦ q.1.1 i.succ)
            (fun τ ↦ q.1.2.2 τ + q.1.1 0 * spinLin z₂ τ)) *
          |nestedExpectPair N r m' (fun i ↦ q.1.1 i.succ)
            (fun σ ↦ q.1.2.1 σ + q.1.1 0 * spinLin q.2 σ)
            (fun τ ↦ q.1.2.2 τ + q.1.1 0 * spinLin z₂ τ) Φ₂|
          ≤ (Real.exp (m 0 * ((N : ℝ) * Real.log 2 + (‖q₀.1.2.2‖ + 1) + K)) *
              prodExpAbs (m 0 * M) z₂) * ‖Φ₂‖ :=
            mul_le_mul (exp_nestedParisi_shift_le (hm 0) hM hK ha hF₂ z₂) (hBnd _ _ _)
              (abs_nonneg _) (mul_pos (Real.exp_pos _) (prodExpAbs_pos _ z₂)).le
        _ = Real.exp (m 0 * ((N : ℝ) * Real.log 2 + (‖q₀.1.2.2‖ + 1) + K)) * ‖Φ₂‖ *
              prodExpAbs (m 0 * M) z₂ := by ring
    have hI2_int_and_bnd (a : Fin (r + 1) → ℝ) (F₁ F₂ : (Fin N → Bool) → ℝ) (z₁ : Fin N → ℝ) :
        |∫ z₂ : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
          (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) *
          nestedExpectPair N r m' (fun i ↦ a i.succ)
            (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)
            (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ) Φ₂ ∂gaussVec N| ≤
        (∫ z₂ : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
          (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) ∂gaussVec N) * ‖Φ₂‖ := by
      have hE₂ := integrable_exp_nestedParisi hm a F₂
      have hint : Integrable (fun z₂ : Fin N → ℝ ↦
          Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
            (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) *
          nestedExpectPair N r m' (fun i ↦ a i.succ)
            (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)
            (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ) Φ₂) (gaussVec N) := by
        refine (hE₂.mul_const ‖Φ₂‖).mono'
          ((Real.continuous_exp.comp (continuous_const.mul
            (hX_cont.comp ((continuous_const (y := (a, F₂))).prodMk continuous_id)))).mul
            (hY2_cont.comp ((continuous_const (y := (a, F₁, F₂))).prodMk
              ((continuous_const (y := z₁)).prodMk continuous_id)))).aestronglyMeasurable
          (ae_of_all _ fun z₂ ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hBnd _ _ _) (Real.exp_pos _).le
      rw [← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans (integral_mono hint.norm (hE₂.mul_const _)
        fun z₂ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hBnd _ _ _) (Real.exp_pos _).le
    refine ⟨fun a F₁ F₂ ↦ ?_, ?_⟩
    · rw [nestedExpectPair]
      have hE₁ := integrable_exp_nestedParisi hm a F₁
      have hD₁ : 0 < ∫ z₁, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
        (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)) ∂gaussVec N := integral_exp_nestedParisi_pos hm a F₁
      have hD₂ : 0 < ∫ z₂, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
        (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) ∂gaussVec N := integral_exp_nestedParisi_pos hm a F₂
      set D₂ := ∫ z₂, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
        (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) ∂gaussVec N
      have hint₁ : Integrable (fun z₁ : Fin N → ℝ ↦
          Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
            (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)) *
          ∫ z₂ : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
            (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) *
            nestedExpectPair N r m' (fun i ↦ a i.succ)
              (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)
              (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ) Φ₂ ∂gaussVec N) (gaussVec N) := by
        refine (hE₁.mul_const (D₂ * ‖Φ₂‖)).mono'
          ((Real.continuous_exp.comp (continuous_const.mul
            (hX_cont.comp ((continuous_const (y := (a, F₁))).prodMk continuous_id)))).mul
            (hI2_cont.comp ((continuous_const (y := (a, F₁, F₂))).prodMk continuous_id))
            ).aestronglyMeasurable (ae_of_all _ fun z₁ ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hI2_int_and_bnd a F₁ F₂ z₁) (Real.exp_pos _).le
      rw [abs_div, abs_of_pos (mul_pos hD₁ hD₂), div_le_iff₀ (mul_pos hD₁ hD₂), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hstep : ∫ z₁ : Fin N → ℝ, ‖Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
          (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)) *
          ∫ z₂ : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
            (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) *
            nestedExpectPair N r m' (fun i ↦ a i.succ)
              (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)
              (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ) Φ₂ ∂gaussVec N‖ ∂gaussVec N ≤
          ∫ z₁ : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
            (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)) * (D₂ * ‖Φ₂‖) ∂gaussVec N :=
        integral_mono hint₁.norm (hE₁.mul_const _) fun z₁ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (hI2_int_and_bnd a F₁ F₂ z₁) (Real.exp_pos _).le
      refine hstep.trans_eq ?_
      rw [integral_mul_const]; ring
    · rw [funext fun p ↦ nestedExpectPair.eq_def ..]
      have hNum_cont : Continuous (fun p :
          (Fin (r + 1) → ℝ) × ((Fin N → Bool) → ℝ) × ((Fin N → Bool) → ℝ) ↦
          ∫ z₁ : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ p.1 i.succ)
            (fun σ ↦ p.2.1 σ + p.1 0 * spinLin z₁ σ)) *
          ∫ z₂ : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ p.1 i.succ)
            (fun τ ↦ p.2.2 τ + p.1 0 * spinLin z₂ τ)) *
            nestedExpectPair N r m' (fun i ↦ p.1 i.succ)
              (fun σ ↦ p.2.1 σ + p.1 0 * spinLin z₁ σ)
              (fun τ ↦ p.2.2 τ + p.1 0 * spinLin z₂ τ) Φ₂ ∂gaussVec N ∂gaussVec N) := by
        rw [continuous_iff_continuousAt]
        intro p₀
        set M : ℝ := ‖p₀.1‖ + 1
        have hM : 0 ≤ M := by positivity
        obtain ⟨K, _, hK⟩ := exists_bound_nestedParisi_sub_logSumExp (N := N) hm' hM
        set C₂ : ℝ := Real.exp (m 0 * ((N : ℝ) * Real.log 2 + (‖p₀.2.2‖ + 1) + K)) *
          (∫ z₂, prodExpAbs (m 0 * M) z₂ ∂gaussVec N) * ‖Φ₂‖
        refine continuousAt_of_dominated
          (bound := fun z₁ ↦
            Real.exp (m 0 * ((N : ℝ) * Real.log 2 + (‖p₀.2.1‖ + 1) + K)) * C₂ *
              prodExpAbs (m 0 * M) z₁)
          (Eventually.of_forall fun p ↦ ((Real.continuous_exp.comp (continuous_const.mul
            (hX_cont.comp ((continuous_const (y := (p.1, p.2.1))).prodMk continuous_id)))).mul
            (hI2_cont.comp ((continuous_const (y := p)).prodMk continuous_id))
            ).aestronglyMeasurable)
          ?_ ((integrable_prodExpAbs _).const_mul _) (ae_of_all _ fun z₁ ↦
            ((Real.continuous_exp.comp (continuous_const.mul
              (hX_cont.comp ((Continuous.prodMk continuous_fst
                (continuous_fst.comp continuous_snd)).prodMk continuous_const)))).mul
              (hI2_cont.comp (continuous_id.prodMk continuous_const))).continuousAt)
        filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
        rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff, Prod.norm_def, max_lt_iff]
          at hp
        have hp1 : ‖p.1 - p₀.1‖ < 1 := hp.1
        have hp21 : ‖p.2.1 - p₀.2.1‖ < 1 := hp.2.1
        have hp22 : ‖p.2.2 - p₀.2.2‖ < 1 := hp.2.2
        have ha : ‖p.1‖ ≤ M := (norm_le_norm_sub_add p.1 p₀.1).trans (by linarith)
        have hF₁ : ‖p.2.1‖ ≤ ‖p₀.2.1‖ + 1 := (norm_le_norm_sub_add p.2.1 p₀.2.1).trans (by linarith)
        have hF₂ : ‖p.2.2‖ ≤ ‖p₀.2.2‖ + 1 := (norm_le_norm_sub_add p.2.2 p₀.2.2).trans (by linarith)
        have hD₂_le : (∫ z₂, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ p.1 i.succ)
            (fun τ ↦ p.2.2 τ + p.1 0 * spinLin z₂ τ)) ∂gaussVec N) * ‖Φ₂‖ ≤ C₂ := by
          have h1 : ∫ z₂, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ p.1 i.succ)
              (fun τ ↦ p.2.2 τ + p.1 0 * spinLin z₂ τ)) ∂gaussVec N ≤
              Real.exp (m 0 * ((N : ℝ) * Real.log 2 + (‖p₀.2.2‖ + 1) + K)) *
                ∫ z₂, prodExpAbs (m 0 * M) z₂ ∂gaussVec N := by
            rw [← integral_const_mul]
            exact integral_mono (integrable_exp_nestedParisi hm p.1 p.2.2)
              ((integrable_prodExpAbs _).const_mul _)
              (exp_nestedParisi_shift_le (hm 0) hM hK ha hF₂)
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg Φ₂)
        refine ae_of_all _ fun z₁ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (m 0 * nestedParisi N r m' (fun i ↦ p.1 i.succ)
              (fun σ ↦ p.2.1 σ + p.1 0 * spinLin z₁ σ)) *
            |∫ z₂, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ p.1 i.succ)
              (fun τ ↦ p.2.2 τ + p.1 0 * spinLin z₂ τ)) *
              nestedExpectPair N r m' (fun i ↦ p.1 i.succ)
                (fun σ ↦ p.2.1 σ + p.1 0 * spinLin z₁ σ)
                (fun τ ↦ p.2.2 τ + p.1 0 * spinLin z₂ τ) Φ₂ ∂gaussVec N|
            ≤ (Real.exp (m 0 * ((N : ℝ) * Real.log 2 + (‖p₀.2.1‖ + 1) + K)) *
                prodExpAbs (m 0 * M) z₁) * C₂ :=
              mul_le_mul (exp_nestedParisi_shift_le (hm 0) hM hK ha hF₁ z₁)
                ((hI2_int_and_bnd p.1 p.2.1 p.2.2 z₁).trans hD₂_le) (abs_nonneg _)
                (mul_pos (Real.exp_pos _) (prodExpAbs_pos _ z₁)).le
          _ = Real.exp (m 0 * ((N : ℝ) * Real.log 2 + (‖p₀.2.1‖ + 1) + K)) * C₂ *
                prodExpAbs (m 0 * M) z₁ := by ring
      refine hNum_cont.div ((hE_cont.comp (Continuous.prodMk continuous_fst
        (continuous_fst.comp continuous_snd))).mul
        (hE_cont.comp (Continuous.prodMk continuous_fst
        (continuous_snd.comp continuous_snd)))) fun p ↦ (mul_pos
          (integral_exp_nestedParisi_pos hm p.1 p.2.1)
          (integral_exp_nestedParisi_pos hm p.1 p.2.2)).ne'

lemma abs_nestedExpectPair_le {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F₁ F₂ : (Fin N → Bool) → ℝ) (Φ₂ : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
    |nestedExpectPair N r m a F₁ F₂ Φ₂| ≤ ‖Φ₂‖ :=
  (nestedExpectPair_bounds_and_cont N r hm Φ₂).1 a F₁ F₂

@[fun_prop] lemma continuous_nestedExpectPair {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (Φ₂ : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
    Continuous (fun p : (Fin r → ℝ) × ((Fin N → Bool) → ℝ) × ((Fin N → Bool) → ℝ) ↦
      nestedExpectPair N r m p.1 p.2.1 p.2.2 Φ₂) :=
  (nestedExpectPair_bounds_and_cont N r hm Φ₂).2

lemma nestedExpectPair_mul {N r : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F₁ F₂ Φ Δ : (Fin N → Bool) → ℝ) :
    nestedExpectPair N r m a F₁ F₂ (fun σ τ ↦ Φ σ * Δ τ) =
      nestedExpect N r m a F₁ Φ * nestedExpect N r m a F₂ Δ := by
  induction r generalizing F₁ F₂ with
  | zero =>
    simp only [nestedExpectPair, nestedExpect, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    ring
  | succ r ih =>
    simp only [nestedExpectPair, nestedExpect]
    set m' : Fin r → ℝ := fun i ↦ m i.succ
    have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
    set a' : Fin r → ℝ := fun i ↦ a i.succ
    have hcongr : ∀ z₁ : Fin N → ℝ,
        (∫ z₂ : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r m' a'
          (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) *
          nestedExpectPair N r m' a' (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ)
            (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ) (fun σ τ ↦ Φ σ * Δ τ) ∂gaussVec N) =
        nestedExpect N r m' a' (fun σ ↦ F₁ σ + a 0 * spinLin z₁ σ) Φ *
          ∫ z₂ : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r m' a'
            (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ)) *
            nestedExpect N r m' a' (fun τ ↦ F₂ τ + a 0 * spinLin z₂ τ) Δ ∂gaussVec N := by
      intro z₁
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z₂ ↦ ?_)
      dsimp only
      rw [ih hm' _ _, mul_left_comm]
    simp_rw [hcongr, ← mul_assoc, integral_mul_const]
    rw [div_mul_div_comm]

lemma nestedExpect2_bounds_and_cont (N r c : ℕ) {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (Φ₂ : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
    (∀ a F, |nestedExpect2 N r c m a F Φ₂| ≤ ‖Φ₂‖) ∧
    Continuous (fun p : (Fin r → ℝ) × ((Fin N → Bool) → ℝ) ↦ nestedExpect2 N r c m p.1 p.2 Φ₂) := by
  induction r generalizing c with
  | zero =>
    cases c with
    | zero =>
      refine ⟨fun a F ↦ abs_nestedExpectPair_le hm a F F Φ₂, ?_⟩
      rw [show (fun p : (Fin 0 → ℝ) × ((Fin N → Bool) → ℝ) ↦ nestedExpect2 N 0 0 m p.1 p.2 Φ₂) =
        (fun p ↦ nestedExpectPair N 0 m p.1 p.2.1 p.2.2 Φ₂) ∘ fun x ↦ (x.1, x.2, x.2) from
        funext fun p ↦ nestedExpect2_zero m p.1 p.2 Φ₂]
      exact (continuous_nestedExpectPair hm Φ₂).comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd))
    | succ c =>
      refine ⟨fun a F ↦ ?_, ?_⟩
      · rw [nestedExpect2]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hle : ∑ σ : Fin N → Bool, |Finset.univ.softmax F σ * Φ₂ σ σ| ≤
            ∑ σ : Fin N → Bool, Finset.univ.softmax F σ * ‖Φ₂‖ :=
          Finset.sum_le_sum fun σ _ ↦ by
            rw [abs_mul, abs_of_nonneg (Finset.softmax_nonneg Finset.univ F σ)]
            exact mul_le_mul_of_nonneg_left
              ((Real.norm_eq_abs (Φ₂ σ σ)) ▸
                (norm_le_pi_norm (Φ₂ σ) σ).trans (norm_le_pi_norm Φ₂ σ))
              (Finset.softmax_nonneg Finset.univ F σ)
        refine hle.trans_eq ?_
        rw [← Finset.sum_mul, Finset.sum_softmax Finset.univ_nonempty, one_mul]
      · simp only [nestedExpect2, Finset.softmax_apply]
        refine continuous_finsetSum _ fun σ _ ↦ Continuous.mul ?_ continuous_const
        refine Continuous.div (Real.continuous_exp.comp ((continuous_apply σ).comp continuous_snd))
          (continuous_finsetSum _ fun τ _ ↦
            Real.continuous_exp.comp ((continuous_apply τ).comp continuous_snd))
          fun p ↦ (Finset.sum_exp_pos Finset.univ_nonempty _).ne'
  | succ r ih =>
    cases c with
    | zero =>
      refine ⟨fun a F ↦ abs_nestedExpectPair_le hm a F F Φ₂, ?_⟩
      rw [show (fun p : (Fin (r + 1) → ℝ) × ((Fin N → Bool) → ℝ) ↦
          nestedExpect2 N (r + 1) 0 m p.1 p.2 Φ₂) =
        (fun p ↦ nestedExpectPair N (r + 1) m p.1 p.2.1 p.2.2 Φ₂) ∘ fun x ↦ (x.1, x.2, x.2) from
        funext fun p ↦ nestedExpect2_zero m p.1 p.2 Φ₂]
      exact (continuous_nestedExpectPair hm Φ₂).comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd))
    | succ c =>
      rcases ih c (fun i ↦ hm i.succ) with ⟨hBnd, hCont⟩
      set m' : Fin r → ℝ := fun i ↦ m i.succ
      have hm' : ∀ i, 0 < m' i := fun i ↦ hm i.succ
      have hX_cont := continuous_nestedParisi_shift (N := N) hm
      have hY_cont : Continuous (fun p : ((Fin (r + 1) → ℝ) × ((Fin N → Bool) → ℝ)) × (Fin N → ℝ) ↦
          nestedExpect2 N r c m' (fun i ↦ p.1.1 i.succ)
            (fun σ ↦ p.1.2 σ + p.1.1 0 * spinLin p.2 σ) Φ₂) :=
        hCont.comp (Continuous.prodMk
          (continuous_pi fun i ↦
            (continuous_apply i.succ).comp (continuous_fst.comp continuous_fst))
          (continuous_pi fun σ ↦
            ((continuous_apply σ).comp (continuous_snd.comp continuous_fst)).add
              (((continuous_apply 0).comp (continuous_fst.comp continuous_fst)).mul
                ((continuous_spinLin σ).comp continuous_snd))))
      have hExp_cont := continuous_integral_exp_nestedParisi (N := N) hm
      refine ⟨fun a F ↦ ?_, ?_⟩
      · rw [nestedExpect2]
        have hE_int := integrable_exp_nestedParisi hm a F
        have hD_pos := integral_exp_nestedParisi_pos hm a F
        have hEY_int : Integrable (fun z ↦
            Real.exp (m 0 * nestedParisi N r m' (fun i ↦ a i.succ)
              (fun σ ↦ F σ + a 0 * spinLin z σ)) *
            nestedExpect2 N r c m' (fun i ↦ a i.succ)
              (fun σ ↦ F σ + a 0 * spinLin z σ) Φ₂) (gaussVec N) := by
          refine (hE_int.mul_const ‖Φ₂‖).mono'
            ((Real.continuous_exp.comp (continuous_const.mul
              (hX_cont.comp ((continuous_const (y := (a, F))).prodMk continuous_id)))).mul
              (hY_cont.comp ((continuous_const (y := (a, F))).prodMk continuous_id))
              ).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (hBnd _ _) (Real.exp_pos _).le
        rw [abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos, ← integral_const_mul]
        refine (norm_integral_le_integral_norm _).trans
          (integral_mono hEY_int.norm (hE_int.const_mul _) fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_left (hBnd _ _) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
      · rw [funext fun p ↦ nestedExpect2.eq_def ..]
        have hNum_cont : Continuous (fun p : (Fin (r + 1) → ℝ) × ((Fin N → Bool) → ℝ) ↦
            ∫ z : Fin N → ℝ, Real.exp (m 0 * nestedParisi N r m' (fun i ↦ p.1 i.succ)
              (fun σ ↦ p.2 σ + p.1 0 * spinLin z σ)) *
            nestedExpect2 N r c m' (fun i ↦ p.1 i.succ)
              (fun σ ↦ p.2 σ + p.1 0 * spinLin z σ) Φ₂ ∂gaussVec N) := by
          rw [continuous_iff_continuousAt]
          intro p₀
          set M : ℝ := ‖p₀.1‖ + 1
          have hM : 0 ≤ M := by positivity
          obtain ⟨K, _, hK⟩ := exists_bound_nestedParisi_sub_logSumExp (N := N) hm' hM
          refine continuousAt_of_dominated
            (bound := fun z ↦
              Real.exp (m 0 * ((N : ℝ) * Real.log 2 + (‖p₀.2‖ + 1) + K)) * ‖Φ₂‖ *
                prodExpAbs (m 0 * M) z)
            (Eventually.of_forall fun p ↦ ((Real.continuous_exp.comp (continuous_const.mul
              (hX_cont.comp ((continuous_const (y := p)).prodMk continuous_id)))).mul
              (hY_cont.comp ((continuous_const (y := p)).prodMk continuous_id))
              ).aestronglyMeasurable)
            ?_ ((integrable_prodExpAbs _).const_mul _) (ae_of_all _ fun z ↦
              ((Real.continuous_exp.comp (continuous_const.mul
                (hX_cont.comp (continuous_id.prodMk continuous_const)))).mul
                (hY_cont.comp (continuous_id.prodMk continuous_const))).continuousAt)
          filter_upwards [Metric.ball_mem_nhds p₀ zero_lt_one] with p hp
          rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def, max_lt_iff] at hp
          have hp1 : ‖p.1 - p₀.1‖ < 1 := hp.1
          have hp2 : ‖p.2 - p₀.2‖ < 1 := hp.2
          have ha : ‖p.1‖ ≤ M := (norm_le_norm_sub_add p.1 p₀.1).trans (by linarith)
          have hF : ‖p.2‖ ≤ ‖p₀.2‖ + 1 := (norm_le_norm_sub_add p.2 p₀.2).trans (by linarith)
          refine ae_of_all _ fun z ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (m 0 * nestedParisi N r m' (fun i ↦ p.1 i.succ)
                (fun σ ↦ p.2 σ + p.1 0 * spinLin z σ)) *
              |nestedExpect2 N r c m' (fun i ↦ p.1 i.succ)
                (fun σ ↦ p.2 σ + p.1 0 * spinLin z σ) Φ₂|
              ≤ (Real.exp (m 0 * ((N : ℝ) * Real.log 2 + (‖p₀.2‖ + 1) + K)) *
                  prodExpAbs (m 0 * M) z) * ‖Φ₂‖ :=
                mul_le_mul (exp_nestedParisi_shift_le (hm 0) hM hK ha hF z) (hBnd _ _)
                  (abs_nonneg _) (mul_pos (Real.exp_pos _) (prodExpAbs_pos _ z)).le
            _ = Real.exp (m 0 * ((N : ℝ) * Real.log 2 + (‖p₀.2‖ + 1) + K)) * ‖Φ₂‖ *
                  prodExpAbs (m 0 * M) z := by ring
        exact hNum_cont.div hExp_cont fun p ↦ (integral_exp_nestedParisi_pos hm p.1 p.2).ne'

lemma abs_nestedExpect2_le {N r c : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (a : Fin r → ℝ) (F : (Fin N → Bool) → ℝ) (Φ₂ : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
    |nestedExpect2 N r c m a F Φ₂| ≤ ‖Φ₂‖ :=
  (nestedExpect2_bounds_and_cont N r c hm Φ₂).1 a F

@[fun_prop] lemma continuous_nestedExpect2 {N r c : ℕ} {m : Fin r → ℝ} (hm : ∀ i, 0 < m i)
    (Φ₂ : (Fin N → Bool) → (Fin N → Bool) → ℝ) :
    Continuous (fun p : (Fin r → ℝ) × ((Fin N → Bool) → ℝ) ↦ nestedExpect2 N r c m p.1 p.2 Φ₂) :=
  (nestedExpect2_bounds_and_cont N r c hm Φ₂).2

end NestedParisiCascade

end ProbabilityTheory
