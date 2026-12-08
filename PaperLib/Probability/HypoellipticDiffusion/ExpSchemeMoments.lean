module

public import PaperLib.Probability.HypoellipticDiffusion.LinearControllability
public import PaperLib.Probability.HypoellipticDiffusion.LinearMatrixSDE

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# Dyadic Exponential Scheme Definitions and Moment Estimates

This module defines the dyadic grid `dyadicTime`, Brownian increment vector `wienerIncr`,
single-step matrix exponential `expStepMat`, and Lie–Trotter exponential scheme `expScheme`,
together with the deterministic operator/Taylor bounds, measurability, independence, Gaussian
moment bounds, and interval $L^2$ bounds used in `ExpScheme.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset NormedSpace
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix.Norms.Operator

namespace ProbabilityTheory

section GridAndIncr

/-- $j$-th dyadic grid time on `[0, T]` at level `n`, clamped at `T`. -/
def dyadicTime (T : ℝ≥0) (n j : ℕ) : ℝ≥0 :=
  ((min j (2 ^ n) : ℕ) : ℝ≥0) * T / (2 : ℝ≥0) ^ n

@[simp]
lemma dyadicTime_zero (T : ℝ≥0) (n : ℕ) : dyadicTime T n 0 = 0 := by
  simp [dyadicTime]

@[simp]
lemma dyadicTime_last (T : ℝ≥0) (n : ℕ) : dyadicTime T n (2 ^ n) = T := by
  rw [dyadicTime, min_self, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]

lemma dyadicTime_mono (T : ℝ≥0) (n : ℕ) : Monotone (dyadicTime T n) :=
  fun _ _ h ↦ div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_min_right _ h)) zero_le) (by positivity)

lemma dyadicTime_le (T : ℝ≥0) (n j : ℕ) : dyadicTime T n j ≤ T := by
  rw [dyadicTime, div_le_iff₀ (by positivity)]
  simpa [mul_comm] using mul_le_mul_right
    (by exact_mod_cast min_le_right j (2 ^ n) :
      ((min j (2 ^ n) : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ n) T

lemma dyadicTime_step (T : ℝ≥0) (n j : ℕ) (hj : j < 2 ^ n) :
    (dyadicTime T n (j + 1) : ℝ) - (dyadicTime T n j : ℝ) = (T : ℝ) / (2 : ℝ) ^ n := by
  simp only [dyadicTime, min_eq_left hj.le, min_eq_left (Nat.succ_le_of_lt hj)]
  push_cast; ring

/-- Coordinatewise Brownian increment vector over `[u, v]` on `MultiWienerSpace κ`. -/
def wienerIncr {κ : Type*} (u v : ℝ≥0) (ω : MultiWienerSpace κ) (k : κ) : ℝ :=
  multiWienerCoord k v ω - multiWienerCoord k u ω

@[simp]
lemma wienerIncr_apply {κ : Type*} (u v : ℝ≥0) (ω : MultiWienerSpace κ) (k : κ) :
    wienerIncr u v ω k = multiWienerCoord k v ω - multiWienerCoord k u ω := rfl

end GridAndIncr

section ElementaryBounds

lemma integral_frobNormSq_eq_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype ι]
    {Z : Ω → Matrix ι ι ℝ} (hZ : ∀ i j : ι, MemLp (fun ω ↦ Z ω i j) 2 P) :
    ∫ ω, frobNormSq (Z ω) ∂P = ∑ i : ι, ∑ j : ι, ∫ ω, (Z ω i j) ^ 2 ∂P := by
  simp_rw [frobNormSq_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hZ i j).integrable_sq]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_finsetSum Finset.univ fun j _ ↦ (hZ i j).integrable_sq

private lemma sq_setIntegral_Ioc_le {u v : ℝ≥0} (huv : u ≤ v) {f : ℝ≥0 → ℝ}
    (hf : MemLp f 2 (nnvolume.restrict (Set.Ioc u v))) :
    (∫ s in Set.Ioc u v, f s ∂nnvolume) ^ 2 ≤
      ((v : ℝ) - (u : ℝ)) * ∫ s in Set.Ioc u v, (f s) ^ 2 ∂nnvolume := by
  have hne : nnvolume (Set.Ioc u v) ≠ ∞ := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top
  have hvol : nnvolume.real (Set.Ioc u v) = (v : ℝ) - (u : ℝ) := by
    rw [Measure.real, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub huv]
  by_cases heq : u = v
  · subst heq; simp
  · have hpos : 0 < (v : ℝ) - (u : ℝ) :=
      sub_pos.mpr (NNReal.coe_lt_coe.mpr (lt_of_le_of_ne huv heq))
    set c : ℝ := (∫ s in Set.Ioc u v, f s ∂nnvolume) / ((v : ℝ) - (u : ℝ))
    have h1 : IntegrableOn (fun s ↦ (f s) ^ 2) (Set.Ioc u v) nnvolume := hf.integrable_sq
    have hf1 : IntegrableOn f (Set.Ioc u v) nnvolume :=
      (h1.add (integrableOn_const (C := (1 : ℝ)) (hs := hne))).mono' hf.aestronglyMeasurable
        (.of_forall fun s ↦ by
          dsimp only [Pi.add_apply]
          rw [Real.norm_eq_abs]; nlinarith [sq_nonneg (|f s| - 1), sq_abs (f s)])
    have h2 : IntegrableOn (fun s ↦ (2 * c) * f s) (Set.Ioc u v) nnvolume := hf1.const_mul _
    have h3 : IntegrableOn (fun _ ↦ c ^ 2) (Set.Ioc u v) nnvolume :=
      integrableOn_const (hs := hne)
    have hnn : 0 ≤ ∫ s in Set.Ioc u v, (f s - c) ^ 2 ∂nnvolume :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ s in Set.Ioc u v, (f s - c) ^ 2 ∂nnvolume =
        (∫ s in Set.Ioc u v, (f s) ^ 2 ∂nnvolume) -
          (∫ s in Set.Ioc u v, f s ∂nnvolume) ^ 2 / ((v : ℝ) - (u : ℝ)) := by
      have hrew : (fun s ↦ (f s - c) ^ 2) = fun s ↦ ((f s) ^ 2 - (2 * c) * f s) + c ^ 2 :=
        funext fun s ↦ by ring
      have h12 : IntegrableOn (fun s ↦ (f s) ^ 2 - (2 * c) * f s) (Set.Ioc u v) nnvolume :=
        h1.sub h2
      rw [hrew, integral_add h12 h3, integral_sub h1 h2, integral_const_mul,
        setIntegral_const, smul_eq_mul, hvol]
      simp only [c]; field_simp; ring
    rw [hexp, sub_nonneg, div_le_iff₀ hpos] at hnn
    simpa only [mul_comm] using hnn

lemma cube_finset_sum_le {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    (∑ a ∈ s, f a) ^ 3 ≤ (s.card : ℝ) ^ 2 * ∑ a ∈ s, (f a) ^ 3 := by
  have h3 : (∑ a ∈ s, f a) ^ 3 = ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, f a * f b * f c := by
    rw [pow_three, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum, mul_assoc]
  rw [h3]
  calc ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, f a * f b * f c
      ≤ ∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ((f a) ^ 3 + (f b) ^ 3 + (f c) ^ 3) / 3 :=
        Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun b hb ↦
          Finset.sum_le_sum fun c hc ↦ by
            have := hf a ha; have := hf b hb; have := hf c hc
            nlinarith [sq_nonneg (f a - f b), sq_nonneg (f b - f c), sq_nonneg (f c - f a)]
    _ = (s.card : ℝ) ^ 2 * ∑ a ∈ s, (f a) ^ 3 := by
        simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.sum_div, ← Finset.mul_sum]; ring

lemma discrete_gronwall {N : ℕ} {a : ℕ → ℝ} {c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (h0 : a 0 ≤ 0) (hstep : ∀ j < N, a (j + 1) ≤ (1 + c) * a j + b) :
    ∀ j ≤ N, a j ≤ (j : ℝ) * b * (1 + c) ^ j := by
  intro j
  induction j with
  | zero => intro _; simpa using h0
  | succ m ih =>
    intro hm
    have hmlt : m < N := Nat.lt_of_succ_le hm
    have h1c_ge1 : (1 : ℝ) ≤ (1 + c) ^ (m + 1) := one_le_pow₀ (by linarith)
    have hle_b : b ≤ b * (1 + c) ^ (m + 1) := le_mul_of_one_le_right hb h1c_ge1
    have hstep_m := hstep m hmlt
    have hmul : (1 + c) * a m ≤ (1 + c) * ((m : ℝ) * b * (1 + c) ^ m) :=
      mul_le_mul_of_nonneg_left (ih hmlt.le) (by linarith)
    calc a (m + 1)
        ≤ (1 + c) * ((m : ℝ) * b * (1 + c) ^ m) + b := by linarith
      _ = (m : ℝ) * b * (1 + c) ^ (m + 1) + b := by rw [pow_succ]; ring
      _ ≤ (m : ℝ) * b * (1 + c) ^ (m + 1) + b * (1 + c) ^ (m + 1) := by linarith
      _ = ((m + 1 : ℕ) : ℝ) * b * (1 + c) ^ (m + 1) := by push_cast; ring

lemma frobNormSq_finset_sum_smul_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : κ → ℝ) (A : κ → Matrix ι ι ℝ) :
    frobNormSq (∑ k : κ, c k • A k) ≤
      (Fintype.card κ : ℝ) * ∑ k : κ, (c k) ^ 2 * frobNormSq (A k) := by
  simp only [frobNormSq_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc ∑ a : ι, ∑ b : ι, (∑ k : κ, c k * A k a b) ^ 2
      ≤ ∑ a : ι, ∑ b : ι, (Fintype.card κ : ℝ) * ∑ k : κ, (c k * A k a b) ^ 2 :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
          simpa only [Finset.card_univ] using
            sq_finset_sum_le_card_mul_sum_sq Finset.univ (fun k : κ ↦ c k * A k a b)
    _ = (Fintype.card κ : ℝ) *
          ∑ k : κ, (c k) ^ 2 * ∑ a : ι, ∑ b : ι, (A k a b) ^ 2 := by
        simp only [← Finset.mul_sum, mul_pow]
        congr 1
        conv_lhs => enter [2, a]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ by simp only [← Finset.mul_sum]

lemma frobNormSq_finset_sum_sum_smul_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : κ → κ → ℝ) (A : κ → κ → Matrix ι ι ℝ) :
    frobNormSq (∑ k : κ, ∑ l : κ, c k l • A k l) ≤
      (Fintype.card κ : ℝ) ^ 2 * ∑ k : κ, ∑ l : κ, (c k l) ^ 2 * frobNormSq (A k l) := by
  have h1 : frobNormSq (∑ k : κ, (1 : ℝ) • (∑ l : κ, c k l • A k l)) ≤
      (Fintype.card κ : ℝ) *
        ∑ k : κ, (1 : ℝ) ^ 2 * frobNormSq (∑ l : κ, c k l • A k l) :=
    frobNormSq_finset_sum_smul_le (fun _ ↦ 1) (fun k ↦ ∑ l : κ, c k l • A k l)
  simp only [one_smul, one_pow, one_mul] at h1
  calc frobNormSq (∑ k : κ, ∑ l : κ, c k l • A k l)
      ≤ (Fintype.card κ : ℝ) * ∑ k : κ, (Fintype.card κ : ℝ) *
          ∑ l : κ, (c k l) ^ 2 * frobNormSq (A k l) :=
        h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
          frobNormSq_finset_sum_smul_le (c k) (A k)) (by positivity))
    _ = (Fintype.card κ : ℝ) ^ 2 * ∑ k : κ, ∑ l : κ, (c k l) ^ 2 * frobNormSq (A k l) := by
        rw [← Finset.mul_sum, ← mul_assoc, sq]

end ElementaryBounds

section WienerIncrMoments

variable {κ : Type*} [Fintype κ]

private lemma integrable_pow_even_of_memLp {f : MultiWienerSpace κ → ℝ} {m : ℕ} (hm : 0 < m)
    (hf : MemLp f ((2 * m : ℕ) : ℝ≥0∞) (multiWienerMeasure κ)) :
    Integrable (fun ω ↦ (f ω) ^ (2 * m)) (multiWienerMeasure κ) :=
  (hf.integrable_norm_rpow (by positivity) (ENNReal.natCast_ne_top _)).congr
    (.of_forall fun ω ↦ by
      dsimp only
      rw [Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul])

lemma memLp_two_mul_of_memLp_four {f g : MultiWienerSpace κ → ℝ}
    (hf : MemLp f 4 (multiWienerMeasure κ)) (hg : MemLp g 4 (multiWienerMeasure κ)) :
    MemLp (fun ω ↦ f ω * g ω) 2 (multiWienerMeasure κ) :=
  (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.fun_mul hg.aestronglyMeasurable)).mpr <|
    ((integrable_pow_even_of_memLp (m := 2) (by norm_num) hf).add
      (integrable_pow_even_of_memLp (m := 2) (by norm_num) hg)).mono'
      ((hf.aestronglyMeasurable.fun_mul hg.aestronglyMeasurable).pow 2)
      (.of_forall fun ω ↦ by
        dsimp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        change (f ω * g ω) ^ 2 ≤ (f ω) ^ 4 + (g ω) ^ 4
        nlinarith [sq_nonneg ((f ω) ^ 2 - (g ω) ^ 2)])

lemma indepFun_comp_wienerIncr_of_stronglyMeasurable {u v : ℝ≥0} (huv : u ≤ v)
    {g : (κ → ℝ) → ℝ} (hg : Measurable g) {F : MultiWienerSpace κ → ℝ}
    (hF : StronglyMeasurable[multiWienerFiltration κ u] F) :
    IndepFun (fun ω ↦ g (wienerIncr u v ω)) F (multiWienerMeasure κ) := by
  let m₁ : MeasurableSpace (MultiWienerSpace κ) :=
    ⨆ k : κ, MeasurableSpace.comap
      (multiWienerCoord k v - multiWienerCoord k u) inferInstance
  have hind := indep_iSup_comap_sub_multiWienerFiltration (κ := κ) huv
  have hmeas_incr : Measurable[m₁] (fun ω ↦ wienerIncr u v ω) := by
    refine @Measurable.of_eval (MultiWienerSpace κ) κ (fun _ ↦ ℝ) m₁
      (fun _ ↦ inferInstance) _ fun k ↦ ?_
    exact Measurable.of_comap_le (le_iSup (fun j : κ ↦
      MeasurableSpace.comap (multiWienerCoord j v - multiWienerCoord j u) inferInstance) k)
  exact indep_of_indep_of_le_left
    (indep_of_indep_of_le_right hind hF.measurable.comap_le)
    (hg.comp hmeas_incr).comap_le

lemma integral_mul_comp_wienerIncr_eq_zero {u v : ℝ≥0} (huv : u ≤ v)
    {F : MultiWienerSpace κ → ℝ} (hF : StronglyMeasurable[multiWienerFiltration κ u] F)
    (hF₂ : MemLp F 2 (multiWienerMeasure κ))
    {g : (κ → ℝ) → ℝ} (hg : Measurable g)
    (hg₂ : MemLp (fun ω ↦ g (wienerIncr u v ω)) 2 (multiWienerMeasure κ))
    (hg0 : ∫ ω, g (wienerIncr u v ω) ∂(multiWienerMeasure κ) = 0) :
    ∫ ω, F ω * g (wienerIncr u v ω) ∂(multiWienerMeasure κ) = 0 := by
  have hind : IndepFun F (fun ω ↦ g (wienerIncr u v ω)) (multiWienerMeasure κ) :=
    (indepFun_comp_wienerIncr_of_stronglyMeasurable huv hg hF).symm
  rw [IndepFun.integral_fun_mul_eq_mul_integral hind
    hF₂.aestronglyMeasurable hg₂.aestronglyMeasurable, hg0, mul_zero]

lemma integral_mul_itoIntegral_sub_eq_zero (k : κ) {u v : ℝ≥0} (huv : u ≤ v)
    {F : MultiWienerSpace κ → ℝ} (hF : StronglyMeasurable[multiWienerFiltration κ u] F)
    (hF₂ : MemLp F 2 (multiWienerMeasure κ))
    {H : ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) H) :
    ∫ ω, F ω *
      ((isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral H v ω -
       (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral H u ω)
      ∂(multiWienerMeasure κ) = 0 := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let hW := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc : ∀ᵐ ω ∂P, Continuous fun s ↦ multiWienerCoord k s ω :=
    .of_forall (continuous_multiWienerCoord k)
  have hM : Martingale (hW.itoIntegral H) ℱ P := hW.martingale_itoIntegral hc hH
  let D : MultiWienerSpace κ → ℝ := fun ω ↦ hW.itoIntegral H v ω - hW.itoIntegral H u ω
  have hD₂ : MemLp D 2 P := (hW.memLp_itoIntegral hc hH v).sub (hW.memLp_itoIntegral hc hH u)
  have hD0 : P[D | ℱ u] =ᵐ[P] 0 := by
    filter_upwards [MeasureTheory.condExp_sub (m := ℱ u) (hM.integrable v) (hM.integrable u),
      hM.condExp_ae_eq huv] with ω h1 h2
    have hcu := condExp_of_stronglyMeasurable (ℱ.le u) (hM.stronglyAdapted u) (hM.integrable u)
    have h1' : P[D | ℱ u] ω =
        P[hW.itoIntegral H v | ℱ u] ω - P[hW.itoIntegral H u | ℱ u] ω := h1
    have h2' : P[hW.itoIntegral H v | ℱ u] ω = hW.itoIntegral H u ω := h2
    have h3' : P[hW.itoIntegral H u | ℱ u] ω = hW.itoIntegral H u ω := congrFun hcu ω
    change P[D | ℱ u] ω = 0
    linarith
  have hmul : P[F * D | ℱ u] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ u) hF
      (hF₂.integrable_mul hD₂) (hD₂.integrable one_le_two), hD0] with ω hp hz
    rw [hp, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]
  calc ∫ ω, F ω * D ω ∂P
      = ∫ ω, P[F * D | ℱ u] ω ∂P := (integral_condExp (ℱ.le u)).symm
    _ = ∫ _ω, (0 : ℝ) ∂P := integral_congr_ae hmul
    _ = 0 := by simp

lemma integral_sq_itoIntegral_sub_mul_incr_eq (k : κ) {u v : ℝ≥0} (huv : u ≤ v)
    {H : ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hH : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) H)
    {Z : MultiWienerSpace κ → ℝ} (hZ : StronglyMeasurable[multiWienerFiltration κ u] Z)
    (hZ₂ : MemLp Z 2 (multiWienerMeasure κ)) :
    ∫ ω, ((isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral H v ω -
        (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral H u ω -
        Z ω * wienerIncr u v ω k) ^ 2 ∂(multiWienerMeasure κ) =
      ∫ s in Set.Ioc u v,
        (∫ ω, (H s ω - Z ω) ^ 2 ∂(multiWienerMeasure κ)) ∂nnvolume := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let hW := isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hc : ∀ᵐ ω ∂P, Continuous fun s ↦ multiWienerCoord k s ω :=
    .of_forall (continuous_multiWienerCoord k)
  let τ : ℕ → ℝ≥0 := fun m ↦ if m = 0 then u else v
  have hτ : MonotoneOn τ (Set.Iic 1) := by
    intro a ha b hb hab
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl
    · exact le_rfl
    · simpa [τ] using huv
    · omega
    · exact le_rfl
  let a : ℕ → MultiWienerSpace κ → ℝ := fun _ ↦ Z
  have ha : ∀ j < 1, StronglyMeasurable[ℱ (τ j)] (a j) := fun j hj ↦ by
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0; simpa [τ, a] using hZ
  have ha₂ : ∀ j < 1, MemLp (a j) 2 P := fun _ _ ↦ hZ₂
  let H₀ : ℝ≥0 → MultiWienerSpace κ → ℝ := simpleHolding τ 1 a
  have hH₀_bi : BrownianIntegrable ℱ P H₀ := brownianIntegrable_simpleHolding ha ha₂
  have hH₀_eval (s : ℝ≥0) (ω : MultiWienerSpace κ) :
      H₀ s ω = if s ∈ Set.Ioc u v then Z ω else 0 := by
    simp [H₀, simpleHolding_def, τ, a, Set.indicator]
  have hH₀_ito := hW.itoIntegral_simpleHolding_indist hc hτ ha ha₂
  have hae_diff : (fun ω ↦ hW.itoIntegral H v ω - hW.itoIntegral H u ω -
        Z ω * wienerIncr u v ω k) =ᵐ[P]
      fun ω ↦ hW.itoIntegral (H - H₀) v ω - hW.itoIntegral (H - H₀) u ω := by
    filter_upwards [(hW.itoIntegral_sub_indist hc hH hH₀_bi).ae_eq_eval v,
      (hW.itoIntegral_sub_indist hc hH hH₀_bi).ae_eq_eval u,
      hH₀_ito.ae_eq_eval v, hH₀_ito.ae_eq_eval u] with ω hsubv hsubu hv hu
    have hv' : hW.itoIntegral H₀ v ω = Z ω * wienerIncr u v ω k :=
      hv.trans (by simp [simpleGains_def, τ, a, min_eq_left huv, wienerIncr_apply])
    have hu' : hW.itoIntegral H₀ u ω = 0 :=
      hu.trans (by simp [simpleGains_def, τ, a, min_eq_right huv])
    have hsv : hW.itoIntegral (H - H₀) v ω =
        hW.itoIntegral H v ω - hW.itoIntegral H₀ v ω := hsubv
    have hsu : hW.itoIntegral (H - H₀) u ω =
        hW.itoIntegral H u ω - hW.itoIntegral H₀ u ω := hsubu
    linarith
  have hdiff_bi : BrownianIntegrable ℱ P (H - H₀) := hH.sub hH₀_bi
  have hsq_v : Integrable (fun p : ℝ≥0 × MultiWienerSpace κ ↦
      ((H - H₀) p.1 p.2) ^ 2) ((timeMeasure v).prod P) :=
    (hdiff_bi.memLp_timeMeasure v).integrable_sq
  have hsq_u : Integrable (fun p : ℝ≥0 × MultiWienerSpace κ ↦
      ((H - H₀) p.1 p.2) ^ 2) ((timeMeasure u).prod P) :=
    (hdiff_bi.memLp_timeMeasure u).integrable_sq
  have hIv : IntegrableOn (fun s ↦ ∫ ω, ((H - H₀) s ω) ^ 2 ∂P)
      (Set.Ioc 0 v) nnvolume := by
    rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
    exact hsq_v.integral_prod_left
  calc ∫ ω, (hW.itoIntegral H v ω - hW.itoIntegral H u ω - Z ω * wienerIncr u v ω k) ^ 2 ∂P
      = ∫ ω, (hW.itoIntegral (H - H₀) v ω - hW.itoIntegral (H - H₀) u ω) ^ 2 ∂P :=
        integral_congr_ae (hae_diff.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
    _ = (∫ p, ((H - H₀) p.1 p.2) ^ 2 ∂((timeMeasure v).prod P)) -
          ∫ p, ((H - H₀) p.1 p.2) ^ 2 ∂((timeMeasure u).prod P) :=
        hW.integral_sq_itoIntegral_sub hc hdiff_bi huv
    _ = (∫ s in Set.Ioc 0 v, ∫ ω, ((H - H₀) s ω) ^ 2 ∂P ∂nnvolume) -
          ∫ s in Set.Ioc 0 u, ∫ ω, ((H - H₀) s ω) ^ 2 ∂P ∂nnvolume := by
        rw [integral_prod _ hsq_v, integral_prod _ hsq_u,
          timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
    _ = ∫ s in Set.Ioc u v, (∫ ω, ((H - H₀) s ω) ^ 2 ∂P) ∂nnvolume := by
        have hun := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hIv.mono_set (Set.Ioc_subset_Ioc_right huv))
          (hIv.mono_set (Set.Ioc_subset_Ioc_left zero_le))
        rw [Set.Ioc_union_Ioc_eq_Ioc zero_le huv] at hun; linarith
    _ = ∫ s in Set.Ioc u v, (∫ ω, (H s ω - Z ω) ^ 2 ∂P) ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
          integral_congr_ae (.of_forall fun ω ↦ by
            simp only [Pi.sub_apply, hH₀_eval, hs, ↓reduceIte])

lemma integral_wienerIncr_eq_zero {u v : ℝ≥0} (huv : u ≤ v) (k : κ) :
    ∫ ω, wienerIncr u v ω k ∂(multiWienerMeasure κ) = 0 := by
  simpa [wienerIncr_apply] using integral_pow_two_mul_add_one_sub_multiWienerCoord k huv 0

lemma integral_wienerIncr_mul_eq [DecidableEq κ] {u v : ℝ≥0} (huv : u ≤ v) (k l : κ) :
    ∫ ω, wienerIncr u v ω k * wienerIncr u v ω l ∂(multiWienerMeasure κ) =
      if k = l then (v : ℝ) - (u : ℝ) else 0 := by
  by_cases hkl : k = l
  · subst hkl
    simpa [wienerIncr_apply, sq] using integral_pow_two_mul_sub_multiWienerCoord k huv 1
  · simp only [hkl, ↓reduceIte]
    have hind : IndepFun (fun ω ↦ wienerIncr u v ω k) (fun ω ↦ wienerIncr u v ω l)
        (multiWienerMeasure κ) :=
      (iIndepFun_sub_multiWienerCoord (κ := κ) (s := u) (t := v)).indepFun hkl
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind
      (memLp_sub_multiWienerCoord k huv 2).aestronglyMeasurable
      (memLp_sub_multiWienerCoord l huv 2).aestronglyMeasurable,
      integral_wienerIncr_eq_zero huv k, zero_mul]

lemma integral_sq_wienerIncr_mul_sub_le [DecidableEq κ] {u v : ℝ≥0} (huv : u ≤ v)
    (k l : κ) :
    ∫ ω, (wienerIncr u v ω k * wienerIncr u v ω l -
        (if k = l then (v : ℝ) - (u : ℝ) else 0)) ^ 2 ∂(multiWienerMeasure κ) ≤
      2 * ((v : ℝ) - (u : ℝ)) ^ 2 := by
  let P := multiWienerMeasure κ
  set h : ℝ := (v : ℝ) - (u : ℝ)
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    have h4 : ∫ ω, (wienerIncr u v ω k) ^ 4 ∂P = 3 * h ^ 2 := by
      have := integral_pow_two_mul_sub_multiWienerCoord k huv 2
      simpa [wienerIncr_apply, h, Nat.doubleFactorial] using by
        convert this using 1; norm_num; ring
    have h2 : ∫ ω, (wienerIncr u v ω k) ^ 2 ∂P = h := by
      simpa [wienerIncr_apply, h] using integral_pow_two_mul_sub_multiWienerCoord k huv 1
    have hint4 : Integrable (fun ω ↦ (wienerIncr u v ω k) ^ 4) P :=
      integrable_pow_even_of_memLp (m := 2) (by norm_num) (memLp_sub_multiWienerCoord k huv 4)
    have hint2 : Integrable (fun ω ↦ (2 * h) * (wienerIncr u v ω k) ^ 2) P :=
      (memLp_sub_multiWienerCoord k huv 2).integrable_sq.const_mul _
    have hrew : (fun ω ↦ (wienerIncr u v ω k * wienerIncr u v ω k - h) ^ 2) =
        fun ω ↦ ((wienerIncr u v ω k) ^ 4 - (2 * h) * (wienerIncr u v ω k) ^ 2) + h ^ 2 :=
      funext fun ω ↦ by ring
    have hsub : Integrable (fun ω ↦ (wienerIncr u v ω k) ^ 4 -
        (2 * h) * (wienerIncr u v ω k) ^ 2) P := hint4.sub hint2
    rw [hrew, integral_add hsub (integrable_const _), integral_sub hint4 hint2,
      integral_const_mul, h4, h2, integral_const, probReal_univ, one_smul]
    linarith
  · simp only [hkl, ↓reduceIte, sub_zero]
    have hrew : (fun ω ↦ (wienerIncr u v ω k * wienerIncr u v ω l) ^ 2) =
        fun ω ↦ (wienerIncr u v ω k) ^ 2 * (wienerIncr u v ω l) ^ 2 :=
      funext fun ω ↦ by ring
    rw [hrew]
    have hind0 : IndepFun (fun ω ↦ wienerIncr u v ω k) (fun ω ↦ wienerIncr u v ω l) P :=
      (iIndepFun_sub_multiWienerCoord (κ := κ) (s := u) (t := v)).indepFun hkl
    have hind : IndepFun (fun ω ↦ (wienerIncr u v ω k) ^ 2)
        (fun ω ↦ (wienerIncr u v ω l) ^ 2) P :=
      hind0.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    rw [IndepFun.integral_fun_mul_eq_mul_integral hind
      (memLp_sub_multiWienerCoord k huv 2).integrable_sq.aestronglyMeasurable
      (memLp_sub_multiWienerCoord l huv 2).integrable_sq.aestronglyMeasurable]
    have hk2 : ∫ ω, (wienerIncr u v ω k) ^ 2 ∂P = h := by
      simpa [wienerIncr_apply, h] using integral_pow_two_mul_sub_multiWienerCoord k huv 1
    have hl2 : ∫ ω, (wienerIncr u v ω l) ^ 2 ∂P = h := by
      simpa [wienerIncr_apply, h] using integral_pow_two_mul_sub_multiWienerCoord l huv 1
    rw [hk2, hl2]; nlinarith [sq_nonneg h]

end WienerIncrMoments

section ExpSchemeCore

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- One exponential step matrix $\exp(h M + \sum_k \delta_k N_k)$. -/
def expStepMat (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (h : ℝ) (δ : κ → ℝ) :
    Matrix ι ι ℝ :=
  exp (h • M + ∑ k : κ, δ k • N k)

@[simp]
lemma expStepMat_def (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (h : ℝ)
    (δ : κ → ℝ) :
    expStepMat M N h δ = exp (h • M + ∑ k : κ, δ k • N k) := rfl

/-- Dyadic Lie–Trotter exponential scheme at horizon `T`, level `n`, step `j`. -/
def expScheme (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (T : ℝ≥0) (n : ℕ) :
    ℕ → MultiWienerSpace κ → Matrix ι ι ℝ
  | 0, _ => (1 : Matrix ι ι ℝ)
  | j + 1, ω =>
      expStepMat M N ((T : ℝ) / (2 : ℝ) ^ n)
        (wienerIncr (dyadicTime T n j) (dyadicTime T n (j + 1)) ω) *
      expScheme M N T n j ω

@[simp]
lemma expScheme_zero (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (T : ℝ≥0) (n : ℕ)
    (ω : MultiWienerSpace κ) : expScheme M N T n 0 ω = 1 := rfl

@[simp]
lemma expScheme_succ (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ) (T : ℝ≥0) (n j : ℕ)
    (ω : MultiWienerSpace κ) :
    expScheme M N T n (j + 1) ω =
      expStepMat M N ((T : ℝ) / (2 : ℝ) ^ n)
        (wienerIncr (dyadicTime T n j) (dyadicTime T n (j + 1)) ω) *
      expScheme M N T n j ω := rfl

/-- Pathwise $\ell^2$ operator growth bound for `expScheme` from a one-step growth bound. -/
lemma dotProduct_expScheme_mulVec_le (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    {r : ℝ}
    (hgrowth : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v) ≤
        Real.exp (r * h) * dotProduct v v)
    (T : ℝ≥0) (n : ℕ) {j : ℕ} (hj : j ≤ 2 ^ n) (ω : MultiWienerSpace κ)
    (v : ι → ℝ) :
    dotProduct ((expScheme M N T n j ω).mulVec v) ((expScheme M N T n j ω).mulVec v) ≤
      Real.exp (r * (dyadicTime T n j : ℝ)) * dotProduct v v := by
  induction j with
  | zero => simp
  | succ m ih =>
    have hm : m < 2 ^ n := Nat.lt_of_succ_le hj
    have hstep := hgrowth (h := (T : ℝ) / (2 : ℝ) ^ n) (by positivity)
      (wienerIncr (dyadicTime T n m) (dyadicTime T n (m + 1)) ω)
      ((expScheme M N T n m ω).mulVec v)
    rw [expScheme_succ, ← Matrix.mulVec_mulVec]
    refine hstep.trans ?_
    calc Real.exp (r * ((T : ℝ) / (2 : ℝ) ^ n)) *
            dotProduct ((expScheme M N T n m ω).mulVec v) ((expScheme M N T n m ω).mulVec v)
        ≤ Real.exp (r * ((T : ℝ) / (2 : ℝ) ^ n)) *
            (Real.exp (r * (dyadicTime T n m : ℝ)) * dotProduct v v) :=
          mul_le_mul_of_nonneg_left (ih hm.le) (Real.exp_pos _).le
      _ = Real.exp (r * (dyadicTime T n (m + 1) : ℝ)) * dotProduct v v := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2; rw [← dyadicTime_step T n m hm]; ring

/-- Deterministic Frobenius bound for `expScheme M N T n j ω` uniform in `(n, j, ω)`. -/
lemma frobNormSq_expScheme_le (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    {r : ℝ} (hr : 0 ≤ r)
    (hgrowth : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v) ≤
        Real.exp (r * h) * dotProduct v v)
    (T : ℝ≥0) (n : ℕ) {j : ℕ} (hj : j ≤ 2 ^ n) (ω : MultiWienerSpace κ) :
    frobNormSq (expScheme M N T n j ω) ≤ (Fintype.card ι : ℝ) * Real.exp (r * (T : ℝ)) := by
  refine frobNormSq_le_of_mulVec_le fun v ↦
    (dotProduct_expScheme_mulVec_le M N hgrowth T n hj ω v).trans ?_
  have hle : (dyadicTime T n j : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr (dyadicTime_le T n j)
  have hv_nn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hr)) hv_nn

lemma frobNormSq_expStepMat_sub_taylor2_le (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    {r : ℝ} (hr : 0 ≤ r)
    (hgrowth : ∀ {h : ℝ}, 0 ≤ h → ∀ δ : κ → ℝ, ∀ v : ι → ℝ,
      dotProduct ((expStepMat M N h δ).mulVec v) ((expStepMat M N h δ).mulVec v) ≤
        Real.exp (r * h) * dotProduct v v)
    {h : ℝ} (hh : 0 ≤ h) (δ : κ → ℝ) :
    frobNormSq (expStepMat M N h δ - expTaylorPoly (h • M + ∑ k : κ, δ k • N k) 2) ≤
      ((Fintype.card ι : ℝ) * Real.exp (r * h) / 4) *
        (frobNormSq (h • M + ∑ k : κ, δ k • N k)) ^ 3 := by
  have h1 := frobNormSq_exp_sub_expTaylorPoly_le (A := h • M + ∑ k : κ, δ k • N k)
    (M := (Fintype.card ι : ℝ) * Real.exp (r * h)) 2 fun s hs ↦ by
    have hsmul : s • (h • M + ∑ k : κ, δ k • N k) =
        (s * h) • M + ∑ k : κ, (s * δ k) • N k := by
      rw [smul_add, Finset.smul_sum, smul_smul]; simp_rw [smul_smul]
    rw [hsmul]
    refine (frobNormSq_le_of_mulVec_le fun v ↦
      hgrowth (mul_nonneg hs.1 hh) (fun k ↦ s * δ k) v).trans ?_
    have hle : r * (s * h) ≤ r * h := mul_le_mul_of_nonneg_left (by nlinarith [hs.2]) hr
    gcongr
  rw [expStepMat_def]
  convert h1 using 1
  norm_num [Nat.factorial]

lemma stronglyMeasurable_expStepMat_wienerIncr (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (h : ℝ) {u v : ℝ≥0} (huv : u ≤ v) (a b : ι) :
    StronglyMeasurable[multiWienerFiltration κ v]
      (fun ω ↦ expStepMat M N h (wienerIncr u v ω) a b) := by
  have hcont_entry : Continuous (fun δ : κ → ℝ ↦ expStepMat M N h δ a b) := by
    have hmat : Continuous (fun δ : κ → ℝ ↦ h • M + ∑ k : κ, δ k • N k) := by fun_prop
    exact ((continuous_apply b).comp ((continuous_apply a).comp
      (NormedSpace.exp_continuous (𝔸 := Matrix ι ι ℝ)))).comp hmat
  have hmeas_incr : Measurable[multiWienerFiltration κ v] (fun ω ↦ wienerIncr u v ω) := by
    refine @Measurable.of_eval (MultiWienerSpace κ) κ (fun _ ↦ ℝ)
      (multiWienerFiltration κ v) (fun _ ↦ inferInstance) _ fun k ↦ ?_
    exact (adapted_multiWienerCoord k v).sub
      ((adapted_multiWienerCoord k u).mono ((multiWienerFiltration κ).mono huv) le_rfl)
  exact (hcont_entry.measurable.comp hmeas_incr).stronglyMeasurable

lemma stronglyMeasurable_expScheme (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (T : ℝ≥0) (n : ℕ) : ∀ j : ℕ, ∀ a b : ι,
    StronglyMeasurable[multiWienerFiltration κ (dyadicTime T n j)]
      (fun ω ↦ expScheme M N T n j ω a b)
  | 0, _, _ => stronglyMeasurable_const
  | j + 1, a, b => by
    have hle : dyadicTime T n j ≤ dyadicTime T n (j + 1) :=
      dyadicTime_mono T n (Nat.le_succ j)
    have hrew : (fun ω ↦ expScheme M N T n (j + 1) ω a b) = fun ω ↦ ∑ c : ι,
        expStepMat M N ((T : ℝ) / (2 : ℝ) ^ n)
          (wienerIncr (dyadicTime T n j) (dyadicTime T n (j + 1)) ω) a c *
        expScheme M N T n j ω c b := by
      ext ω; simp [expScheme_succ, Matrix.mul_apply]
    rw [hrew]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun c _ ↦
      (stronglyMeasurable_expStepMat_wienerIncr M N _ hle a c).fun_mul
        ((stronglyMeasurable_expScheme M N T n j c b).mono ((multiWienerFiltration κ).mono hle))

omit [DecidableEq ι] in
lemma integral_frobNormSq_stepGen_cube_le (M : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u v : ℝ≥0}, u ≤ v → v ≤ T →
      Integrable (fun ω ↦ (frobNormSq (((v : ℝ) - (u : ℝ)) • M +
          ∑ k : κ, wienerIncr u v ω k • N k)) ^ 3) (multiWienerMeasure κ) ∧
      ∫ ω, (frobNormSq (((v : ℝ) - (u : ℝ)) • M +
          ∑ k : κ, wienerIncr u v ω k • N k)) ^ 3 ∂(multiWienerMeasure κ) ≤
        C * ((v : ℝ) - (u : ℝ)) ^ 3 := by
  let P := multiWienerMeasure κ
  let CN : ℝ := ∑ k : κ, (frobNormSq (N k)) ^ 3
  have hCN_nn : 0 ≤ CN := Finset.sum_nonneg fun k _ ↦ pow_nonneg (frobNormSq_nonneg _) 3
  let C : ℝ := 32 * (T : ℝ) ^ 3 * (frobNormSq M) ^ 3 +
    480 * (Fintype.card κ : ℝ) ^ 5 * CN
  have hC_nn : 0 ≤ C := by have := frobNormSq_nonneg M; positivity
  refine ⟨C, hC_nn, fun {u v} huv hvT ↦ ?_⟩
  set h : ℝ := (v : ℝ) - (u : ℝ)
  have hh_nn : 0 ≤ h := sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv)
  have hh_le_T : h ≤ (T : ℝ) := by
    have : (v : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hvT
    have : (0 : ℝ) ≤ (u : ℝ) := u.coe_nonneg; linarith
  have hdom_pw (ω : MultiWienerSpace κ) :
      (frobNormSq (h • M + ∑ k : κ, wienerIncr u v ω k • N k)) ^ 3 ≤
        32 * h ^ 6 * (frobNormSq M) ^ 3 +
        32 * (Fintype.card κ : ℝ) ^ 5 *
          ∑ k : κ, (wienerIncr u v ω k) ^ 6 * (frobNormSq (N k)) ^ 3 := by
    have hsum_frob := frobNormSq_finset_sum_smul_le (wienerIncr u v ω) N
    have hstep1 : frobNormSq (h • M + ∑ k : κ, wienerIncr u v ω k • N k) ≤
        2 * h ^ 2 * frobNormSq M +
        2 * (Fintype.card κ : ℝ) * ∑ k : κ, (wienerIncr u v ω k) ^ 2 * frobNormSq (N k) := by
      have hadd := frobNormSq_add_le (h • M) (∑ k : κ, wienerIncr u v ω k • N k)
      rw [frobNormSq_smul] at hadd; linarith
    have hcube2 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) :=
      fun a b ha hb ↦ by nlinarith [sq_nonneg (a - b)]
    have hA_nn : 0 ≤ 2 * h ^ 2 * frobNormSq M := by have := frobNormSq_nonneg M; positivity
    have hB_nn : 0 ≤ 2 * (Fintype.card κ : ℝ) *
        ∑ k : κ, (wienerIncr u v ω k) ^ 2 * frobNormSq (N k) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (sq_nonneg _) (frobNormSq_nonneg _))
    have hcube_sum := cube_finset_sum_le Finset.univ
      (f := fun k : κ ↦ (wienerIncr u v ω k) ^ 2 * frobNormSq (N k))
      (fun k _ ↦ mul_nonneg (sq_nonneg _) (frobNormSq_nonneg _))
    simp only [Finset.card_univ] at hcube_sum
    have hpow3 : (frobNormSq (h • M + ∑ k : κ, wienerIncr u v ω k • N k)) ^ 3 ≤
        4 * ((2 * h ^ 2 * frobNormSq M) ^ 3 +
          (2 * (Fintype.card κ : ℝ) *
            ∑ k : κ, (wienerIncr u v ω k) ^ 2 * frobNormSq (N k)) ^ 3) :=
      (pow_le_pow_left₀ (frobNormSq_nonneg _) hstep1 3).trans (hcube2 _ _ hA_nn hB_nn)
    refine hpow3.trans ?_
    have hmul_pow : (2 * (Fintype.card κ : ℝ) *
        ∑ k : κ, (wienerIncr u v ω k) ^ 2 * frobNormSq (N k)) ^ 3 ≤
        8 * (Fintype.card κ : ℝ) ^ 5 *
          ∑ k : κ, (wienerIncr u v ω k) ^ 6 * (frobNormSq (N k)) ^ 3 := by
      calc (2 * (Fintype.card κ : ℝ) *
              ∑ k : κ, (wienerIncr u v ω k) ^ 2 * frobNormSq (N k)) ^ 3
          = 8 * (Fintype.card κ : ℝ) ^ 3 *
              (∑ k : κ, (wienerIncr u v ω k) ^ 2 * frobNormSq (N k)) ^ 3 := by ring
        _ ≤ 8 * (Fintype.card κ : ℝ) ^ 3 * ((Fintype.card κ : ℝ) ^ 2 *
              ∑ k : κ, ((wienerIncr u v ω k) ^ 2 * frobNormSq (N k)) ^ 3) :=
            mul_le_mul_of_nonneg_left hcube_sum (by positivity)
        _ = 8 * (Fintype.card κ : ℝ) ^ 5 *
              ∑ k : κ, (wienerIncr u v ω k) ^ 6 * (frobNormSq (N k)) ^ 3 := by
            rw [← mul_assoc]; congr 1
            · ring
            · exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hint6 (k : κ) : Integrable (fun ω ↦ (wienerIncr u v ω k) ^ 6) P :=
    integrable_pow_even_of_memLp (m := 3) (by norm_num) (memLp_sub_multiWienerCoord k huv 6)
  have hint_dom : Integrable (fun ω ↦
      32 * h ^ 6 * (frobNormSq M) ^ 3 +
      32 * (Fintype.card κ : ℝ) ^ 5 *
        ∑ k : κ, (wienerIncr u v ω k) ^ 6 * (frobNormSq (N k)) ^ 3) P :=
    (integrable_const _).fun_add ((integrable_finsetSum Finset.univ fun k _ ↦
      (hint6 k).mul_const _).const_mul _)
  have hmeas_lhs : AEStronglyMeasurable (fun ω ↦
      (frobNormSq (h • M + ∑ k : κ, wienerIncr u v ω k • N k)) ^ 3) P := by
    have : (fun ω : MultiWienerSpace κ ↦
        (frobNormSq (h • M + ∑ k : κ, wienerIncr u v ω k • N k)) ^ 3) =
      fun ω ↦ (∑ a : ι, ∑ b : ι,
        (h * M a b + ∑ k : κ, wienerIncr u v ω k * N k a b) ^ 2) ^ 3 :=
      funext fun ω ↦ by simp [frobNormSq_apply, Matrix.sum_apply, Matrix.smul_apply]
    rw [this]
    have hincr (k : κ) : AEStronglyMeasurable (fun ω : MultiWienerSpace κ ↦ wienerIncr u v ω k) P :=
      (memLp_sub_multiWienerCoord k huv 2).aestronglyMeasurable
    exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ ↦
        (aestronglyMeasurable_const.add
          (Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
            (hincr k).mul aestronglyMeasurable_const)).pow 2).pow 3
  have hint_lhs : Integrable (fun ω ↦
      (frobNormSq (h • M + ∑ k : κ, wienerIncr u v ω k • N k)) ^ 3) P :=
    hint_dom.mono' hmeas_lhs (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (frobNormSq_nonneg _) 3)]; exact hdom_pw ω)
  refine ⟨hint_lhs, ?_⟩
  have h6 (k : κ) : ∫ ω, (wienerIncr u v ω k) ^ 6 ∂P = 15 * h ^ 3 := by
    have := integral_pow_two_mul_sub_multiWienerCoord k huv 3
    simpa [wienerIncr_apply, h, Nat.doubleFactorial] using by
      convert this using 1; norm_num; ring
  calc ∫ ω, (frobNormSq (h • M + ∑ k : κ, wienerIncr u v ω k • N k)) ^ 3 ∂P
      ≤ ∫ ω, (32 * h ^ 6 * (frobNormSq M) ^ 3 +
          32 * (Fintype.card κ : ℝ) ^ 5 *
            ∑ k : κ, (wienerIncr u v ω k) ^ 6 * (frobNormSq (N k)) ^ 3) ∂P :=
        integral_mono_ae hint_lhs hint_dom (.of_forall hdom_pw)
    _ = 32 * h ^ 6 * (frobNormSq M) ^ 3 +
        32 * (Fintype.card κ : ℝ) ^ 5 *
          ∑ k : κ, (15 * h ^ 3) * (frobNormSq (N k)) ^ 3 := by
        rw [integral_add (integrable_const _) ((integrable_finsetSum Finset.univ fun k _ ↦
            (hint6 k).mul_const _).const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul,
          integral_finsetSum Finset.univ fun k _ ↦ (hint6 k).mul_const _]
        congr 2; exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_mul_const, h6 k]
    _ ≤ C * h ^ 3 := by
        have hh6 : h ^ 6 ≤ (T : ℝ) ^ 3 * h ^ 3 := by
          have : h ^ 3 ≤ (T : ℝ) ^ 3 := pow_le_pow_left₀ hh_nn hh_le_T 3
          nlinarith [pow_nonneg hh_nn 3]
        have hM3 : 0 ≤ (frobNormSq M) ^ 3 := pow_nonneg (frobNormSq_nonneg M) 3
        have hsum_eq : ∑ k : κ, (15 * h ^ 3) * (frobNormSq (N k)) ^ 3 = 15 * h ^ 3 * CN := by
          simp only [CN, Finset.mul_sum]
        rw [hsum_eq]; dsimp only [C]; nlinarith

lemma stronglyMeasurable_mul_linearMatrixSDE (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (A : Matrix ι ι ℝ) (u : ℝ≥0) (a b : ι) :
    StronglyMeasurable[multiWienerFiltration κ u]
      (fun ω ↦ (A * linearMatrixSDE D N u ω) a b) := by
  have : (fun ω ↦ (A * linearMatrixSDE D N u ω) a b) =
      fun ω ↦ ∑ c : ι, A a c * linearMatrixSDE D N u ω c b := by
    ext ω; simp [Matrix.mul_apply]
  rw [this]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun c _ ↦
    ((isStronglyPredictable_linearMatrixSDE D N c b).stronglyAdapted u).const_mul _

lemma memLp_mul_linearMatrixSDE (D : Matrix ι ι ℝ) (N : κ → Matrix ι ι ℝ)
    (A : Matrix ι ι ℝ) {u : ℝ≥0}
    (hY : ∀ c b : ι, MemLp (fun ω ↦ linearMatrixSDE D N u ω c b) 2 (multiWienerMeasure κ))
    (a b : ι) :
    MemLp (fun ω ↦ (A * linearMatrixSDE D N u ω) a b) 2 (multiWienerMeasure κ) := by
  have : (fun ω ↦ (A * linearMatrixSDE D N u ω) a b) =
      fun ω ↦ ∑ c : ι, A a c * linearMatrixSDE D N u ω c b := by
    ext ω; simp [Matrix.mul_apply]
  rw [this]
  exact memLp_finsetSum Finset.univ fun c _ ↦ (hY c b).const_mul _

lemma integral_Ioc_mul_linearMatrixSDE_sub_bounds (D : Matrix ι ι ℝ)
    (N : κ → Matrix ι ι ℝ) (A0 : Matrix ι ι ℝ) {T : ℝ≥0} {Cinc : ℝ}
    (hY : ∀ s ≤ T, ∀ a b : ι,
      MemLp (fun ω ↦ linearMatrixSDE D N s ω a b) 2 (multiWienerMeasure κ))
    (hCinc : ∀ {u v : ℝ≥0}, u ≤ v → v ≤ T →
      ∫ ω, frobNormSq (linearMatrixSDE D N v ω - linearMatrixSDE D N u ω)
        ∂(multiWienerMeasure κ) ≤ Cinc * ((v : ℝ) - (u : ℝ)))
    {u v : ℝ≥0} (huv : u ≤ v) (hvT : v ≤ T) :
    (∑ a : ι, ∑ b : ι, ∫ s in Set.Ioc u v,
        ∫ ω, ((A0 * (linearMatrixSDE D N s ω - linearMatrixSDE D N u ω)) a b) ^ 2
          ∂(multiWienerMeasure κ) ∂nnvolume ≤
      frobNormSq A0 * Cinc * ((v : ℝ) - (u : ℝ)) ^ 2) ∧
    (∫ ω, frobNormSq (Matrix.of fun a b ↦
        ∫ s in Set.Ioc u v, (A0 * (linearMatrixSDE D N s ω - linearMatrixSDE D N u ω)) a b
          ∂nnvolume) ∂(multiWienerMeasure κ) ≤
      frobNormSq A0 * Cinc * ((v : ℝ) - (u : ℝ)) ^ 3) := by
  let P := multiWienerMeasure κ
  let ℱ := multiWienerFiltration κ
  let Y := linearMatrixSDE D N
  set h : ℝ := (v : ℝ) - (u : ℝ)
  have hh_nn : 0 ≤ h := sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv)
  have hvol : nnvolume.real (Set.Ioc u v) = h := by
    rw [Measure.real, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub huv]
  let τ : ℕ → ℝ≥0 := fun m ↦ if m = 0 then u else v
  let H₀ (a b : ι) : ℝ≥0 → MultiWienerSpace κ → ℝ :=
    simpleHolding τ 1 (fun _ ω ↦ (A0 * Y u ω) a b)
  have hH₀_bi (a b : ι) : BrownianIntegrable ℱ P (H₀ a b) :=
    brownianIntegrable_simpleHolding
      (fun j hj ↦ by
        have hj0 : j = 0 := Nat.lt_one_iff.mp hj; subst hj0
        simpa [τ] using stronglyMeasurable_mul_linearMatrixSDE D N A0 u a b)
      (fun _ _ ↦ memLp_mul_linearMatrixSDE D N A0 (hY u (huv.trans hvT)) a b)
  have hH_bi (a b : ι) : BrownianIntegrable ℱ P
      (fun s ω ↦ (A0 * Y s ω) a b - H₀ a b s ω) :=
    (brownianIntegrable_mul_linearMatrixSDE D N A0 a b).sub (hH₀_bi a b)
  have hH_eq (a b : ι) {s : ℝ≥0} (hs : s ∈ Set.Ioc u v) (ω : MultiWienerSpace κ) :
      (A0 * Y s ω) a b - H₀ a b s ω = (A0 * (Y s ω - Y u ω)) a b := by
    have : H₀ a b s ω = (A0 * Y u ω) a b := by
      simp [H₀, simpleHolding_def, τ, Set.indicator, hs.1, hs.2]
    rw [this]; simp [mul_sub]
  have hsq_v (a b : ι) : Integrable (fun p : ℝ≥0 × MultiWienerSpace κ ↦
      ((A0 * Y p.1 p.2) a b - H₀ a b p.1 p.2) ^ 2) ((timeMeasure v).prod P) :=
    ((hH_bi a b).memLp_timeMeasure v).integrable_sq
  have hIoc_int (a b : ι) : IntegrableOn
      (fun s ↦ ∫ ω, ((A0 * (Y s ω - Y u ω)) a b) ^ 2 ∂P) (Set.Ioc u v) nnvolume := by
    have hIv : IntegrableOn (fun s ↦ ∫ ω, ((A0 * Y s ω) a b - H₀ a b s ω) ^ 2 ∂P)
        (Set.Ioc 0 v) nnvolume := by
      rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
      exact (hsq_v a b).integral_prod_left
    exact (hIv.mono_set (Set.Ioc_subset_Ioc_left zero_le)).congr_fun
      (fun s hs ↦ integral_congr_ae (.of_forall fun ω ↦ by
        dsimp only; exact congrArg (· ^ 2) (hH_eq a b hs ω)))
      measurableSet_Ioc
  have hpart1 : ∑ a : ι, ∑ b : ι, ∫ s in Set.Ioc u v,
        ∫ ω, ((A0 * (Y s ω - Y u ω)) a b) ^ 2 ∂P ∂nnvolume ≤
      frobNormSq A0 * Cinc * h ^ 2 := by
    have hswap : ∑ a : ι, ∑ b : ι, ∫ s in Set.Ioc u v,
          ∫ ω, ((A0 * (Y s ω - Y u ω)) a b) ^ 2 ∂P ∂nnvolume =
        ∫ s in Set.Ioc u v, (∑ a : ι, ∑ b : ι,
          ∫ ω, ((A0 * (Y s ω - Y u ω)) a b) ^ 2 ∂P) ∂nnvolume := by
      have hinner_swap (a : ι) :
          ∑ b : ι, ∫ s in Set.Ioc u v, ∫ ω, ((A0 * (Y s ω - Y u ω)) a b) ^ 2 ∂P ∂nnvolume =
            ∫ s in Set.Ioc u v, ∑ b : ι,
              ∫ ω, ((A0 * (Y s ω - Y u ω)) a b) ^ 2 ∂P ∂nnvolume :=
        (integral_finsetSum Finset.univ fun b _ ↦ hIoc_int a b).symm
      simp_rw [hinner_swap]
      exact (integral_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b _ ↦ hIoc_int a b).symm
    rw [hswap]
    have hinner (s : ℝ≥0) (hs : s ∈ Set.Ioc u v) :
        ∑ a : ι, ∑ b : ι, ∫ ω, ((A0 * (Y s ω - Y u ω)) a b) ^ 2 ∂P ≤
          frobNormSq A0 * Cinc * h := by
      have hus : u ≤ s := hs.1.le
      have hsT : s ≤ T := hs.2.trans hvT
      have hlp_diff (a b : ι) : MemLp (fun ω ↦ (Y s ω - Y u ω) a b) 2 P :=
        (hY s hsT a b).sub (hY u (huv.trans hvT) a b)
      have hlp_mul (a b : ι) : MemLp (fun ω ↦ (A0 * (Y s ω - Y u ω)) a b) 2 P := by
        have : (fun ω ↦ (A0 * (Y s ω - Y u ω)) a b) =
            fun ω ↦ ∑ c : ι, A0 a c * (Y s ω - Y u ω) c b := by
          ext ω; simp [Matrix.mul_apply]
        rw [this]; exact memLp_finsetSum Finset.univ fun c _ ↦ (hlp_diff c b).const_mul _
      rw [← integral_frobNormSq_eq_sum hlp_mul]
      have hdiff_int : Integrable (fun ω ↦ frobNormSq (Y s ω - Y u ω)) P := by
        simp_rw [frobNormSq_apply]
        exact integrable_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun b _ ↦ (hlp_diff a b).integrable_sq
      have hmul_int : Integrable (fun ω ↦ frobNormSq (A0 * (Y s ω - Y u ω))) P := by
        simp_rw [frobNormSq_apply]
        exact integrable_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun b _ ↦ (hlp_mul a b).integrable_sq
      have hle_s : (s : ℝ) - (u : ℝ) ≤ h := by
        have : (s : ℝ) ≤ (v : ℝ) := NNReal.coe_le_coe.mpr hs.2; linarith
      have hCinc_nn : 0 ≤ Cinc * ((s : ℝ) - (u : ℝ)) :=
        (integral_nonneg fun _ ↦ frobNormSq_nonneg _).trans (hCinc hus hsT)
      have hCinc_ge0 : 0 ≤ Cinc := by
        have hpos : 0 < (s : ℝ) - (u : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hs.1)
        exact nonneg_of_mul_nonneg_left hCinc_nn hpos
      calc ∫ ω, frobNormSq (A0 * (Y s ω - Y u ω)) ∂P
          ≤ ∫ ω, frobNormSq A0 * frobNormSq (Y s ω - Y u ω) ∂P :=
            integral_mono_ae hmul_int (hdiff_int.const_mul _)
              (.of_forall fun ω ↦ frobNormSq_mul_le A0 (Y s ω - Y u ω))
        _ = frobNormSq A0 * ∫ ω, frobNormSq (Y s ω - Y u ω) ∂P := integral_const_mul _ _
        _ ≤ frobNormSq A0 * (Cinc * ((s : ℝ) - (u : ℝ))) :=
            mul_le_mul_of_nonneg_left (hCinc hus hsT) (frobNormSq_nonneg A0)
        _ ≤ frobNormSq A0 * Cinc * h := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hle_s hCinc_ge0) (frobNormSq_nonneg A0)
    calc ∫ s in Set.Ioc u v, (∑ a : ι, ∑ b : ι,
            ∫ ω, ((A0 * (Y s ω - Y u ω)) a b) ^ 2 ∂P) ∂nnvolume
        ≤ ∫ _s in Set.Ioc u v, (frobNormSq A0 * Cinc * h) ∂nnvolume :=
          setIntegral_mono_on (integrable_finsetSum Finset.univ fun a _ ↦
            integrable_finsetSum Finset.univ fun b _ ↦ hIoc_int a b)
            (integrableOn_const (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
            measurableSet_Ioc hinner
      _ = frobNormSq A0 * Cinc * h ^ 2 := by rw [setIntegral_const, smul_eq_mul, hvol]; ring
  refine ⟨hpart1, ?_⟩
  let W (ω : MultiWienerSpace κ) : Matrix ι ι ℝ :=
    Matrix.of fun a b ↦ ∫ s in Set.Ioc u v, (A0 * (Y s ω - Y u ω)) a b ∂nnvolume
  have hW_lp (a b : ι) : MemLp (fun ω ↦ W ω a b) 2 P := by
    have hbi_A0 := brownianIntegrable_mul_linearMatrixSDE D N A0 a b
    have hIoc_lp : MemLp (fun ω ↦ ∫ s in Set.Ioc u v, (A0 * Y s ω) a b ∂nnvolume) 2 P := by
      refine ((memLp_and_integral_sq_integral_Ioc_le hbi_A0 v).1.sub
        (memLp_and_integral_sq_integral_Ioc_le hbi_A0 u).1).ae_eq ?_
      filter_upwards [ae_integrableOn_and_continuous_integral_Ioc hbi_A0] with ω hint
      have hun := setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        ((hint.1 v).mono_set (Set.Ioc_subset_Ioc_right huv))
        ((hint.1 v).mono_set (Set.Ioc_subset_Ioc_left zero_le))
      rw [Set.Ioc_union_Ioc_eq_Ioc zero_le huv] at hun
      dsimp only [Pi.sub_apply]; linarith
    have hAu_lp : MemLp (fun ω ↦ h * (A0 * Y u ω) a b) 2 P :=
      (memLp_mul_linearMatrixSDE D N A0 (hY u (huv.trans hvT)) a b).const_mul h
    refine (hIoc_lp.sub hAu_lp).ae_eq ?_
    filter_upwards [ae_integrableOn_and_continuous_integral_Ioc hbi_A0] with ω hint
    have hsub : (fun s ↦ (A0 * (Y s ω - Y u ω)) a b) =
        fun s ↦ (A0 * Y s ω) a b - (A0 * Y u ω) a b := funext fun s ↦ by simp [mul_sub]
    change _ = ∫ s in Set.Ioc u v, (A0 * (Y s ω - Y u ω)) a b ∂nnvolume
    rw [hsub, integral_sub ((hint.1 v).mono_set (Set.Ioc_subset_Ioc_left zero_le))
        (integrableOn_const (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)),
      setIntegral_const, smul_eq_mul, hvol]
    rfl
  have hentry (a b : ι) :
      ∫ ω, (W ω a b) ^ 2 ∂P ≤
        h * ∫ s in Set.Ioc u v, ∫ ω, ((A0 * (Y s ω - Y u ω)) a b) ^ 2 ∂P ∂nnvolume := by
    have hind : Integrable (fun p : ℝ≥0 × MultiWienerSpace κ ↦
        (Set.Ioc u v).indicator (fun s ↦ ((A0 * Y s p.2) a b - H₀ a b s p.2) ^ 2) p.1)
        ((timeMeasure v).prod P) :=
      (hsq_v a b).indicator (measurableSet_Ioc.preimage measurable_fst)
    have hprod_eq :
        ∫ ω, (∫ s in Set.Ioc u v, ((A0 * (Y s ω - Y u ω)) a b) ^ 2 ∂nnvolume) ∂P =
        ∫ s in Set.Ioc u v, ∫ ω, ((A0 * (Y s ω - Y u ω)) a b) ^ 2 ∂P ∂nnvolume := by
      have hsymm := integral_prod_symm _ hind
      have hdir := integral_prod _ hind
      have hl : ∫ ω, (∫ s, (Set.Ioc u v).indicator
            (fun r ↦ ((A0 * Y r ω) a b - H₀ a b r ω) ^ 2) s ∂timeMeasure v) ∂P =
          ∫ ω, (∫ s in Set.Ioc u v, ((A0 * (Y s ω - Y u ω)) a b) ^ 2 ∂nnvolume) ∂P := by
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only
        rw [timeMeasure_eq_nnvolume_restrict, setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left zero_le)]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
          congrArg (· ^ 2) (hH_eq a b hs ω)
      have hr : ∫ s, (∫ ω, (Set.Ioc u v).indicator
            (fun r ↦ ((A0 * Y r ω) a b - H₀ a b r ω) ^ 2) s ∂P) ∂timeMeasure v =
          ∫ s in Set.Ioc u v, ∫ ω, ((A0 * (Y s ω - Y u ω)) a b) ^ 2 ∂P ∂nnvolume := by
        have hrew_s : (fun s ↦ ∫ ω, (Set.Ioc u v).indicator
              (fun r ↦ ((A0 * Y r ω) a b - H₀ a b r ω) ^ 2) s ∂P) =
            (Set.Ioc u v).indicator
              (fun s ↦ ∫ ω, ((A0 * (Y s ω - Y u ω)) a b) ^ 2 ∂P) := by
          ext s; by_cases hs : s ∈ Set.Ioc u v
          · simp only [Set.indicator_of_mem hs]
            exact integral_congr_ae (.of_forall fun ω ↦ by
              dsimp only; exact congrArg (· ^ 2) (hH_eq a b hs ω))
          · simp [Set.indicator_of_notMem hs]
        rw [timeMeasure_eq_nnvolume_restrict, hrew_s, setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left zero_le)]
      linarith
    have hint_rhs : Integrable (fun ω ↦
        ∫ s in Set.Ioc u v, ((A0 * (Y s ω - Y u ω)) a b) ^ 2 ∂nnvolume) P :=
      hind.integral_prod_right.congr (.of_forall fun ω ↦ by
        dsimp only
        rw [timeMeasure_eq_nnvolume_restrict, setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_left zero_le)]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
          congrArg (· ^ 2) (hH_eq a b hs ω))
    have hae_cs : ∀ᵐ ω ∂P, (W ω a b) ^ 2 ≤
        h * ∫ s in Set.Ioc u v, ((A0 * (Y s ω - Y u ω)) a b) ^ 2 ∂nnvolume := by
      filter_upwards [(hsq_v a b).prod_left_ae,
        (((hH_bi a b).memLp_timeMeasure v).integrable one_le_two).prod_left_ae] with ω hsq hm
      have hm_on : IntegrableOn (fun s ↦ (A0 * Y s ω) a b - H₀ a b s ω)
          (Set.Ioc 0 v) nnvolume := by
        rwa [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
      have hsq_on : IntegrableOn (fun s ↦ ((A0 * Y s ω) a b - H₀ a b s ω) ^ 2)
          (Set.Ioc 0 v) nnvolume := by
        rwa [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
      have hmem : MemLp (fun s ↦ (A0 * (Y s ω - Y u ω)) a b) 2
          (nnvolume.restrict (Set.Ioc u v)) := by
        have hsm_Ioc : AEStronglyMeasurable (fun s ↦ (A0 * (Y s ω - Y u ω)) a b)
            (nnvolume.restrict (Set.Ioc u v)) :=
          (hm_on.mono_set (Set.Ioc_subset_Ioc_left zero_le)).aestronglyMeasurable.congr
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hH_eq a b hs ω)
        refine (memLp_two_iff_integrable_sq hsm_Ioc).mpr ?_
        exact (hsq_on.mono_set (Set.Ioc_subset_Ioc_left zero_le)).congr_fun
          (fun s hs ↦ by dsimp only; exact congrArg (· ^ 2) (hH_eq a b hs ω)) measurableSet_Ioc
      exact sq_setIntegral_Ioc_le huv hmem
    calc ∫ ω, (W ω a b) ^ 2 ∂P
        ≤ ∫ ω, h * ∫ s in Set.Ioc u v, ((A0 * (Y s ω - Y u ω)) a b) ^ 2 ∂nnvolume ∂P :=
          integral_mono_ae (hW_lp a b).integrable_sq (hint_rhs.const_mul h) hae_cs
      _ = h * ∫ s in Set.Ioc u v, ∫ ω, ((A0 * (Y s ω - Y u ω)) a b) ^ 2 ∂P ∂nnvolume := by
          rw [integral_const_mul, hprod_eq]
  change ∫ ω, frobNormSq (W ω) ∂P ≤ _
  rw [integral_frobNormSq_eq_sum hW_lp]
  calc ∑ a : ι, ∑ b : ι, ∫ ω, (W ω a b) ^ 2 ∂P
      ≤ ∑ a : ι, ∑ b : ι, h * ∫ s in Set.Ioc u v,
          ∫ ω, ((A0 * (Y s ω - Y u ω)) a b) ^ 2 ∂P ∂nnvolume :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hentry a b
    _ = h * ∑ a : ι, ∑ b : ι, ∫ s in Set.Ioc u v,
          ∫ ω, ((A0 * (Y s ω - Y u ω)) a b) ^ 2 ∂P ∂nnvolume := by
        simp only [← Finset.mul_sum]
    _ ≤ h * (frobNormSq A0 * Cinc * h ^ 2) := mul_le_mul_of_nonneg_left hpart1 hh_nn
    _ = frobNormSq A0 * Cinc * h ^ 3 := by ring

end ExpSchemeCore

end ProbabilityTheory
