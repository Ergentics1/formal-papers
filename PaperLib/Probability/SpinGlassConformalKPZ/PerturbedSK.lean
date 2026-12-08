module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiFunctional
public import PaperLib.Probability.SpinGlassConformalKPZ.CavityBridge

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Perturbed Sherrington–Kirkpatrick Model and Finite-Volume Free-Energy Comparison

Defines the multi-spin Gaussian perturbation (`PertSpinIdx`, `pertTermField`, `pertHamiltonian`)
at amplitude `pertScale N = N ^ (3 / 8)` and uniform weights `u ∈ [1, 2]`, computes the exact
covariance of `pertTermField` (`covariance_pertTermField`), proves the free-energy comparison
`0 ≤ pertQuenchedFreeEnergy N β h - skQuenchedFreeEnergy N β h ≤ (2 / 3) * N ^ (-1 / 4)`
(`pertQuenchedFreeEnergy_sub_bounds`), and establishes the analogous `(N + m)`-spin extended
log-partition comparison (`pertExt_sub_sk_bounds`).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology

namespace ProbabilityTheory

section PerturbedSKDefs

/-- Finite multi-spin perturbation index `(p, α)` with `p : Fin P` and
`α : Fin (p.1 + 1) → Fin N`. -/
abbrev PertSpinIdx (N P : ℕ) : Type := Σ p : Fin P, (Fin (p.1 + 1) → Fin N)

/-- Independent standard Gaussian law on multi-spin perturbation couplings. -/
noncomputable def pertCouplingMeasure (N P : ℕ) : Measure (PertSpinIdx N P → ℝ) :=
  Measure.pi fun _ : PertSpinIdx N P ↦ gaussianReal 0 1

lemma pertCouplingMeasure_def (N P : ℕ) :
    pertCouplingMeasure N P = Measure.pi fun _ : PertSpinIdx N P ↦ gaussianReal 0 1 := rfl

instance instIsProbabilityMeasurePertCouplingMeasure (N P : ℕ) :
    IsProbabilityMeasure (pertCouplingMeasure N P) := by
  rw [pertCouplingMeasure_def]
  infer_instance

/-- Uniform probability measure on `Set.Icc (1 : ℝ) 2`. -/
noncomputable def pertUnifMeasure : Measure ℝ := volume.restrict (Set.Icc (1 : ℝ) 2)

lemma pertUnifMeasure_def :
    pertUnifMeasure = volume.restrict (Set.Icc (1 : ℝ) 2) := rfl

instance instIsProbabilityMeasurePertUnifMeasure : IsProbabilityMeasure pertUnifMeasure :=
  ⟨by norm_num [pertUnifMeasure_def, Real.volume_Icc]⟩

/-- Product uniform probability measure on `[1, 2]^P`. -/
noncomputable def pertParamMeasure (P : ℕ) : Measure (Fin P → ℝ) :=
  Measure.pi fun _ : Fin P ↦ pertUnifMeasure

lemma pertParamMeasure_def (P : ℕ) :
    pertParamMeasure P = Measure.pi fun _ : Fin P ↦ pertUnifMeasure := rfl

instance instIsProbabilityMeasurePertParamMeasure (P : ℕ) :
    IsProbabilityMeasure (pertParamMeasure P) := by
  rw [pertParamMeasure_def]
  infer_instance

/-- Perturbation amplitude scale `s_N = N ^ (3 / 8)`. -/
noncomputable def pertScale (N : ℕ) : ℝ := (N : ℝ) ^ ((3 : ℝ) / 8)

lemma pertScale_def (N : ℕ) : pertScale N = (N : ℝ) ^ ((3 : ℝ) / 8) := rfl

lemma pertScale_nonneg (N : ℕ) : 0 ≤ pertScale N :=
  Real.rpow_nonneg (Nat.cast_nonneg N) _

/-- Geometric decay weight `2 ^ (-(p + 1))` for the `(p + 1)`-spin perturbation term. -/
noncomputable def pertWeight (p : ℕ) : ℝ := ((2 : ℝ) ^ (p + 1))⁻¹

lemma pertWeight_nonneg (p : ℕ) : 0 ≤ pertWeight p := by
  dsimp only [pertWeight]
  positivity

/-- Normalized `(p + 1)`-spin Gaussian perturbation field
`N^(-(p+1)/2) ∑ α, z_{p, α} ∏ j, σ_{α j}`. -/
noncomputable def pertTermField {N P : ℕ} (p : Fin P) (z : PertSpinIdx N P → ℝ)
    (σ : Fin N → Bool) : ℝ :=
  (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
    ∑ α : Fin (p.1 + 1) → Fin N,
      z ⟨p, α⟩ * ∏ j : Fin (p.1 + 1), isingSpin (σ (α j))

lemma pertTermField_def {N P : ℕ} (p : Fin P) (z : PertSpinIdx N P → ℝ)
    (σ : Fin N → Bool) :
    pertTermField p z σ = (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
      ∑ α : Fin (p.1 + 1) → Fin N,
        z ⟨p, α⟩ * ∏ j : Fin (p.1 + 1), isingSpin (σ (α j)) := rfl

lemma continuous_pertTermField {N P : ℕ} (p : Fin P) (σ : Fin N → Bool) :
    Continuous (fun z : PertSpinIdx N P → ℝ ↦ pertTermField p z σ) := by
  simp_rw [pertTermField_def]
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun α _ ↦
    (continuous_apply (⟨p, α⟩ : PertSpinIdx N P)).mul continuous_const)

@[simp]
lemma pertTermField_neg {N P : ℕ} (p : Fin P) (z : PertSpinIdx N P → ℝ)
    (σ : Fin N → Bool) : pertTermField p (-z) σ = -pertTermField p z σ := by
  simp only [pertTermField_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]

/-- Total multi-spin perturbation Hamiltonian `s * ∑ p, 2^(-(p+1)) u_p X_p(z, σ)`. -/
noncomputable def pertHamiltonian {N P : ℕ} (s : ℝ) (u : Fin P → ℝ)
    (z : PertSpinIdx N P → ℝ) (σ : Fin N → Bool) : ℝ :=
  s * ∑ p : Fin P, pertWeight p.1 * u p * pertTermField p z σ

lemma pertHamiltonian_def {N P : ℕ} (s : ℝ) (u : Fin P → ℝ)
    (z : PertSpinIdx N P → ℝ) (σ : Fin N → Bool) :
    pertHamiltonian s u z σ =
      s * ∑ p : Fin P, pertWeight p.1 * u p * pertTermField p z σ := rfl

lemma continuous_pertHamiltonian {N P : ℕ} (s : ℝ) (σ : Fin N → Bool) :
    Continuous (fun p : (Fin P → ℝ) × (PertSpinIdx N P → ℝ) ↦
      pertHamiltonian s p.1 p.2 σ) := by
  simp_rw [pertHamiltonian_def]
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun q _ ↦
    (continuous_const.mul ((continuous_apply q).comp continuous_fst)).mul
      ((continuous_pertTermField q σ).comp continuous_snd))

@[simp]
lemma pertHamiltonian_neg {N P : ℕ} (s : ℝ) (u : Fin P → ℝ)
    (z : PertSpinIdx N P → ℝ) (σ : Fin N → Bool) :
    pertHamiltonian s u (-z) σ = -pertHamiltonian s u z σ := by
  simp only [pertHamiltonian_def, pertTermField_neg, mul_neg, Finset.sum_neg_distrib]

/-- Perturbed SK partition function at effective inverse temperature `β_eff`, external field `h`,
and perturbation amplitude `s`. -/
noncomputable def pertPartition (N P : ℕ) (β_eff h s : ℝ) (u : Fin P → ℝ)
    (g : Fin N × Fin N → ℝ) (z : PertSpinIdx N P → ℝ) : ℝ :=
  ∑ σ : Fin N → Bool, Real.exp
    (β_eff * skHamiltonian g σ + h * ∑ i : Fin N, isingSpin (σ i) + pertHamiltonian s u z σ)

lemma pertPartition_def (N P : ℕ) (β_eff h s : ℝ) (u : Fin P → ℝ)
    (g : Fin N × Fin N → ℝ) (z : PertSpinIdx N P → ℝ) :
    pertPartition N P β_eff h s u g z = ∑ σ : Fin N → Bool, Real.exp
      (β_eff * skHamiltonian g σ + h * ∑ i : Fin N, isingSpin (σ i) +
        pertHamiltonian s u z σ) := rfl

theorem pertPartition_pos (N P : ℕ) (β_eff h s : ℝ) (u : Fin P → ℝ)
    (g : Fin N × Fin N → ℝ) (z : PertSpinIdx N P → ℝ) :
    0 < pertPartition N P β_eff h s u g z :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Perturbed Gibbs probability weight on `Fin N → Bool`. -/
noncomputable def pertBaseWeight {N P : ℕ} (β_eff h s : ℝ) (u : Fin P → ℝ)
    (g : Fin N × Fin N → ℝ) (z : PertSpinIdx N P → ℝ) (σ : Fin N → Bool) : ℝ :=
  Real.exp (β_eff * skHamiltonian g σ + h * ∑ i : Fin N, isingSpin (σ i) +
      pertHamiltonian s u z σ) / pertPartition N P β_eff h s u g z

lemma pertBaseWeight_nonneg {N P : ℕ} (β_eff h s : ℝ) (u : Fin P → ℝ)
    (g : Fin N × Fin N → ℝ) (z : PertSpinIdx N P → ℝ) (σ : Fin N → Bool) :
    0 ≤ pertBaseWeight β_eff h s u g z σ :=
  div_nonneg (Real.exp_pos _).le (pertPartition_pos N P β_eff h s u g z).le

lemma sum_pertBaseWeight {N P : ℕ} (β_eff h s : ℝ) (u : Fin P → ℝ)
    (g : Fin N × Fin N → ℝ) (z : PertSpinIdx N P → ℝ) :
    ∑ σ : Fin N → Bool, pertBaseWeight β_eff h s u g z σ = 1 := by
  simp only [pertBaseWeight, ← Finset.sum_div, ← pertPartition_def]
  exact div_self (pertPartition_pos N P β_eff h s u g z).ne'

/-- Joint disorder-and-parameter probability measure on
`(Fin N × Fin N → ℝ) × (PertSpinIdx N P → ℝ) × (Fin P → ℝ)`. -/
noncomputable def pertJointMeasure (N P : ℕ) :
    Measure ((Fin N × Fin N → ℝ) × (PertSpinIdx N P → ℝ) × (Fin P → ℝ)) :=
  (skCouplingMeasure N).prod ((pertCouplingMeasure N P).prod (pertParamMeasure P))

instance instIsProbabilityMeasurePertJointMeasure (N P : ℕ) :
    IsProbabilityMeasure (pertJointMeasure N P) := by
  dsimp only [pertJointMeasure]
  infer_instance

/-- Perturbed SK quenched free energy per spin, averaged over disorder `(g, z)` and parameters
`u ∈ [1, 2]^N` at scale `pertScale N = N ^ (3 / 8)`. -/
noncomputable def pertQuenchedFreeEnergy (N : ℕ) (β h : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∫ ω, Real.log (pertPartition N N β h (pertScale N) ω.2.2 ω.1 ω.2.1)
    ∂pertJointMeasure N N

lemma pertQuenchedFreeEnergy_def (N : ℕ) (β h : ℝ) :
    pertQuenchedFreeEnergy N β h = (N : ℝ)⁻¹ *
      ∫ ω, Real.log (pertPartition N N β h (pertScale N) ω.2.2 ω.1 ω.2.1)
        ∂pertJointMeasure N N := rfl

/-- Effective inverse temperature `β_N = β √(N / (N + 1))` of the `N`-spin cavity base. -/
noncomputable def skBaseEffTemp (N : ℕ) (β : ℝ) : ℝ :=
  β * Real.sqrt ((N : ℝ) / ((N : ℝ) + 1))

end PerturbedSKDefs

section IntegrabilityAndCovariance

private lemma memLp_two_eval_pertCoupling (N P : ℕ) (idx : PertSpinIdx N P) :
    MemLp (fun z : PertSpinIdx N P → ℝ ↦ z idx) 2 (pertCouplingMeasure N P) := by
  rw [pertCouplingMeasure_def]
  exact (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : PertSpinIdx N P ↦ gaussianReal 0 1) idx)

private lemma memLp_two_eval_skCoupling (N : ℕ) (p : Fin N × Fin N) :
    MemLp (fun g : Fin N × Fin N → ℝ ↦ g p) 2 (skCouplingMeasure N) := by
  rw [skCouplingMeasure_def]
  exact (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin N × Fin N ↦ gaussianReal 0 1) p)

private lemma abs_pertTermField_le {N P : ℕ} (p : Fin P) (z : PertSpinIdx N P → ℝ)
    (σ : Fin N → Bool) :
    |pertTermField p z σ| ≤ (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
      ∑ α : Fin (p.1 + 1) → Fin N, |z ⟨p, α⟩| := by
  rw [pertTermField_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_)
    (inv_nonneg.mpr (Real.sqrt_nonneg _))
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [abs_mul, Finset.abs_prod]
  simp [abs_isingSpin]

lemma continuous_pertPartition (N P : ℕ) (β_eff h s : ℝ) :
    Continuous
      (fun ω : (Fin N × Fin N → ℝ) × (PertSpinIdx N P → ℝ) × (Fin P → ℝ) ↦
        pertPartition N P β_eff h s ω.2.2 ω.1 ω.2.1) := by
  simp_rw [pertPartition_def, skHamiltonian_def]
  refine continuous_finsetSum Finset.univ fun σ _ ↦ Real.continuous_exp.comp ?_
  have h1 : Continuous
      (fun ω : (Fin N × Fin N → ℝ) × (PertSpinIdx N P → ℝ) × (Fin P → ℝ) ↦
        β_eff * ((Real.sqrt (2 * (N : ℝ)))⁻¹ *
          ∑ p : Fin N × Fin N, ω.1 p * isingSpin (σ p.1) * isingSpin (σ p.2))) :=
    continuous_const.mul (continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
      (((continuous_apply p).comp continuous_fst).mul continuous_const).mul continuous_const))
  have h2 : Continuous
      (fun ω : (Fin N × Fin N → ℝ) × (PertSpinIdx N P → ℝ) × (Fin P → ℝ) ↦
        pertHamiltonian s ω.2.2 ω.2.1 σ) :=
    (continuous_pertHamiltonian s σ).comp (continuous_snd.snd.prodMk continuous_snd.fst)
  exact (h1.add continuous_const).add h2

lemma sum_pertWeight_sq_le (P : ℕ) : ∑ p : Fin P, pertWeight p.1 ^ 2 ≤ 1 / 3 := by
  have hterm (p : ℕ) : pertWeight p ^ 2 = (1 / 4 : ℝ) ^ (p + 1) := by
    rw [pertWeight, inv_pow, one_div, inv_pow]
    congr 1
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hsum : ∑ p : Fin P, (1 / 4 : ℝ) ^ (p.1 + 1) =
      (1 / 4 : ℝ) * ∑ p : Fin P, (1 / 4 : ℝ) ^ p.1 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by rw [pow_succ']
  have hgeom : ∑ p : Fin P, (1 / 4 : ℝ) ^ p.1 =
      (1 - (1 / 4 : ℝ) ^ P) / (1 - (1 / 4 : ℝ)) := by
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ (1 / 4 : ℝ) ^ n), geom_sum_eq (by norm_num)]
    have h1 : (1 / 4 : ℝ) - 1 ≠ 0 := by norm_num
    field_simp [h1]; ring
  have hnn : 0 ≤ (1 / 4 : ℝ) ^ P := by positivity
  calc ∑ p : Fin P, pertWeight p.1 ^ 2
      = (1 / 4 : ℝ) * ∑ p : Fin P, (1 / 4 : ℝ) ^ p.1 := by
        simp_rw [hterm]; exact hsum
    _ = (1 - (1 / 4 : ℝ) ^ P) / 3 := by rw [hgeom]; ring
    _ ≤ 1 / 3 := by linarith

lemma ae_pertParamMeasure_mem (P : ℕ) :
    ∀ᵐ u ∂pertParamMeasure P, ∀ p : Fin P, u p ∈ Set.Icc (1 : ℝ) 2 := by
  rw [ae_all_iff]
  intro p
  have hmp := measurePreserving_eval (fun _ : Fin P ↦ pertUnifMeasure) p
  rw [pertParamMeasure_def]
  have hs : MeasurableSet (Set.Icc (1 : ℝ) 2) := measurableSet_Icc
  have h1 : pertUnifMeasure (Set.Icc (1 : ℝ) 2) = 1 := by
    norm_num [pertUnifMeasure_def, Real.volume_Icc]
  have hpre : (Measure.pi fun _ : Fin P ↦ pertUnifMeasure)
      ((Function.eval p) ⁻¹' Set.Icc (1 : ℝ) 2) = 1 := by
    rw [← Measure.map_apply (measurable_pi_apply p) hs, hmp.map_eq, h1]
  exact (mem_ae_iff_prob_eq_one (hs.preimage (measurable_pi_apply p))).mpr hpre

/-- Integrability of `log (pertPartition ...)` under `pertJointMeasure` on arbitrary finite
coupling arrays and bounded parameters. -/
lemma integrable_log_pertPartition (N P : ℕ) (β_eff h s : ℝ) :
    Integrable
      (fun ω : (Fin N × Fin N → ℝ) × (PertSpinIdx N P → ℝ) × (Fin P → ℝ) ↦
        Real.log (pertPartition N P β_eff h s ω.2.2 ω.1 ω.2.1))
      (pertJointMeasure N P) := by
  have hcont : Continuous
      (fun ω : (Fin N × Fin N → ℝ) × (PertSpinIdx N P → ℝ) × (Fin P → ℝ) ↦
        Real.log (pertPartition N P β_eff h s ω.2.2 ω.1 ω.2.1)) :=
    Continuous.log (continuous_pertPartition N P β_eff h s)
      fun ω ↦ (pertPartition_pos N P β_eff h s ω.2.2 ω.1 ω.2.1).ne'
  let C (ω : (Fin N × Fin N → ℝ) × (PertSpinIdx N P → ℝ) × (Fin P → ℝ)) : ℝ :=
    |β_eff| * ((Real.sqrt (2 * (N : ℝ)))⁻¹ * ∑ p : Fin N × Fin N, |ω.1 p|) +
      |h| * (N : ℝ) +
      |s| * ∑ p : Fin P, pertWeight p.1 * 2 *
        ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
          ∑ α : Fin (p.1 + 1) → Fin N, |ω.2.1 ⟨p, α⟩|)
  have hg_int (p : Fin N × Fin N) : Integrable
      (fun ω : (Fin N × Fin N → ℝ) × (PertSpinIdx N P → ℝ) × (Fin P → ℝ) ↦
        |ω.1 p|) (pertJointMeasure N P) := by
    have h1 : Integrable (fun g : Fin N × Fin N → ℝ ↦ |g p|) (skCouplingMeasure N) := by
      simpa [Real.norm_eq_abs] using ((memLp_two_eval_skCoupling N p).integrable one_le_two).norm
    exact h1.comp_fst _
  have hz_int (idx : PertSpinIdx N P) : Integrable
      (fun ω : (Fin N × Fin N → ℝ) × (PertSpinIdx N P → ℝ) × (Fin P → ℝ) ↦
        |ω.2.1 idx|) (pertJointMeasure N P) := by
    have h1 : Integrable (fun z : PertSpinIdx N P → ℝ ↦ |z idx|)
        (pertCouplingMeasure N P) := by
      simpa [Real.norm_eq_abs] using
        ((memLp_two_eval_pertCoupling N P idx).integrable one_le_two).norm
    exact (h1.comp_fst (pertParamMeasure P)).comp_snd (skCouplingMeasure N)
  have hdom : Integrable (fun ω ↦ (N : ℝ) * Real.log 2 + C ω) (pertJointMeasure N P) := by
    refine (integrable_const _).add (((((integrable_finsetSum Finset.univ fun p _ ↦
      hg_int p).const_mul _).const_mul _).add (integrable_const _)).add ?_)
    exact (integrable_finsetSum Finset.univ fun p _ ↦
      ((integrable_finsetSum Finset.univ fun α _ ↦
        hz_int ⟨p, α⟩).const_mul _).const_mul _).const_mul _
  have hae_u :
      ∀ᵐ ω ∂pertJointMeasure N P, ∀ p : Fin P, ω.2.2 p ∈ Set.Icc (1 : ℝ) 2 := by
    have h1 : ∀ᵐ q : (PertSpinIdx N P → ℝ) × (Fin P → ℝ)
        ∂((pertCouplingMeasure N P).prod (pertParamMeasure P)),
        ∀ p : Fin P, q.2 p ∈ Set.Icc (1 : ℝ) 2 :=
      TauCeti.ae_of_ae_snd (ae_pertParamMeasure_mem P)
    exact TauCeti.ae_of_ae_snd (μ := skCouplingMeasure N) h1
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [hae_u] with ω hu
  have hterm (σ : Fin N → Bool) :
      |β_eff * skHamiltonian ω.1 σ + h * ∑ i : Fin N, isingSpin (σ i) +
        pertHamiltonian s ω.2.2 ω.2.1 σ| ≤ C ω := by
    have hH : |skHamiltonian ω.1 σ| ≤
        (Real.sqrt (2 * (N : ℝ)))⁻¹ * ∑ p : Fin N × Fin N, |ω.1 p| := by
      rw [skHamiltonian_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      gcongr
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by
        simp [abs_mul, abs_isingSpin])
    have hmag : |∑ i : Fin N, isingSpin (σ i)| ≤ (N : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_isingSpin])
    have hpert : |pertHamiltonian s ω.2.2 ω.2.1 σ| ≤
        |s| * ∑ p : Fin P, pertWeight p.1 * 2 *
          ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
            ∑ α : Fin (p.1 + 1) → Fin N, |ω.2.1 ⟨p, α⟩|) := by
      rw [pertHamiltonian_def, abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (pertWeight_nonneg p.1),
        abs_of_nonneg (by linarith [(hu p).1])]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (hu p).2 (pertWeight_nonneg p.1))
        (abs_pertTermField_le p ω.2.1 σ)
        (abs_nonneg _) (mul_nonneg (pertWeight_nonneg p.1) (by norm_num))
    calc |β_eff * skHamiltonian ω.1 σ + h * ∑ i : Fin N, isingSpin (σ i) +
            pertHamiltonian s ω.2.2 ω.2.1 σ|
        ≤ |β_eff * skHamiltonian ω.1 σ + h * ∑ i : Fin N, isingSpin (σ i)| +
            |pertHamiltonian s ω.2.2 ω.2.1 σ| := abs_add_le _ _
      _ ≤ (|β_eff * skHamiltonian ω.1 σ| + |h * ∑ i : Fin N, isingSpin (σ i)|) +
            |pertHamiltonian s ω.2.2 ω.2.1 σ| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (|β_eff| * ((Real.sqrt (2 * (N : ℝ)))⁻¹ * ∑ p : Fin N × Fin N, |ω.1 p|) +
            |h| * (N : ℝ)) +
            |s| * ∑ p : Fin P, pertWeight p.1 * 2 *
              ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
                ∑ α : Fin (p.1 + 1) → Fin N, |ω.2.1 ⟨p, α⟩|) := by
          rw [abs_mul, abs_mul]
          exact add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hH (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hmag (abs_nonneg _))) hpert
      _ = C ω := by dsimp only [C]
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hlo : Real.exp (-C ω) ≤ pertPartition N P β_eff h s ω.2.2 ω.1 ω.2.1 := by
      rw [pertPartition_def]
      exact (Real.exp_le_exp.mpr (neg_le_of_abs_le (hterm (fun _ ↦ true)))).trans
        (Finset.single_le_sum (f := fun σ : Fin N → Bool ↦ Real.exp
            (β_eff * skHamiltonian ω.1 σ + h * ∑ i : Fin N, isingSpin (σ i) +
              pertHamiltonian s ω.2.2 ω.2.1 σ))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (fun _ ↦ true)))
    have h1 := Real.log_le_log (Real.exp_pos (-C ω)) hlo
    rw [Real.log_exp] at h1
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N)
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  · have hup : pertPartition N P β_eff h s ω.2.2 ω.1 ω.2.1 ≤
        (2 : ℝ) ^ N * Real.exp (C ω) := by
      rw [pertPartition_def]
      exact (Finset.sum_le_sum fun σ _ ↦
        Real.exp_le_exp.mpr ((le_abs_self _).trans (hterm σ))).trans_eq (by simp)
    exact (Real.log_le_log (pertPartition_pos N P β_eff h s ω.2.2 ω.1 ω.2.1) hup).trans_eq (by
      rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp])

/-- Integrability of `z ↦ log (pertPartition ...)` at fixed `(u, g)`. -/
lemma integrable_log_pertPartition_z (N P : ℕ) (β_eff h s : ℝ)
    (u : Fin P → ℝ) (g : Fin N × Fin N → ℝ) :
    Integrable (fun z : PertSpinIdx N P → ℝ ↦
      Real.log (pertPartition N P β_eff h s u g z)) (pertCouplingMeasure N P) := by
  have hpart_cont : Continuous (fun z : PertSpinIdx N P → ℝ ↦
      pertPartition N P β_eff h s u g z) := by
    simp_rw [pertPartition_def]
    refine continuous_finsetSum Finset.univ fun σ _ ↦ Real.continuous_exp.comp ?_
    refine continuous_const.add ?_
    rw [show (fun z ↦ pertHamiltonian s u z σ) =
        fun z ↦ s * ∑ p : Fin P, pertWeight p.1 * u p * pertTermField p z σ by rfl]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
      continuous_const.mul (continuous_pertTermField p σ))
  have hcont : Continuous (fun z : PertSpinIdx N P → ℝ ↦
      Real.log (pertPartition N P β_eff h s u g z)) :=
    Continuous.log hpart_cont fun z ↦ (pertPartition_pos N P β_eff h s u g z).ne'
  let b (σ : Fin N → Bool) : ℝ :=
    β_eff * skHamiltonian g σ + h * ∑ i : Fin N, isingSpin (σ i)
  let B₀ : ℝ := ∑ σ : Fin N → Bool, |b σ|
  let C (z : PertSpinIdx N P → ℝ) : ℝ :=
    B₀ + |s| * ∑ p : Fin P, pertWeight p.1 * |u p| *
      ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
        ∑ α : Fin (p.1 + 1) → Fin N, |z ⟨p, α⟩|)
  have hz_int (idx : PertSpinIdx N P) :
      Integrable (fun z : PertSpinIdx N P → ℝ ↦ |z idx|) (pertCouplingMeasure N P) := by
    simpa [Real.norm_eq_abs] using
      ((memLp_two_eval_pertCoupling N P idx).integrable one_le_two).norm
  have hdom : Integrable (fun z ↦ (N : ℝ) * Real.log 2 + C z) (pertCouplingMeasure N P) :=
    (integrable_const _).add ((integrable_const B₀).add
      ((integrable_finsetSum Finset.univ fun p _ ↦
        ((integrable_finsetSum Finset.univ fun α _ ↦
          hz_int ⟨p, α⟩).const_mul _).const_mul _).const_mul _))
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have hterm (σ : Fin N → Bool) : |b σ + pertHamiltonian s u z σ| ≤ C z := by
    have hb : |b σ| ≤ B₀ :=
      Finset.single_le_sum (fun τ _ ↦ abs_nonneg (b τ)) (Finset.mem_univ σ)
    have hp : |pertHamiltonian s u z σ| ≤
        |s| * ∑ p : Fin P, pertWeight p.1 * |u p| *
          ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
            ∑ α : Fin (p.1 + 1) → Fin N, |z ⟨p, α⟩|) := by
      rw [pertHamiltonian_def, abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (pertWeight_nonneg p.1)]
      refine mul_le_mul_of_nonneg_left (abs_pertTermField_le p z σ)
        (mul_nonneg (pertWeight_nonneg p.1) (abs_nonneg (u p)))
    exact (abs_add_le _ _).trans (add_le_add hb hp)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hlo : Real.exp (-C z) ≤ pertPartition N P β_eff h s u g z := by
      rw [pertPartition_def]
      exact (Real.exp_le_exp.mpr (neg_le_of_abs_le (hterm (fun _ ↦ true)))).trans
        (Finset.single_le_sum (f := fun σ : Fin N → Bool ↦ Real.exp
            (β_eff * skHamiltonian g σ + h * ∑ i : Fin N, isingSpin (σ i) +
              pertHamiltonian s u z σ))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (fun _ ↦ true)))
    have h1 := Real.log_le_log (Real.exp_pos (-C z)) hlo
    rw [Real.log_exp] at h1
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N)
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  · have hup : pertPartition N P β_eff h s u g z ≤ (2 : ℝ) ^ N * Real.exp (C z) := by
      rw [pertPartition_def]
      exact (Finset.sum_le_sum fun σ _ ↦
        Real.exp_le_exp.mpr ((le_abs_self _).trans (hterm σ))).trans_eq (by simp)
    exact (Real.log_le_log (pertPartition_pos N P β_eff h s u g z) hup).trans_eq (by
      rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp])

/-- Exact covariance of `pertTermField` under `pertCouplingMeasure N P`. -/
theorem covariance_pertTermField {N P : ℕ} (hN : N ≠ 0) (p q : Fin P) (σ τ : Fin N → Bool) :
    cov[fun z ↦ pertTermField p z σ, fun z ↦ pertTermField q z τ; pertCouplingMeasure N P] =
      if p = q then (siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ)) ^ (p.1 + 1)
      else 0 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hμ : pertCouplingMeasure N P =
      Measure.pi fun _ : PertSpinIdx N P ↦ gaussianReal 0 1 := rfl
  have hindep :
      iIndepFun (fun idx (z : PertSpinIdx N P → ℝ) ↦ z idx) (pertCouplingMeasure N P) :=
    hμ ▸ iIndepFun_pi (X := fun _ x ↦ x) (fun _ ↦ aemeasurable_id)
  have hcov_idx (a b : PertSpinIdx N P) :
      cov[fun z ↦ z a, fun z ↦ z b; pertCouplingMeasure N P] = if a = b then 1 else 0 := by
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte,
        covariance_self (memLp_two_eval_pertCoupling N P a).aestronglyMeasurable.aemeasurable]
      have hmp := measurePreserving_eval (fun _ : PertSpinIdx N P ↦ gaussianReal 0 1) a
      have hvar : Var[id; Measure.map (Function.eval a) (pertCouplingMeasure N P)] =
          Var[fun z ↦ z a; pertCouplingMeasure N P] :=
        variance_map (μ := pertCouplingMeasure N P) aemeasurable_id hmp.measurable.aemeasurable
      rw [← hvar, hμ, hmp.map_eq, variance_id_gaussianReal, NNReal.coe_one]
    · simp only [hab, ↓reduceIte]
      exact (hindep.indepFun hab).covariance_eq_zero
        (memLp_two_eval_pertCoupling N P a) (memLp_two_eval_pertCoupling N P b)
  have hmem (r : Fin P) (s : Fin N → Bool) (α : Fin (r.1 + 1) → Fin N) :
      MemLp (fun z : PertSpinIdx N P → ℝ ↦
        z ⟨r, α⟩ * ∏ j : Fin (r.1 + 1), isingSpin (s (α j))) 2 (pertCouplingMeasure N P) :=
    (memLp_two_eval_pertCoupling N P ⟨r, α⟩).mul_const _
  simp_rw [pertTermField_def]
  rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sum_left (fun α ↦ hmem p σ α) (memLp_finsetSum _ fun β _ ↦ hmem q τ β)]
  have hsum_cov : (∑ α : Fin (p.1 + 1) → Fin N,
      cov[fun z ↦ z ⟨p, α⟩ * ∏ j : Fin (p.1 + 1), isingSpin (σ (α j)),
        fun z ↦ ∑ β : Fin (q.1 + 1) → Fin N,
          z ⟨q, β⟩ * ∏ j : Fin (q.1 + 1), isingSpin (τ (β j)); pertCouplingMeasure N P]) =
      if h : p = q then
        (∑ i : Fin N, isingSpin (σ i) * isingSpin (τ i)) ^ (p.1 + 1)
      else 0 := by
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceDIte]
      have h1 : ∀ α : Fin (p.1 + 1) → Fin N,
          cov[fun z ↦ z ⟨p, α⟩ * ∏ j : Fin (p.1 + 1), isingSpin (σ (α j)),
            fun z ↦ ∑ β : Fin (p.1 + 1) → Fin N,
              z ⟨p, β⟩ * ∏ j : Fin (p.1 + 1), isingSpin (τ (β j));
              pertCouplingMeasure N P] =
            ∏ j : Fin (p.1 + 1), isingSpin (σ (α j)) * isingSpin (τ (α j)) := fun α ↦ by
        rw [covariance_fun_sum_right (fun β ↦ hmem p τ β) (hmem p σ α)]
        simp_rw [covariance_mul_const_left, covariance_mul_const_right, hcov_idx ⟨p, α⟩]
        rw [Finset.sum_eq_single α (fun β _ hβα ↦ by
            have hne : (⟨p, α⟩ : PertSpinIdx N P) ≠ ⟨p, β⟩ := by
              intro h; exact hβα (by cases h; rfl)
            simp [hne]) (fun hmem' ↦ absurd (Finset.mem_univ α) hmem')]
        simp only [↓reduceIte]
        rw [one_mul, mul_comm, ← Finset.prod_mul_distrib]
      rw [Finset.sum_congr rfl fun α _ ↦ h1 α]
      exact (Fintype.prod_sum fun (_ : Fin (p.1 + 1)) (i : Fin N) ↦
        isingSpin (σ i) * isingSpin (τ i)).symm.trans (by simp)
    · simp only [hpq, ↓reduceDIte]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      rw [covariance_fun_sum_right (fun β ↦ hmem q τ β) (hmem p σ α)]
      refine Finset.sum_eq_zero fun β _ ↦ ?_
      rw [covariance_mul_const_left, covariance_mul_const_right, hcov_idx ⟨p, α⟩ ⟨q, β⟩]
      have hne : (⟨p, α⟩ : PertSpinIdx N P) ≠ ⟨q, β⟩ :=
        fun h ↦ hpq (congrArg Sigma.fst h)
      simp [hne]
  rw [hsum_cov]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceDIte, ↓reduceIte]
    rw [siteOverlap_def, Finset.card_univ, Fintype.card_fin, mul_pow, inv_pow]
    simp only [Function.comp_apply]
    have hsq : (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ * (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ =
        ((N : ℝ) ^ (p.1 + 1))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    rw [← mul_assoc, hsq, mul_comm]
  · simp [hpq]

end IntegrabilityAndCovariance

section FreeEnergyComparison

private lemma measurePreserving_neg_pertCoupling (N P : ℕ) :
    MeasurePreserving (fun z : PertSpinIdx N P → ℝ ↦ -z)
      (pertCouplingMeasure N P) (pertCouplingMeasure N P) := by
  have h1 : ∀ i : PertSpinIdx N P,
      MeasurePreserving (fun x : ℝ ↦ -x) (gaussianReal 0 1) (gaussianReal 0 1) := fun _ ↦
    ⟨measurable_neg, by simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)⟩
  have heq : (fun z : PertSpinIdx N P → ℝ ↦ -z) = fun z i ↦ -z i := rfl
  rw [pertCouplingMeasure_def, heq]
  exact measurePreserving_pi _ _ h1

private lemma two_mul_log_skPartition_le (N P : ℕ) (β h s : ℝ) (u : Fin P → ℝ)
    (g : Fin N × Fin N → ℝ) (z : PertSpinIdx N P → ℝ) :
    2 * Real.log (skPartition N β h g) ≤
      Real.log (pertPartition N P β h s u g z) +
        Real.log (pertPartition N P β h s u g (-z)) := by
  let b (σ : Fin N → Bool) : ℝ := β * skHamiltonian g σ + h * ∑ i : Fin N, isingSpin (σ i)
  let f1 (σ : Fin N → Bool) : ℝ := Real.exp ((b σ + pertHamiltonian s u z σ) / 2)
  let f2 (σ : Fin N → Bool) : ℝ := Real.exp ((b σ - pertHamiltonian s u z σ) / 2)
  have hsq : (skPartition N β h g) ^ 2 ≤
      pertPartition N P β h s u g z * pertPartition N P β h s u g (-z) := by
    have hid : skPartition N β h g = ∑ σ : Fin N → Bool, f1 σ * f2 σ := by
      rw [skPartition_def]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      dsimp only [f1, f2]
      rw [← Real.exp_add]
      congr 1; dsimp only [b]; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f1 f2
    have hf1 : ∑ σ : Fin N → Bool, f1 σ ^ 2 = pertPartition N P β h s u g z := by
      rw [pertPartition_def]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      dsimp only [f1]; rw [← Real.exp_nat_mul]; congr 1; dsimp only [b]; ring
    have hf2 : ∑ σ : Fin N → Bool, f2 σ ^ 2 = pertPartition N P β h s u g (-z) := by
      rw [pertPartition_def]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      dsimp only [f2]; rw [← Real.exp_nat_mul, pertHamiltonian_neg]; congr 1; dsimp only [b]; ring
    rw [← hid, hf1, hf2] at hcs
    exact hcs
  have hlog := Real.log_le_log (sq_pos_of_pos (skPartition_pos N β h g)) hsq
  rw [Real.log_pow, Real.log_mul (pertPartition_pos N P β h s u g z).ne'
    (pertPartition_pos N P β h s u g (-z)).ne', Nat.cast_ofNat] at hlog
  exact hlog

/-- Pointwise lower bound: adding the symmetric Gaussian perturbation does not decrease the
disorder-averaged log-partition function at any `g` and `u`. -/
lemma log_skPartition_le_integral_log_pertPartition (N P : ℕ) (β h s : ℝ)
    (u : Fin P → ℝ) (g : Fin N × Fin N → ℝ) :
    Real.log (skPartition N β h g) ≤
      ∫ z, Real.log (pertPartition N P β h s u g z) ∂pertCouplingMeasure N P := by
  let f : (PertSpinIdx N P → ℝ) → ℝ := fun z ↦ Real.log (pertPartition N P β h s u g z)
  let fn : (PertSpinIdx N P → ℝ) → ℝ :=
    fun z ↦ Real.log (pertPartition N P β h s u g (-z))
  have hint : Integrable f (pertCouplingMeasure N P) :=
    integrable_log_pertPartition_z N P β h s u g
  have hmp := measurePreserving_neg_pertCoupling N P
  let negE : (PertSpinIdx N P → ℝ) ≃ᵐ (PertSpinIdx N P → ℝ) :=
    ⟨Equiv.neg _, measurable_neg, measurable_neg⟩
  have hint_neg : Integrable fn (pertCouplingMeasure N P) :=
    hmp.integrable_comp_of_integrable hint
  have hneg : (∫ z, fn z ∂pertCouplingMeasure N P) = ∫ z, f z ∂pertCouplingMeasure N P :=
    hmp.integral_comp negE.measurableEmbedding f
  have hmono : (∫ _ : PertSpinIdx N P → ℝ, 2 * Real.log (skPartition N β h g)
      ∂pertCouplingMeasure N P) ≤
      ∫ z, f z + fn z ∂pertCouplingMeasure N P :=
    integral_mono (integrable_const _) (Integrable.add hint hint_neg)
      (fun z ↦ two_mul_log_skPartition_le N P β h s u g z)
  rw [integral_const, probReal_univ, one_smul, integral_add hint hint_neg,
    hneg, ← two_mul] at hmono
  exact le_of_mul_le_mul_left hmono two_pos

private lemma integral_exp_pertHamiltonian_le {N P : ℕ} (hN : 1 ≤ N) (s : ℝ)
    {u : Fin P → ℝ} (hu : ∀ p : Fin P, u p ∈ Set.Icc (1 : ℝ) 2) (σ : Fin N → Bool) :
    (∫ z, Real.exp (pertHamiltonian s u z σ) ∂pertCouplingMeasure N P) ≤
      Real.exp (2 / 3 * s ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hexp_eq : (fun z : PertSpinIdx N P → ℝ ↦ Real.exp (pertHamiltonian s u z σ)) =
      fun z ↦ ∏ idx : PertSpinIdx N P,
        Real.exp (s * pertWeight idx.1.1 * u idx.1 *
          (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹ *
          (∏ j : Fin (idx.1.1 + 1), isingSpin (σ (idx.2 j))) * z idx) := by
    ext z
    rw [pertHamiltonian_def, Finset.mul_sum, Real.exp_sum]
    have hprod_p : ∀ p : Fin P,
        Real.exp (s * (pertWeight p.1 * u p * pertTermField p z σ)) =
          ∏ α : Fin (p.1 + 1) → Fin N,
            Real.exp (s * pertWeight p.1 * u p *
              (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
              (∏ j : Fin (p.1 + 1), isingSpin (σ (α j))) * z ⟨p, α⟩) := fun p ↦ by
      rw [pertTermField_def, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun α _ ↦ ?_
      ring_nf
    simp_rw [hprod_p]
    exact (Fintype.prod_sigma (f := fun idx : PertSpinIdx N P ↦
      Real.exp (s * pertWeight idx.1.1 * u idx.1 * (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹ *
        (∏ j : Fin (idx.1.1 + 1), isingSpin (σ (idx.2 j))) * z idx))).symm
  let c (idx : PertSpinIdx N P) : ℝ :=
    s * pertWeight idx.1.1 * u idx.1 * (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹ *
      (∏ j : Fin (idx.1.1 + 1), isingSpin (σ (idx.2 j)))
  have hmgf (t : ℝ) :
      (∫ x : ℝ, Real.exp (t * x) ∂gaussianReal 0 1) = Real.exp (t ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  have hpi : (∫ z : PertSpinIdx N P → ℝ,
      ∏ idx : PertSpinIdx N P, Real.exp (c idx * z idx) ∂pertCouplingMeasure N P) =
      ∏ idx : PertSpinIdx N P, Real.exp (c idx ^ 2 / 2) := by
    rw [pertCouplingMeasure_def,
      integral_fintype_prod_eq_prod (f := fun idx (x : ℝ) ↦ Real.exp (c idx * x))]
    exact Finset.prod_congr rfl fun idx _ ↦ hmgf (c idx)
  have hc_sum : ∑ idx : PertSpinIdx N P, c idx ^ 2 / 2 ≤ 2 / 3 * s ^ 2 := by
    have hspin_sq (p : Fin P) (α : Fin (p.1 + 1) → Fin N) :
        (∏ j : Fin (p.1 + 1), isingSpin (σ (α j))) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_eq_one fun j _ ↦ ?_
      cases σ (α j) <;> simp [isingSpin_true, isingSpin_false]
    have hsq_term (p : Fin P) (α : Fin (p.1 + 1) → Fin N) :
        c ⟨p, α⟩ ^ 2 / 2 =
          (s ^ 2 * pertWeight p.1 ^ 2 * u p ^ 2 / 2) * ((N : ℝ) ^ (p.1 + 1))⁻¹ := by
      dsimp only [c]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hspin_sq p α, mul_one, inv_pow,
        Real.sq_sqrt (pow_nonneg hNpos.le _)]
      ring
    calc ∑ idx : PertSpinIdx N P, c idx ^ 2 / 2
        = ∑ p : Fin P, ∑ α : Fin (p.1 + 1) → Fin N, c ⟨p, α⟩ ^ 2 / 2 :=
          Fintype.sum_sigma _
      _ = ∑ p : Fin P, (s ^ 2 * pertWeight p.1 ^ 2 * u p ^ 2 / 2) *
            ((N : ℝ) ^ (p.1 + 1))⁻¹ * (Fintype.card (Fin (p.1 + 1) → Fin N) : ℝ) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp_rw [hsq_term, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ = ∑ p : Fin P, s ^ 2 * pertWeight p.1 ^ 2 * u p ^ 2 / 2 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
          rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hNpos.ne'), mul_one]
      _ ≤ ∑ p : Fin P, 2 * s ^ 2 * pertWeight p.1 ^ 2 := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          have hu2 : u p ^ 2 ≤ 4 := by nlinarith [(hu p).1, (hu p).2]
          calc s ^ 2 * pertWeight p.1 ^ 2 * u p ^ 2 / 2
              = (s ^ 2 * pertWeight p.1 ^ 2) * (u p ^ 2 / 2) := by ring
            _ ≤ (s ^ 2 * pertWeight p.1 ^ 2) * 2 :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 2 * s ^ 2 * pertWeight p.1 ^ 2 := by ring
      _ = 2 * s ^ 2 * ∑ p : Fin P, pertWeight p.1 ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 2 * s ^ 2 * (1 / 3) := by gcongr; exact sum_pertWeight_sq_le P
      _ = 2 / 3 * s ^ 2 := by ring
  rw [hexp_eq]
  change (∫ z : PertSpinIdx N P → ℝ,
      ∏ idx : PertSpinIdx N P, Real.exp (c idx * z idx) ∂pertCouplingMeasure N P) ≤ _
  rw [hpi, ← Real.exp_sum]
  exact Real.exp_le_exp.mpr hc_sum

/-- Pointwise upper bound: `E_z[log pertPartition] ≤ log skPartition + (2 / 3) * s ^ 2`. -/
lemma integral_log_pertPartition_le {N P : ℕ} (hN : 1 ≤ N) (β h s : ℝ)
    {u : Fin P → ℝ} (hu : ∀ p : Fin P, u p ∈ Set.Icc (1 : ℝ) 2)
    (g : Fin N × Fin N → ℝ) :
    (∫ z, Real.log (pertPartition N P β h s u g z) ∂pertCouplingMeasure N P) ≤
      Real.log (skPartition N β h g) + 2 / 3 * s ^ 2 := by
  let Z0 : ℝ := skPartition N β h g
  let c : ℝ := Z0 * Real.exp (2 / 3 * s ^ 2)
  have hZ0_pos : 0 < Z0 := skPartition_pos N β h g
  have hc_pos : 0 < c := mul_pos hZ0_pos (Real.exp_pos _)
  have hexp_int_single (σ : Fin N → Bool) :
      Integrable (fun z : PertSpinIdx N P → ℝ ↦ Real.exp (pertHamiltonian s u z σ))
        (pertCouplingMeasure N P) := by
    have heq : (fun z : PertSpinIdx N P → ℝ ↦ Real.exp (pertHamiltonian s u z σ)) =
        fun z ↦ ∏ idx : PertSpinIdx N P,
          Real.exp (s * pertWeight idx.1.1 * u idx.1 *
            (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹ *
            (∏ j : Fin (idx.1.1 + 1), isingSpin (σ (idx.2 j))) * z idx) := by
      ext z
      rw [pertHamiltonian_def, Finset.mul_sum, Real.exp_sum]
      have hprod_p : ∀ p : Fin P,
          Real.exp (s * (pertWeight p.1 * u p * pertTermField p z σ)) =
            ∏ α : Fin (p.1 + 1) → Fin N,
              Real.exp (s * pertWeight p.1 * u p *
                (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
                (∏ j : Fin (p.1 + 1), isingSpin (σ (α j))) * z ⟨p, α⟩) := fun p ↦ by
        rw [pertTermField_def, ← mul_assoc, ← mul_assoc, ← mul_assoc,
          Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun α _ ↦ ?_
        ring_nf
      simp_rw [hprod_p]
      exact (Fintype.prod_sigma (f := fun idx : PertSpinIdx N P ↦
        Real.exp (s * pertWeight idx.1.1 * u idx.1 * (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹ *
          (∏ j : Fin (idx.1.1 + 1), isingSpin (σ (idx.2 j))) * z idx))).symm
    rw [heq, pertCouplingMeasure_def]
    exact Integrable.fintype_prod (μ := fun _ : PertSpinIdx N P ↦ gaussianReal 0 1)
      fun idx ↦ by
        simpa using integrable_exp_mul_gaussianReal
          (s * pertWeight idx.1.1 * u idx.1 * (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹ *
            ∏ j : Fin (idx.1.1 + 1), isingSpin (σ (idx.2 j)))
  have hpart_int : Integrable (fun z ↦ pertPartition N P β h s u g z)
      (pertCouplingMeasure N P) := by
    simp_rw [pertPartition_def, add_assoc]
    have hsplit : (fun z : PertSpinIdx N P → ℝ ↦
        ∑ σ : Fin N → Bool, Real.exp (β * skHamiltonian g σ +
          (h * ∑ i : Fin N, isingSpin (σ i) + pertHamiltonian s u z σ))) =
        fun z ↦ ∑ σ : Fin N → Bool,
          Real.exp (β * skHamiltonian g σ + h * ∑ i : Fin N, isingSpin (σ i)) *
            Real.exp (pertHamiltonian s u z σ) := by
      ext z
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← add_assoc, Real.exp_add]
    rw [hsplit]
    exact integrable_finsetSum Finset.univ fun σ _ ↦ (hexp_int_single σ).const_mul _
  have hEZ_le : (∫ z, pertPartition N P β h s u g z ∂pertCouplingMeasure N P) ≤ c := by
    have hsplit : (fun z : PertSpinIdx N P → ℝ ↦ pertPartition N P β h s u g z) =
        fun z ↦ ∑ σ : Fin N → Bool,
          Real.exp (β * skHamiltonian g σ + h * ∑ i : Fin N, isingSpin (σ i)) *
            Real.exp (pertHamiltonian s u z σ) := by
      ext z
      rw [pertPartition_def]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Real.exp_add]
    rw [hsplit, integral_finsetSum Finset.univ fun σ _ ↦ (hexp_int_single σ).const_mul _]
    calc ∑ σ : Fin N → Bool, ∫ z,
            Real.exp (β * skHamiltonian g σ + h * ∑ i : Fin N, isingSpin (σ i)) *
              Real.exp (pertHamiltonian s u z σ) ∂pertCouplingMeasure N P
        = ∑ σ : Fin N → Bool,
            Real.exp (β * skHamiltonian g σ + h * ∑ i : Fin N, isingSpin (σ i)) *
              ∫ z, Real.exp (pertHamiltonian s u z σ) ∂pertCouplingMeasure N P := by
          refine Finset.sum_congr rfl fun σ _ ↦ integral_const_mul _ _
      _ ≤ ∑ σ : Fin N → Bool,
            Real.exp (β * skHamiltonian g σ + h * ∑ i : Fin N, isingSpin (σ i)) *
              Real.exp (2 / 3 * s ^ 2) := by
          refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left
            (integral_exp_pertHamiltonian_le hN s hu σ) (Real.exp_pos _).le
      _ = c := by rw [← Finset.sum_mul]; rfl
  have hpt (z : PertSpinIdx N P → ℝ) :
      Real.log (pertPartition N P β h s u g z) ≤
        Real.log c + (pertPartition N P β h s u g z / c - 1) := by
    have hdiv_pos : 0 < pertPartition N P β h s u g z / c :=
      div_pos (pertPartition_pos N P β h s u g z) hc_pos
    have h1 := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div (pertPartition_pos N P β h s u g z).ne' hc_pos.ne'] at h1
    linarith
  have hint_log := integrable_log_pertPartition_z N P β h s u g
  have hint_rhs : Integrable (fun z ↦ Real.log c + (pertPartition N P β h s u g z / c - 1))
      (pertCouplingMeasure N P) :=
    (integrable_const _).add ((hpart_int.div_const c).sub (integrable_const 1))
  have hmono := integral_mono hint_log hint_rhs hpt
  have hrhs_eq :
      (∫ z, Real.log c + (pertPartition N P β h s u g z / c - 1) ∂pertCouplingMeasure N P) =
        Real.log c +
          ((∫ z, pertPartition N P β h s u g z ∂pertCouplingMeasure N P) / c - 1) := by
    rw [integral_add (f := fun _ ↦ Real.log c)
        (g := fun z ↦ pertPartition N P β h s u g z / c - 1)
        (integrable_const _) ((hpart_int.div_const c).sub (integrable_const 1)),
      integral_sub (f := fun z ↦ pertPartition N P β h s u g z / c) (g := fun _ ↦ 1)
        (hpart_int.div_const c) (integrable_const 1),
      integral_const, probReal_univ, one_smul,
      integral_const, probReal_univ, one_smul,
      integral_div]
  rw [hrhs_eq] at hmono
  have hdiv_le :
      (∫ z, pertPartition N P β h s u g z ∂pertCouplingMeasure N P) / c - 1 ≤ 0 := by
    linarith [div_le_one_of_le₀ hEZ_le hc_pos.le]
  have hlogc : Real.log c = Real.log Z0 + 2 / 3 * s ^ 2 := by
    dsimp only [c]
    rw [Real.log_mul hZ0_pos.ne' (Real.exp_ne_zero _), Real.log_exp]
  linarith

/-- Perturbed-vs-unperturbed SK free energy comparison for `N ≥ 1`:
`0 ≤ pertQuenchedFreeEnergy N β h - skQuenchedFreeEnergy N β h ≤ (2 / 3) * N ^ (-1 / 4)`. -/
theorem pertQuenchedFreeEnergy_sub_bounds {N : ℕ} (hN : 1 ≤ N) (β h : ℝ) :
    0 ≤ pertQuenchedFreeEnergy N β h - skQuenchedFreeEnergy N β h ∧
      pertQuenchedFreeEnergy N β h - skQuenchedFreeEnergy N β h ≤
        (2 / 3 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hint_J := integrable_log_pertPartition N N β h (pertScale N)
  have hint_sk := integrable_log_skPartition N β h
  have hae_g_int : ∀ᵐ g ∂skCouplingMeasure N,
      Integrable (fun p : (PertSpinIdx N N → ℝ) × (Fin N → ℝ) ↦
        Real.log (pertPartition N N β h (pertScale N) p.2 g p.1))
        ((pertCouplingMeasure N N).prod (pertParamMeasure N)) :=
    (integrable_prod_iff hint_J.aestronglyMeasurable).mp hint_J |>.1
  let Fg (g : Fin N × Fin N → ℝ) : ℝ :=
    ∫ p : (PertSpinIdx N N → ℝ) × (Fin N → ℝ),
      Real.log (pertPartition N N β h (pertScale N) p.2 g p.1)
      ∂((pertCouplingMeasure N N).prod (pertParamMeasure N))
  have hint_Fg : Integrable Fg (skCouplingMeasure N) :=
    hint_J.integral_prod_left
  have hJ_eq : (∫ ω, Real.log (pertPartition N N β h (pertScale N) ω.2.2 ω.1 ω.2.1)
      ∂pertJointMeasure N N) = ∫ g, Fg g ∂skCouplingMeasure N := by
    dsimp only [pertJointMeasure, Fg]
    exact integral_prod _ hint_J
  have hFg_ae : ∀ᵐ g ∂skCouplingMeasure N,
      Real.log (skPartition N β h g) ≤ Fg g ∧
        Fg g ≤ Real.log (skPartition N β h g) + 2 / 3 * (pertScale N) ^ 2 := by
    filter_upwards [hae_g_int] with g hg_int
    have hFg_symm : Fg g = ∫ u, ∫ z,
        Real.log (pertPartition N N β h (pertScale N) u g z) ∂pertCouplingMeasure N N
        ∂pertParamMeasure N := by
      dsimp only [Fg]
      exact integral_prod_symm _ hg_int
    have hint_u : Integrable (fun u : Fin N → ℝ ↦
        ∫ z, Real.log (pertPartition N N β h (pertScale N) u g z) ∂pertCouplingMeasure N N)
        (pertParamMeasure N) := by
      let swapf : (Fin N → ℝ) × (PertSpinIdx N N → ℝ) → ℝ :=
        fun q ↦ Real.log (pertPartition N N β h (pertScale N) q.1 g q.2)
      have hswap : Integrable swapf ((pertParamMeasure N).prod (pertCouplingMeasure N N)) :=
        ((Measure.measurePreserving_swap).integrable_comp_emb
          MeasurableEquiv.prodComm.measurableEmbedding).mp hg_int
      exact hswap.integral_prod_left
    rw [hFg_symm]
    constructor
    · have hpt : ∀ u : Fin N → ℝ, Real.log (skPartition N β h g) ≤
          ∫ z, Real.log (pertPartition N N β h (pertScale N) u g z) ∂pertCouplingMeasure N N :=
        fun u ↦ log_skPartition_le_integral_log_pertPartition N N β h (pertScale N) u g
      have hm := integral_mono (integrable_const _) hint_u hpt
      simpa only [integral_const, probReal_univ, one_smul] using hm
    · have hae_u : ∀ᵐ u ∂pertParamMeasure N,
          (∫ z, Real.log (pertPartition N N β h (pertScale N) u g z)
              ∂pertCouplingMeasure N N) ≤
            Real.log (skPartition N β h g) + 2 / 3 * (pertScale N) ^ 2 := by
        filter_upwards [ae_pertParamMeasure_mem N] with u hu
        exact integral_log_pertPartition_le hN β h (pertScale N) hu g
      have hm := integral_mono_ae hint_u (integrable_const _) hae_u
      simpa only [integral_const, probReal_univ, one_smul] using hm
  have hlo : (∫ g, Real.log (skPartition N β h g) ∂skCouplingMeasure N) ≤
      ∫ g, Fg g ∂skCouplingMeasure N :=
    integral_mono_ae hint_sk hint_Fg (hFg_ae.mono fun _ h ↦ h.1)
  have hhi : (∫ g, Fg g ∂skCouplingMeasure N) ≤
      (∫ g, Real.log (skPartition N β h g) ∂skCouplingMeasure N) +
        2 / 3 * (pertScale N) ^ 2 := by
    have hm := integral_mono_ae hint_Fg (hint_sk.add (integrable_const _))
      (hFg_ae.mono fun _ h ↦ h.2)
    have hadd :
        (∫ g, Real.log (skPartition N β h g) + 2 / 3 * (pertScale N) ^ 2
            ∂skCouplingMeasure N) =
          (∫ g, Real.log (skPartition N β h g) ∂skCouplingMeasure N) +
            2 / 3 * (pertScale N) ^ 2 := by
      rw [integral_add (f := fun g ↦ Real.log (skPartition N β h g))
          (g := fun _ ↦ 2 / 3 * (pertScale N) ^ 2) hint_sk (integrable_const _),
        integral_const, probReal_univ, one_smul]
    exact hm.trans_eq hadd
  have hscale :
      (N : ℝ)⁻¹ * (2 / 3 * (pertScale N) ^ 2) =
        (2 / 3 : ℝ) * (N : ℝ) ^ (-(1 : ℝ) / 4) := by
    dsimp only [pertScale]
    have hrpow2 : ((N : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 = (N : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ ((3 : ℝ) / 8)) 2, ← Real.rpow_mul hNpos.le]
      norm_num
    rw [hrpow2, mul_left_comm, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hNpos]
    norm_num
  rw [pertQuenchedFreeEnergy_def, skQuenchedFreeEnergy_def, hJ_eq]
  constructor
  · have hm := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hNpos.le)
    linarith
  · have hm := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hNpos.le)
    rw [mul_add, hscale] at hm
    linarith

end FreeEnergyComparison

section ExtendedPerturbation

/-- Restriction of `(N + m)` Ising spins to the first `N` coordinates. -/
def pertExtSpinRestr {N m : ℕ} (σ : Fin (N + m) → Bool) : Fin N → Bool :=
  fun i ↦ σ (Fin.castAdd m i)

/-- Extended `(N + m)`-spin SK partition function with `N`-spin multi-spin perturbation. -/
noncomputable def pertExtPartition (N m : ℕ) (β_eff h s : ℝ) (u : Fin N → ℝ)
    (g : Fin (N + m) × Fin (N + m) → ℝ) (z : PertSpinIdx N N → ℝ) : ℝ :=
  ∑ σ : Fin (N + m) → Bool, Real.exp
    (β_eff * skHamiltonian g σ + h * ∑ i : Fin (N + m), isingSpin (σ i) +
      pertHamiltonian s u z (pertExtSpinRestr σ))

lemma pertExtPartition_def (N m : ℕ) (β_eff h s : ℝ) (u : Fin N → ℝ)
    (g : Fin (N + m) × Fin (N + m) → ℝ) (z : PertSpinIdx N N → ℝ) :
    pertExtPartition N m β_eff h s u g z = ∑ σ : Fin (N + m) → Bool, Real.exp
      (β_eff * skHamiltonian g σ + h * ∑ i : Fin (N + m), isingSpin (σ i) +
        pertHamiltonian s u z (pertExtSpinRestr σ)) := rfl

theorem pertExtPartition_pos (N m : ℕ) (β_eff h s : ℝ) (u : Fin N → ℝ)
    (g : Fin (N + m) × Fin (N + m) → ℝ) (z : PertSpinIdx N N → ℝ) :
    0 < pertExtPartition N m β_eff h s u g z :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Extended `(N + m)`-spin perturbed Gibbs weight. -/
noncomputable def pertExtWeight {N m : ℕ} (β_eff h s : ℝ) (u : Fin N → ℝ)
    (g : Fin (N + m) × Fin (N + m) → ℝ) (z : PertSpinIdx N N → ℝ)
    (σ : Fin (N + m) → Bool) : ℝ :=
  Real.exp (β_eff * skHamiltonian g σ + h * ∑ i : Fin (N + m), isingSpin (σ i) +
      pertHamiltonian s u z (pertExtSpinRestr σ)) /
    pertExtPartition N m β_eff h s u g z

lemma pertExtWeight_nonneg {N m : ℕ} (β_eff h s : ℝ) (u : Fin N → ℝ)
    (g : Fin (N + m) × Fin (N + m) → ℝ) (z : PertSpinIdx N N → ℝ)
    (σ : Fin (N + m) → Bool) :
    0 ≤ pertExtWeight β_eff h s u g z σ :=
  div_nonneg (Real.exp_pos _).le (pertExtPartition_pos N m β_eff h s u g z).le

lemma sum_pertExtWeight {N m : ℕ} (β_eff h s : ℝ) (u : Fin N → ℝ)
    (g : Fin (N + m) × Fin (N + m) → ℝ) (z : PertSpinIdx N N → ℝ) :
    ∑ σ : Fin (N + m) → Bool, pertExtWeight β_eff h s u g z σ = 1 := by
  simp only [pertExtWeight, ← Finset.sum_div, ← pertExtPartition_def]
  exact div_self (pertExtPartition_pos N m β_eff h s u g z).ne'

/-- Joint disorder-and-parameter measure for the `(N + m)`-spin extended perturbed SK model. -/
noncomputable def pertExtJointMeasure (N m : ℕ) :
    Measure ((Fin (N + m) × Fin (N + m) → ℝ) ×
      (PertSpinIdx N N → ℝ) × (Fin N → ℝ)) :=
  (skCouplingMeasure (N + m)).prod ((pertCouplingMeasure N N).prod (pertParamMeasure N))

instance instIsProbabilityMeasurePertExtJointMeasure (N m : ℕ) :
    IsProbabilityMeasure (pertExtJointMeasure N m) := by
  dsimp only [pertExtJointMeasure]
  infer_instance

lemma continuous_pertExtPartition (N m : ℕ) (β_eff h s : ℝ) :
    Continuous (fun ω : (Fin (N + m) × Fin (N + m) → ℝ) ×
        (PertSpinIdx N N → ℝ) × (Fin N → ℝ) ↦
      pertExtPartition N m β_eff h s ω.2.2 ω.1 ω.2.1) := by
  simp_rw [pertExtPartition_def, skHamiltonian_def]
  refine continuous_finsetSum Finset.univ fun σ _ ↦ Real.continuous_exp.comp ?_
  have h1 : Continuous (fun ω : (Fin (N + m) × Fin (N + m) → ℝ) ×
        (PertSpinIdx N N → ℝ) × (Fin N → ℝ) ↦
      β_eff * ((Real.sqrt (2 * ((N + m : ℕ) : ℝ)))⁻¹ *
        ∑ p : Fin (N + m) × Fin (N + m), ω.1 p * isingSpin (σ p.1) * isingSpin (σ p.2))) :=
    continuous_const.mul (continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
      (((continuous_apply p).comp continuous_fst).mul continuous_const).mul continuous_const))
  have h2 : Continuous (fun ω : (Fin (N + m) × Fin (N + m) → ℝ) ×
        (PertSpinIdx N N → ℝ) × (Fin N → ℝ) ↦
      pertHamiltonian s ω.2.2 ω.2.1 (pertExtSpinRestr σ)) :=
    (continuous_pertHamiltonian s (pertExtSpinRestr σ)).comp
      (continuous_snd.snd.prodMk continuous_snd.fst)
  exact (h1.add continuous_const).add h2

lemma integrable_log_pertExtPartition (N m : ℕ) (β_eff h s : ℝ) :
    Integrable (fun ω : (Fin (N + m) × Fin (N + m) → ℝ) ×
        (PertSpinIdx N N → ℝ) × (Fin N → ℝ) ↦
      Real.log (pertExtPartition N m β_eff h s ω.2.2 ω.1 ω.2.1))
      (pertExtJointMeasure N m) := by
  have hcont : Continuous (fun ω : (Fin (N + m) × Fin (N + m) → ℝ) ×
        (PertSpinIdx N N → ℝ) × (Fin N → ℝ) ↦
      Real.log (pertExtPartition N m β_eff h s ω.2.2 ω.1 ω.2.1)) :=
    Continuous.log (continuous_pertExtPartition N m β_eff h s)
      fun ω ↦ (pertExtPartition_pos N m β_eff h s ω.2.2 ω.1 ω.2.1).ne'
  let C (ω : (Fin (N + m) × Fin (N + m) → ℝ) ×
      (PertSpinIdx N N → ℝ) × (Fin N → ℝ)) : ℝ :=
    |β_eff| * ((Real.sqrt (2 * ((N + m : ℕ) : ℝ)))⁻¹ *
        ∑ p : Fin (N + m) × Fin (N + m), |ω.1 p|) +
      |h| * ((N + m : ℕ) : ℝ) +
      |s| * ∑ p : Fin N, pertWeight p.1 * 2 *
        ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
          ∑ α : Fin (p.1 + 1) → Fin N, |ω.2.1 ⟨p, α⟩|)
  have hg_int (p : Fin (N + m) × Fin (N + m)) :
      Integrable (fun ω : (Fin (N + m) × Fin (N + m) → ℝ) ×
          (PertSpinIdx N N → ℝ) × (Fin N → ℝ) ↦ |ω.1 p|)
        (pertExtJointMeasure N m) := by
    have h1 : Integrable (fun g : Fin (N + m) × Fin (N + m) → ℝ ↦ |g p|)
        (skCouplingMeasure (N + m)) := by
      simpa [Real.norm_eq_abs] using
        ((memLp_two_eval_skCoupling (N + m) p).integrable one_le_two).norm
    exact h1.comp_fst _
  have hz_int (idx : PertSpinIdx N N) :
      Integrable (fun ω : (Fin (N + m) × Fin (N + m) → ℝ) ×
          (PertSpinIdx N N → ℝ) × (Fin N → ℝ) ↦ |ω.2.1 idx|)
        (pertExtJointMeasure N m) := by
    have h1 : Integrable (fun z : PertSpinIdx N N → ℝ ↦ |z idx|)
        (pertCouplingMeasure N N) := by
      simpa [Real.norm_eq_abs] using
        ((memLp_two_eval_pertCoupling N N idx).integrable one_le_two).norm
    exact (h1.comp_fst (pertParamMeasure N)).comp_snd (skCouplingMeasure (N + m))
  have hdom : Integrable (fun ω ↦ ((N + m : ℕ) : ℝ) * Real.log 2 + C ω)
      (pertExtJointMeasure N m) := by
    refine (integrable_const _).add (((((integrable_finsetSum Finset.univ fun p _ ↦
      hg_int p).const_mul _).const_mul _).add (integrable_const _)).add ?_)
    exact (integrable_finsetSum Finset.univ fun p _ ↦
      ((integrable_finsetSum Finset.univ fun α _ ↦
        hz_int ⟨p, α⟩).const_mul _).const_mul _).const_mul _
  have hae_u : ∀ᵐ ω ∂pertExtJointMeasure N m,
      ∀ p : Fin N, ω.2.2 p ∈ Set.Icc (1 : ℝ) 2 := by
    have h1 : ∀ᵐ q : (PertSpinIdx N N → ℝ) × (Fin N → ℝ)
        ∂((pertCouplingMeasure N N).prod (pertParamMeasure N)),
        ∀ p : Fin N, q.2 p ∈ Set.Icc (1 : ℝ) 2 :=
      TauCeti.ae_of_ae_snd (ae_pertParamMeasure_mem N)
    exact TauCeti.ae_of_ae_snd (μ := skCouplingMeasure (N + m)) h1
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [hae_u] with ω hu
  have hterm (σ : Fin (N + m) → Bool) :
      |β_eff * skHamiltonian ω.1 σ + h * ∑ i : Fin (N + m), isingSpin (σ i) +
        pertHamiltonian s ω.2.2 ω.2.1 (pertExtSpinRestr σ)| ≤ C ω := by
    have hH : |skHamiltonian ω.1 σ| ≤
        (Real.sqrt (2 * ((N + m : ℕ) : ℝ)))⁻¹ *
          ∑ p : Fin (N + m) × Fin (N + m), |ω.1 p| := by
      rw [skHamiltonian_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      gcongr
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ by
        simp [abs_mul, abs_isingSpin])
    have hmag : |∑ i : Fin (N + m), isingSpin (σ i)| ≤ ((N + m : ℕ) : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_isingSpin])
    have hpert : |pertHamiltonian s ω.2.2 ω.2.1 (pertExtSpinRestr σ)| ≤
        |s| * ∑ p : Fin N, pertWeight p.1 * 2 *
          ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
            ∑ α : Fin (p.1 + 1) → Fin N, |ω.2.1 ⟨p, α⟩|) := by
      rw [pertHamiltonian_def, abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (pertWeight_nonneg p.1),
        abs_of_nonneg (by linarith [(hu p).1])]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (hu p).2 (pertWeight_nonneg p.1))
        (abs_pertTermField_le p ω.2.1 (pertExtSpinRestr σ))
        (abs_nonneg _) (mul_nonneg (pertWeight_nonneg p.1) (by norm_num))
    calc |β_eff * skHamiltonian ω.1 σ + h * ∑ i : Fin (N + m), isingSpin (σ i) +
            pertHamiltonian s ω.2.2 ω.2.1 (pertExtSpinRestr σ)|
        ≤ |β_eff * skHamiltonian ω.1 σ + h * ∑ i : Fin (N + m), isingSpin (σ i)| +
            |pertHamiltonian s ω.2.2 ω.2.1 (pertExtSpinRestr σ)| := abs_add_le _ _
      _ ≤ (|β_eff * skHamiltonian ω.1 σ| + |h * ∑ i : Fin (N + m), isingSpin (σ i)|) +
            |pertHamiltonian s ω.2.2 ω.2.1 (pertExtSpinRestr σ)| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (|β_eff| * ((Real.sqrt (2 * ((N + m : ℕ) : ℝ)))⁻¹ *
              ∑ p : Fin (N + m) × Fin (N + m), |ω.1 p|) +
            |h| * ((N + m : ℕ) : ℝ)) +
            |s| * ∑ p : Fin N, pertWeight p.1 * 2 *
              ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
                ∑ α : Fin (p.1 + 1) → Fin N, |ω.2.1 ⟨p, α⟩|) := by
          rw [abs_mul, abs_mul]
          exact add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hH (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hmag (abs_nonneg _))) hpert
      _ = C ω := rfl
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hlo : Real.exp (-C ω) ≤ pertExtPartition N m β_eff h s ω.2.2 ω.1 ω.2.1 := by
      rw [pertExtPartition_def]
      exact (Real.exp_le_exp.mpr (neg_le_of_abs_le (hterm (fun _ ↦ true)))).trans
        (Finset.single_le_sum (f := fun σ : Fin (N + m) → Bool ↦ Real.exp
            (β_eff * skHamiltonian ω.1 σ + h * ∑ i : Fin (N + m), isingSpin (σ i) +
              pertHamiltonian s ω.2.2 ω.2.1 (pertExtSpinRestr σ)))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (fun _ ↦ true)))
    have h1 := Real.log_le_log (Real.exp_pos (-C ω)) hlo
    rw [Real.log_exp] at h1
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (N + m))
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  · have hup : pertExtPartition N m β_eff h s ω.2.2 ω.1 ω.2.1 ≤
        (2 : ℝ) ^ (N + m) * Real.exp (C ω) := by
      rw [pertExtPartition_def]
      exact (Finset.sum_le_sum fun σ _ ↦
        Real.exp_le_exp.mpr ((le_abs_self _).trans (hterm σ))).trans_eq (by simp)
    exact (Real.log_le_log (pertExtPartition_pos N m β_eff h s ω.2.2 ω.1 ω.2.1) hup).trans_eq
      (by rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp])

lemma integrable_log_pertExtPartition_z (N m : ℕ) (β_eff h s : ℝ)
    (u : Fin N → ℝ) (g : Fin (N + m) × Fin (N + m) → ℝ) :
    Integrable (fun z : PertSpinIdx N N → ℝ ↦
      Real.log (pertExtPartition N m β_eff h s u g z)) (pertCouplingMeasure N N) := by
  have hpart_cont : Continuous (fun z : PertSpinIdx N N → ℝ ↦
      pertExtPartition N m β_eff h s u g z) := by
    simp_rw [pertExtPartition_def]
    refine continuous_finsetSum Finset.univ fun σ _ ↦ Real.continuous_exp.comp ?_
    refine continuous_const.add ?_
    rw [show (fun z ↦ pertHamiltonian s u z (pertExtSpinRestr σ)) =
        fun z ↦ s * ∑ p : Fin N, pertWeight p.1 * u p *
          pertTermField p z (pertExtSpinRestr σ) by rfl]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
      continuous_const.mul (continuous_pertTermField p (pertExtSpinRestr σ)))
  have hcont : Continuous (fun z : PertSpinIdx N N → ℝ ↦
      Real.log (pertExtPartition N m β_eff h s u g z)) :=
    Continuous.log hpart_cont fun z ↦ (pertExtPartition_pos N m β_eff h s u g z).ne'
  let b (σ : Fin (N + m) → Bool) : ℝ :=
    β_eff * skHamiltonian g σ + h * ∑ i : Fin (N + m), isingSpin (σ i)
  let B₀ : ℝ := ∑ σ : Fin (N + m) → Bool, |b σ|
  let C (z : PertSpinIdx N N → ℝ) : ℝ :=
    B₀ + |s| * ∑ p : Fin N, pertWeight p.1 * |u p| *
      ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
        ∑ α : Fin (p.1 + 1) → Fin N, |z ⟨p, α⟩|)
  have hz_int (idx : PertSpinIdx N N) :
      Integrable (fun z : PertSpinIdx N N → ℝ ↦ |z idx|) (pertCouplingMeasure N N) := by
    simpa [Real.norm_eq_abs] using
      ((memLp_two_eval_pertCoupling N N idx).integrable one_le_two).norm
  have hdom : Integrable (fun z ↦ ((N + m : ℕ) : ℝ) * Real.log 2 + C z)
      (pertCouplingMeasure N N) :=
    (integrable_const _).add ((integrable_const B₀).add
      ((integrable_finsetSum Finset.univ fun p _ ↦
        ((integrable_finsetSum Finset.univ fun α _ ↦
          hz_int ⟨p, α⟩).const_mul _).const_mul _).const_mul _))
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have hterm (σ : Fin (N + m) → Bool) :
      |b σ + pertHamiltonian s u z (pertExtSpinRestr σ)| ≤ C z := by
    have hb : |b σ| ≤ B₀ :=
      Finset.single_le_sum (fun τ _ ↦ abs_nonneg (b τ)) (Finset.mem_univ σ)
    have hp : |pertHamiltonian s u z (pertExtSpinRestr σ)| ≤
        |s| * ∑ p : Fin N, pertWeight p.1 * |u p| *
          ((Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
            ∑ α : Fin (p.1 + 1) → Fin N, |z ⟨p, α⟩|) := by
      rw [pertHamiltonian_def, abs_mul]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (pertWeight_nonneg p.1)]
      refine mul_le_mul_of_nonneg_left (abs_pertTermField_le p z (pertExtSpinRestr σ))
        (mul_nonneg (pertWeight_nonneg p.1) (abs_nonneg (u p)))
    exact (abs_add_le _ _).trans (add_le_add hb hp)
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hlo : Real.exp (-C z) ≤ pertExtPartition N m β_eff h s u g z := by
      rw [pertExtPartition_def]
      exact (Real.exp_le_exp.mpr (neg_le_of_abs_le (hterm (fun _ ↦ true)))).trans
        (Finset.single_le_sum (f := fun σ : Fin (N + m) → Bool ↦ Real.exp
            (β_eff * skHamiltonian g σ + h * ∑ i : Fin (N + m), isingSpin (σ i) +
              pertHamiltonian s u z (pertExtSpinRestr σ)))
          (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ (fun _ ↦ true)))
    have h1 := Real.log_le_log (Real.exp_pos (-C z)) hlo
    rw [Real.log_exp] at h1
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (N + m))
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  · have hup : pertExtPartition N m β_eff h s u g z ≤ (2 : ℝ) ^ (N + m) * Real.exp (C z) := by
      rw [pertExtPartition_def]
      exact (Finset.sum_le_sum fun σ _ ↦
        Real.exp_le_exp.mpr ((le_abs_self _).trans (hterm σ))).trans_eq (by simp)
    exact (Real.log_le_log (pertExtPartition_pos N m β_eff h s u g z) hup).trans_eq
      (by rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_pow, Real.log_exp])

private lemma two_mul_log_skPartition_ext_le (N m : ℕ) (β h s : ℝ) (u : Fin N → ℝ)
    (g : Fin (N + m) × Fin (N + m) → ℝ) (z : PertSpinIdx N N → ℝ) :
    2 * Real.log (skPartition (N + m) β h g) ≤
      Real.log (pertExtPartition N m β h s u g z) +
        Real.log (pertExtPartition N m β h s u g (-z)) := by
  let b (σ : Fin (N + m) → Bool) : ℝ :=
    β * skHamiltonian g σ + h * ∑ i : Fin (N + m), isingSpin (σ i)
  let f1 (σ : Fin (N + m) → Bool) : ℝ :=
    Real.exp ((b σ + pertHamiltonian s u z (pertExtSpinRestr σ)) / 2)
  let f2 (σ : Fin (N + m) → Bool) : ℝ :=
    Real.exp ((b σ - pertHamiltonian s u z (pertExtSpinRestr σ)) / 2)
  have hsq : (skPartition (N + m) β h g) ^ 2 ≤
      pertExtPartition N m β h s u g z * pertExtPartition N m β h s u g (-z) := by
    have hid : skPartition (N + m) β h g = ∑ σ : Fin (N + m) → Bool, f1 σ * f2 σ := by
      rw [skPartition_def]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      dsimp only [f1, f2]
      rw [← Real.exp_add]
      congr 1; dsimp only [b]; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f1 f2
    have hf1 : ∑ σ : Fin (N + m) → Bool, f1 σ ^ 2 = pertExtPartition N m β h s u g z := by
      rw [pertExtPartition_def]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      dsimp only [f1]; rw [← Real.exp_nat_mul]; congr 1; dsimp only [b]; ring
    have hf2 : ∑ σ : Fin (N + m) → Bool, f2 σ ^ 2 =
        pertExtPartition N m β h s u g (-z) := by
      rw [pertExtPartition_def]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      dsimp only [f2]; rw [← Real.exp_nat_mul, pertHamiltonian_neg]; congr 1; dsimp only [b]; ring
    rw [← hid, hf1, hf2] at hcs
    exact hcs
  have hlog := Real.log_le_log (sq_pos_of_pos (skPartition_pos (N + m) β h g)) hsq
  rw [Real.log_pow, Real.log_mul (pertExtPartition_pos N m β h s u g z).ne'
    (pertExtPartition_pos N m β h s u g (-z)).ne', Nat.cast_ofNat] at hlog
  exact hlog

lemma log_skPartition_le_integral_log_pertExtPartition (N m : ℕ) (β h s : ℝ)
    (u : Fin N → ℝ) (g : Fin (N + m) × Fin (N + m) → ℝ) :
    Real.log (skPartition (N + m) β h g) ≤
      ∫ z, Real.log (pertExtPartition N m β h s u g z) ∂pertCouplingMeasure N N := by
  let f : (PertSpinIdx N N → ℝ) → ℝ :=
    fun z ↦ Real.log (pertExtPartition N m β h s u g z)
  let fn : (PertSpinIdx N N → ℝ) → ℝ :=
    fun z ↦ Real.log (pertExtPartition N m β h s u g (-z))
  have hint : Integrable f (pertCouplingMeasure N N) :=
    integrable_log_pertExtPartition_z N m β h s u g
  have hmp := measurePreserving_neg_pertCoupling N N
  let negE : (PertSpinIdx N N → ℝ) ≃ᵐ (PertSpinIdx N N → ℝ) :=
    ⟨Equiv.neg _, measurable_neg, measurable_neg⟩
  have hint_neg : Integrable fn (pertCouplingMeasure N N) :=
    hmp.integrable_comp_of_integrable hint
  have hneg : (∫ z, fn z ∂pertCouplingMeasure N N) = ∫ z, f z ∂pertCouplingMeasure N N :=
    hmp.integral_comp negE.measurableEmbedding f
  have hmono : (∫ _ : PertSpinIdx N N → ℝ, 2 * Real.log (skPartition (N + m) β h g)
      ∂pertCouplingMeasure N N) ≤
      ∫ z, f z + fn z ∂pertCouplingMeasure N N :=
    integral_mono (integrable_const _) (Integrable.add hint hint_neg)
      (fun z ↦ two_mul_log_skPartition_ext_le N m β h s u g z)
  rw [integral_const, probReal_univ, one_smul, integral_add hint hint_neg,
    hneg, ← two_mul] at hmono
  exact le_of_mul_le_mul_left hmono two_pos

lemma integral_log_pertExtPartition_le {N m : ℕ} (hN : 1 ≤ N) (β h s : ℝ)
    {u : Fin N → ℝ} (hu : ∀ p : Fin N, u p ∈ Set.Icc (1 : ℝ) 2)
    (g : Fin (N + m) × Fin (N + m) → ℝ) :
    (∫ z, Real.log (pertExtPartition N m β h s u g z) ∂pertCouplingMeasure N N) ≤
      Real.log (skPartition (N + m) β h g) + 2 / 3 * s ^ 2 := by
  let Z0 : ℝ := skPartition (N + m) β h g
  let c : ℝ := Z0 * Real.exp (2 / 3 * s ^ 2)
  have hZ0_pos : 0 < Z0 := skPartition_pos (N + m) β h g
  have hc_pos : 0 < c := mul_pos hZ0_pos (Real.exp_pos _)
  have hexp_int_single (σ : Fin (N + m) → Bool) :
      Integrable (fun z : PertSpinIdx N N → ℝ ↦
          Real.exp (pertHamiltonian s u z (pertExtSpinRestr σ)))
        (pertCouplingMeasure N N) := by
    have heq : (fun z : PertSpinIdx N N → ℝ ↦
          Real.exp (pertHamiltonian s u z (pertExtSpinRestr σ))) =
        fun z ↦ ∏ idx : PertSpinIdx N N,
          Real.exp (s * pertWeight idx.1.1 * u idx.1 *
            (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹ *
            (∏ j : Fin (idx.1.1 + 1), isingSpin ((pertExtSpinRestr σ) (idx.2 j))) * z idx) := by
      ext z
      rw [pertHamiltonian_def, Finset.mul_sum, Real.exp_sum]
      have hprod_p : ∀ p : Fin N,
          Real.exp (s * (pertWeight p.1 * u p * pertTermField p z (pertExtSpinRestr σ))) =
            ∏ α : Fin (p.1 + 1) → Fin N,
              Real.exp (s * pertWeight p.1 * u p *
                (Real.sqrt ((N : ℝ) ^ (p.1 + 1)))⁻¹ *
                (∏ j : Fin (p.1 + 1), isingSpin ((pertExtSpinRestr σ) (α j))) *
                z ⟨p, α⟩) := fun p ↦ by
        rw [pertTermField_def, ← mul_assoc, ← mul_assoc, ← mul_assoc,
          Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun α _ ↦ ?_
        ring_nf
      simp_rw [hprod_p]
      exact (Fintype.prod_sigma (f := fun idx : PertSpinIdx N N ↦
        Real.exp (s * pertWeight idx.1.1 * u idx.1 * (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹ *
          (∏ j : Fin (idx.1.1 + 1), isingSpin ((pertExtSpinRestr σ) (idx.2 j))) *
          z idx))).symm
    rw [heq, pertCouplingMeasure_def]
    exact Integrable.fintype_prod (μ := fun _ : PertSpinIdx N N ↦ gaussianReal 0 1)
      fun idx ↦ by
        simpa using integrable_exp_mul_gaussianReal
          (s * pertWeight idx.1.1 * u idx.1 * (Real.sqrt ((N : ℝ) ^ (idx.1.1 + 1)))⁻¹ *
            ∏ j : Fin (idx.1.1 + 1), isingSpin ((pertExtSpinRestr σ) (idx.2 j)))
  have hpart_int : Integrable (fun z ↦ pertExtPartition N m β h s u g z)
      (pertCouplingMeasure N N) := by
    simp_rw [pertExtPartition_def, add_assoc]
    have hsplit : (fun z : PertSpinIdx N N → ℝ ↦
        ∑ σ : Fin (N + m) → Bool, Real.exp (β * skHamiltonian g σ +
          (h * ∑ i : Fin (N + m), isingSpin (σ i) +
            pertHamiltonian s u z (pertExtSpinRestr σ)))) =
        fun z ↦ ∑ σ : Fin (N + m) → Bool,
          Real.exp (β * skHamiltonian g σ + h * ∑ i : Fin (N + m), isingSpin (σ i)) *
            Real.exp (pertHamiltonian s u z (pertExtSpinRestr σ)) := by
      ext z
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← add_assoc, Real.exp_add]
    rw [hsplit]
    exact integrable_finsetSum Finset.univ fun σ _ ↦ (hexp_int_single σ).const_mul _
  have hEZ_le : (∫ z, pertExtPartition N m β h s u g z ∂pertCouplingMeasure N N) ≤ c := by
    have hsplit : (fun z : PertSpinIdx N N → ℝ ↦ pertExtPartition N m β h s u g z) =
        fun z ↦ ∑ σ : Fin (N + m) → Bool,
          Real.exp (β * skHamiltonian g σ + h * ∑ i : Fin (N + m), isingSpin (σ i)) *
            Real.exp (pertHamiltonian s u z (pertExtSpinRestr σ)) := by
      ext z
      rw [pertExtPartition_def]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Real.exp_add]
    rw [hsplit, integral_finsetSum Finset.univ fun σ _ ↦ (hexp_int_single σ).const_mul _]
    calc ∑ σ : Fin (N + m) → Bool, ∫ z,
            Real.exp (β * skHamiltonian g σ + h * ∑ i : Fin (N + m), isingSpin (σ i)) *
              Real.exp (pertHamiltonian s u z (pertExtSpinRestr σ)) ∂pertCouplingMeasure N N
        = ∑ σ : Fin (N + m) → Bool,
            Real.exp (β * skHamiltonian g σ + h * ∑ i : Fin (N + m), isingSpin (σ i)) *
              ∫ z, Real.exp (pertHamiltonian s u z (pertExtSpinRestr σ))
                ∂pertCouplingMeasure N N := by
          refine Finset.sum_congr rfl fun σ _ ↦ integral_const_mul _ _
      _ ≤ ∑ σ : Fin (N + m) → Bool,
            Real.exp (β * skHamiltonian g σ + h * ∑ i : Fin (N + m), isingSpin (σ i)) *
              Real.exp (2 / 3 * s ^ 2) := by
          refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_of_nonneg_left
            (integral_exp_pertHamiltonian_le hN s hu (pertExtSpinRestr σ)) (Real.exp_pos _).le
      _ = c := by rw [← Finset.sum_mul]; rfl
  have hpt (z : PertSpinIdx N N → ℝ) :
      Real.log (pertExtPartition N m β h s u g z) ≤
        Real.log c + (pertExtPartition N m β h s u g z / c - 1) := by
    have hdiv_pos : 0 < pertExtPartition N m β h s u g z / c :=
      div_pos (pertExtPartition_pos N m β h s u g z) hc_pos
    have h1 := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div (pertExtPartition_pos N m β h s u g z).ne' hc_pos.ne'] at h1
    linarith
  have hint_log := integrable_log_pertExtPartition_z N m β h s u g
  have hint_rhs : Integrable (fun z ↦ Real.log c + (pertExtPartition N m β h s u g z / c - 1))
      (pertCouplingMeasure N N) :=
    (integrable_const _).add ((hpart_int.div_const c).sub (integrable_const 1))
  have hmono := integral_mono hint_log hint_rhs hpt
  have hrhs_eq :
      (∫ z, Real.log c + (pertExtPartition N m β h s u g z / c - 1) ∂pertCouplingMeasure N N) =
        Real.log c +
          ((∫ z, pertExtPartition N m β h s u g z ∂pertCouplingMeasure N N) / c - 1) := by
    rw [integral_add (f := fun _ ↦ Real.log c)
        (g := fun z ↦ pertExtPartition N m β h s u g z / c - 1)
        (integrable_const _) ((hpart_int.div_const c).sub (integrable_const 1)),
      integral_sub (f := fun z ↦ pertExtPartition N m β h s u g z / c) (g := fun _ ↦ 1)
        (hpart_int.div_const c) (integrable_const 1),
      integral_const, probReal_univ, one_smul,
      integral_const, probReal_univ, one_smul,
      integral_div]
  rw [hrhs_eq] at hmono
  have hdiv_le :
      (∫ z, pertExtPartition N m β h s u g z ∂pertCouplingMeasure N N) / c - 1 ≤ 0 := by
    linarith [div_le_one_of_le₀ hEZ_le hc_pos.le]
  have hlogc : Real.log c = Real.log Z0 + 2 / 3 * s ^ 2 := by
    dsimp only [c]
    rw [Real.log_mul hZ0_pos.ne' (Real.exp_ne_zero _), Real.log_exp]
  linarith

/-- Extended `(N + m)`-spin perturbed-vs-unperturbed log-partition comparison for `N ≥ 1`. -/
theorem pertExt_sub_sk_bounds {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (β h : ℝ) :
    0 ≤ (∫ ω, Real.log (pertExtPartition N m β h (pertScale N) ω.2.2 ω.1 ω.2.1)
          ∂pertExtJointMeasure N m) -
          (∫ g, Real.log (skPartition (N + m) β h g) ∂skCouplingMeasure (N + m)) ∧
      (∫ ω, Real.log (pertExtPartition N m β h (pertScale N) ω.2.2 ω.1 ω.2.1)
          ∂pertExtJointMeasure N m) -
          (∫ g, Real.log (skPartition (N + m) β h g) ∂skCouplingMeasure (N + m)) ≤
        2 / 3 * (pertScale N) ^ 2 := by
  have hint_J := integrable_log_pertExtPartition N m β h (pertScale N)
  have hint_sk := integrable_log_skPartition (N + m) β h
  have hae_g_int : ∀ᵐ g ∂skCouplingMeasure (N + m),
      Integrable (fun p : (PertSpinIdx N N → ℝ) × (Fin N → ℝ) ↦
        Real.log (pertExtPartition N m β h (pertScale N) p.2 g p.1))
        ((pertCouplingMeasure N N).prod (pertParamMeasure N)) :=
    (integrable_prod_iff hint_J.aestronglyMeasurable).mp hint_J |>.1
  let Fg (g : Fin (N + m) × Fin (N + m) → ℝ) : ℝ :=
    ∫ p : (PertSpinIdx N N → ℝ) × (Fin N → ℝ),
      Real.log (pertExtPartition N m β h (pertScale N) p.2 g p.1)
      ∂((pertCouplingMeasure N N).prod (pertParamMeasure N))
  have hint_Fg : Integrable Fg (skCouplingMeasure (N + m)) :=
    hint_J.integral_prod_left
  have hJ_eq : (∫ ω, Real.log (pertExtPartition N m β h (pertScale N) ω.2.2 ω.1 ω.2.1)
      ∂pertExtJointMeasure N m) = ∫ g, Fg g ∂skCouplingMeasure (N + m) := by
    dsimp only [pertExtJointMeasure, Fg]
    exact integral_prod _ hint_J
  have hFg_ae : ∀ᵐ g ∂skCouplingMeasure (N + m),
      Real.log (skPartition (N + m) β h g) ≤ Fg g ∧
        Fg g ≤ Real.log (skPartition (N + m) β h g) + 2 / 3 * (pertScale N) ^ 2 := by
    filter_upwards [hae_g_int] with g hg_int
    have hFg_symm : Fg g = ∫ u, ∫ z,
        Real.log (pertExtPartition N m β h (pertScale N) u g z) ∂pertCouplingMeasure N N
        ∂pertParamMeasure N := by
      dsimp only [Fg]
      exact integral_prod_symm _ hg_int
    have hint_u : Integrable (fun u : Fin N → ℝ ↦
        ∫ z, Real.log (pertExtPartition N m β h (pertScale N) u g z) ∂pertCouplingMeasure N N)
        (pertParamMeasure N) := by
      let swapf : (Fin N → ℝ) × (PertSpinIdx N N → ℝ) → ℝ :=
        fun q ↦ Real.log (pertExtPartition N m β h (pertScale N) q.1 g q.2)
      have hswap : Integrable swapf ((pertParamMeasure N).prod (pertCouplingMeasure N N)) :=
        ((Measure.measurePreserving_swap).integrable_comp_emb
          MeasurableEquiv.prodComm.measurableEmbedding).mp hg_int
      exact hswap.integral_prod_left
    rw [hFg_symm]
    constructor
    · have hpt : ∀ u : Fin N → ℝ, Real.log (skPartition (N + m) β h g) ≤
          ∫ z, Real.log (pertExtPartition N m β h (pertScale N) u g z)
            ∂pertCouplingMeasure N N :=
        fun u ↦ log_skPartition_le_integral_log_pertExtPartition N m β h (pertScale N) u g
      have hm := integral_mono (integrable_const _) hint_u hpt
      simpa only [integral_const, probReal_univ, one_smul] using hm
    · have hae_u : ∀ᵐ u ∂pertParamMeasure N,
          (∫ z, Real.log (pertExtPartition N m β h (pertScale N) u g z)
              ∂pertCouplingMeasure N N) ≤
            Real.log (skPartition (N + m) β h g) + 2 / 3 * (pertScale N) ^ 2 := by
        filter_upwards [ae_pertParamMeasure_mem N] with u hu
        exact integral_log_pertExtPartition_le hN β h (pertScale N) hu g
      have hm := integral_mono_ae hint_u (integrable_const _) hae_u
      simpa only [integral_const, probReal_univ, one_smul] using hm
  have hlo : (∫ g, Real.log (skPartition (N + m) β h g) ∂skCouplingMeasure (N + m)) ≤
      ∫ g, Fg g ∂skCouplingMeasure (N + m) :=
    integral_mono_ae hint_sk hint_Fg (hFg_ae.mono fun _ h ↦ h.1)
  have hhi : (∫ g, Fg g ∂skCouplingMeasure (N + m)) ≤
      (∫ g, Real.log (skPartition (N + m) β h g) ∂skCouplingMeasure (N + m)) +
        2 / 3 * (pertScale N) ^ 2 := by
    have hm := integral_mono_ae hint_Fg (hint_sk.add (integrable_const _))
      (hFg_ae.mono fun _ h ↦ h.2)
    have hadd :
        (∫ g, Real.log (skPartition (N + m) β h g) + 2 / 3 * (pertScale N) ^ 2
            ∂skCouplingMeasure (N + m)) =
          (∫ g, Real.log (skPartition (N + m) β h g) ∂skCouplingMeasure (N + m)) +
            2 / 3 * (pertScale N) ^ 2 := by
      rw [integral_add (f := fun g ↦ Real.log (skPartition (N + m) β h g))
          (g := fun _ ↦ 2 / 3 * (pertScale N) ^ 2) hint_sk (integrable_const _),
        integral_const, probReal_univ, one_smul]
    exact hm.trans_eq hadd
  rw [hJ_eq]
  exact ⟨sub_nonneg.mpr hlo, sub_le_iff_le_add'.mpr hhi⟩

end ExtendedPerturbation

end ProbabilityTheory
