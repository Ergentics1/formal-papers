module

public import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedSK
public import PaperLib.Probability.SpinGlassConformalKPZ.GaussianPoincare
public import PaperLib.Probability.StatisticalMechanics.ReplicaOverlap.Compactness

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.MeasureTheory.Integral.Bind
public import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Perturbed SK Replica Overlap Law

Constructs the quenched extended perturbed SK Gibbs measure `pertExtGibbsMeasure` on the closed
unit ball of `EuclideanSpace ℝ (Fin N)` and its `(g, z)`-averaged replica overlap law
`pertExtOverlapLawAt N m β_eff h u` for fixed perturbation `u : Fin N → ℝ`.

Proves `IsReplicaOverlapLaw` (`isReplicaOverlapLaw_pertExtOverlapLawAt`), support on
`unitPsdOverlapCone` (`pertExtOverlapLawAt_unitPsdOverlapCone_eq_one`), the finite-replica
integral formula (`integral_pertExtOverlapLawAt_principal`), and continuity in `u`
(`continuous_pertExtOverlapLawAt`).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology ENNReal InnerProductSpace

namespace ProbabilityTheory

section PerturbedGibbsLaw

/-- Unit-sphere spin embedding `σ ↦ N^(-1/2) (isingSpin ∘ σ)` in Euclidean space. -/
noncomputable def pertSpinVec (N : ℕ) (σ : Fin N → Bool) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N ↦ (Real.sqrt (N : ℝ))⁻¹ * isingSpin (σ i))

lemma pertSpinVec_norm_sq {N : ℕ} (hN : 1 ≤ N) (σ : Fin N → Bool) :
    ‖pertSpinVec N σ‖ ^ 2 = 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [EuclideanSpace.norm_sq_eq]
  have hterm (i : Fin N) : ‖pertSpinVec N σ i‖ ^ 2 = (N : ℝ)⁻¹ := by
    change ‖(Real.sqrt (N : ℝ))⁻¹ * isingSpin (σ i)‖ ^ 2 = (N : ℝ)⁻¹
    rw [Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt hNpos.le]
    cases σ i <;> simp [isingSpin_true, isingSpin_false]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ hNpos.ne'

lemma pertSpinVec_norm_le_one (N : ℕ) (σ : Fin N → Bool) :
    ‖pertSpinVec N σ‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [pertSpinVec, EuclideanSpace.norm_eq]
  · have hsq : ‖pertSpinVec N σ‖ ^ 2 = 1 := pertSpinVec_norm_sq hN σ
    nlinarith [norm_nonneg (pertSpinVec N σ)]

/-- Closed unit-ball embedding of Ising spin configurations `σ : Fin N → Bool`. -/
noncomputable def pertSpinBallVec (N : ℕ) (σ : Fin N → Bool) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 :=
  ⟨pertSpinVec N σ, mem_closedBall_zero_iff.mpr (pertSpinVec_norm_le_one N σ)⟩

@[simp]
lemma pertSpinBallVec_coe (N : ℕ) (σ : Fin N → Bool) :
    (pertSpinBallVec N σ : EuclideanSpace ℝ (Fin N)) = pertSpinVec N σ := rfl

lemma pertSpinBallVec_norm {N : ℕ} (hN : 1 ≤ N) (σ : Fin N → Bool) :
    ‖(pertSpinBallVec N σ : EuclideanSpace ℝ (Fin N))‖ = 1 := by
  have hsq : ‖(pertSpinBallVec N σ : EuclideanSpace ℝ (Fin N))‖ ^ 2 = 1 :=
    pertSpinVec_norm_sq hN σ
  nlinarith [norm_nonneg (pertSpinBallVec N σ : EuclideanSpace ℝ (Fin N))]

lemma inner_pertSpinBallVec {N : ℕ} (hN : 1 ≤ N) (σ τ : Fin N → Bool) :
    ⟪(pertSpinBallVec N σ : EuclideanSpace ℝ (Fin N)),
      (pertSpinBallVec N τ : EuclideanSpace ℝ (Fin N))⟫_ℝ =
      siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [PiLp.inner_apply]
  have hterm (i : Fin N) :
      ⟪(pertSpinBallVec N σ : EuclideanSpace ℝ (Fin N)) i,
        (pertSpinBallVec N τ : EuclideanSpace ℝ (Fin N)) i⟫_ℝ =
        (N : ℝ)⁻¹ * (isingSpin (σ i) * isingSpin (τ i)) := by
    rw [RCLike.inner_apply, conj_trivial]
    change ((Real.sqrt (N : ℝ))⁻¹ * isingSpin (τ i)) *
        ((Real.sqrt (N : ℝ))⁻¹ * isingSpin (σ i)) =
      (N : ℝ)⁻¹ * (isingSpin (σ i) * isingSpin (τ i))
    have hsq : (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹ = (N : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hNpos.le]
    calc ((Real.sqrt (N : ℝ))⁻¹ * isingSpin (τ i)) *
          ((Real.sqrt (N : ℝ))⁻¹ * isingSpin (σ i))
        = ((Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹) *
            (isingSpin (σ i) * isingSpin (τ i)) := by ring
      _ = (N : ℝ)⁻¹ * (isingSpin (σ i) * isingSpin (τ i)) := by rw [hsq]
  have hsum : (∑ i : Fin N, ⟪(pertSpinBallVec N σ : EuclideanSpace ℝ (Fin N)) i,
      (pertSpinBallVec N τ : EuclideanSpace ℝ (Fin N)) i⟫_ℝ) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, isingSpin (σ i) * isingSpin (τ i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hsum, siteOverlap_def, Finset.card_univ, Fintype.card_fin]
  rfl

lemma siteOverlap_ising_mem_Icc {N : ℕ} (σ τ : Fin N → Bool) :
    siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ τ) ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [siteOverlap_def]
  · rw [← inner_pertSpinBallVec hN σ τ]
    have h1 : ‖(pertSpinBallVec N σ : EuclideanSpace ℝ (Fin N))‖ ≤ 1 :=
      pertSpinVec_norm_le_one N σ
    have h2 : ‖(pertSpinBallVec N τ : EuclideanSpace ℝ (Fin N))‖ ≤ 1 :=
      pertSpinVec_norm_le_one N τ
    exact abs_le.mp ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans (by linarith)))

/-- Product Gaussian disorder measure `(g, z)` for the `(N + m)`-spin extended
perturbed SK model. -/
noncomputable def pertExtGZMeasure (N m : ℕ) :
    Measure ((Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) :=
  (skCouplingMeasure (N + m)).prod (pertCouplingMeasure N N)

lemma pertExtGZMeasure_def (N m : ℕ) :
    pertExtGZMeasure N m = (skCouplingMeasure (N + m)).prod (pertCouplingMeasure N N) := rfl

instance instIsProbabilityMeasurePertExtGZMeasure (N m : ℕ) :
    IsProbabilityMeasure (pertExtGZMeasure N m) := by
  rw [pertExtGZMeasure_def]
  infer_instance

private lemma sum_smul_dirac_apply_local {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (w : ι → ℝ≥0) (x : ι → α) {t : Set α} (ht : MeasurableSet t) :
    (∑ i ∈ s, w i • Measure.dirac (x i)) t =
      ∑ i ∈ s, (w i : ℝ≥0∞) * Set.indicator t (fun _ ↦ (1 : ℝ≥0∞)) (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply,
      Measure.coe_nnreal_smul_apply, Measure.dirac_apply' _ ht, ih]
    rfl

private lemma sum_ofReal_smul_dirac_apply_local {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (w : ι → ℝ) (x : ι → α) {t : Set α} (ht : MeasurableSet t) :
    (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (x i)) t =
      ∑ i ∈ s, ENNReal.ofReal (w i) * Set.indicator t (fun _ ↦ (1 : ℝ≥0∞)) (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ ht, ih]
    rfl

/-- Quenched Gibbs probability measure on the closed unit ball of `EuclideanSpace ℝ (Fin N)`
for the `(N + m)`-spin extended perturbed SK model at `(β_eff, h, s, u, g, z)`. -/
noncomputable def pertExtGibbsMeasure (N m : ℕ) (β_eff h s : ℝ) (u : Fin N → ℝ)
    (g : Fin (N + m) × Fin (N + m) → ℝ) (z : PertSpinIdx N N → ℝ) :
    ProbabilityMeasure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) :=
  ⟨∑ σ : Fin (N + m) → Bool,
      (pertExtWeight β_eff h s u g z σ).toNNReal •
        Measure.dirac (pertSpinBallVec N (pertExtSpinRestr σ)),
    TauCeti.isProbabilityMeasure_sum_smul_dirac (by
      rw [← NNReal.coe_inj, NNReal.coe_sum, NNReal.coe_one]
      simp only [Real.coe_toNNReal _ (pertExtWeight_nonneg β_eff h s u g z _)]
      exact sum_pertExtWeight β_eff h s u g z)
      (fun σ ↦ pertSpinBallVec N (pertExtSpinRestr σ))⟩

lemma pertExtGibbsMeasure_toMeasure_eq (N m : ℕ) (β_eff h s : ℝ) (u : Fin N → ℝ)
    (g : Fin (N + m) × Fin (N + m) → ℝ) (z : PertSpinIdx N N → ℝ) :
    (pertExtGibbsMeasure N m β_eff h s u g z :
        Measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)) =
      ∑ σ : Fin (N + m) → Bool,
        ENNReal.ofReal (pertExtWeight β_eff h s u g z σ) •
          Measure.dirac (pertSpinBallVec N (pertExtSpinRestr σ)) := by
  refine Measure.ext fun t ht ↦ ?_
  change (∑ σ : Fin (N + m) → Bool,
      (pertExtWeight β_eff h s u g z σ).toNNReal •
        Measure.dirac (pertSpinBallVec N (pertExtSpinRestr σ))) t = _
  rw [sum_smul_dirac_apply_local _ _ _ ht, sum_ofReal_smul_dirac_apply_local _ _ _ ht]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal,
    Real.coe_toNNReal _ (pertExtWeight_nonneg _ _ _ _ _ _ _)]

lemma continuous_pertExtWeight_gz (N m : ℕ) (β_eff h s : ℝ) (u : Fin N → ℝ)
    (σ : Fin (N + m) → Bool) :
    Continuous (fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
      pertExtWeight β_eff h s u q.1 q.2 σ) := by
  have hnum (τ : Fin (N + m) → Bool) :
      Continuous (fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
        Real.exp (β_eff * skHamiltonian q.1 τ + h * ∑ i : Fin (N + m), isingSpin (τ i) +
          pertHamiltonian s u q.2 (pertExtSpinRestr τ))) := by
    refine Real.continuous_exp.comp ?_
    have h1 : Continuous
        (fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
          β_eff * skHamiltonian q.1 τ) := by
      simp_rw [skHamiltonian_def]
      exact continuous_const.mul (continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
        (((continuous_apply p).comp continuous_fst).mul continuous_const).mul continuous_const))
    have h2 : Continuous
        (fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
          pertHamiltonian s u q.2 (pertExtSpinRestr τ)) := by
      simp_rw [pertHamiltonian_def]
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
        continuous_const.mul ((continuous_pertTermField p (pertExtSpinRestr τ)).comp
          continuous_snd))
    exact (h1.add continuous_const).add h2
  refine (hnum σ).div (continuous_finsetSum Finset.univ fun τ _ ↦ hnum τ) fun q ↦ ?_
  exact (pertExtPartition_pos N m β_eff h s u q.1 q.2).ne'

lemma measurable_pertExtGibbsMeasureAt (N m : ℕ) (β_eff h s : ℝ) (u : Fin N → ℝ) :
    Measurable (fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
      pertExtGibbsMeasure N m β_eff h s u q.1 q.2) := by
  refine Measurable.subtype_mk (Measure.measurable_of_measurable_coe _ fun t ht ↦ ?_)
  have heq : (fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
      (pertExtGibbsMeasure N m β_eff h s u q.1 q.2 :
        Measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)) t) =
      fun q ↦ ∑ σ : Fin (N + m) → Bool,
        ENNReal.ofReal (pertExtWeight β_eff h s u q.1 q.2 σ) *
          Set.indicator t (fun _ ↦ (1 : ℝ≥0∞))
            (pertSpinBallVec N (pertExtSpinRestr σ)) := by
    ext q
    rw [pertExtGibbsMeasure_toMeasure_eq, sum_ofReal_smul_dirac_apply_local _ _ _ ht]
  change Measurable fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
    (pertExtGibbsMeasure N m β_eff h s u q.1 q.2 :
      Measure (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1)) t
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun σ _ ↦ ?_
  exact (ENNReal.measurable_ofReal.comp
    (continuous_pertExtWeight_gz N m β_eff h s u σ).measurable).mul measurable_const

/-- `(g, z)`-averaged Gibbs replica overlap law of the `(N + m)`-spin extended perturbed SK
model at fixed parameter vector `u : Fin N → ℝ` and effective temperature `β_eff`. -/
noncomputable def pertExtOverlapLawAt (N m : ℕ) (β_eff h : ℝ) (u : Fin N → ℝ) :
    ProbabilityMeasure OverlapArray :=
  gibbsOverlapLaw (pertExtGZMeasure N m)
    (fun q ↦ pertExtGibbsMeasure N m β_eff h (pertScale N) u q.1 q.2)
    (measurable_pertExtGibbsMeasureAt N m β_eff h (pertScale N) u)

theorem isReplicaOverlapLaw_pertExtOverlapLawAt (N m : ℕ) (β_eff h : ℝ) (u : Fin N → ℝ) :
    IsReplicaOverlapLaw (pertExtOverlapLawAt N m β_eff h u) :=
  isReplicaOverlapLaw_gibbsOverlapLaw _ _ _

theorem pertExtOverlapLawAt_unitPsdOverlapCone_eq_one {N : ℕ} (hN : 1 ≤ N) (m : ℕ)
    (β_eff h : ℝ) (u : Fin N → ℝ) :
    (pertExtOverlapLawAt N m β_eff h u : Measure OverlapArray) unitPsdOverlapCone = 1 := by
  refine gibbsOverlapLaw_unitPsdOverlapCone_eq_one _ _ _ (.of_forall fun q ↦ ?_)
  rw [pertExtGibbsMeasure_toMeasure_eq]
  let S : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    {v | ‖(v : EuclideanSpace ℝ (Fin N))‖ = 1}
  have hS_meas : MeasurableSet S :=
    (isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const).measurableSet
  change (∑ σ : Fin (N + m) → Bool,
      ENNReal.ofReal (pertExtWeight β_eff h (pertScale N) u q.1 q.2 σ) •
        Measure.dirac (pertSpinBallVec N (pertExtSpinRestr σ))) S = 1
  rw [sum_ofReal_smul_dirac_apply_local _ _ _ hS_meas]
  have hdirac (σ : Fin (N + m) → Bool) :
      ENNReal.ofReal (pertExtWeight β_eff h (pertScale N) u q.1 q.2 σ) *
          Set.indicator S (fun _ ↦ (1 : ℝ≥0∞)) (pertSpinBallVec N (pertExtSpinRestr σ)) =
        ENNReal.ofReal (pertExtWeight β_eff h (pertScale N) u q.1 q.2 σ) := by
    rw [Set.indicator_of_mem (pertSpinBallVec_norm hN (pertExtSpinRestr σ)), mul_one]
  simp_rw [hdirac]
  have hsum_nn : ∑ σ : Fin (N + m) → Bool,
      ENNReal.ofReal (pertExtWeight β_eff h (pertScale N) u q.1 q.2 σ) =
      ENNReal.ofReal (∑ σ : Fin (N + m) → Bool,
        pertExtWeight β_eff h (pertScale N) u q.1 q.2 σ) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun σ _ ↦ pertExtWeight_nonneg _ _ _ _ _ _ _]
  rw [hsum_nn, sum_pertExtWeight, ENNReal.ofReal_one]

private lemma integral_pi_fin_sum_dirac_local {E S : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [Fintype S]
    {μ : Measure E} [IsProbabilityMeasure μ] {w : S → ℝ} (hw : ∀ s, 0 ≤ w s) (e : S → E)
    (hμ : μ = ∑ s : S, ENNReal.ofReal (w s) • Measure.dirac (e s)) :
    ∀ (r : ℕ) (Ψ : (Fin r → E) → ℝ),
      Measurable Ψ → (∃ M : ℝ, ∀ x, |Ψ x| ≤ M) →
      ∫ x : Fin r → E, Ψ x ∂(Measure.pi fun _ : Fin r ↦ μ) =
        ∑ τ : Fin r → S, (∏ i : Fin r, w (τ i)) * Ψ (fun i ↦ e (τ i))
  | 0, Ψ, _, _ => by
    have huniq : Unique (Fin 0 → S) := Pi.uniqueOfIsEmpty _
    have huniv : (Finset.univ : Finset (Fin 0 → S)) = {default} := Finset.univ_unique
    have hconst : ∀ x : Fin 0 → E, Ψ x = Ψ default := fun x ↦ by
      congr 1; exact Subsingleton.elim x default
    simp_rw [hconst]
    rw [integral_const, Measure.real_def, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one,
      one_smul, huniv, Finset.sum_singleton, Fin.prod_univ_zero, one_mul]
  | r + 1, Ψ, hΨm, ⟨M, hΨM⟩ => by
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ μ) 0).symm
    rw [← hmp.integral_comp']
    have hprod_eq : (∫ p : E × (Fin r → E),
        Ψ (Fin.cons p.1 p.2) ∂(μ.prod (Measure.pi fun _ : Fin r ↦ μ))) =
        ∫ x₀ : E, (∫ x' : Fin r → E,
          Ψ (Fin.cons x₀ x') ∂(Measure.pi fun _ : Fin r ↦ μ)) ∂μ := by
      have hcons_m : Measurable (fun p : E × (Fin r → E) ↦ Ψ (Fin.cons p.1 p.2)) :=
        hΨm.comp (Measurable.of_eval fun i ↦
          Fin.cases measurable_fst (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i)
      have hint_prod : Integrable (fun p : E × (Fin r → E) ↦ Ψ (Fin.cons p.1 p.2))
          (μ.prod (Measure.pi fun _ : Fin r ↦ μ)) :=
        Integrable.of_bound hcons_m.aestronglyMeasurable M
          (.of_forall fun p ↦ by rw [Real.norm_eq_abs]; exact hΨM _)
      exact integral_prod _ hint_prod
    have hcons_meas (x₀ : E) : Measurable (fun x' : Fin r → E ↦ Ψ (Fin.cons x₀ x')) :=
      hΨm.comp (Measurable.of_eval fun i ↦
        Fin.cases measurable_const (fun j ↦ measurable_pi_apply j) i)
    have hih (x₀ : E) :
        (∫ x' : Fin r → E, Ψ (Fin.cons x₀ x') ∂(Measure.pi fun _ : Fin r ↦ μ)) =
          ∑ τ' : Fin r → S,
            (∏ i : Fin r, w (τ' i)) * Ψ (Fin.cons x₀ (fun i ↦ e (τ' i))) :=
      integral_pi_fin_sum_dirac_local hw e hμ r _ (hcons_meas x₀) ⟨M, fun x' ↦ hΨM _⟩
    have hstep1 :
        (∫ x₀ : E, (∑ τ' : Fin r → S,
            (∏ i : Fin r, w (τ' i)) * Ψ (Fin.cons x₀ (fun i ↦ e (τ' i)))) ∂μ) =
          ∑ s₀ : S, w s₀ * ∑ τ' : Fin r → S,
            (∏ i : Fin r, w (τ' i)) * Ψ (Fin.cons (e s₀) (fun i ↦ e (τ' i))) := by
      rw [hμ, ← Measure.sum_fintype, integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top),
        tsum_fintype]
      refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hw s₀)]
    calc ∫ p : E × (Fin r → E), Ψ ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ E) 0).symm p)
          ∂(μ.prod (Measure.pi fun _ : Fin r ↦ μ))
        = ∫ p : E × (Fin r → E), Ψ (Fin.cons p.1 p.2)
            ∂(μ.prod (Measure.pi fun _ : Fin r ↦ μ)) := by
          refine integral_congr_ae (.of_forall fun p ↦ congrArg Ψ ?_)
          ext i
          simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      _ = ∫ x₀ : E, (∫ x' : Fin r → E, Ψ (Fin.cons x₀ x')
            ∂(Measure.pi fun _ : Fin r ↦ μ)) ∂μ := hprod_eq
      _ = ∫ x₀ : E, (∑ τ' : Fin r → S,
            (∏ i : Fin r, w (τ' i)) * Ψ (Fin.cons x₀ (fun i ↦ e (τ' i)))) ∂μ := by
          refine integral_congr_ae (.of_forall fun x₀ ↦ hih x₀)
      _ = ∑ s₀ : S, w s₀ * ∑ τ' : Fin r → S,
            (∏ i : Fin r, w (τ' i)) * Ψ (Fin.cons (e s₀) (fun i ↦ e (τ' i))) := hstep1
      _ = ∑ τ : Fin (r + 1) → S,
            (∏ i : Fin (r + 1), w (τ i)) * Ψ (fun i ↦ e (τ i)) := by
          let eqv : (Fin (r + 1) → S) ≃ (S × (Fin r → S)) :=
            ⟨fun τ ↦ (τ 0, Fin.tail τ), fun p ↦ Fin.cons p.1 p.2,
              fun τ ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i,
              fun p ↦ by ext <;> simp⟩
          symm
          rw [Fintype.sum_equiv eqv _ (fun p : S × (Fin r → S) ↦
            (w p.1 * ∏ i : Fin r, w (p.2 i)) * Ψ (Fin.cons (e p.1) (fun i ↦ e (p.2 i))))
            (fun τ ↦ ?_), Fintype.sum_prod_type]
          · refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ' _ ↦ by rw [mul_assoc]
          · rw [Fin.prod_univ_succ]
            congr 2
            ext i
            refine Fin.cases rfl (fun _ ↦ rfl) i

lemma integral_pertExtOverlapLawAt_principal {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (β_eff h : ℝ)
    (u : Fin N → ℝ) (r : ℕ) {Φ : (Fin r × Fin r → Set.Icc (-1 : ℝ) 1) → ℝ}
    (hΦm : Measurable Φ) (hΦb : ∃ M : ℝ, ∀ A, |Φ A| ≤ M) :
    (∫ Q, Φ (overlapPrincipal r Q)
        ∂(pertExtOverlapLawAt N m β_eff h u : Measure OverlapArray)) =
      ∫ q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ),
        ∑ τ : Fin r → (Fin (N + m) → Bool),
          (∏ i : Fin r, pertExtWeight β_eff h (pertScale N) u q.1 q.2 (τ i)) *
            Φ (fun p ↦ ⟨siteOverlap Finset.univ
                (isingSpin ∘ pertExtSpinRestr (τ p.1))
                (isingSpin ∘ pertExtSpinRestr (τ p.2)),
              siteOverlap_ising_mem_Icc _ _⟩)
        ∂pertExtGZMeasure N m := by
  obtain ⟨M, hM⟩ := hΦb
  let H := EuclideanSpace ℝ (Fin N)
  let X := Metric.closedBall (0 : H) 1
  let G : ((Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) →
      ProbabilityMeasure X :=
    fun q ↦ pertExtGibbsMeasure N m β_eff h (pertScale N) u q.1 q.2
  have hG : Measurable G :=
    measurable_pertExtGibbsMeasureAt N m β_eff h (pertScale N) u
  let Ψ' : (Fin r → X) → ℝ := fun v ↦
    Φ (fun p ↦ ⟨⟪(v p.1 : H), (v p.2 : H)⟫_ℝ, by
      have hu : ‖(v p.1 : H)‖ ≤ 1 := mem_closedBall_zero_iff.mp (v p.1).2
      have hw : ‖(v p.2 : H)‖ ≤ 1 := mem_closedBall_zero_iff.mp (v p.2).2
      exact abs_le.mp ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans (by linarith)))⟩)
  have hΨ'c : Continuous (fun v : Fin r → X ↦
      (fun p : Fin r × Fin r ↦ (⟨⟪(v p.1 : H), (v p.2 : H)⟫_ℝ, by
        have hu : ‖(v p.1 : H)‖ ≤ 1 := mem_closedBall_zero_iff.mp (v p.1).2
        have hw : ‖(v p.2 : H)‖ ≤ 1 := mem_closedBall_zero_iff.mp (v p.2).2
        exact abs_le.mp ((abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans (by linarith)))⟩ :
        Set.Icc (-1 : ℝ) 1))) :=
    continuous_pi fun p ↦ Continuous.subtype_mk
      (Continuous.inner (continuous_subtype_val.comp (continuous_apply p.1))
        (continuous_subtype_val.comp (continuous_apply p.2))) _
  have hΨ'm : Measurable Ψ' := hΦm.comp hΨ'c.measurable
  let prefixProj : (ℕ → X) → (Fin r → X) := fun v i ↦ v i.1
  have hprojm : Measurable prefixProj :=
    Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hmap_eq :
      (∫ Q, Φ (overlapPrincipal r Q)
          ∂(pertExtOverlapLawAt N m β_eff h u : Measure OverlapArray)) =
        ∫ v : ℕ → X, Ψ' (prefixProj v)
          ∂(gibbsReplicaInfiniteLaw (pertExtGZMeasure N m) G hG : Measure (ℕ → X)) := by
    rw [pertExtOverlapLawAt, gibbsOverlapLaw_toMeasure]
    have hmeas_int : AEStronglyMeasurable (fun Q : OverlapArray ↦ Φ (overlapPrincipal r Q))
        (Measure.map hilbertOverlapMap
          (gibbsReplicaInfiniteLaw (pertExtGZMeasure N m) G hG : Measure (ℕ → X))) :=
      (hΦm.comp (measurable_overlapPrincipal r)).aestronglyMeasurable
    rw [integral_map measurable_hilbertOverlapMap.aemeasurable hmeas_int]
    refine integral_congr_ae (.of_forall fun v ↦ congrArg Φ ?_)
    ext p
    simp [overlapPrincipal_apply, hilbertOverlapMap_coe_apply, prefixProj]
  have hint_inf : Integrable (fun v : ℕ → X ↦ Ψ' (prefixProj v))
      ((pertExtGZMeasure N m).bind fun q ↦
        Measure.infinitePi fun _ : ℕ ↦ (G q : Measure X)) := by
    rw [← gibbsReplicaInfiniteLaw_def (pertExtGZMeasure N m) G hG]
    exact Integrable.of_bound (hΨ'm.comp hprojm).aestronglyMeasurable M
      (.of_forall fun v ↦ by rw [Real.norm_eq_abs]; exact hM _)
  have hbind := Measure.integral_bind
    (μ := pertExtGZMeasure N m)
    (K := fun q ↦ Measure.infinitePi fun _ : ℕ ↦ (G q : Measure X))
    (f := fun v : ℕ → X ↦ Ψ' (prefixProj v))
    (TauCeti.MeasureTheory.measurable_infinitePi_const.comp hG).aemeasurable hint_inf
  rw [hmap_eq, gibbsReplicaInfiniteLaw_def, hbind]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  dsimp only
  have hmap_inf :
      (∫ v : ℕ → X, Ψ' (prefixProj v)
          ∂(Measure.infinitePi fun _ : ℕ ↦ (G q : Measure X))) =
        ∫ x : Fin r → X, Ψ' x ∂(Measure.pi fun _ : Fin r ↦ (G q : Measure X)) := by
    rw [← integral_map hprojm.aemeasurable hΨ'm.aestronglyMeasurable,
      TauCeti.MeasureTheory.map_prefixProj_infinitePi_const (G q) r]
  rw [hmap_inf, integral_pi_fin_sum_dirac_local
    (fun σ ↦ pertExtWeight_nonneg _ _ _ _ _ _ _)
    (fun σ ↦ pertSpinBallVec N (pertExtSpinRestr σ))
    (pertExtGibbsMeasure_toMeasure_eq N m β_eff h (pertScale N) u q.1 q.2)
    r Ψ' hΨ'm ⟨M, fun _ ↦ hM _⟩]
  simp only [Ψ', inner_pertSpinBallVec hN]

private noncomputable def pertExtCoordProdIntegrand {N m k : ℕ} (β_eff h : ℝ)
    (idx : Fin k → ℕ × ℕ) (r : ℕ) (hlt1 : ∀ j, (idx j).1 < r)
    (hlt2 : ∀ j, (idx j).2 < r)
    (u : Fin N → ℝ)
    (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) : ℝ :=
  ∑ τ : Fin r → (Fin (N + m) → Bool),
    (∏ i : Fin r, pertExtWeight β_eff h (pertScale N) u q.1 q.2 (τ i)) *
      ∏ j : Fin k, siteOverlap Finset.univ
        (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).1, hlt1 j⟩))
        (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).2, hlt2 j⟩))

private lemma continuous_pertExtCoordProdIntegrand_u {N m k : ℕ} (β_eff h : ℝ)
    (idx : Fin k → ℕ × ℕ) (r : ℕ) (hlt1 : ∀ j, (idx j).1 < r)
    (hlt2 : ∀ j, (idx j).2 < r)
    (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) :
    Continuous (fun u : Fin N → ℝ ↦
      pertExtCoordProdIntegrand β_eff h idx r hlt1 hlt2 u q) := by
  have hw (σ : Fin (N + m) → Bool) : Continuous (fun u : Fin N → ℝ ↦
      pertExtWeight β_eff h (pertScale N) u q.1 q.2 σ) := by
    have hnum (τ : Fin (N + m) → Bool) : Continuous (fun u : Fin N → ℝ ↦
        Real.exp (β_eff * skHamiltonian q.1 τ + h * ∑ i : Fin (N + m), isingSpin (τ i) +
          pertHamiltonian (pertScale N) u q.2 (pertExtSpinRestr τ))) := by
      refine Real.continuous_exp.comp (continuous_const.add ?_)
      simp_rw [pertHamiltonian_def]
      exact continuous_const.mul (continuous_finsetSum Finset.univ fun p _ ↦
        (continuous_const.mul (continuous_apply p)).mul continuous_const)
    refine (hnum σ).div (continuous_finsetSum Finset.univ fun τ _ ↦ hnum τ) fun u ↦ ?_
    exact (pertExtPartition_pos N m β_eff h (pertScale N) u q.1 q.2).ne'
  have hterm (τ : Fin r → (Fin (N + m) → Bool)) : Continuous (fun u : Fin N → ℝ ↦
      (∏ i : Fin r, pertExtWeight β_eff h (pertScale N) u q.1 q.2 (τ i)) *
        ∏ j : Fin k, siteOverlap Finset.univ
          (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).1, hlt1 j⟩))
          (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).2, hlt2 j⟩))) :=
    (continuous_finsetProd Finset.univ fun i _ ↦ hw (τ i)).mul continuous_const
  unfold pertExtCoordProdIntegrand
  exact continuous_finsetSum Finset.univ fun τ _ ↦ hterm τ

private lemma continuous_pertExtCoordProdIntegrand_q {N m k : ℕ} (β_eff h : ℝ)
    (idx : Fin k → ℕ × ℕ) (r : ℕ) (hlt1 : ∀ j, (idx j).1 < r)
    (hlt2 : ∀ j, (idx j).2 < r) (u : Fin N → ℝ) :
    Continuous (fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
      pertExtCoordProdIntegrand β_eff h idx r hlt1 hlt2 u q) := by
  have hterm (τ : Fin r → (Fin (N + m) → Bool)) :
      Continuous (fun q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ) ↦
        (∏ i : Fin r, pertExtWeight β_eff h (pertScale N) u q.1 q.2 (τ i)) *
          ∏ j : Fin k, siteOverlap Finset.univ
            (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).1, hlt1 j⟩))
            (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).2, hlt2 j⟩))) :=
    (continuous_finsetProd Finset.univ fun i _ ↦
      continuous_pertExtWeight_gz N m β_eff h (pertScale N) u (τ i)).mul
      continuous_const
  unfold pertExtCoordProdIntegrand
  exact continuous_finsetSum Finset.univ fun τ _ ↦ hterm τ

private lemma norm_pertExtCoordProdIntegrand_le_one {N m k : ℕ} (β_eff h : ℝ)
    (idx : Fin k → ℕ × ℕ) (r : ℕ) (hlt1 : ∀ j, (idx j).1 < r)
    (hlt2 : ∀ j, (idx j).2 < r)
    (u : Fin N → ℝ)
    (q : (Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) :
    ‖pertExtCoordProdIntegrand β_eff h idx r hlt1 hlt2 u q‖ ≤ 1 := by
  unfold pertExtCoordProdIntegrand
  rw [Real.norm_eq_abs]
  have hprod_le (τ : Fin r → (Fin (N + m) → Bool)) :
      |∏ j : Fin k, siteOverlap Finset.univ
          (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).1, hlt1 j⟩))
          (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).2, hlt2 j⟩))| ≤ 1 := by
    rw [abs_prod]
    calc ∏ j : Fin k, |siteOverlap Finset.univ
            (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).1, hlt1 j⟩))
            (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).2, hlt2 j⟩))|
        ≤ ∏ _j : Fin k, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
            abs_le.mpr (siteOverlap_ising_mem_Icc _ _)
      _ = 1 := by simp
  calc |∑ τ : Fin r → (Fin (N + m) → Bool),
          (∏ i : Fin r, pertExtWeight β_eff h (pertScale N) u q.1 q.2 (τ i)) *
            ∏ j : Fin k, siteOverlap Finset.univ
              (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).1, hlt1 j⟩))
              (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).2, hlt2 j⟩))|
      ≤ ∑ τ : Fin r → (Fin (N + m) → Bool),
          (∏ i : Fin r, pertExtWeight β_eff h (pertScale N) u q.1 q.2 (τ i)) *
            |∏ j : Fin k, siteOverlap Finset.univ
              (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).1, hlt1 j⟩))
              (isingSpin ∘ pertExtSpinRestr (τ ⟨(idx j).2, hlt2 j⟩))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun τ _ ↦ by
          rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
            pertExtWeight_nonneg _ _ _ _ _ _ _)]
    _ ≤ ∑ τ : Fin r → (Fin (N + m) → Bool),
          (∏ i : Fin r, pertExtWeight β_eff h (pertScale N) u q.1 q.2 (τ i)) :=
        Finset.sum_le_sum fun τ _ ↦ mul_le_of_le_one_right
          (Finset.prod_nonneg fun i _ ↦ pertExtWeight_nonneg _ _ _ _ _ _ _) (hprod_le τ)
    _ = 1 := by
        rw [← Fintype.sum_pow (fun σ ↦
          pertExtWeight β_eff h (pertScale N) u q.1 q.2 σ) r]
        simp [sum_pertExtWeight]

theorem continuous_pertExtOverlapLawAt (N m : ℕ) (β_eff h : ℝ) :
    Continuous (pertExtOverlapLawAt N m β_eff h) := by
  rw [continuous_iff_seqContinuous]
  intro uₙ u₀ hu
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hfun : (fun k ↦ pertExtOverlapLawAt 0 m β_eff h (uₙ k)) =
        fun _ ↦ pertExtOverlapLawAt 0 m β_eff h u₀ := by
      ext1 k
      congr 1
      exact Subsingleton.elim (uₙ k) u₀
    change Tendsto (fun k ↦ pertExtOverlapLawAt 0 m β_eff h (uₙ k)) atTop
      (𝓝 (pertExtOverlapLawAt 0 m β_eff h u₀))
    rw [hfun]
    exact tendsto_const_nhds
  · refine ((tfae_tendsto_probabilityMeasure_overlapArray
        (fun k ↦ pertExtOverlapLawAt N m β_eff h (uₙ k))
        (pertExtOverlapLawAt N m β_eff h u₀)).out 3 1).mp
      fun k idx ↦ ?_
    let r : ℕ := (Finset.univ.sup fun j : Fin k ↦ max (idx j).1 (idx j).2) + 1
    have hlt1 (j : Fin k) : (idx j).1 < r := Nat.lt_succ_of_le <|
      (le_max_left _ _).trans (Finset.le_sup (f := fun i : Fin k ↦ max (idx i).1 (idx i).2)
        (Finset.mem_univ j))
    have hlt2 (j : Fin k) : (idx j).2 < r := Nat.lt_succ_of_le <|
      (le_max_right _ _).trans (Finset.le_sup (f := fun i : Fin k ↦ max (idx i).1 (idx i).2)
        (Finset.mem_univ j))
    let Φ : (Fin r × Fin r → Set.Icc (-1 : ℝ) 1) → ℝ :=
      fun A ↦ ∏ j : Fin k, (A (⟨(idx j).1, hlt1 j⟩, ⟨(idx j).2, hlt2 j⟩) : ℝ)
    have hΦc : Continuous Φ := continuous_finsetProd Finset.univ fun j _ ↦
      continuous_subtype_val.comp (continuous_apply _)
    have hΦb : ∀ A, |Φ A| ≤ 1 := fun A ↦ by
      rw [abs_prod]
      calc ∏ j : Fin k, |(A (⟨(idx j).1, hlt1 j⟩, ⟨(idx j).2, hlt2 j⟩) : ℝ)|
          ≤ ∏ _j : Fin k, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦
              abs_le.mpr (A (⟨(idx j).1, hlt1 j⟩, ⟨(idx j).2, hlt2 j⟩)).2
        _ = 1 := by simp
    have heval (u : Fin N → ℝ) :
        (∫ Q, (∏ j : Fin k, overlapCoord (idx j).1 (idx j).2 Q)
          ∂(pertExtOverlapLawAt N m β_eff h u : Measure OverlapArray)) =
          ∫ q, pertExtCoordProdIntegrand β_eff h idx r hlt1 hlt2 u q
            ∂pertExtGZMeasure N m := by
      have hcomp : (fun Q : OverlapArray ↦ ∏ j : Fin k, overlapCoord (idx j).1 (idx j).2 Q) =
          fun Q ↦ Φ (overlapPrincipal r Q) := by
        ext Q
        simp only [Φ, overlapPrincipal_apply, overlapCoord_apply]
      rw [hcomp]
      exact integral_pertExtOverlapLawAt_principal hN m β_eff h u r hΦc.measurable ⟨1, hΦb⟩
    simp_rw [heval]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun j ↦ (continuous_pertExtCoordProdIntegrand_q β_eff h idx r hlt1 hlt2
        (uₙ j)).aestronglyMeasurable)
      (integrable_const 1)
      (fun j ↦ .of_forall fun q ↦
        norm_pertExtCoordProdIntegrand_le_one β_eff h idx r hlt1 hlt2 (uₙ j) q)
      (.of_forall fun q ↦
        ((continuous_pertExtCoordProdIntegrand_u β_eff h idx r hlt1 hlt2 q).tendsto u₀).comp hu)

end PerturbedGibbsLaw

end ProbabilityTheory

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-- Self-overlap of any `N ≥ 1` Ising spin configuration equals `1`. -/
lemma siteOverlap_ising_self {N : ℕ} (hN : 1 ≤ N) (σ : Fin N → Bool) :
    siteOverlap Finset.univ (isingSpin ∘ σ) (isingSpin ∘ σ) = 1 :=
  siteOverlap_self_eq_one (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
    fun i _ ↦ by cases hb : σ i <;> simp [hb]

end PaperLib.ProbabilityTheory
