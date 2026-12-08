module

public import PaperLib.Dynamics.Birkhoff.BochnerErgodic
public import PaperLib.Statistics.TimeSeries.FunctionalDependence
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import TauCeti.Analysis.Normed.Operator.Nuclear
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# $L^p$-$m$-Approximability, Empirical Covariance Rates, and Maximal Ergodic Integrability

This module develops the theory of $L^p$-$m$-approximable Banach- and Hilbert-space causal
functional processes over two-sided i.i.d.\ innovation sequences `(ℤ → E, μ^{⊗ℤ})` together with
ergodic convergence of sample means and empirical covariance operators, the $O(n^{-1})$
Hilbert–Schmidt variance rate under $L^4$-$m$-approximability, and a maximal ergodic
$\sqrt{\sup}$ integrability inequality.

## Main declarations

- `ProbabilityTheory.causalFunProcess`, `ProbabilityTheory.coupledApprox`,
  `ProbabilityTheory.IsLpMApproximable`: Banach/Hilbert causal processes of two-sided i.i.d.\
  innovations, $m$-step coupled approximations on `(ℤ → E) × (ℤ → E)`, distribution invariance,
  decoupled independence at lag $j \le k - m$, and $L^p$-$m$-approximability with exponent
  monotonicity (`IsLpMApproximable.mono_exponent`).
- `ProbabilityTheory.ae_tendsto_birkhoffAverage_causalFunProcess`,
  `ProbabilityTheory.tendsto_integral_norm_birkhoffAverage_causalFunProcess`,
  `ProbabilityTheory.rankOneNuclear`,
  `ProbabilityTheory.tendsto_empiricalCovariance_causalFunProcess`,
  `ProbabilityTheory.rankOneHS`, `ProbabilityTheory.isLpMApproximable_covariance_rate`:
  almost-sure and $L^1$ ergodic convergence for sample means and nuclear empirical covariance
  operators, plus the explicit $O(n^{-1})$ Hilbert–Schmidt covariance convergence rate under
  $L^4$-$m$-approximability.
- `ProbabilityTheory.ae_lt_top_iSup_birkhoffAverage`,
  `ProbabilityTheory.ae_sqrt_birkhoffAverage_le_sqrt_iSup`,
  `ProbabilityTheory.integrable_sqrt_iSup_birkhoffAverage`,
  `ProbabilityTheory.integral_sqrt_iSup_birkhoffAverage_le`,
  `ProbabilityTheory.integrable_sqrt_iSup_birkhoffAverage_causalFunProcess`: finiteness,
  $L^1$-integrability, and the $2\sqrt{\mathbb{E}[g]}$ layer-cake bound for
  $\sqrt{\sup_n A_n^T g}$.
- `ProbabilityTheory.exists_isLpMApproximable_hilbert_witness`: infinite-dimensional stationary
  causal linear process witness in $\ell^2(\mathbb{N}, \mathbb{R})$ satisfying
  $L^4$-$m$-approximability with non-degenerate variance.
-/

public section

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Causal functional processes, coupled approximations, and $L^p$-$m$-approximability -/

section CausalFunProcessDefs

/-- Causal Banach/Hilbert-valued process
$X_k(\omega) = f(\omega_k, \omega_{k - 1}, \omega_{k - 2}, \dots)$ induced by a functional
`f : (ℕ → E) → H` acting on the past innovations of `ω : ℤ → E`. -/
def causalFunProcess {E H : Type*} (f : (ℕ → E) → H) (k : ℤ) (ω : ℤ → E) : H :=
  f fun j : ℕ ↦ ω (k - (j : ℤ))

/-- Definitional equality for `causalFunProcess`. -/
lemma causalFunProcess_def {E H : Type*} (f : (ℕ → E) → H) :
    causalFunProcess f = fun k ω ↦ f fun j : ℕ ↦ ω (k - (j : ℤ)) := by rfl

/-- Pointwise evaluation of `causalFunProcess`. -/
@[simp, grind =]
lemma causalFunProcess_apply {E H : Type*} (f : (ℕ → E) → H) (k : ℤ) (ω : ℤ → E) :
    causalFunProcess f k ω = f fun j : ℕ ↦ ω (k - (j : ℤ)) := by rfl

/-- Applying the two-sided left shift `intShift E` advances the time index by `1`. -/
lemma causalFunProcess_intShift {E H : Type*} (f : (ℕ → E) → H) (k : ℤ) (ω : ℤ → E) :
    causalFunProcess f k (intShift E ω) = causalFunProcess f (k + 1) ω := by
  simp only [causalFunProcess_apply, intShift_apply]
  exact congrArg f (funext fun j ↦ congrArg ω (by ring))

/-- Iterating the two-sided left shift `intShift E` advances the time index by `n`. -/
lemma causalFunProcess_intShift_iterate {E H : Type*} (f : (ℕ → E) → H) (n : ℕ) (k : ℤ)
    (ω : ℤ → E) :
    causalFunProcess f k ((intShift E)^[n] ω) = causalFunProcess f (k + (n : ℤ)) ω := by
  simp only [causalFunProcess_apply, intShift_iterate_apply]
  exact congrArg f (funext fun j ↦ congrArg ω (by ring))

/-- Coupled $m$-step approximation $X_{k, m}(\omega, \omega')$ agreeing with `ω` at lags
`0 ≤ j < m` and switching to the independent innovation copy `ω'` at lags `j ≥ m`. -/
def coupledApprox {E H : Type*} (f : (ℕ → E) → H) (m : ℕ) (k : ℤ)
    (z : (ℤ → E) × (ℤ → E)) : H :=
  f fun j : ℕ ↦ if j < m then z.1 (k - (j : ℤ)) else z.2 (k - (j : ℤ))

/-- Definitional equality for `coupledApprox`. -/
lemma coupledApprox_def {E H : Type*} (f : (ℕ → E) → H) (m : ℕ) (k : ℤ) :
    coupledApprox f m k = fun z : (ℤ → E) × (ℤ → E) ↦
        f fun j : ℕ ↦ if j < m then z.1 (k - (j : ℤ)) else z.2 (k - (j : ℤ)) := by rfl

/-- Pointwise evaluation of `coupledApprox`. -/
@[simp, grind =]
lemma coupledApprox_apply {E H : Type*} (f : (ℕ → E) → H) (m : ℕ) (k : ℤ)
    (z : (ℤ → E) × (ℤ → E)) :
    coupledApprox f m k z =
      f fun j : ℕ ↦ if j < m then z.1 (k - (j : ℤ)) else z.2 (k - (j : ℤ)) := by rfl

/-- At truncation depth `m = 0`, `coupledApprox f 0 k z` depends solely on `z.2`. -/
lemma coupledApprox_zero {E H : Type*} (f : (ℕ → E) → H) (k : ℤ) (z : (ℤ → E) × (ℤ → E)) :
    coupledApprox f 0 k z = causalFunProcess f k z.2 := by
  simp [coupledApprox_apply, causalFunProcess_apply]

/-- Applying the joint two-sided shift advances the time index of `coupledApprox` by `1`. -/
lemma coupledApprox_intShift {E H : Type*} (f : (ℕ → E) → H) (m : ℕ) (k : ℤ)
    (z : (ℤ → E) × (ℤ → E)) :
    coupledApprox f m k (intShift E z.1, intShift E z.2) = coupledApprox f m (k + 1) z := by
  simp only [coupledApprox_apply, intShift_apply]
  refine congrArg f (funext fun j ↦ ?_)
  by_cases hj : j < m <;> simp only [hj, ↓reduceIte] <;> exact congrArg _ (by ring)

/-- Iterating the joint two-sided shift advances the time index of `coupledApprox` by `n`. -/
lemma coupledApprox_intShift_iterate {E H : Type*} (f : (ℕ → E) → H) (m n : ℕ) (k : ℤ)
    (z : (ℤ → E) × (ℤ → E)) :
    coupledApprox f m k ((intShift E)^[n] z.1, (intShift E)^[n] z.2) =
      coupledApprox f m (k + (n : ℤ)) z := by
  simp only [coupledApprox_apply, intShift_iterate_apply]
  refine congrArg f (funext fun j ↦ ?_)
  by_cases hj : j < m <;> simp only [hj, ↓reduceIte] <;> exact congrArg _ (by ring)

/-- A measurable causal functional `f : (ℕ → E) → H` produces a measurable process
`causalFunProcess f k`. -/
@[fun_prop]
theorem measurable_causalFunProcess {E H : Type*} [MeasurableSpace E] [MeasurableSpace H]
    {f : (ℕ → E) → H} (hf : Measurable f) (k : ℤ) : Measurable (causalFunProcess f k) :=
  hf.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (k - (j : ℤ)))

/-- A measurable causal functional `f : (ℕ → E) → H` produces an
`innovationFiltration E k`-measurable process `causalFunProcess f k`. -/
theorem measurable_innovationFiltration_causalFunProcess {E H : Type*}
    [MeasurableSpace E] [MeasurableSpace H] {f : (ℕ → E) → H} (hf : Measurable f) (k : ℤ) :
    Measurable[innovationFiltration E k] (causalFunProcess f k) := by
  have hlag : @Measurable (ℤ → E) (ℕ → E) (innovationFiltration E k) inferInstance
      (fun ω (j : ℕ) ↦ ω (k - (j : ℤ))) :=
    @Measurable.of_eval (ℤ → E) ℕ (fun _ ↦ E) (innovationFiltration E k) _ _ fun j ↦
      TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun i (ω : ℤ → E) ↦ ω i) (S := Set.Iic k) (show k - (j : ℤ) ≤ k by omega)
  exact hf.comp hlag

/-- A measurable causal functional `f : (ℕ → E) → H` produces a measurable coupled
approximation `coupledApprox f m k` on `(ℤ → E) × (ℤ → E)`. -/
@[fun_prop]
theorem measurable_coupledApprox {E H : Type*} [MeasurableSpace E] [MeasurableSpace H]
    {f : (ℕ → E) → H} (hf : Measurable f) (m : ℕ) (k : ℤ) :
    Measurable (coupledApprox f m k) := by
  refine hf.comp (measurable_pi_iff.mpr fun j ↦ ?_)
  by_cases hj : j < m <;> simp only [hj, ↓reduceIte]
  · exact (measurable_pi_apply (k - (j : ℤ))).comp measurable_fst
  · exact (measurable_pi_apply (k - (j : ℤ))).comp measurable_snd

end CausalFunProcessDefs

section StationarityAndDecoupling

private def intTranslateEquiv (E : Type*) [MeasurableSpace E] (r : ℤ) :
    (ℤ → E) ≃ᵐ (ℤ → E) where
  toFun ω i := ω (i + r)
  invFun ω i := ω (i - r)
  left_inv ω := funext fun i ↦ congrArg ω (by ring)
  right_inv ω := funext fun i ↦ congrArg ω (by ring)
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i + r)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i - r)

private lemma measurePreserving_intTranslateEquiv (E : Type*) [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] (r : ℤ) :
    MeasurePreserving (intTranslateEquiv E r)
      (Measure.infinitePi fun _ : ℤ ↦ μ) (Measure.infinitePi fun _ : ℤ ↦ μ) :=
  ⟨(intTranslateEquiv E r).measurable,
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ ↦ μ) (add_left_injective r)⟩

private lemma map_prod_infinitePi_eq {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] :
    (Measure.infinitePi fun _ : ℤ ⊕ ℤ ↦ μ).map
        (fun x : ℤ ⊕ ℤ → E ↦ (fun a : ℤ ↦ x (Sum.inl a), fun b : ℤ ↦ x (Sum.inr b))) =
      (Measure.infinitePi fun _ : ℤ ↦ μ).prod (Measure.infinitePi fun _ : ℤ ↦ μ) := by
  have hdisj : Disjoint (Set.range (Sum.inl : ℤ → ℤ ⊕ ℤ))
      (Set.range (Sum.inr : ℤ → ℤ ⊕ ℤ)) := by
    rw [Set.disjoint_left]; rintro _ ⟨a, rfl⟩ ⟨b, hab⟩; cases hab
  have hpair := TauCeti.Probability.infinitePi_map_pair_comp
    (P := fun _ : ℤ ⊕ ℤ ↦ μ) Sum.inr_injective hdisj
  have hleft : (Measure.infinitePi fun _ : ℤ ⊕ ℤ ↦ μ).map
      (fun (x : ℤ ⊕ ℤ → E) (a : ℤ) ↦ x (Sum.inl a)) = Measure.infinitePi fun _ : ℤ ↦ μ :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ ⊕ ℤ ↦ μ) Sum.inl_injective
  rwa [hleft] at hpair

private lemma map_causalLag_infinitePi {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (r : ℤ) :
    (Measure.infinitePi fun _ : ℤ ↦ μ).map (fun (ω : ℤ → E) (i : ℕ) ↦ ω (r - (i : ℤ))) =
      Measure.infinitePi fun _ : ℕ ↦ μ :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ ↦ μ)
    (fun i₁ i₂ (h : r - (i₁ : ℤ) = r - (i₂ : ℤ)) ↦ by omega)

/-- Under an i.i.d. innovation law `Measure.infinitePi fun _ : ℤ ↦ μ`, `causalFunProcess f` is
identically distributed across all time indices `j, k : ℤ`. -/
theorem identDistrib_causalFunProcess {E H : Type*} [MeasurableSpace E] [MeasurableSpace H]
    {f : (ℕ → E) → H} (hf : Measurable f) (μ : Measure E) [IsProbabilityMeasure μ] (j k : ℤ) :
    IdentDistrib (causalFunProcess f j) (causalFunProcess f k)
      (Measure.infinitePi fun _ : ℤ ↦ μ) (Measure.infinitePi fun _ : ℤ ↦ μ) := by
  have hmeas (r : ℤ) : Measurable (fun (ω : ℤ → E) (i : ℕ) ↦ ω (r - (i : ℤ))) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (r - (i : ℤ))
  refine ⟨(measurable_causalFunProcess hf j).aemeasurable,
    (measurable_causalFunProcess hf k).aemeasurable, ?_⟩
  rw [show causalFunProcess f j = f ∘ (fun (ω : ℤ → E) (i : ℕ) ↦ ω (j - (i : ℤ))) from rfl,
    show causalFunProcess f k = f ∘ (fun (ω : ℤ → E) (i : ℕ) ↦ ω (k - (i : ℤ))) from rfl,
    ← Measure.map_map hf (hmeas j), ← Measure.map_map hf (hmeas k),
    map_causalLag_infinitePi μ j, map_causalLag_infinitePi μ k]

/-- For every truncation depth `m : ℕ` and time indices `j, k : ℤ`, `coupledApprox f m j` under
`P.prod P` has the same distribution as `causalFunProcess f k` under `P`. -/
theorem identDistrib_coupledApprox {E H : Type*} [MeasurableSpace E] [MeasurableSpace H]
    {f : (ℕ → E) → H} (hf : Measurable f) (μ : Measure E) [IsProbabilityMeasure μ]
    (m : ℕ) (j k : ℤ) :
    IdentDistrib (coupledApprox f m j) (causalFunProcess f k)
      ((Measure.infinitePi fun _ : ℤ ↦ μ).prod (Measure.infinitePi fun _ : ℤ ↦ μ))
      (Measure.infinitePi fun _ : ℤ ↦ μ) := by
  set P : Measure (ℤ → E) := Measure.infinitePi fun _ : ℤ ↦ μ
  let φ : (ℤ ⊕ ℤ → E) → (ℤ → E) × (ℤ → E) :=
    fun x ↦ (fun a : ℤ ↦ x (Sum.inl a), fun b : ℤ ↦ x (Sum.inr b))
  have hφ_meas : Measurable φ :=
    (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (Sum.inl a)).prodMk
      (measurable_pi_iff.mpr fun b ↦ measurable_pi_apply (Sum.inr b))
  let splice : (ℤ → E) × (ℤ → E) → ℕ → E :=
    fun z i ↦ if i < m then z.1 (j - (i : ℤ)) else z.2 (j - (i : ℤ))
  have hsplice_meas : Measurable splice := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hi : i < m <;> simp only [splice, hi, ↓reduceIte]
    · exact (measurable_pi_apply (j - (i : ℤ))).comp measurable_fst
    · exact (measurable_pi_apply (j - (i : ℤ))).comp measurable_snd
  let idx : ℕ → ℤ ⊕ ℤ :=
    fun i ↦ if i < m then Sum.inl (j - (i : ℤ)) else Sum.inr (j - (i : ℤ))
  have hidx_inj : Function.Injective idx := by
    intro i₁ i₂ h
    by_cases h1 : i₁ < m <;> by_cases h2 : i₂ < m <;> simp only [idx, h1, h2, ↓reduceIte] at h
    · have := Sum.inl.inj h; omega
    · cases h
    · cases h
    · have := Sum.inr.inj h; omega
  have hmap_splice : (P.prod P).map splice = Measure.infinitePi fun _ : ℕ ↦ μ := by
    rw [← map_prod_infinitePi_eq μ, Measure.map_map hsplice_meas hφ_meas]
    have hcomp : splice ∘ φ = fun x i ↦ x (idx i) := by
      ext x i; dsimp [splice, φ, idx]; split_ifs <;> rfl
    rw [hcomp]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ ⊕ ℤ ↦ μ) hidx_inj
  have hlag_meas : Measurable (fun (ω : ℤ → E) (i : ℕ) ↦ ω (k - (i : ℤ))) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (k - (i : ℤ))
  refine ⟨(measurable_coupledApprox hf m j).aemeasurable,
    (measurable_causalFunProcess hf k).aemeasurable, ?_⟩
  rw [show coupledApprox f m j = f ∘ splice from rfl,
    show causalFunProcess f k = f ∘ (fun (ω : ℤ → E) (i : ℕ) ↦ ω (k - (i : ℤ))) from rfl,
    ← Measure.map_map hf hsplice_meas, ← Measure.map_map hf hlag_meas, hmap_splice,
    map_causalLag_infinitePi μ k]

/-- Shift invariance of the `L^p` approximation error between `causalFunProcess f k` and
`coupledApprox f m k`. -/
theorem eLpNorm_causalFunProcess_sub_coupledApprox {E H : Type*}
    [MeasurableSpace E] [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] {f : (ℕ → E) → H} (hf : Measurable f)
    (μ : Measure E) [IsProbabilityMeasure μ] (p : ℝ≥0∞) (m : ℕ) (k : ℤ) :
    eLpNorm (fun z : (ℤ → E) × (ℤ → E) ↦
        causalFunProcess f k z.1 - coupledApprox f m k z) p
      ((Measure.infinitePi fun _ : ℤ ↦ μ).prod (Measure.infinitePi fun _ : ℤ ↦ μ)) =
    eLpNorm (fun z : (ℤ → E) × (ℤ → E) ↦
        causalFunProcess f 0 z.1 - coupledApprox f m 0 z) p
      ((Measure.infinitePi fun _ : ℤ ↦ μ).prod (Measure.infinitePi fun _ : ℤ ↦ μ)) := by
  set P : Measure (ℤ → E) := Measure.infinitePi fun _ : ℤ ↦ μ
  have hτ := measurePreserving_intTranslateEquiv E μ k
  have hcomp : (fun z : (ℤ → E) × (ℤ → E) ↦ causalFunProcess f k z.1 - coupledApprox f m k z) =
      (fun w : (ℤ → E) × (ℤ → E) ↦ causalFunProcess f 0 w.1 - coupledApprox f m 0 w) ∘
        Prod.map (intTranslateEquiv E k) (intTranslateEquiv E k) := by
    ext z; simp only [Function.comp_apply, causalFunProcess_apply, coupledApprox_apply]
    refine congrArg₂ (· - ·) (congrArg f (funext fun j ↦ congrArg z.1 (by ring)))
      (congrArg f (funext fun j ↦ ?_))
    by_cases hj : j < m <;> simp only [hj, ↓reduceIte] <;> exact congrArg _ (by ring)
  have haesm : AEStronglyMeasurable
      (fun w : (ℤ → E) × (ℤ → E) ↦ causalFunProcess f 0 w.1 - coupledApprox f m 0 w)
      (P.prod P) :=
    (((measurable_causalFunProcess hf 0).comp measurable_fst).sub
      (measurable_coupledApprox hf m 0)).aestronglyMeasurable
  rw [hcomp]; exact eLpNorm_comp_measurePreserving haesm (hτ.prod hτ)

/-- **Decoupled independence across lag `m`.** Whenever `j ≤ k - (m : ℤ)`, the past variable
`z ↦ causalFunProcess f j z.1` and the coupled approximation `z ↦ coupledApprox f m k z` are
independent under `P.prod P`. -/
theorem indepFun_causalFunProcess_coupledApprox {E H : Type*}
    [MeasurableSpace E] [MeasurableSpace H] {f : (ℕ → E) → H} (hf : Measurable f)
    (μ : Measure E) [IsProbabilityMeasure μ] {j k : ℤ} {m : ℕ} (hjk : j ≤ k - (m : ℤ)) :
    IndepFun (fun z : (ℤ → E) × (ℤ → E) ↦ causalFunProcess f j z.1)
      (coupledApprox f m k)
      ((Measure.infinitePi fun _ : ℤ ↦ μ).prod (Measure.infinitePi fun _ : ℤ ↦ μ)) := by
  set P : Measure (ℤ → E) := Measure.infinitePi fun _ : ℤ ↦ μ
  set Psum : Measure (ℤ ⊕ ℤ → E) := Measure.infinitePi fun _ : ℤ ⊕ ℤ ↦ μ
  let φ : (ℤ ⊕ ℤ → E) → (ℤ → E) × (ℤ → E) :=
    fun x ↦ (fun a : ℤ ↦ x (Sum.inl a), fun b : ℤ ↦ x (Sum.inr b))
  have hφ_meas : Measurable φ :=
    (measurable_pi_iff.mpr fun a ↦ measurable_pi_apply (Sum.inl a)).prodMk
      (measurable_pi_iff.mpr fun b ↦ measurable_pi_apply (Sum.inr b))
  let S : Set (ℤ ⊕ ℤ) := Sum.inl '' Set.Iic j
  let T : Set (ℤ ⊕ ℤ) := (Sum.inl '' Set.Ioi j) ∪ Set.range Sum.inr
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]; rintro _ ⟨a, ha, rfl⟩ (⟨b, hb, h⟩ | ⟨b, h⟩)
    · have := Sum.inl.inj h; rw [Set.mem_Iic] at ha; rw [Set.mem_Ioi] at hb; omega
    · cases h
  have hind_res := TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℤ ⊕ ℤ ↦ μ) hST
  let gS : (S → E) → H := fun w ↦
    f fun r : ℕ ↦ w ⟨Sum.inl (j - (r : ℤ)), ⟨j - (r : ℤ), Set.mem_Iic.mpr (by omega), rfl⟩⟩
  let gT : (T → E) → H := fun w ↦ f fun r : ℕ ↦
    if hr : r < m then
      w ⟨Sum.inl (k - (r : ℤ)), Or.inl ⟨k - (r : ℤ),
        lt_of_le_of_lt hjk (sub_lt_sub_left (Int.ofNat_lt.mpr hr) k), rfl⟩⟩
    else w ⟨Sum.inr (k - (r : ℤ)), Or.inr ⟨k - (r : ℤ), rfl⟩⟩
  have hgS_meas : Measurable gS := hf.comp (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply _)
  have hgT_meas : Measurable gT := by
    refine hf.comp (measurable_pi_iff.mpr fun r ↦ ?_)
    by_cases hr : r < m <;> simp only [hr, ↓reduceDIte] <;> exact measurable_pi_apply _
  have hind_comp : IndepFun (fun x ↦ causalFunProcess f j (φ x).1)
      (fun x ↦ coupledApprox f m k (φ x)) Psum := by
    have h1 : (fun x ↦ causalFunProcess f j (φ x).1) = gS ∘ (S.domRestrict ·) := rfl
    have h2 : (fun x ↦ coupledApprox f m k (φ x)) = gT ∘ (T.domRestrict ·) := by
      ext x; simp only [Function.comp_apply, coupledApprox_apply, gT, Set.domRestrict_apply, φ]
      refine congrArg f (funext fun r ↦ ?_)
      by_cases hr : r < m <;> simp only [hr, ↓reduceIte, ↓reduceDIte]
    rw [h1, h2]; exact hind_res.comp hgS_meas hgT_meas
  have hmeas_fst : Measurable (fun z : (ℤ → E) × (ℤ → E) ↦ causalFunProcess f j z.1) :=
    (measurable_causalFunProcess hf j).comp measurable_fst
  have hmeas_lhs : Measurable (fun z : (ℤ → E) × (ℤ → E) ↦
      (causalFunProcess f j z.1, coupledApprox f m k z)) :=
    hmeas_fst.prodMk (measurable_coupledApprox hf m k)
  rw [indepFun_iff_map_prod_eq_prod_map_map hmeas_fst.aemeasurable
    (measurable_coupledApprox hf m k).aemeasurable, ← map_prod_infinitePi_eq μ,
    Measure.map_map hmeas_lhs hφ_meas, Measure.map_map hmeas_fst hφ_meas,
    Measure.map_map (measurable_coupledApprox hf m k) hφ_meas]
  exact hind_comp.map_prod_eq_prod_map_map
    (hmeas_fst.comp hφ_meas).aemeasurable
    ((measurable_coupledApprox hf m k).comp hφ_meas).aemeasurable

/-- A causal functional `f : (ℕ → E) → H` with innovation law `μ` is **$L^p$-$m$-approximable**
if `causalFunProcess f 0 ∈ L^p(μ^{⊗ℤ})` and the $L^p$ coupling errors
$\|X_0 - X_{0, m}\|_{L^p}$ are summable over `m : ℕ`. -/
def IsLpMApproximable {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H]
    (f : (ℕ → E) → H) (μ : Measure E) (p : ℝ≥0∞) : Prop :=
  let P := Measure.infinitePi fun _ : ℤ ↦ μ
  MemLp (causalFunProcess f 0) p P ∧
    (∑' m : ℕ, eLpNorm (fun z : (ℤ → E) × (ℤ → E) ↦
      causalFunProcess f 0 z.1 - coupledApprox f m 0 z) p (P.prod P)) < ∞

/-- Definitional equality for `IsLpMApproximable`. -/
lemma isLpMApproximable_def {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H]
    (f : (ℕ → E) → H) (μ : Measure E) (p : ℝ≥0∞) :
    IsLpMApproximable f μ p =
      (MemLp (causalFunProcess f 0) p (Measure.infinitePi fun _ : ℤ ↦ μ) ∧
        (∑' m : ℕ, eLpNorm (fun z : (ℤ → E) × (ℤ → E) ↦
            causalFunProcess f 0 z.1 - coupledApprox f m 0 z) p
          ((Measure.infinitePi fun _ : ℤ ↦ μ).prod
            (Measure.infinitePi fun _ : ℤ ↦ μ))) < ∞) := by rfl

/-- Characterization of `IsLpMApproximable`. -/
@[simp]
lemma isLpMApproximable_iff {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H]
    (f : (ℕ → E) → H) (μ : Measure E) (p : ℝ≥0∞) :
    IsLpMApproximable f μ p ↔
      MemLp (causalFunProcess f 0) p (Measure.infinitePi fun _ : ℤ ↦ μ) ∧
        (∑' m : ℕ, eLpNorm (fun z : (ℤ → E) × (ℤ → E) ↦
            causalFunProcess f 0 z.1 - coupledApprox f m 0 z) p
          ((Measure.infinitePi fun _ : ℤ ↦ μ).prod
            (Measure.infinitePi fun _ : ℤ ↦ μ))) < ∞ := by rfl

/-- An $L^p$-$m$-approximable process satisfies `causalFunProcess f 0 ∈ L^p`. -/
theorem IsLpMApproximable.memLp {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H]
    {f : (ℕ → E) → H} {μ : Measure E} {p : ℝ≥0∞} (hf : IsLpMApproximable f μ p) :
    MemLp (causalFunProcess f 0) p (Measure.infinitePi fun _ : ℤ ↦ μ) := hf.1

/-- An $L^p$-$m$-approximable process has finite extended sum of coupling errors. -/
theorem IsLpMApproximable.tsum_eLpNorm_lt_top {E H : Type*}
    [MeasurableSpace E] [NormedAddCommGroup H] {f : (ℕ → E) → H} {μ : Measure E} {p : ℝ≥0∞}
    (hf : IsLpMApproximable f μ p) :
    (∑' m : ℕ, eLpNorm (fun z : (ℤ → E) × (ℤ → E) ↦
        causalFunProcess f 0 z.1 - coupledApprox f m 0 z) p
      ((Measure.infinitePi fun _ : ℤ ↦ μ).prod (Measure.infinitePi fun _ : ℤ ↦ μ))) < ∞ :=
  hf.2

/-- An $L^p$-$m$-approximable process has real-summable coupling error norms. -/
theorem IsLpMApproximable.summable_toReal {E H : Type*}
    [MeasurableSpace E] [NormedAddCommGroup H] {f : (ℕ → E) → H} {μ : Measure E} {p : ℝ≥0∞}
    (hf : IsLpMApproximable f μ p) :
    Summable fun m : ℕ ↦
      (eLpNorm (fun z : (ℤ → E) × (ℤ → E) ↦
          causalFunProcess f 0 z.1 - coupledApprox f m 0 z) p
        ((Measure.infinitePi fun _ : ℤ ↦ μ).prod
          (Measure.infinitePi fun _ : ℤ ↦ μ))).toReal :=
  ENNReal.summable_toReal hf.2.ne

/-- **Exponent monotonicity of $L^p$-$m$-approximability.** On any probability innovation space,
$L^p$-$m$-approximability implies $L^q$-$m$-approximability whenever `q ≤ p` (e.g.
$L^4 \Rightarrow L^2 \Rightarrow L^1$). -/
theorem IsLpMApproximable.mono_exponent {E H : Type*} [MeasurableSpace E] [NormedAddCommGroup H]
    {f : (ℕ → E) → H} {μ : Measure E} [IsProbabilityMeasure μ] {p q : ℝ≥0∞} (hqp : q ≤ p)
    (hf : IsLpMApproximable f μ p) : IsLpMApproximable f μ q :=
  ⟨hf.1.mono_exponent hqp,
    (tsum_le_tsum fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le hqp).trans_lt hf.2⟩

end StationarityAndDecoupling

/-! ### Ergodicity and empirical covariance convergence -/

section ErgodicAndCovariance

private lemma birkhoffAverage_intShift_causalFunProcess {E H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] (f : (ℕ → E) → H) (n : ℕ) (ω : ℤ → E) :
    birkhoffAverage ℝ (intShift E) (causalFunProcess f 0) n ω =
      (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, causalFunProcess f (k : ℤ) ω := by
  simp only [birkhoffAverage, birkhoffSum, causalFunProcess_intShift_iterate, zero_add]

/-- **Pointwise ergodic theorem for Banach-valued causal processes.** For any integrable causal
process `causalFunProcess f 0` over i.i.d. innovations `μ`, sample means converge almost surely
to the population expectation `∫ x, causalFunProcess f 0 x ∂P`. -/
theorem ae_tendsto_birkhoffAverage_causalFunProcess {E H : Type*} [MeasurableSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {f : (ℕ → E) → H}
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hf_int : Integrable (causalFunProcess f 0) (Measure.infinitePi fun _ : ℤ ↦ μ)) :
    ∀ᵐ ω ∂Measure.infinitePi fun _ : ℤ ↦ μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, causalFunProcess f (k : ℤ) ω)
        atTop (𝓝 (∫ x, causalFunProcess f 0 x ∂Measure.infinitePi fun _ : ℤ ↦ μ)) := by
  simpa only [birkhoffAverage_intShift_causalFunProcess] using
    (ergodic_intShift_infinitePi_const μ).ae_tendsto_bochner_birkhoffAverage_integral hf_int

/-- **$L^1$ mean ergodic theorem for Banach-valued causal processes.** For any integrable causal
process `causalFunProcess f 0` over i.i.d. innovations `μ`, sample means converge in $L^1(P)$ to
`∫ x, causalFunProcess f 0 x ∂P`. -/
theorem tendsto_integral_norm_birkhoffAverage_causalFunProcess {E H : Type*} [MeasurableSpace E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {f : (ℕ → E) → H}
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hf_int : Integrable (causalFunProcess f 0) (Measure.infinitePi fun _ : ℤ ↦ μ)) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, causalFunProcess f (k : ℤ) ω -
          ∫ x, causalFunProcess f 0 x ∂Measure.infinitePi fun _ : ℤ ↦ μ‖
        ∂Measure.infinitePi fun _ : ℤ ↦ μ)
      atTop (𝓝 0) := by
  simpa only [birkhoffAverage_intShift_causalFunProcess] using
    (ergodic_intShift_infinitePi_const μ).tendsto_integral_norm_birkhoffAverage_sub_integral
      hf_int

/-- Rank-one outer product `v ⊗ u` viewed in the nuclear operator Banach space
`TauCeti.NuclearOperator ℝ H H`. -/
noncomputable def rankOneNuclear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v u : H) : TauCeti.NuclearOperator ℝ H H :=
  TauCeti.NuclearOperator.smulRight (innerSL ℝ u) v

/-- Definitional equality for `rankOneNuclear`. -/
lemma rankOneNuclear_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v u : H) :
    rankOneNuclear v u = TauCeti.NuclearOperator.smulRight (innerSL ℝ u) v := by rfl

/-- Underlying continuous linear map of `rankOneNuclear v u` is `InnerProductSpace.rankOne ℝ v u`.
-/
@[simp, grind =]
lemma toContinuousLinearMap_rankOneNuclear {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (v u : H) :
    (rankOneNuclear v u).toContinuousLinearMap = rankOne ℝ v u := by
  rw [rankOneNuclear_def, TauCeti.NuclearOperator.toContinuousLinearMap_smulRight, rankOne_def]

/-- Nuclear norm of `rankOneNuclear v u` equals `‖v‖ * ‖u‖`. -/
@[simp]
lemma norm_rankOneNuclear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v u : H) :
    ‖rankOneNuclear v u‖ = ‖v‖ * ‖u‖ := by
  rw [rankOneNuclear_def, TauCeti.NuclearOperator.norm_smulRight, innerSL_apply_norm, mul_comm]

private lemma continuous_of_bilin_norm_mul {H G : Type*} [NormedAddCommGroup H]
    [NormedAddCommGroup G] (B : H → H → G)
    (hsub : ∀ x₁ y₁ x₂ y₂, B x₁ y₁ - B x₂ y₂ = B (x₁ - x₂) y₁ + B x₂ (y₁ - y₂))
    (hnorm : ∀ x y, ‖B x y‖ = ‖x‖ * ‖y‖) : Continuous (fun x : H ↦ B x x) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨min 1 (ε / (2 * (‖x‖ + 1))), lt_min zero_lt_one (div_pos hε (by positivity)),
    fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hy1 : ‖y - x‖ < 1 := hy.trans_le (min_le_left _ _)
  have hy2 : ‖y - x‖ < ε / (2 * (‖x‖ + 1)) := hy.trans_le (min_le_right _ _)
  have hyn : ‖y‖ ≤ ‖x‖ + 1 := (norm_le_norm_sub_add y x).trans (by linarith)
  calc ‖B y y - B x x‖ = ‖B (y - x) y + B x (y - x)‖ := by rw [hsub]
    _ ≤ ‖B (y - x) y‖ + ‖B x (y - x)‖ := norm_add_le _ _
    _ = ‖y - x‖ * ‖y‖ + ‖x‖ * ‖y - x‖ := by simp [hnorm]
    _ ≤ ‖y - x‖ * (2 * (‖x‖ + 1)) := by nlinarith [norm_nonneg (y - x)]
    _ < (ε / (2 * (‖x‖ + 1))) * (2 * (‖x‖ + 1)) := mul_lt_mul_of_pos_right hy2 (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

private lemma rankOneNuclear_sub_rankOneNuclear {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x₁ y₁ x₂ y₂ : H) :
    rankOneNuclear x₁ y₁ - rankOneNuclear x₂ y₂ =
      rankOneNuclear (x₁ - x₂) y₁ + rankOneNuclear x₂ (y₁ - y₂) := by
  apply TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective
  simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, toContinuousLinearMap_rankOneNuclear]
  ext z; simp only [sub_apply, add_apply, rankOne_apply, inner_sub_left, smul_sub, sub_smul]; abel

private lemma continuous_rankOneNuclear_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    Continuous (fun x : H ↦ rankOneNuclear x x) :=
  continuous_of_bilin_norm_mul rankOneNuclear rankOneNuclear_sub_rankOneNuclear
    norm_rankOneNuclear

/-- **Ergodic convergence of empirical covariance operators in nuclear norm.** Whenever
`causalFunProcess f 0 ∈ L^2(P; H)` for a real Hilbert space `H`, the empirical covariance
operators converge both almost surely and in $L^1(P; \mathcal{N}(H))$ to the population
covariance operator `∫ x, rankOneNuclear (causalFunProcess f 0 x) (causalFunProcess f 0 x) ∂P`. -/
theorem tendsto_empiricalCovariance_causalFunProcess {E H : Type*} [MeasurableSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {f : (ℕ → E) → H}
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hf2 : MemLp (causalFunProcess f 0) 2 (Measure.infinitePi fun _ : ℤ ↦ μ)) :
    let P := Measure.infinitePi fun _ : ℤ ↦ μ
    let g : (ℕ → E) → TauCeti.NuclearOperator ℝ H H := fun ω ↦
      rankOneNuclear (f ω) (f ω)
    let C := ∫ x, causalFunProcess g 0 x ∂P
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
        (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, causalFunProcess g (k : ℤ) ω) atTop (𝓝 C)) ∧
      Tendsto (fun n : ℕ ↦
        ∫ ω, ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, causalFunProcess g (k : ℤ) ω - C‖ ∂P)
        atTop (𝓝 0) := by
  set P := Measure.infinitePi fun _ : ℤ ↦ μ
  let g : (ℕ → E) → TauCeti.NuclearOperator ℝ H H := fun ω ↦ rankOneNuclear (f ω) (f ω)
  have hg_eq : causalFunProcess g 0 = fun ω ↦
      rankOneNuclear (causalFunProcess f 0 ω) (causalFunProcess f 0 ω) := rfl
  have hg_aem : AEStronglyMeasurable (causalFunProcess g 0) P :=
    hg_eq ▸ continuous_rankOneNuclear_self.comp_aestronglyMeasurable hf2.aestronglyMeasurable
  have hg_int : Integrable (causalFunProcess g 0) P := ⟨hg_aem, by
    simpa [hasFiniteIntegral_iff_norm, hg_eq, sq] using
      (hf2.integrable_norm_rpow (by norm_num) (by norm_num)).hasFiniteIntegral⟩
  exact ⟨ae_tendsto_birkhoffAverage_causalFunProcess μ hg_int,
    tendsto_integral_norm_birkhoffAverage_causalFunProcess μ hg_int⟩

/-! ### Hilbert–Schmidt empirical covariance convergence rate under $L^4$-$m$-approximability -/

private lemma hilbertSchmidtEnergy_rankOne {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (b : HilbertBasis ι ℝ H) (v u : H) :
    (rankOne ℝ v u).hilbertSchmidtEnergy b = ‖v‖ₑ ^ 2 * ‖u‖ₑ ^ 2 := by
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]
  simp_rw [fun i : ι ↦ show ‖rankOne ℝ v u (b i)‖ₑ ^ 2 = ‖v‖ₑ ^ 2 * ‖⟪b i, u⟫_ℝ‖ₑ ^ 2 by
    rw [rankOne_apply, real_inner_comm u (b i), eNorm_smul, mul_pow, mul_comm]]
  rw [ENNReal.tsum_mul_left, b.tsum_enorm_sq_inner u]

/-- Rank-one outer product `v ⊗ u` viewed in the Hilbert–Schmidt operator Banach space
`((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H).Carrier`. -/
noncomputable def rankOneHS {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v u : H) :
    ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H).Carrier :=
  ⟨rankOne ℝ v u, by
    obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ H
    rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b,
      hilbertSchmidtEnergy_rankOne]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) (ENNReal.pow_ne_top eNorm_ne_top)⟩

/-- Definitional equality for `rankOneHS`. -/
lemma rankOneHS_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v u : H) :
    (rankOneHS v u).toContinuousLinearMap = rankOne ℝ v u := by rfl

/-- Underlying continuous linear map of `rankOneHS v u` is `InnerProductSpace.rankOne ℝ v u`. -/
@[simp, grind =]
lemma toContinuousLinearMap_rankOneHS {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (v u : H) :
    (rankOneHS v u).toContinuousLinearMap = rankOne ℝ v u := by rfl

/-- Hilbert–Schmidt norm of `rankOneHS v u` equals `‖v‖ * ‖u‖`. -/
@[simp]
lemma norm_rankOneHS {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v u : H) :
    ‖rankOneHS v u‖ = ‖v‖ * ‖u‖ := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ H
  rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_hilbertSchmidt _ b, toContinuousLinearMap_rankOneHS,
    hilbertSchmidtEnergy_rankOne, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.sq_rpow_one_half, ENNReal.sq_rpow_one_half, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _), ENNReal.toReal_ofReal (by positivity)]

private lemma rankOneHS_sub_rankOneHS {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (x₁ y₁ x₂ y₂ : H) :
    rankOneHS x₁ y₁ - rankOneHS x₂ y₂ =
      rankOneHS (x₁ - x₂) y₁ + rankOneHS x₂ (y₁ - y₂) := by
  apply TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_injective
  simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, toContinuousLinearMap_rankOneHS]
  ext z; simp only [sub_apply, add_apply, rankOne_apply, inner_sub_left, smul_sub, sub_smul]; abel

private lemma continuous_rankOneHS_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] : Continuous (fun x : H ↦ rankOneHS x x) :=
  continuous_of_bilin_norm_mul rankOneHS rankOneHS_sub_rankOneHS norm_rankOneHS

private lemma carrier_isHilbertSchmidt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H).Carrier) :
    T.toContinuousLinearMap.IsHilbertSchmidt := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℝ H
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
    ← TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b]
  exact T.mem_finiteSubmodule

private lemma carrier_norm_eq_hilbertSchmidtNorm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H).Carrier) :
    ‖T‖ = T.toContinuousLinearMap.hilbertSchmidtNorm := by
  rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.toReal_gauge_hilbertSchmidt]

private noncomputable def hsInnerL (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H).Carrier →L[ℝ]
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H).Carrier →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun S :=
        { toFun T :=
            PaperLib.ContinuousLinearMap.hilbertSchmidtInner
              S.toContinuousLinearMap T.toContinuousLinearMap
          map_add' T₁ T₂ := PaperLib.ContinuousLinearMap.hilbertSchmidtInner_add_right
            (carrier_isHilbertSchmidt S) (carrier_isHilbertSchmidt T₁)
            (carrier_isHilbertSchmidt T₂)
          map_smul' c T := by
            simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
              PaperLib.ContinuousLinearMap.hilbertSchmidtInner_smul_right,
              RingHom.id_apply, smul_eq_mul] }
      map_add' S₁ S₂ := by
        ext T; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add]
        exact PaperLib.ContinuousLinearMap.hilbertSchmidtInner_add_left
          (carrier_isHilbertSchmidt S₁)
          (carrier_isHilbertSchmidt S₂) (carrier_isHilbertSchmidt T)
      map_smul' c S := by
        ext T; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
          PaperLib.ContinuousLinearMap.hilbertSchmidtInner_smul_left,
          starRingEnd_apply, star_trivial, RingHom.id_apply, smul_eq_mul] }
    1 fun S T ↦ by
      rw [one_mul]; simpa only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs,
        ← carrier_norm_eq_hilbertSchmidtNorm] using
        ContinuousLinearMap.norm_hilbertSchmidtInner_le
          (carrier_isHilbertSchmidt S) (carrier_isHilbertSchmidt T)

private lemma hsInnerL_comm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (S T : ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H).Carrier) :
    hsInnerL H S T = hsInnerL H T S := by
  simpa only [hsInnerL, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
    starRingEnd_apply, star_trivial] using
    (ContinuousLinearMap.hilbertSchmidtInner_conj_symm
      S.toContinuousLinearMap T.toContinuousLinearMap).symm

private lemma hsInnerL_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H).Carrier) :
    hsInnerL H S S = ‖S‖ ^ 2 := by
  change PaperLib.ContinuousLinearMap.hilbertSchmidtInner
    S.toContinuousLinearMap S.toContinuousLinearMap = ‖S‖ ^ 2
  rw [PaperLib.ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm,
    carrier_norm_eq_hilbertSchmidtNorm]; simp

private lemma norm_hsInnerL_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (S T : ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H).Carrier) :
    |hsInnerL H S T| ≤ ‖S‖ * ‖T‖ := by
  simpa only [hsInnerL, LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Real.norm_eq_abs, ← carrier_norm_eq_hilbertSchmidtNorm] using
    ContinuousLinearMap.norm_hilbertSchmidtInner_le
      (carrier_isHilbertSchmidt S) (carrier_isHilbertSchmidt T)

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]

private lemma holderTriple_two_two_one : ENNReal.HolderTriple 2 2 1 where
  inv_add_inv_eq_inv := by
    rw [inv_one, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top]

private lemma integrable_hsInnerL {α H : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f g : α → ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H).Carrier}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ hsInnerL H (f ω) (g ω)) μ :=
  let _ := holderTriple_two_two_one
  memLp_one_iff_integrable.mp ((hsInnerL H).memLp_of_bilin 1 hf hg)

private lemma centered_rankOneHS_eLpNorm_le {E H : Type*} [MeasurableSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {f : (ℕ → E) → H} (hf_meas : Measurable f) (μ : Measure E) [IsProbabilityMeasure μ]
    (hX4 : MemLp (causalFunProcess f 0) 4 (Measure.infinitePi fun _ : ℤ ↦ μ)) :
    let P := Measure.infinitePi fun _ : ℤ ↦ μ
    let Y₀ := fun ω ↦ rankOneHS (causalFunProcess f 0 ω) (causalFunProcess f 0 ω)
    let C_X := ∫ ω, Y₀ ω ∂P
    MemLp (fun ω ↦ Y₀ ω - C_X) 2 P ∧
      (eLpNorm (fun ω ↦ Y₀ ω - C_X) 2 P).toReal ≤
        (eLpNorm (causalFunProcess f 0) 4 P).toReal ^ 2 := by
  dsimp only
  set P := Measure.infinitePi fun _ : ℤ ↦ μ
  let Y₀ := fun ω ↦ rankOneHS (causalFunProcess f 0 ω) (causalFunProcess f 0 ω)
  let C_X := ∫ ω, Y₀ ω ∂P
  have hX0_aem : AEStronglyMeasurable (causalFunProcess f 0) P :=
    (measurable_causalFunProcess hf_meas 0).stronglyMeasurable.aestronglyMeasurable
  have hY0_aem : AEStronglyMeasurable Y₀ P :=
    continuous_rankOneHS_self.comp_aestronglyMeasurable hX0_aem
  have hY0_2 : MemLp Y₀ 2 P := by
    have := holderTriple_four_four_two
    have hb := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := P) (p := 4) (q := 4) (r := 2)
      (fun a b : ℝ ↦ a * b) 1 continuous_mul hX0_aem.norm hX0_aem.norm
      (Eventually.of_forall fun _ ↦ by simp)
    have hX4_norm : eLpNorm (fun ω ↦ ‖causalFunProcess f 0 ω‖) 4 P < ∞ := by
      rw [eLpNorm_norm _ hX0_aem]; exact hX4.eLpNorm_lt_top
    have hmul : eLpNorm (fun ω ↦ ‖causalFunProcess f 0 ω‖ * ‖causalFunProcess f 0 ω‖) 2 P < ∞ :=
      hb.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hX4_norm) hX4_norm)
    refine (eLpNorm_mono_ae hY0_aem (Eventually.of_forall fun ω ↦ ?_)).trans_lt hmul
    simp only [Y₀, norm_rankOneHS,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), le_rfl]
  have hZ0_2 : MemLp (fun ω ↦ Y₀ ω - C_X) 2 P := hY0_2.sub (memLp_const C_X)
  refine ⟨hZ0_2, ?_⟩
  have hY0_int : Integrable Y₀ P := hY0_2.integrable one_le_two
  have hprod_int : Integrable (fun ω ↦ hsInnerL H (Y₀ ω) C_X) P :=
    ((hsInnerL H).flip C_X).integrable_comp hY0_int
  have h_inner_int : ∫ ω, hsInnerL H (Y₀ ω) C_X ∂P = ‖C_X‖ ^ 2 := by
    rw [show (fun ω ↦ hsInnerL H (Y₀ ω) C_X) = fun ω ↦ ((hsInnerL H).flip C_X) (Y₀ ω) from rfl,
      ((hsInnerL H).flip C_X).integral_comp_comm hY0_int]
    exact hsInnerL_self C_X
  have hY0_sq_int : Integrable (fun ω ↦ ‖Y₀ ω‖ ^ 2) P :=
    (hY0_2.integrable_norm_rpow (by norm_num) (by norm_num)).congr
      (Eventually.of_forall fun _ ↦ by simp)
  have h_int_le : ∫ ω, ‖Y₀ ω - C_X‖ ^ 2 ∂P ≤ ∫ ω, ‖Y₀ ω‖ ^ 2 ∂P := by
    have hexp : ∀ ω, ‖Y₀ ω - C_X‖ ^ 2 = ‖Y₀ ω‖ ^ 2 - 2 * hsInnerL H (Y₀ ω) C_X + ‖C_X‖ ^ 2 :=
      fun ω ↦ by
        rw [← hsInnerL_self (Y₀ ω - C_X)]
        simp only [map_sub, sub_apply, hsInnerL_self, hsInnerL_comm C_X (Y₀ ω)]; ring
    simp_rw [hexp]
    rw [integral_add (f := fun ω ↦ ‖Y₀ ω‖ ^ 2 - 2 * hsInnerL H (Y₀ ω) C_X)
      (g := fun _ ↦ ‖C_X‖ ^ 2) (hY0_sq_int.sub (hprod_int.const_mul 2)) (integrable_const _),
      integral_sub hY0_sq_int (hprod_int.const_mul 2), integral_const_mul, h_inner_int,
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
    linarith [sq_nonneg ‖C_X‖]
  have hZ0_sq : ∫ ω, ‖Y₀ ω - C_X‖ ^ 2 ∂P = (eLpNorm (fun ω ↦ Y₀ ω - C_X) 2 P).toReal ^ 2 := by
    rw [← Lp.norm_toLp (fun ω ↦ Y₀ ω - C_X) hZ0_2,
      ← Lp.integral_norm_sq_eq_norm_sq (hZ0_2.toLp (fun ω ↦ Y₀ ω - C_X))]
    exact integral_congr_ae (hZ0_2.coeFn_toLp.mono fun ω hω ↦ by simp [hω])
  have hY0_sq : ∫ ω, ‖Y₀ ω‖ ^ 2 ∂P = (eLpNorm (causalFunProcess f 0) 4 P).toReal ^ 4 := by
    have h := Lp.integral_norm_rpow_eq_norm_rpow (by norm_num) (by norm_num)
      (hX4.toLp (causalFunProcess f 0))
    simp only [ENNReal.toReal_ofNat, Lp.norm_toLp] at h
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    rw [← h]
    refine integral_congr_ae (hX4.coeFn_toLp.mono fun ω hω ↦ ?_)
    simp [Y₀, norm_rankOneHS, hω]; ring
  rw [hZ0_sq, hY0_sq] at h_int_le
  nlinarith [sq_nonneg (eLpNorm (fun ω ↦ Y₀ ω - C_X) 2 P).toReal,
    sq_nonneg (eLpNorm (causalFunProcess f 0) 4 P).toReal,
    ENNReal.toReal_nonneg (a := eLpNorm (fun ω ↦ Y₀ ω - C_X) 2 P),
    ENNReal.toReal_nonneg (a := eLpNorm (causalFunProcess f 0) 4 P),
    show (eLpNorm (causalFunProcess f 0) 4 P).toReal ^ 4 =
      ((eLpNorm (causalFunProcess f 0) 4 P).toReal ^ 2) ^ 2 by ring]

private lemma rankOneHS_centered_shift {E H : Type*} [MeasurableSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : (ℕ → E) → H} (C_X :
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H).Carrier) (r : ℤ) :
    (fun ω ↦ rankOneHS (causalFunProcess f r ω) (causalFunProcess f r ω) - C_X) =
      (fun ω ↦ rankOneHS (causalFunProcess f 0 ω) (causalFunProcess f 0 ω) - C_X) ∘
        (intTranslateEquiv E r) := by
  ext ω
  have harg : (fun i : ℕ ↦ ω (r - (i : ℤ))) = fun i : ℕ ↦ ω (0 - (i : ℤ) + r) :=
    funext fun i ↦ congrArg ω (by ring)
  simp only [Function.comp_apply, causalFunProcess_apply, intTranslateEquiv, harg]; rfl

private lemma cov_hsInnerL_bound {E H : Type*} [MeasurableSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {f : (ℕ → E) → H} (hf_meas : Measurable f) (μ : Measure E) [IsProbabilityMeasure μ]
    (hf_app : IsLpMApproximable f μ 4) {j k : ℤ} (hjk : j ≤ k) :
    let P := Measure.infinitePi fun _ : ℤ ↦ μ
    let C_X := ∫ ω, rankOneHS (causalFunProcess f 0 ω) (causalFunProcess f 0 ω) ∂P
    let Z : ℤ → (ℤ → E) →
        ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H).Carrier :=
      fun r ω ↦ rankOneHS (causalFunProcess f r ω) (causalFunProcess f r ω) - C_X
    |∫ ω, hsInnerL H (Z j ω) (Z k ω) ∂P| ≤
      2 * (eLpNorm (causalFunProcess f 0) 4 P).toReal ^ 3 *
        (eLpNorm (fun z : (ℤ → E) × (ℤ → E) ↦
          causalFunProcess f 0 z.1 - coupledApprox f (k - j).toNat 0 z) 4 (P.prod P)).toReal := by
  dsimp only
  set P := Measure.infinitePi fun _ : ℤ ↦ μ
  set Q := P.prod P
  let HS := ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H).Carrier
  let C_X : HS := ∫ ω, rankOneHS (causalFunProcess f 0 ω) (causalFunProcess f 0 ω) ∂P
  let Z : ℤ → (ℤ → E) → HS := fun r ω ↦
    rankOneHS (causalFunProcess f r ω) (causalFunProcess f r ω) - C_X
  change |∫ ω, hsInnerL H (Z j ω) (Z k ω) ∂P| ≤ _
  let m : ℕ := (k - j).toNat
  have hX4 : MemLp (causalFunProcess f 0) 4 P := hf_app.memLp
  have hXk_aem : ∀ r : ℤ, AEStronglyMeasurable (causalFunProcess f r) P := fun r ↦
    (measurable_causalFunProcess hf_meas r).stronglyMeasurable.aestronglyMeasurable
  obtain ⟨hZ0_2, hZ0_eLp⟩ := centered_rankOneHS_eLpNorm_le hf_meas μ hX4
  have hZk2 : ∀ r : ℤ, MemLp (Z r) 2 P := fun r ↦ by
    dsimp only [Z]; rw [rankOneHS_centered_shift C_X r]
    exact hZ0_2.comp_measurePreserving (measurePreserving_intTranslateEquiv E μ r)
  have hZk_int : ∀ r : ℤ, Integrable (Z r) P := fun r ↦ (hZk2 r).integrable one_le_two
  have hZ0_mean : ∫ ω, Z 0 ω ∂P = 0 := by
    have hY0_int : Integrable (fun ω ↦
        rankOneHS (causalFunProcess f 0 ω) (causalFunProcess f 0 ω)) P :=
      ((hZk_int 0).add (integrable_const C_X)).congr (Eventually.of_forall fun ω ↦ by simp [Z])
    rw [integral_sub hY0_int (integrable_const C_X), integral_const, measureReal_def,
      measure_univ, ENNReal.toReal_one, one_smul]; exact sub_self C_X
  let Xj : (ℤ → E) × (ℤ → E) → H := fun z ↦ causalFunProcess f j z.1
  let Xkm : (ℤ → E) × (ℤ → E) → H := coupledApprox f m k
  let φ : H → HS := fun x ↦ rankOneHS x x - C_X
  have hφ_cont : Continuous φ := continuous_rankOneHS_self.sub continuous_const
  have hind : IndepFun Xj Xkm Q :=
    indepFun_causalFunProcess_coupledApprox hf_meas μ (by dsimp [m]; omega)
  have hXj_aem : AEStronglyMeasurable Xj Q := (hXk_aem j).comp_fst
  have hXkm_aem : AEStronglyMeasurable Xkm Q :=
    (measurable_coupledApprox hf_meas m k).stronglyMeasurable.aestronglyMeasurable
  have hZkm_id : IdentDistrib Xkm (causalFunProcess f k) Q P :=
    identDistrib_coupledApprox hf_meas μ m k k
  have hφXkm_mem_map : MemLp φ 2 (Q.map Xkm) := by
    rw [hZkm_id.map_eq]
    exact (memLp_map_measure_iff hφ_cont.aestronglyMeasurable (hXk_aem k).aemeasurable).mpr
      (hZk2 k)
  have hφXkm_mem : MemLp (fun z ↦ φ (Xkm z)) 2 Q :=
    (memLp_map_measure_iff hφ_cont.aestronglyMeasurable hXkm_aem.aemeasurable).mp hφXkm_mem_map
  have hφXj_int_map : Integrable φ (Q.map Xj) :=
    (integrable_map_measure hφ_cont.aestronglyMeasurable hXj_aem.aemeasurable).mpr
      ((hZk_int j).comp_fst P)
  have hind_zero : ∫ z, hsInnerL H (φ (Xj z)) (φ (Xkm z)) ∂Q = 0 := by
    have hbilin := hind.integral_bilin_comp_comp hXj_aem.aemeasurable hXkm_aem.aemeasurable
      hφXj_int_map (hφXkm_mem_map.integrable one_le_two) (hsInnerL H)
    have hmean_j : ∫ z, φ (Xj z) ∂Q = 0 := by
      change ∫ z, Z j z.1 ∂(P.prod P) = 0
      rw [integral_fun_fst, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      dsimp only [Z]; rw [rankOneHS_centered_shift C_X j]
      have hmp := (measurePreserving_intTranslateEquiv E μ j).integral_comp'
        (g := fun ω ↦ rankOneHS (causalFunProcess f 0 ω) (causalFunProcess f 0 ω) - C_X)
      exact hmp.trans hZ0_mean
    rw [hbilin, hmean_j, map_zero, zero_apply]
  have hZk_eq : ∫ ω, hsInnerL H (Z j ω) (Z k ω) ∂P =
      ∫ z, hsInnerL H (Z j z.1) (Z k z.1 - φ (Xkm z)) ∂Q := by
    have hp1 : Integrable (fun z ↦ hsInnerL H (Z j z.1) (Z k z.1)) Q :=
      (integrable_hsInnerL (hZk2 j) (hZk2 k)).comp_fst P
    have hp2 : Integrable (fun z ↦ hsInnerL H (φ (Xj z)) (φ (Xkm z))) Q :=
      integrable_hsInnerL ((hZk2 j).comp_fst P) hφXkm_mem
    have hlin : ∀ z, hsInnerL H (Z j z.1) (Z k z.1 - φ (Xkm z)) =
        hsInnerL H (Z j z.1) (Z k z.1) - hsInnerL H (φ (Xj z)) (φ (Xkm z)) := fun z ↦ by
      simp [map_sub, Xj, Z, φ]
    simp_rw [hlin]; rw [integral_sub hp1 hp2, hind_zero, sub_zero]
    have hfst := integral_fun_fst (μ := P) (ν := P)
      (f := fun ω ↦ hsInnerL H (Z j ω) (Z k ω))
    rw [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hfst; exact hfst.symm
  rw [hZk_eq]
  let D : (ℤ → E) × (ℤ → E) → H := fun z ↦ causalFunProcess f k z.1 - Xkm z
  let S : (ℤ → E) × (ℤ → E) → ℝ := fun z ↦ ‖causalFunProcess f k z.1‖ + ‖Xkm z‖
  let R : (ℤ → E) × (ℤ → E) → ℝ := fun z ↦ ‖Z j z.1‖ * (S z * ‖D z‖)
  have hD_aem : AEStronglyMeasurable D Q := (hXk_aem k).comp_fst.sub hXkm_aem
  have hS_aem : AEStronglyMeasurable S Q := (hXk_aem k).comp_fst.norm.add hXkm_aem.norm
  have hpt : ∀ z, ‖hsInnerL H (Z j z.1) (Z k z.1 - φ (Xkm z))‖ ≤ R z := fun z ↦ by
    rw [Real.norm_eq_abs]
    refine (norm_hsInnerL_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have hsub : Z k z.1 - φ (Xkm z) =
        rankOneHS (causalFunProcess f k z.1) (causalFunProcess f k z.1) -
          rankOneHS (Xkm z) (Xkm z) := by dsimp [Z, φ]; abel
    rw [hsub, rankOneHS_sub_rankOneHS]
    refine (norm_add_le _ _).trans ?_; simp only [norm_rankOneHS, S, D]; linarith
  have hS_4 : eLpNorm S 4 Q ≤ 2 * eLpNorm (causalFunProcess f 0) 4 P := by
    have h1 : eLpNorm (fun z : (ℤ → E) × (ℤ → E) ↦ ‖causalFunProcess f k z.1‖) 4 Q =
        eLpNorm (causalFunProcess f 0) 4 P := by
      rw [eLpNorm_norm _ (hXk_aem k).comp_fst]
      exact (eLpNorm_comp_measurePreserving (hXk_aem k)
        (measurePreserving_fst (μ := P) (ν := P))).trans
        ((identDistrib_causalFunProcess hf_meas μ k 0).eLpNorm_eq 4)
    have h2 : eLpNorm (fun z : (ℤ → E) × (ℤ → E) ↦ ‖Xkm z‖) 4 Q =
        eLpNorm (causalFunProcess f 0) 4 P := by
      rw [eLpNorm_norm _ hXkm_aem, hZkm_id.eLpNorm_eq,
        (identDistrib_causalFunProcess hf_meas μ k 0).eLpNorm_eq]
    exact (eLpNorm_add_le (by norm_num)).trans (by rw [h1, h2, two_mul])
  have hprod2 : eLpNorm (fun z ↦ S z * ‖D z‖) 2 Q ≤ 2 * eLpNorm (causalFunProcess f 0) 4 P *
        eLpNorm (fun z ↦ causalFunProcess f 0 z.1 - coupledApprox f m 0 z) 4 Q := by
    have := holderTriple_four_four_two
    have hb := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := Q) (p := 4) (q := 4) (r := 2)
      (fun a b : ℝ ↦ a * b) 1 continuous_mul hS_aem hD_aem.norm
      (Eventually.of_forall fun _ ↦ by simp)
    rw [ENNReal.coe_one, one_mul, eLpNorm_norm _ hD_aem,
      eLpNorm_causalFunProcess_sub_coupledApprox hf_meas μ 4 m k] at hb
    exact hb.trans (mul_le_mul' hS_4 le_rfl)
  have hZj_2 : eLpNorm (fun z : (ℤ → E) × (ℤ → E) ↦ ‖Z j z.1‖) 2 Q ≤
      eLpNorm (causalFunProcess f 0) 4 P ^ 2 := by
    have hZ_id : eLpNorm (Z j) 2 P = eLpNorm (Z 0) 2 P := by
      dsimp only [Z]; rw [rankOneHS_centered_shift C_X j]
      exact eLpNorm_comp_measurePreserving hZ0_2.aestronglyMeasurable
        (measurePreserving_intTranslateEquiv E μ j)
    have hZ_fst : eLpNorm (fun z : (ℤ → E) × (ℤ → E) ↦ Z j z.1) 2 (P.prod P) =
        eLpNorm (Z 0) 2 P :=
      (eLpNorm_comp_measurePreserving (hZk2 j).aestronglyMeasurable
        (measurePreserving_fst (μ := P) (ν := P))).trans hZ_id
    rw [eLpNorm_norm _ (hZk2 j).aestronglyMeasurable.comp_fst, hZ_fst,
      ← ENNReal.ofReal_toReal hZ0_2.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hX4.eLpNorm_ne_top,
      ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal hZ0_eLp
  have hprod1 : eLpNorm R 1 Q ≤ 2 * eLpNorm (causalFunProcess f 0) 4 P ^ 3 *
      eLpNorm (fun z ↦ causalFunProcess f 0 z.1 - coupledApprox f m 0 z) 4 Q := by
    have hb := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := Q) (p := 2) (q := 2) (r := 1)
      (fun a b : ℝ ↦ a * b) 1 continuous_mul (hZk2 j).aestronglyMeasurable.comp_fst.norm
      (hS_aem.mul hD_aem.norm) (Eventually.of_forall fun _ ↦ by simp)
    rw [ENNReal.coe_one, one_mul] at hb
    calc eLpNorm R 1 Q ≤ eLpNorm (fun z ↦ ‖Z j z.1‖) 2 Q * eLpNorm (fun z ↦ S z * ‖D z‖) 2 Q := hb
      _ ≤ eLpNorm (causalFunProcess f 0) 4 P ^ 2 * (2 * eLpNorm (causalFunProcess f 0) 4 P *
            eLpNorm (fun z ↦ causalFunProcess f 0 z.1 - coupledApprox f m 0 z) 4 Q) :=
          mul_le_mul' hZj_2 hprod2
      _ = 2 * eLpNorm (causalFunProcess f 0) 4 P ^ 3 *
            eLpNorm (fun z ↦ causalFunProcess f 0 z.1 - coupledApprox f m 0 z) 4 Q := by ring
  have hfin_rhs : 2 * eLpNorm (causalFunProcess f 0) 4 P ^ 3 *
      eLpNorm (fun z ↦ causalFunProcess f 0 z.1 - coupledApprox f m 0 z) 4 Q ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hX4.eLpNorm_ne_top))
      (ne_top_of_tsum_ne_top hf_app.tsum_eLpNorm_lt_top.ne m)
  have hR_nn : ∀ z, 0 ≤ R z := fun z ↦ mul_nonneg (norm_nonneg _)
    (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
  have hR_aem : AEStronglyMeasurable R Q :=
    (hZk2 j).aestronglyMeasurable.comp_fst.norm.mul (hS_aem.mul hD_aem.norm)
  have hR_int : Integrable R Q := ⟨hR_aem, by
    dsimp only [HasFiniteIntegral]
    rw [← eLpNorm_one_eq_lintegral_eNorm hR_aem]; exact hprod1.trans_lt hfin_rhs.lt_top⟩
  have hR_eq : ∫ z, R z ∂Q = (eLpNorm R 1 Q).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hR_aem,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hR_nn) hR_aem]
    congr 1; refine lintegral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    exact (Real.eNorm_of_nonneg (hR_nn z)).symm
  calc |∫ z, hsInnerL H (Z j z.1) (Z k z.1 - φ (Xkm z)) ∂Q|
      ≤ ∫ z, ‖hsInnerL H (Z j z.1) (Z k z.1 - φ (Xkm z))‖ ∂Q := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun z ↦ hsInnerL H (Z j z.1) (Z k z.1 - φ (Xkm z)))
    _ ≤ ∫ z, R z ∂Q :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hR_int
          (Eventually.of_forall hpt)
    _ = (eLpNorm R 1 Q).toReal := hR_eq
    _ ≤ (2 * eLpNorm (causalFunProcess f 0) 4 P ^ 3 *
          eLpNorm (fun z : (ℤ → E) × (ℤ → E) ↦
            causalFunProcess f 0 z.1 - coupledApprox f m 0 z) 4 Q).toReal :=
        ENNReal.toReal_mono hfin_rhs hprod1
    _ = 2 * (eLpNorm (causalFunProcess f 0) 4 P).toReal ^ 3 *
          (eLpNorm (fun z : (ℤ → E) × (ℤ → E) ↦
            causalFunProcess f 0 z.1 - coupledApprox f m 0 z) 4 Q).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow]; norm_num

private lemma toeplitz_row_sum_le {δ : ℕ → ℝ} (hδ_nn : ∀ m, 0 ≤ δ m)
    (hδ_sum : Summable δ) (n j : ℕ) :
    ∑ k ∈ Finset.range n, δ (Int.natAbs ((k : ℤ) - (j : ℤ))) ≤ 2 * ∑' m : ℕ, δ m := by
  have hpart : ∀ s : Finset ℕ, Set.InjOn (fun k : ℕ ↦ Int.natAbs ((k : ℤ) - (j : ℤ))) s →
      ∑ k ∈ s, δ (Int.natAbs ((k : ℤ) - (j : ℤ))) ≤ ∑' m : ℕ, δ m := fun s hinj ↦ by
    rw [← Finset.sum_image hinj]; exact hδ_sum.sum_le_tsum _ fun _ _ ↦ hδ_nn _
  have h1 := hpart ((Finset.range n).filter (fun k ↦ j ≤ k)) fun k₁ hk₁ k₂ hk₂ h ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂; dsimp only at h; omega
  have h2 := hpart ((Finset.range n).filter (fun k ↦ k < j)) fun k₁ hk₁ k₂ hk₂ h ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂; dsimp only at h; omega
  have hsplit : Finset.range n =
      ((Finset.range n).filter (fun k ↦ j ≤ k)) ∪ ((Finset.range n).filter (fun k ↦ k < j)) := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
  have hdisj : Disjoint ((Finset.range n).filter (fun k ↦ j ≤ k))
      ((Finset.range n).filter (fun k ↦ k < j)) := by
    rw [Finset.disjoint_left]; intro k ha hb; simp only [Finset.mem_filter] at ha hb; omega
  rw [hsplit, Finset.sum_union hdisj]; linarith

/-- **Hörmann–Kokoszka $L^4$-$m$-approximability Hilbert–Schmidt empirical covariance rate.**
For a real separable Hilbert space `H` and a measurable $L^4$-$m$-approximable causal functional
process `X_k = causalFunProcess f k` over i.i.d. innovations `μ`, let `C_X` denote the population
covariance operator `∫ ω, rankOneHS (X_0 ω) (X_0 ω) ∂P`. Then for every sample size `n ≥ 1`,
$$n \cdot \mathbb{E}\!\left[\left\|\frac{1}{n}\sum_{k=0}^{n-1} (X_k \otimes X_k) - C_X
\right\|_{\mathrm{HS}}^2\right]
\le 4\,\|X_0\|_{L^4}^3 \sum_{m = 0}^{\infty} \|X_0 - X_{0, m}\|_{L^4}.$$ -/
theorem isLpMApproximable_covariance_rate {E H : Type*} [MeasurableSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {f : (ℕ → E) → H} (hf_meas : Measurable f) (μ : Measure E) [IsProbabilityMeasure μ]
    (hf_app : IsLpMApproximable f μ 4) {n : ℕ} (hn : 1 ≤ n) :
    let P := Measure.infinitePi fun _ : ℤ ↦ μ
    let C_X := ∫ ω, rankOneHS (causalFunProcess f 0 ω) (causalFunProcess f 0 ω) ∂P
    let δ : ℕ → ℝ := fun m ↦ (eLpNorm (fun z : (ℤ → E) × (ℤ → E) ↦
        causalFunProcess f 0 z.1 - coupledApprox f m 0 z) 4 (P.prod P)).toReal
    (n : ℝ) * ∫ ω,
        ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n,
          rankOneHS (causalFunProcess f (k : ℤ) ω) (causalFunProcess f (k : ℤ) ω) - C_X‖ ^ 2 ∂P ≤
      4 * (eLpNorm (causalFunProcess f 0) 4 P).toReal ^ 3 * ∑' m : ℕ, δ m := by
  dsimp only
  set P := Measure.infinitePi fun _ : ℤ ↦ μ
  let HS := ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge H H).Carrier
  let Y : ℤ → (ℤ → E) → HS := fun k ω ↦
    rankOneHS (causalFunProcess f k ω) (causalFunProcess f k ω)
  let C_X : HS := ∫ ω, Y 0 ω ∂P
  let Z : ℤ → (ℤ → E) → HS := fun k ω ↦ Y k ω - C_X
  let δ : ℕ → ℝ := fun m ↦ (eLpNorm (fun z : (ℤ → E) × (ℤ → E) ↦
    causalFunProcess f 0 z.1 - coupledApprox f m 0 z) 4 (P.prod P)).toReal
  have hZ0_2 : MemLp (Z 0) 2 P := (centered_rankOneHS_eLpNorm_le hf_meas μ hf_app.memLp).1
  have hZk2 : ∀ r : ℤ, MemLp (Z r) 2 P := fun r ↦ by
    dsimp only [Z, Y]; rw [rankOneHS_centered_shift C_X r]
    exact hZ0_2.comp_measurePreserving (measurePreserving_intTranslateEquiv E μ r)
  have hcov_symm : ∀ j k : ℤ, ∫ ω, hsInnerL H (Z j ω) (Z k ω) ∂P ≤
      2 * (eLpNorm (causalFunProcess f 0) 4 P).toReal ^ 3 * δ (Int.natAbs (k - j)) := by
    intro j k
    rcases le_or_gt j k with hjk | hkj
    · have hnat : (k - j).toNat = Int.natAbs (k - j) := by omega
      exact (le_abs_self _).trans
        ((cov_hsInnerL_bound hf_meas μ hf_app hjk).trans_eq (by rw [hnat]))
    · have hnat : (j - k).toNat = Int.natAbs (k - j) := by omega
      have heq : ∫ ω, hsInnerL H (Z j ω) (Z k ω) ∂P = ∫ ω, hsInnerL H (Z k ω) (Z j ω) ∂P :=
        integral_congr_ae (Eventually.of_forall fun _ ↦ hsInnerL_comm _ _)
      rw [heq]; exact (le_abs_self _).trans
        ((cov_hsInnerL_bound hf_meas μ hf_app hkj.le).trans_eq (by rw [hnat]))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h_sum_sq : ∀ ω, ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y (k : ℤ) ω - C_X‖ ^ 2 =
      (n : ℝ) ^ (-2 : ℤ) *
        ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, hsInnerL H (Z (j : ℤ) ω) (Z (k : ℤ) ω) := by
    intro ω
    have hdiff : (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y (k : ℤ) ω - C_X =
        (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Z (k : ℤ) ω := by
      simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub]
      rw [← Nat.cast_smul_eq_nsmul ℝ n C_X, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
      ← hsInnerL_self (∑ k ∈ Finset.range n, Z (k : ℤ) ω)]
    have hbilin : hsInnerL H (∑ j ∈ Finset.range n, Z (j : ℤ) ω)
          (∑ k ∈ Finset.range n, Z (k : ℤ) ω) =
        ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, hsInnerL H (Z (j : ℤ) ω) (Z (k : ℤ) ω) := by
      simp only [map_sum, sum_apply]; exact Finset.sum_comm
    rw [hbilin, zpow_neg, zpow_two, ← sq, inv_pow]
  have hint_expand :
      ∫ ω, (n : ℝ) ^ (-2 : ℤ) *
          ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, hsInnerL H (Z (j : ℤ) ω) (Z (k : ℤ) ω) ∂P =
        (n : ℝ) ^ (-2 : ℤ) * ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
          ∫ ω, hsInnerL H (Z (j : ℤ) ω) (Z (k : ℤ) ω) ∂P := by
    rw [integral_const_mul]; congr 1
    rw [integral_finsetSum (Finset.range n) (fun j _ ↦
      integrable_finsetSum (Finset.range n) fun k _ ↦ integrable_hsInnerL (hZk2 j) (hZk2 k))]
    exact Finset.sum_congr rfl fun j _ ↦
      integral_finsetSum (Finset.range n) fun k _ ↦ integrable_hsInnerL (hZk2 j) (hZk2 k)
  change (n : ℝ) * ∫ ω, ‖(n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, Y (k : ℤ) ω - C_X‖ ^ 2 ∂P ≤
    4 * (eLpNorm (causalFunProcess f 0) 4 P).toReal ^ 3 * ∑' m : ℕ, δ m
  simp_rw [h_sum_sq, hint_expand]
  have hsum_le : ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      ∫ ω, hsInnerL H (Z (j : ℤ) ω) (Z (k : ℤ) ω) ∂P ≤
        (n : ℝ) * (4 * (eLpNorm (causalFunProcess f 0) 4 P).toReal ^ 3 * ∑' m : ℕ, δ m) :=
    calc ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
          ∫ ω, hsInnerL H (Z (j : ℤ) ω) (Z (k : ℤ) ω) ∂P
      _ ≤ ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
            2 * (eLpNorm (causalFunProcess f 0) 4 P).toReal ^ 3 *
              δ (Int.natAbs ((k : ℤ) - (j : ℤ))) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hcov_symm (j : ℤ) (k : ℤ)
      _ = ∑ j ∈ Finset.range n, (2 * (eLpNorm (causalFunProcess f 0) 4 P).toReal ^ 3 *
            ∑ k ∈ Finset.range n, δ (Int.natAbs ((k : ℤ) - (j : ℤ)))) :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ _j ∈ Finset.range n,
            (2 * (eLpNorm (causalFunProcess f 0) 4 P).toReal ^ 3 * (2 * ∑' m : ℕ, δ m)) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (toeplitz_row_sum_le (fun _ ↦ ENNReal.toReal_nonneg) hf_app.summable_toReal n j)
            (by positivity)
      _ = (n : ℝ) * (4 * (eLpNorm (causalFunProcess f 0) 4 P).toReal ^ 3 * ∑' m : ℕ, δ m) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  calc (n : ℝ) * ((n : ℝ) ^ (-2 : ℤ) * ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        ∫ ω, hsInnerL H (Z (j : ℤ) ω) (Z (k : ℤ) ω) ∂P)
      ≤ (n : ℝ) * ((n : ℝ) ^ (-2 : ℤ) *
          ((n : ℝ) * (4 * (eLpNorm (causalFunProcess f 0) 4 P).toReal ^ 3 * ∑' m : ℕ, δ m))) := by
        gcongr
    _ = 4 * (eLpNorm (causalFunProcess f 0) 4 P).toReal ^ 3 * ∑' m : ℕ, δ m := by
        rw [zpow_neg, zpow_two]; field_simp [hn_pos.ne']

end ErgodicAndCovariance

/-! ### Maximal ergodic $\sqrt{\sup}$ integrability theorem -/

section MaximalSqrtIntegrable

private lemma aemeasurable_iSup_birkhoffAverage {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {g : Ω → ℝ}
    (hg : Integrable g μ) :
    AEMeasurable (fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (birkhoffAverage ℝ T g n ω)) μ := by
  let gtilde : Ω → ℝ := hg.aestronglyMeasurable.mk g
  have hgtilde_meas : Measurable gtilde :=
    hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have h_all_k : ∀ᵐ ω ∂μ, ∀ k : ℕ, g (T^[k] ω) = gtilde (T^[k] ω) := ae_all_iff.mpr fun k ↦
    (hT.iterate k).quasiMeasurePreserving.ae_eq_comp hg.aestronglyMeasurable.ae_eq_mk
  have h_all_n : ∀ᵐ ω ∂μ, ∀ n : ℕ,
      birkhoffAverage ℝ T g n ω = birkhoffAverage ℝ T gtilde n ω := by
    filter_upwards [h_all_k] with ω hω n
    simp only [birkhoffAverage, birkhoffSum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ hω k)
  have hmeas_sup :
      Measurable (fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (birkhoffAverage ℝ T gtilde n ω)) :=
    Measurable.iSup fun n ↦ ENNReal.continuous_ofReal.measurable.comp
      ((Finset.measurable_sum (Finset.range n) fun k _ ↦
        hgtilde_meas.comp (hT.measurable.iterate k)).const_mul (n : ℝ)⁻¹)
  exact hmeas_sup.aemeasurable.congr
    (h_all_n.mono fun ω hω ↦ iSup_congr fun n ↦ congrArg ENNReal.ofReal (hω n).symm)

private lemma measure_iSup_birkhoffAverage_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {g : Ω → ℝ} (hg_nonneg : ∀ ω, 0 ≤ g ω) (hg : Integrable g μ) {c : ℝ} (hc : 0 < c) :
    μ {ω : Ω | ENNReal.ofReal c < ⨆ n : ℕ, ENNReal.ofReal (birkhoffAverage ℝ T g n ω)} ≤
      ENNReal.ofReal ((∫ ω, g ω ∂μ) / c) := by
  have hsub : {ω : Ω | ENNReal.ofReal c < ⨆ n : ℕ, ENNReal.ofReal (birkhoffAverage ℝ T g n ω)} ⊆
      {ω : Ω | ∃ n : ℕ, 1 ≤ n ∧ c < ‖birkhoffAverage ℝ T g n ω‖} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, lt_iSup_iff] at hω
    rcases hω with ⟨n, hn⟩
    have hn_lt : c < birkhoffAverage ℝ T g n ω :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc.le).mp hn
    have hn_pos : 1 ≤ n := by
      by_contra h0; have h0' : n = 0 := by omega
      subst h0'; rw [birkhoffAverage_zero_apply] at hn_lt; linarith
    have hba_nn : 0 ≤ birkhoffAverage ℝ T g n ω := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun k _ ↦ hg_nonneg _)
    exact ⟨n, hn_pos, by rwa [Real.norm_of_nonneg hba_nn]⟩
  have hweak := hT.mul_measureReal_norm_birkhoffAverage_gt_le_integral_norm hg hc.le
  rw [integral_congr_ae (Eventually.of_forall fun ω ↦ Real.norm_of_nonneg (hg_nonneg ω))] at hweak
  calc μ {ω : Ω | ENNReal.ofReal c < ⨆ n : ℕ, ENNReal.ofReal (birkhoffAverage ℝ T g n ω)}
      ≤ μ {ω : Ω | ∃ n : ℕ, 1 ≤ n ∧ c < ‖birkhoffAverage ℝ T g n ω‖} := measure_mono hsub
    _ = ENNReal.ofReal (μ.real {ω : Ω | ∃ n : ℕ, 1 ≤ n ∧ c < ‖birkhoffAverage ℝ T g n ω‖}) :=
        (MeasureTheory.ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal ((∫ ω, g ω ∂μ) / c) :=
        ENNReal.ofReal_le_ofReal ((le_div_iff₀' hc).mpr hweak)

/-- **Almost-everywhere finiteness of the ergodic maximal function.** For a measure-preserving
map `T` on a probability space `(Ω, μ)` and nonnegative integrable `g : Ω → ℝ`, the supremum
`⨆ n : ℕ, ENNReal.ofReal (birkhoffAverage ℝ T g n ω)` is finite almost everywhere. -/
theorem ae_lt_top_iSup_birkhoffAverage {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {g : Ω → ℝ} (hg_nonneg : ∀ ω, 0 ≤ g ω) (hg : Integrable g μ) :
    ∀ᵐ ω ∂μ, (⨆ n : ℕ, ENNReal.ofReal (birkhoffAverage ℝ T g n ω)) < ∞ := by
  rw [ae_iff]
  have hle : ∀ k : ℕ,
      μ {ω : Ω | ¬ (⨆ n : ℕ, ENNReal.ofReal (birkhoffAverage ℝ T g n ω)) < ∞} ≤
        ENNReal.ofReal ((∫ ω, g ω ∂μ) / ((k : ℝ) + 1)) := fun k ↦ by
    refine (measure_mono fun ω hω ↦ ?_).trans
      (measure_iSup_birkhoffAverage_gt_le hT hg_nonneg hg (c := (k : ℝ) + 1) (by positivity))
    simp only [Set.mem_ofPred_eq, not_lt, top_le_iff] at hω ⊢
    rw [hω]; exact ENNReal.ofReal_lt_top
  have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((∫ ω, g ω ∂μ) / ((k : ℝ) + 1)))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hle) bot_le

/-- **Almost-everywhere pointwise domination by the ergodic maximal square root.** -/
theorem ae_sqrt_birkhoffAverage_le_sqrt_iSup {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {g : Ω → ℝ} (hg_nonneg : ∀ ω, 0 ≤ g ω) (hg : Integrable g μ) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, √(birkhoffAverage ℝ T g n ω) ≤
      √(ENNReal.toReal (⨆ m : ℕ, ENNReal.ofReal (birkhoffAverage ℝ T g m ω))) := by
  filter_upwards [ae_lt_top_iSup_birkhoffAverage hT hg_nonneg hg] with ω hω n
  refine Real.sqrt_le_sqrt ?_
  have hba_nn : 0 ≤ birkhoffAverage ℝ T g n ω :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun k _ ↦ hg_nonneg _)
  simpa only [ENNReal.toReal_ofReal hba_nn] using
    ENNReal.toReal_mono hω.ne (le_iSup (fun m ↦ ENNReal.ofReal (birkhoffAverage ℝ T g m ω)) n)

private lemma lintegral_sqrt_iSup_birkhoffAverage_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {g : Ω → ℝ} (hg_nonneg : ∀ ω, 0 ≤ g ω) (hg : Integrable g μ) :
    AEMeasurable (fun ω ↦ √(ENNReal.toReal (⨆ n : ℕ, ENNReal.ofReal (birkhoffAverage ℝ T g n ω))))
        μ ∧
      ∫⁻ ω, ENNReal.ofReal
          (√(ENNReal.toReal (⨆ n : ℕ, ENNReal.ofReal (birkhoffAverage ℝ T g n ω)))) ∂μ ≤
        ENNReal.ofReal (2 * √(∫ ω, g ω ∂μ)) := by
  let S : Ω → ℝ≥0∞ := fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (birkhoffAverage ℝ T g n ω)
  let F : Ω → ℝ := fun ω ↦ √(S ω).toReal
  have hF_aem : AEMeasurable F μ := Real.continuous_sqrt.measurable.comp_aemeasurable
    (ENNReal.measurable_toReal.comp_aemeasurable (aemeasurable_iSup_birkhoffAverage hT hg))
  refine ⟨hF_aem, ?_⟩
  set A : ℝ := ∫ ω, g ω ∂μ
  have hA_nn : 0 ≤ A := integral_nonneg hg_nonneg
  have hlayer : ∫⁻ ω, ENNReal.ofReal (F ω) ∂μ = ∫⁻ t in Set.Ioi (0 : ℝ), μ {ω | t < F ω} :=
    lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hF_aem
  have hset_sub : ∀ {t : ℝ}, 0 < t →
      {ω : Ω | t < F ω} ⊆ {ω : Ω | ENNReal.ofReal (t ^ 2) < S ω} := by
    intro t ht ω hω
    have hlt_sq : t ^ 2 < (S ω).toReal := by
      have hlt_s : t ^ 2 < (√(S ω).toReal) ^ 2 := pow_lt_pow_left₀ hω ht.le two_ne_zero
      rwa [Real.sq_sqrt ENNReal.toReal_nonneg] at hlt_s
    have hS_pos : 0 < (S ω).toReal := (sq_nonneg t).trans_lt hlt_sq
    have hS_ne_top : S ω ≠ ∞ := fun htop ↦ by simp [htop] at hS_pos
    change ENNReal.ofReal (t ^ 2) < S ω; rw [← ENNReal.ofReal_toReal hS_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hS_pos).2 hlt_sq
  have hmeas_le : ∀ {t : ℝ}, 0 < t →
      μ {ω | t < F ω} ≤ min 1 (ENNReal.ofReal (A / t ^ 2)) := fun ht ↦
    le_min (measure_mono (Set.subset_univ _) |>.trans_eq measure_univ)
      ((measure_mono (hset_sub ht)).trans
        (measure_iSup_birkhoffAverage_gt_le hT hg_nonneg hg (sq_pos_of_pos ht)))
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · have hzero : ∫⁻ t in Set.Ioi (0 : ℝ), μ {ω | t < F ω} = 0 :=
      (lintegral_congr_ae (g := fun _ ↦ 0) (ae_restrict_of_forall_mem measurableSet_Ioi
        fun t ht ↦ le_antisymm ((hmeas_le ht).trans (by
          rw [← hA0, zero_div, ENNReal.ofReal_zero]; exact min_le_right _ _)) bot_le)).trans
        lintegral_zero
    rw [hlayer, ← hA0, Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero, hzero]
  · let a : ℝ := √A
    have ha_pos : 0 < a := Real.sqrt_pos.mpr hA_pos
    have ha_sq : a ^ 2 = A := Real.sq_sqrt hA_nn
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 a ∪ Set.Ioi a := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      exact ⟨fun ht ↦ (le_or_gt t a).imp (fun h ↦ ⟨ht, h⟩) id,
        by rintro (⟨_, _⟩ | _) <;> linarith⟩
    have h_part1 : ∫⁻ t in Set.Ioc 0 a, μ {ω | t < F ω} ≤ ENNReal.ofReal a :=
      (lintegral_mono fun _ ↦ (measure_mono (Set.subset_univ _)).trans_eq measure_univ).trans_eq
        (by rw [lintegral_const, one_mul, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero])
    have h_part2 : ∫⁻ t in Set.Ioi a, μ {ω | t < F ω} ≤ ENNReal.ofReal a := by
      have hint_on : IntegrableOn (fun t : ℝ ↦ A * t ^ (-2 : ℝ)) (Set.Ioi a) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) ha_pos).const_mul A
      have hint_val : ∫ t in Set.Ioi a, A * t ^ (-2 : ℝ) = a := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) ha_pos,
          show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        have : -a⁻¹ / -1 = a⁻¹ := by ring
        rw [this, ← ha_sq, sq, mul_assoc, mul_inv_cancel₀ ha_pos.ne', mul_one]
      calc ∫⁻ t in Set.Ioi a, μ {ω | t < F ω}
          ≤ ∫⁻ t in Set.Ioi a, ENNReal.ofReal (A * t ^ (-2 : ℝ)) := by
            refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
            have ht_pos : 0 < t := ha_pos.trans ht
            refine (hmeas_le ht_pos).trans ((min_le_right _ _).trans_eq ?_)
            congr 1; rw [div_eq_mul_inv, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_neg ht_pos.le, Real.rpow_natCast]
        _ = ENNReal.ofReal (∫ t in Set.Ioi a, A * t ^ (-2 : ℝ)) :=
            (ofReal_integral_eq_lintegral_ofReal hint_on (ae_restrict_of_forall_mem
              measurableSet_Ioi fun t ht ↦ mul_nonneg hA_nn
                (Real.rpow_nonneg (ha_pos.trans ht).le _))).symm
        _ = ENNReal.ofReal a := by rw [hint_val]
    calc ∫⁻ ω, ENNReal.ofReal (F ω) ∂μ
        = ∫⁻ t in Set.Ioc 0 a ∪ Set.Ioi a, μ {ω | t < F ω} := by rw [hlayer, hsplit]
      _ ≤ (∫⁻ t in Set.Ioc 0 a, μ {ω | t < F ω}) + (∫⁻ t in Set.Ioi a, μ {ω | t < F ω}) :=
          lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal a + ENNReal.ofReal a := add_le_add h_part1 h_part2
      _ = ENNReal.ofReal (2 * a) := by rw [← ENNReal.ofReal_add ha_pos.le ha_pos.le, two_mul]

/-- **Maximal ergodic $\sqrt{\sup}$ integrability theorem.** For any measure-preserving map `T` on
a probability space `(Ω, μ)` and nonnegative integrable `g : Ω → ℝ`, the maximal function
`ω ↦ √(ENNReal.toReal (⨆ n : ℕ, ENNReal.ofReal (birkhoffAverage ℝ T g n ω)))` is integrable. -/
theorem integrable_sqrt_iSup_birkhoffAverage {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {g : Ω → ℝ} (hg_nonneg : ∀ ω, 0 ≤ g ω) (hg : Integrable g μ) :
    Integrable (fun ω ↦ √(ENNReal.toReal (⨆ n : ℕ, ENNReal.ofReal (birkhoffAverage ℝ T g n ω))))
      μ := by
  obtain ⟨hF_aem, hlint⟩ := lintegral_sqrt_iSup_birkhoffAverage_le hT hg_nonneg hg
  refine ⟨hF_aem.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]; simp_rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact hlint.trans_lt ENNReal.ofReal_lt_top

/-- **Quantitative $L^1$ bound for the square root of the ergodic maximal function.** For any
measure-preserving map `T` on a probability space `(Ω, μ)` and nonnegative integrable `g : Ω → ℝ`,
$$\int_\Omega \sqrt{\sup_{n \in \mathbb{N}} A_n^T g(\omega)}\,\mathrm{d}\mu(\omega)
\le 2\,\sqrt{\int_\Omega g(\omega)\,\mathrm{d}\mu(\omega)}.$$ -/
theorem integral_sqrt_iSup_birkhoffAverage_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {g : Ω → ℝ} (hg_nonneg : ∀ ω, 0 ≤ g ω) (hg : Integrable g μ) :
    ∫ ω, √(ENNReal.toReal (⨆ n : ℕ, ENNReal.ofReal (birkhoffAverage ℝ T g n ω))) ∂μ ≤
      2 * √(∫ ω, g ω ∂μ) := by
  have hF_int := integrable_sqrt_iSup_birkhoffAverage hT hg_nonneg hg
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hF_int (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)]
  exact (lintegral_sqrt_iSup_birkhoffAverage_le hT hg_nonneg hg).2

/-- **Maximal ergodic $\sqrt{\sup}$ integrability for causal functional processes.**
Specialization of `integrable_sqrt_iSup_birkhoffAverage` to the two-sided Bernoulli shift
`intShift E` and a nonnegative integrable functional `φ ∘ causalFunProcess f 0`. -/
theorem integrable_sqrt_iSup_birkhoffAverage_causalFunProcess {E H : Type*} [MeasurableSpace E]
    {f : (ℕ → E) → H} (μ : Measure E) [IsProbabilityMeasure μ] {φ : H → ℝ}
    (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hφ_int : Integrable (fun ω ↦ φ (causalFunProcess f 0 ω))
      (Measure.infinitePi fun _ : ℤ ↦ μ)) :
    Integrable (fun ω ↦ √(ENNReal.toReal (⨆ n : ℕ,
        ENNReal.ofReal ((n : ℝ)⁻¹ *
          ∑ k ∈ Finset.range n, φ (causalFunProcess f (k : ℤ) ω)))))
      (Measure.infinitePi fun _ : ℤ ↦ μ) := by
  have heq : (fun ω ↦ √(ENNReal.toReal (⨆ n : ℕ,
      ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, φ (causalFunProcess f (k : ℤ) ω))))) =
      fun ω ↦ √(ENNReal.toReal (⨆ n : ℕ, ENNReal.ofReal (birkhoffAverage ℝ (intShift E)
        (fun ω' ↦ φ (causalFunProcess f 0 ω')) n ω))) := by
    ext ω; congr 2; refine iSup_congr fun n ↦ ?_; congr 1
    simp only [birkhoffAverage, birkhoffSum, smul_eq_mul, causalFunProcess_intShift_iterate,
      zero_add]
  rw [heq]
  exact integrable_sqrt_iSup_birkhoffAverage (measurePreserving_intShift_infinitePi_const μ)
    (fun ω ↦ hφ_nonneg _) hφ_int

end MaximalSqrtIntegrable

/-! ### Non-vacuity witness: causal linear AR(1) process in $\ell^2(\mathbb{N}, \mathbb{R})$ -/

section HilbertWitness

private def rademacherFinTwo (i : Fin 2) : ℝ := if i = 0 then -1 else 1

private lemma abs_rademacherFinTwo (i : Fin 2) : |rademacherFinTwo i| = 1 := by
  fin_cases i <;> simp [rademacherFinTwo]

private noncomputable def ar1CausalFun (ω : ℕ → Fin 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun j ↦ (2 : ℝ)⁻¹ ^ j * rademacherFinTwo (ω j), by
    refine Memℓp.of_norm_le_geometric (r := (2 : ℝ)⁻¹) (C := 1) (by positivity) (by norm_num)
      (fun j ↦ ?_) (by norm_num)
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹),
      abs_rademacherFinTwo, mul_one, one_mul, le_rfl]⟩

private lemma ar1CausalFun_apply (ω : ℕ → Fin 2) (j : ℕ) :
    (ar1CausalFun ω) j = (2 : ℝ)⁻¹ ^ j * rademacherFinTwo (ω j) := rfl

/-- **Non-vacuity witness for $L^4$-$m$-approximability on an infinite-dimensional separable
Hilbert space.** On `E = Fin 2` with `μ = MeasureTheory.uniformFinTwoMeasure` and
`H = ℓ²(ℕ, ℝ)`, the stationary causal linear process $X_k(\omega) = \sum_{j=0}^\infty 2^{-j}
\varepsilon_{k-j} e_j$ with i.i.d. Rademacher signs $\varepsilon_t \in \{-1, 1\}$ is measurable,
infinite-dimensional-valued, $L^4$-$m$-approximable, non-constant, and has strictly positive
variance. -/
theorem exists_isLpMApproximable_hilbert_witness :
    ∃ (E : Type) (_ : MeasurableSpace E) (μ : Measure E) (_ : IsProbabilityMeasure μ)
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (_ : MeasurableSpace H) (_ : BorelSpace H) (_ : SecondCountableTopology H)
      (f : (ℕ → E) → H),
      ¬ FiniteDimensional ℝ H ∧
      Measurable f ∧
      IsLpMApproximable f μ 4 ∧
      (0 < ∫ ω, ‖causalFunProcess f 0 ω -
          ∫ x, causalFunProcess f 0 x ∂(Measure.infinitePi fun _ : ℤ ↦ μ)‖ ^ 2
        ∂(Measure.infinitePi fun _ : ℤ ↦ μ)) ∧
      (∃ ω₁ ω₂ : ℤ → E, causalFunProcess f 0 ω₁ ≠ causalFunProcess f 0 ω₂) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let instMS : MeasurableSpace H := borel H
  have instBS : BorelSpace H := ⟨rfl⟩
  have instSep : TopologicalSpace.SeparableSpace H := lp.separableSpace (by norm_num)
  have instSC : SecondCountableTopology H := inferInstance
  set P : Measure (ℤ → Fin 2) := Measure.infinitePi fun _ : ℤ ↦ MeasureTheory.uniformFinTwoMeasure
  have hnotfin : ¬ FiniteDimensional ℝ H := fun _ ↦
    @not_finite ℕ _ (lp.linearIndependent_single_one (𝕜 := ℝ) (ι := ℕ) (p := 2)).finite
  have hf_meas : Measurable ar1CausalFun := by
    refine measurable_of_tendsto_metrizable (fun N ↦ Finset.measurable_sum (Finset.range N)
      fun j _ ↦ ?_) (tendsto_pi_nhds.mpr fun ω ↦
        (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (ar1CausalFun ω)).tendsto_sum_nat)
    have hcoord : Measurable fun ω : ℕ → Fin 2 ↦ (ar1CausalFun ω) j := by
      simp_rw [ar1CausalFun_apply]
      exact measurable_const.mul
        ((measurable_of_countable rademacherFinTwo).comp (measurable_pi_apply j))
    exact (lp.isometry_single (E := fun _ : ℕ ↦ ℝ) (p := 2) j).continuous.measurable.comp hcoord
  have hbound : ∀ ω : ℕ → Fin 2, ‖ar1CausalFun ω‖ ≤ 2 := fun ω ↦ by
    have h := lp.norm_le_of_norm_le_geometric (f := ar1CausalFun ω) (r := (2 : ℝ)⁻¹) (C := 1)
      (by positivity) (by norm_num) fun j ↦ by
        simp [ar1CausalFun_apply, abs_rademacherFinTwo]
    norm_num at h; exact h
  have hX0_mem : MemLp (causalFunProcess ar1CausalFun 0) 4 P :=
    MemLp.of_bound (measurable_causalFunProcess hf_meas 0).stronglyMeasurable.aestronglyMeasurable
      2 (Eventually.of_forall fun ω ↦ hbound _)
  have hdiff_bound : ∀ (m : ℕ) (z : (ℤ → Fin 2) × (ℤ → Fin 2)),
      ‖causalFunProcess ar1CausalFun 0 z.1 - coupledApprox ar1CausalFun m 0 z‖ ≤
        4 * (2 : ℝ)⁻¹ ^ m := fun m z ↦ by
    let diff : H := causalFunProcess ar1CausalFun 0 z.1 - coupledApprox ar1CausalFun m 0 z
    have hterm : ∀ j : ℕ, ‖diff j‖ ≤ if j < m then 0 else 2 * (2 : ℝ)⁻¹ ^ j := fun j ↦ by
      simp only [diff, lp.coeFn_sub, Pi.sub_apply, causalFunProcess_apply, coupledApprox_apply,
        ar1CausalFun_apply]
      split_ifs with hj
      · simp
      · refine (norm_sub_le _ _).trans_eq ?_
        simp only [Real.norm_eq_abs, abs_mul, abs_pow,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹), abs_rademacherFinTwo, mul_one]; ring
    have hgeom : Summable (fun j : ℕ ↦ 2 * (2 : ℝ)⁻¹ ^ j) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left 2
    have hdiff_sum : Summable (fun j : ℕ ↦ ‖diff j‖) := .of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ (hterm j).trans (by split_ifs <;> first | positivity | exact le_rfl)) hgeom
    have h0 : ∑ j ∈ Finset.range m, ‖diff j‖ = 0 := Finset.sum_eq_zero fun j hj ↦
      le_antisymm (by simpa [Finset.mem_range.mp hj] using hterm j) (norm_nonneg _)
    have hr_bound : ∀ r : ℕ, ‖diff (r + m)‖ ≤ (2 * (2 : ℝ)⁻¹ ^ m) * (2 : ℝ)⁻¹ ^ r := fun r ↦ by
      have h := hterm (r + m)
      simp only [show ¬ (r + m < m) by omega, ↓reduceIte] at h
      exact h.trans_eq (by rw [pow_add]; ring)
    calc ‖diff‖ ≤ ∑' j : ℕ, ‖diff j‖ := lp.norm_le_tsum_norm diff hdiff_sum
      _ = ∑' r : ℕ, ‖diff (r + m)‖ := by rw [← hdiff_sum.sum_add_tsum_nat_add m, h0, zero_add]
      _ ≤ ∑' r : ℕ, (2 * (2 : ℝ)⁻¹ ^ m) * (2 : ℝ)⁻¹ ^ r :=
          ((summable_nat_add_iff m).mpr hdiff_sum).tsum_le_tsum hr_bound
            ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _)
      _ = 4 * (2 : ℝ)⁻¹ ^ m := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
          norm_num; ring
  have happ : IsLpMApproximable ar1CausalFun MeasureTheory.uniformFinTwoMeasure 4 := by
    refine ⟨hX0_mem, (tsum_le_tsum fun m ↦ ?_).trans_lt
      ((summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹)
        (by positivity) (by norm_num)).mul_left 4).tsum_ofReal_lt_top⟩
    have hmeas : AEStronglyMeasurable (fun z : (ℤ → Fin 2) × (ℤ → Fin 2) ↦
        causalFunProcess ar1CausalFun 0 z.1 - coupledApprox ar1CausalFun m 0 z) (P.prod P) :=
      (((measurable_causalFunProcess hf_meas 0).comp measurable_fst).sub
        (measurable_coupledApprox hf_meas m 0)).stronglyMeasurable.aestronglyMeasurable
    simpa using eLpNorm_le_of_ae_bound hmeas (Eventually.of_forall (hdiff_bound m))
  have hvar_pos : 0 < ∫ ω, ‖causalFunProcess ar1CausalFun 0 ω -
      ∫ x, causalFunProcess ar1CausalFun 0 x ∂P‖ ^ 2 ∂P := by
    let ev0 : H →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0
    have hev0_norm : ∀ y : H, |ev0 y| ≤ ‖y‖ := fun y ↦ by
      change |(lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0) y| ≤ ‖y‖
      rw [lp.evalCLM_apply]
      simpa only [Real.norm_eq_abs] using
        lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) y 0
    have hev0_mean : ev0 (∫ x, causalFunProcess ar1CausalFun 0 x ∂P) = 0 := by
      rw [← ev0.integral_comp_comm (hX0_mem.integrable (by norm_num))]
      have hcoord0 : (fun x : ℤ → Fin 2 ↦ ev0 (causalFunProcess ar1CausalFun 0 x)) =
          fun x ↦ rademacherFinTwo (x 0) := by
        ext x; dsimp only [ev0]; rw [lp.evalCLM_apply, causalFunProcess_apply, ar1CausalFun_apply]
        simp
      rw [hcoord0, ← integral_map (measurable_pi_apply 0).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable,
        Measure.infinitePi_map_eval (fun _ : ℤ ↦ MeasureTheory.uniformFinTwoMeasure) 0,
        MeasureTheory.uniformFinTwoMeasure_def, integral_smul_measure,
        integral_add_measure Integrable.of_finite Integrable.of_finite,
        integral_dirac, integral_dirac]
      norm_num [rademacherFinTwo]
    have hpt1 : ∀ ω : ℤ → Fin 2, 1 ≤
        ‖causalFunProcess ar1CausalFun 0 ω - ∫ x, causalFunProcess ar1CausalFun 0 x ∂P‖ ^ 2 := by
      intro ω
      have hdiff0 : |ev0 (causalFunProcess ar1CausalFun 0 ω -
          ∫ x, causalFunProcess ar1CausalFun 0 x ∂P)| = 1 := by
        rw [map_sub, hev0_mean, sub_zero]
        dsimp only [ev0]; rw [lp.evalCLM_apply, causalFunProcess_apply, ar1CausalFun_apply]
        simp [abs_rademacherFinTwo]
      have h1 : (1 : ℝ) ≤ ‖causalFunProcess ar1CausalFun 0 ω -
          ∫ x, causalFunProcess ar1CausalFun 0 x ∂P‖ := hdiff0 ▸ hev0_norm _
      nlinarith
    have hsq_int : Integrable (fun ω ↦ ‖causalFunProcess ar1CausalFun 0 ω -
        ∫ x, causalFunProcess ar1CausalFun 0 x ∂P‖ ^ 2) P := by
      have hmem2 : MemLp (fun ω ↦ causalFunProcess ar1CausalFun 0 ω -
          ∫ x, causalFunProcess ar1CausalFun 0 x ∂P) 2 P :=
        (hX0_mem.mono_exponent (by norm_num)).sub (memLp_const _)
      simpa using hmem2.integrable_norm_rpow (by norm_num) (by norm_num)
    calc (0 : ℝ) < 1 := zero_lt_one
      _ = ∫ _ω : ℤ → Fin 2, (1 : ℝ) ∂P := by simp
      _ ≤ ∫ ω, ‖causalFunProcess ar1CausalFun 0 ω -
            ∫ x, causalFunProcess ar1CausalFun 0 x ∂P‖ ^ 2 ∂P :=
          integral_mono (integrable_const _) hsq_int hpt1
  have hnonconst : ∃ ω₁ ω₂ : ℤ → Fin 2,
      causalFunProcess ar1CausalFun 0 ω₁ ≠ causalFunProcess ar1CausalFun 0 ω₂ := by
    refine ⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ ?_⟩
    have h0 := congrArg (fun y : H ↦ y 0) h
    simp [causalFunProcess_apply, ar1CausalFun_apply, rademacherFinTwo] at h0; norm_num at h0
  exact ⟨Fin 2, inferInstance, MeasureTheory.uniformFinTwoMeasure, inferInstance,
    H, inferInstance, inferInstance, inferInstance, instMS, instBS, instSC,
    ar1CausalFun, hnotfin, hf_meas, happ, hvar_pos, hnonconst⟩

end HilbertWitness

end ProbabilityTheory
