module

public import PaperLib.Probability.MarkovChain.OcinneidePerturbation
public import PaperLib.Probability.MarkovChain.TimeReversal
public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Probability.MarkovProcess.VarentropyCutoff

/-!
# Continuous-Time Markov Semigroups and Non-Reversible Poincaré–Cheeger Theory

Continuous-time Markov chain bridges for finite row-stochastic matrices
$K \in \mathbb{R}^{S \times S}$, extending `PaperLib.Probability.MarkovChain` and
`PaperLib.Probability.MarkovProcess` beyond reversibility:

1. **Matrix-to-kernel bridge, unique stationary distribution, and rate-$1$ generator $K - I$**:
   `ProbabilityTheory.IsStochasticMatrix.toKernel`, `Matrix.stationaryDist`,
   `Matrix.isProbDist_stationaryDist`, `Matrix.isStationaryMeasure_stationaryDist`,
   `Matrix.eq_stationaryDist_of_isStationaryMeasure`, and rate-$1$ continuization `K - 1`.
2. **Additive reversibilization and non-reversible Cheeger inequalities**:
   `ProbabilityTheory.Kernel.addReversibilization`, invariance of Dirichlet energy, cut edge flow,
   spectral gap, and bottleneck conductance under `Kernel.timeReversed` and
   `Kernel.addReversibilization`, and the non-reversible Cheeger inequalities
   `ProbabilityTheory.Kernel.Invariant.cheeger_inequality` and
   `Matrix.cheeger_inequality_of_isIrreducible`.
3. **Non-reversible continuous-time convergence, Lipschitz decay, and varentropy window bounds**:
   semigroup entry positivity, $1$-Lipschitz continuity of `ctmcMaxTvDist`, convergence via
   rate-$2$ lazy uniformization, time-reversed $L^2(\pi)$ semigroup duality, and the non-reversible
   Salez varentropy mixing-window estimate without reversibility or transitivity.

## Main declarations

* `ProbabilityTheory.IsStochasticMatrix.toKernel`, `Matrix.stationaryDist`,
  `Matrix.stationaryDist_pos`, `Matrix.isProbDist_stationaryDist`,
  `Matrix.isStationaryMeasure_stationaryDist`, `Matrix.eq_stationaryDist_of_isStationaryMeasure`.
* `Matrix.matrixVar`, `Matrix.matrixDirichlet`, `Matrix.poincareConst`,
  `Matrix.isoperimetricConst`, `Matrix.poincareConst_eq_spectralGap`,
  `Matrix.isoperimetricConst_eq_bottleneckRatio`.
* `ProbabilityTheory.Kernel.addReversibilization`,
  `ProbabilityTheory.Kernel.Invariant.isReversible_addReversibilization`,
  `ProbabilityTheory.Kernel.Invariant.spectralGap_timeReversed`,
  `ProbabilityTheory.Kernel.Invariant.spectralGap_addReversibilization`,
  `ProbabilityTheory.Kernel.Invariant.cheeger_inequality`,
  `Matrix.cheeger_inequality_of_isIrreducible`, `Matrix.poincareConst_pos_of_isIrreducible`.
* `ProbabilityTheory.IsStochasticMatrix.exp_smul_sub_one_pos_of_isIrreducible`,
  `ProbabilityTheory.IsStochasticMatrix.abs_ctmcMaxTvDist_sub_le`,
  `ProbabilityTheory.IsStochasticMatrix.tendsto_ctmcMaxTvDist_of_isIrreducible`,
  `ProbabilityTheory.IsStochasticMatrix.ctmcMaxTvDist_ctmcMixingTime_eq_of_isIrreducible`,
  `ProbabilityTheory.tvDistVec_vecMul_exp_add_le_of_invariant`,
  `ProbabilityTheory.IsStochasticMatrix.ctmcMaxTvDist_add_le_of_relVarentropy`.
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter Finset MeasureTheory

/-! ### 1. Matrix-to-kernel bridge, rate-1 generator, and unique stationary distribution -/

namespace ProbabilityTheory

section MatrixBridge

variable {S : Type*}

/-- Entrywise evaluation of `IsStochasticMatrix.toRowStochastic`. -/
lemma IsStochasticMatrix.toRowStochastic_apply [Fintype S] [DecidableEq S]
    {K : Matrix S S ℝ} (hK : IsStochasticMatrix K) (x y : S) :
    ((hK.toRowStochastic.val x y : ℝ≥0) : ℝ) = K x y :=
  hK.coe_toRowStochastic_apply x y

/-- Markov kernel associated with a real row-stochastic matrix `K : Matrix S S ℝ`. -/
noncomputable def IsStochasticMatrix.toKernel [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {K : Matrix S S ℝ} (hK : IsStochasticMatrix K) : Kernel S S :=
  Matrix.rowStochastic.toKernel hK.toRowStochastic

/-- Markov kernel property for `IsStochasticMatrix.toKernel`. -/
lemma IsStochasticMatrix.isMarkovKernel_toKernel [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {K : Matrix S S ℝ} (hK : IsStochasticMatrix K) :
    IsMarkovKernel hK.toKernel :=
  inferInstanceAs (IsMarkovKernel (Matrix.rowStochastic.toKernel hK.toRowStochastic))

/-- Singleton `ℝ≥0∞`-mass of `hK.toKernel`. -/
@[simp, grind =]
lemma IsStochasticMatrix.toKernel_apply_singleton [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (x y : S) :
    hK.toKernel x {y} = ENNReal.ofReal (K x y) := by
  rw [IsStochasticMatrix.toKernel, Matrix.rowStochastic.toKernel_apply_singleton,
    IsStochasticMatrix.toRowStochastic_def, ENNReal.ofReal]
  rfl

/-- Real singleton mass of `hK.toKernel`. -/
@[simp, grind =]
lemma IsStochasticMatrix.toKernel_real_singleton [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (x y : S) :
    (hK.toKernel x).real {y} = K x y := by
  rw [Measure.real, hK.toKernel_apply_singleton, ENNReal.toReal_ofReal (hK.nonneg x y)]

/-- `rateOneGenerator hK.toKernel` equals `K - 1`. -/
@[simp, grind =]
lemma IsStochasticMatrix.rateOneGenerator_toKernel [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) :
    rateOneGenerator hK.toKernel = K - (1 : Matrix S S ℝ) := by
  ext x y; simp [rateOneGenerator_apply]

/-- `K - 1` is a `Matrix.IsMarkovGenerator` for any row-stochastic matrix `K`. -/
theorem IsStochasticMatrix.isMarkovGenerator_sub_one [Fintype S] [DecidableEq S]
    {K : Matrix S S ℝ} (hK : IsStochasticMatrix K) :
    (K - (1 : Matrix S S ℝ)).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ by simp [hij, hK.nonneg i j], fun i ↦ ?_⟩
  simp only [Matrix.sub_apply, Matrix.one_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, hK.row_sum i, sub_self]

/-- Every departure rate of `K - 1` is at most `1`. -/
theorem IsStochasticMatrix.departureRate_sub_one_le_one [Fintype S] [DecidableEq S]
    {K : Matrix S S ℝ} (hK : IsStochasticMatrix K) (i : S) :
    Matrix.departureRate (K - (1 : Matrix S S ℝ)) i ≤ 1 := by
  rw [hK.isMarkovGenerator_sub_one.departureRate_eq_neg_diag]
  simp [hK.nonneg i i]

/-- Stationarity of a probability distribution `π` for `K` is equivalent to invariance of
`hπ.toPMF.toMeasure` under `hK.toKernel`. -/
theorem IsStochasticMatrix.invariant_toKernel_iff [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) {π : S → ℝ} (hπ : IsProbDist π) :
    hK.toKernel.Invariant hπ.toPMF.toMeasure ↔ IsStationaryMeasure K π := by
  rw [IsStochasticMatrix.toKernel, Matrix.rowStochastic.invariant_toKernel_toMeasure_iff_vecMul,
    isStationaryMeasure_iff]
  have hcast : (fun a : S ↦ (hπ.toPMF a).toNNReal) =
      fun a : S ↦ NNReal.mk (π a) (hπ.nonneg a) := by
    ext a
    exact hπ.toReal_toPMF_apply a
  rw [hcast]
  constructor
  · intro h
    ext y
    have hy := congrArg (fun v : S → ℝ≥0 ↦ (v y : ℝ)) h
    simpa only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk,
      IsStochasticMatrix.coe_toRowStochastic_apply] using hy
  · intro h
    ext y
    have hy := congrFun h y
    simpa only [Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk,
      IsStochasticMatrix.coe_toRowStochastic_apply] using hy

/-- Stationarity vector equation `π ᵥ* (K - 1) = 0` for any stationary distribution `π` of `K`. -/
lemma IsStationaryMeasure.vecMul_sub_one_eq_zero [Fintype S] [DecidableEq S]
    {K : Matrix S S ℝ} {π : S → ℝ} (hstat : IsStationaryMeasure K π) :
    π ᵥ* (K - (1 : Matrix S S ℝ)) = 0 := by
  rw [Matrix.vecMul_sub, Matrix.vecMul_one, (isStationaryMeasure_iff K π).mp hstat, sub_self]

end MatrixBridge

end ProbabilityTheory

namespace Matrix

open ProbabilityTheory

section UniformizationIdentities

variable {S : Type*} [DecidableEq S]

/-- Uniformization of `K - 1` at clock rate `Λ = 1` equals `K`. -/
@[simp, grind =]
lemma uniformizedChain_sub_one_one (K : Matrix S S ℝ) :
    uniformizedChain (K - (1 : Matrix S S ℝ)) 1 = K := by
  ext i j; simp [uniformizedChain_apply]

/-- Uniformization of `K - 1` at clock rate `Λ = 2` equals `K.lazyChain`. -/
@[simp, grind =]
lemma uniformizedChain_sub_one_two (K : Matrix S S ℝ) :
    uniformizedChain (K - (1 : Matrix S S ℝ)) 2 = K.lazyChain := by
  ext i j
  simp only [uniformizedChain_apply, Matrix.sub_apply, lazyChain_apply, Matrix.one_apply]
  split_ifs <;> ring

end UniformizationIdentities

section StationaryAndParameters

variable {S : Type*} [Fintype S]

private lemma treeWeightSum_congr_decEq (d₁ d₂ : DecidableEq S) (K : Matrix S S ℝ) :
    @treeWeightSum S _ d₁ K = @treeWeightSum S _ d₂ K := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd; rfl

/-- Normalized stationary probability distribution $\pi_K(r) = \tau_K(r) / \sum_s \tau_K(s)$ from
the Markov Chain Tree Theorem weights of a finite matrix $K$. -/
noncomputable def stationaryDist (K : Matrix S S ℝ) (r : S) : ℝ := by
  classical exact treeWeightSum K r / ∑ s : S, treeWeightSum K s

/-- Definitional unfolding of `Matrix.stationaryDist`. -/
lemma stationaryDist_def (K : Matrix S S ℝ) [DecidableEq S] (r : S) :
    K.stationaryDist r = treeWeightSum K r / ∑ s : S, treeWeightSum K s := by
  classical
  rw [stationaryDist]
  simp_rw [treeWeightSum_congr_decEq _ ‹DecidableEq S› K]

/-- For an irreducible matrix `K`, `K.stationaryDist` is strictly positive everywhere. -/
theorem stationaryDist_pos {K : Matrix S S ℝ} (hIrr : K.IsIrreducible) (r : S) :
    0 < K.stationaryDist r := by
  classical
  rw [stationaryDist_def]
  have hpos : ∀ s : S, 0 < treeWeightSum K s := treeWeightSum_pos_of_isIrreducible hIrr
  exact div_pos (hpos r) (Finset.sum_pos (fun s _ ↦ hpos s) ⟨r, Finset.mem_univ r⟩)

/-- For an irreducible nonnegative matrix `K` on a nonempty finite set `S`, `K.stationaryDist` is a
probability distribution. -/
theorem isProbDist_stationaryDist [Nonempty S] {K : Matrix S S ℝ} (hIrr : K.IsIrreducible) :
    IsProbDist K.stationaryDist := by
  classical
  have hpos : ∀ s : S, 0 < treeWeightSum K s := treeWeightSum_pos_of_isIrreducible hIrr
  have hZpos : 0 < ∑ s : S, treeWeightSum K s :=
    Finset.sum_pos (fun s _ ↦ hpos s) Finset.univ_nonempty
  refine ⟨fun r ↦ (stationaryDist_pos hIrr r).le, ?_⟩
  simp_rw [stationaryDist_def, ← Finset.sum_div]
  exact div_self hZpos.ne'

/-- For any row-stochastic matrix `K`, `K.stationaryDist` is left-stationary (`π ᵥ* K = π`)
and is a probability distribution when `K` is irreducible. -/
theorem isStationaryMeasure_stationaryDist {K : Matrix S S ℝ} (hK : IsStochasticMatrix K) :
    IsStationaryMeasure K K.stationaryDist := by
  classical
  by_cases hE : IsEmpty S
  · rw [isStationaryMeasure_iff]; ext y; exact isEmptyElim y
  · have : Nonempty S := not_isEmpty_iff.mp hE
    have hsmul : K.stationaryDist = (∑ s : S, treeWeightSum K s)⁻¹ • treeWeightSum K := by
      ext r; simp only [stationaryDist_def, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [isStationaryMeasure_iff, hsmul, Matrix.smul_vecMul,
      (isStationaryMeasure_iff K (treeWeightSum K)).mp (isStationaryMeasure_treeWeightSum hK)]

/-- Uniqueness of stationary probability distributions for irreducible matrices: any stationary
probability distribution `π` for `K` coincides with `K.stationaryDist`. -/
theorem eq_stationaryDist_of_isStationaryMeasure {K : Matrix S S ℝ} (hK : IsStochasticMatrix K)
    (hIrr : K.IsIrreducible) {π : S → ℝ} (hstat : IsStationaryMeasure K π)
    (hprob : IsProbDist π) :
    π = K.stationaryDist := by
  classical
  ext r; rw [stationaryDist_def]
  exact stationary_eq_treeWeightSum_div hK hIrr hstat hprob r

/-- `K.stationaryDist ᵥ* (K - 1) = 0` for any row-stochastic matrix `K`. -/
lemma stationaryDist_vecMul_sub_one [DecidableEq S] {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) :
    K.stationaryDist ᵥ* (K - (1 : Matrix S S ℝ)) = 0 :=
  (isStationaryMeasure_stationaryDist hK).vecMul_sub_one_eq_zero

/-- Stationary variance $\mathrm{Var}_{\pi_K}(f)$ with respect to `K.stationaryDist`. -/
noncomputable def matrixVar (K : Matrix S S ℝ) (f : S → ℝ) : ℝ :=
  ∑ x : S, K.stationaryDist x * (f x - ∑ y : S, K.stationaryDist y * f y) ^ 2

/-- Definitional unfolding of `Matrix.matrixVar`. -/
lemma matrixVar_def (K : Matrix S S ℝ) (f : S → ℝ) :
    K.matrixVar f =
      ∑ x : S, K.stationaryDist x * (f x - ∑ y : S, K.stationaryDist y * f y) ^ 2 := rfl

/-- Dirichlet energy $\mathcal{E}_{K, \pi_K}(f)$ with respect to `(K, K.stationaryDist)`. -/
noncomputable def matrixDirichlet (K : Matrix S S ℝ) (f : S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, K.stationaryDist x * K x y * (f x - f y) ^ 2

/-- Definitional unfolding of `Matrix.matrixDirichlet`. -/
lemma matrixDirichlet_def (K : Matrix S S ℝ) (f : S → ℝ) :
    K.matrixDirichlet f =
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, K.stationaryDist x * K x y * (f x - f y) ^ 2 := rfl

/-- **Poincaré constant** (variational spectral gap) $\gamma(K)$ of a finite stochastic matrix
$K$, defined with respect to `K.stationaryDist` as
$\inf\{\mathcal{E}_{K,\pi_K}(f) / \mathrm{Var}_{\pi_K}(f) : \mathrm{Var}_{\pi_K}(f) > 0\}$
(and $1$ if $\mathrm{Var}_{\pi_K} \equiv 0$). -/
noncomputable def poincareConst (K : Matrix S S ℝ) : ℝ := by
  classical
  exact if ∃ f : S → ℝ, 0 < matrixVar K f then
    sInf ((fun f ↦ matrixDirichlet K f / matrixVar K f) ''
      {f : S → ℝ | 0 < matrixVar K f}) else 1

/-- Definitional unfolding of `Matrix.poincareConst`. -/
lemma poincareConst_def (K : Matrix S S ℝ) :
    K.poincareConst = by
      classical
      exact if ∃ f : S → ℝ, 0 < matrixVar K f then
        sInf ((fun f ↦ matrixDirichlet K f / matrixVar K f) ''
          {f : S → ℝ | 0 < matrixVar K f}) else 1 := rfl

/-- **Isoperimetric constant** (conductance) $\Phi(K)$ of a finite stochastic matrix $K$, defined
with respect to `K.stationaryDist` as
$\min_{\emptyset \subsetneq A \subsetneq S} \frac{\sum_{x \in A, y \notin A} \pi_K(x) K(x, y)}
{\min(\pi_K(A), \pi_K(A^c))}$ (and $1$ if $|S| \le 1$). -/
noncomputable def isoperimetricConst (K : Matrix S S ℝ) : ℝ :=
  let _ := Classical.decEq S
  @ite _ ({A : Finset S | A.Nonempty ∧ A ≠ Finset.univ}.Nonempty) (Classical.propDecidable _)
    (sInf ((fun A : Finset S ↦
      (∑ x ∈ A, ∑ y ∈ Aᶜ, K.stationaryDist x * K x y) /
        min (∑ x ∈ A, K.stationaryDist x) (∑ x ∈ Aᶜ, K.stationaryDist x)) ''
      {A : Finset S | A.Nonempty ∧ A ≠ Finset.univ})) 1

/-- Definitional unfolding of `Matrix.isoperimetricConst`. -/
lemma isoperimetricConst_def (K : Matrix S S ℝ) [DecidableEq S]
    [Decidable ({A : Finset S | A.Nonempty ∧ A ≠ Finset.univ}.Nonempty)] :
    K.isoperimetricConst =
      if {A : Finset S | A.Nonempty ∧ A ≠ Finset.univ}.Nonempty then
        sInf ((fun A : Finset S ↦
          (∑ x ∈ A, ∑ y ∈ Aᶜ, K.stationaryDist x * K x y) /
            min (∑ x ∈ A, K.stationaryDist x) (∑ x ∈ Aᶜ, K.stationaryDist x)) ''
          {A : Finset S | A.Nonempty ∧ A ≠ Finset.univ}) else 1 := by
  have hd : Classical.decEq S = ‹DecidableEq S› := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  have hp : Classical.propDecidable ({A : Finset S | A.Nonempty ∧ A ≠ Finset.univ}.Nonempty) =
      ‹Decidable ({A : Finset S | A.Nonempty ∧ A ≠ Finset.univ}.Nonempty)› :=
    Subsingleton.elim _ _
  let F : ∀ (_d : DecidableEq S)
      (_p : Decidable ({A : Finset S | A.Nonempty ∧ A ≠ Finset.univ}.Nonempty)), ℝ := fun d p ↦
    let _ := d
    @ite _ ({A : Finset S | A.Nonempty ∧ A ≠ Finset.univ}.Nonempty) p
      (sInf ((fun A : Finset S ↦
        (∑ x ∈ A, ∑ y ∈ Aᶜ, K.stationaryDist x * K x y) /
          min (∑ x ∈ A, K.stationaryDist x) (∑ x ∈ Aᶜ, K.stationaryDist x)) ''
        {A : Finset S | A.Nonempty ∧ A ≠ Finset.univ})) 1
  exact congrArg₂ F hd hp

end StationaryAndParameters

end Matrix

/-! ### 2. Additive reversibilization and non-reversible Poincaré–Cheeger inequalities -/

namespace ProbabilityTheory.Kernel

section AdditiveReversibilization

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

/-- **Additive reversibilization** $\kappa_{\mathrm{sym}} = \frac{1}{2}\kappa +
\frac{1}{2}\kappa^{*,\pi}$ of a kernel $\kappa$ on a countable measurable space with respect to a
measure $\pi$. -/
noncomputable def addReversibilization (κ : Kernel S S) (π : Measure S) : Kernel S S :=
  ProbabilityTheory.binaryMixtureKernel (1 / 2) κ (κ.timeReversed π)

/-- Definitional unfolding of `ProbabilityTheory.Kernel.addReversibilization`. -/
lemma addReversibilization_def (κ : Kernel S S) (π : Measure S) :
    κ.addReversibilization π =
      ProbabilityTheory.binaryMixtureKernel (1 / 2) κ (κ.timeReversed π) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.Kernel.addReversibilization`. -/
@[simp, grind =]
lemma addReversibilization_apply (κ : Kernel S S) (π : Measure S) (x : S) :
    (κ.addReversibilization π) x =
      (1 / 2 : ℝ≥0∞) • κ x + (1 / 2 : ℝ≥0∞) • (κ.timeReversed π) x := by
  rw [addReversibilization_def, ProbabilityTheory.binaryMixtureKernel_apply,
    ProbabilityTheory.binaryMixtureMeasure_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- Singleton transition mass of `ProbabilityTheory.Kernel.addReversibilization`. -/
@[grind =]
lemma addReversibilization_apply_singleton (κ : Kernel S S) (π : Measure S) (x y : S) :
    (κ.addReversibilization π) x {y} =
      (1 / 2 : ℝ≥0∞) * κ x {y} + (1 / 2 : ℝ≥0∞) * (κ.timeReversed π) x {y} := by
  simp [addReversibilization_apply]

/-- When `κ` is a Markov kernel and `π` is `σ`-finite and `κ`-invariant,
`κ.addReversibilization π` is a Markov kernel. -/
theorem Invariant.isMarkovKernel_addReversibilization {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [SigmaFinite π] (hπ : κ.Invariant π) :
    IsMarkovKernel (κ.addReversibilization π) := by
  have : IsMarkovKernel (κ.timeReversed π) := hπ.isMarkovKernel_timeReversed
  rw [addReversibilization_def]
  exact ProbabilityTheory.isMarkovKernel_binaryMixtureKernel (by norm_num) (by norm_num) κ
    (κ.timeReversed π)

/-- When `π` is `σ`-finite and `κ`-invariant, `κ.addReversibilization π` is `π`-reversible. -/
theorem Invariant.isReversible_addReversibilization {κ : Kernel S S}
    {π : Measure S} [SigmaFinite π] (hπ : κ.Invariant π) :
    (κ.addReversibilization π).IsReversible π := by
  rw [isReversible_iff_singleton]
  intro x y
  simp only [addReversibilization_apply_singleton, mul_add]
  have h1 := hπ.mul_timeReversed_apply_singleton x y
  have h2 := hπ.mul_timeReversed_apply_singleton y x
  calc
    π {x} * ((1 / 2 : ℝ≥0∞) * κ x {y}) + π {x} * ((1 / 2 : ℝ≥0∞) * (κ.timeReversed π) x {y})
        = (1 / 2 : ℝ≥0∞) * (π {x} * κ x {y} + π {x} * (κ.timeReversed π) x {y}) := by ring
    _ = (1 / 2 : ℝ≥0∞) * (π {y} * (κ.timeReversed π) y {x} + π {y} * κ y {x}) := by rw [← h1, h2]
    _ = π {y} * ((1 / 2 : ℝ≥0∞) * κ y {x}) +
          π {y} * ((1 / 2 : ℝ≥0∞) * (κ.timeReversed π) y {x}) := by ring

/-- When `κ` is a Markov kernel and `π` is `σ`-finite and `κ`-invariant,
`π` is invariant under `κ.addReversibilization π`. -/
theorem Invariant.addReversibilization {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [SigmaFinite π] (hπ : κ.Invariant π) :
    (κ.addReversibilization π).Invariant π := by
  have := hπ.isMarkovKernel_addReversibilization
  exact hπ.isReversible_addReversibilization.invariant

private lemma mul_timeReversed_real_singleton {κ : Kernel S S} {π : Measure S}
    [IsFiniteMeasure π] (hπ : κ.Invariant π) (x y : S) :
    π.real {x} * ((κ.timeReversed π) x).real {y} = π.real {y} * (κ y).real {x} := by
  simpa only [Measure.real_def, ENNReal.toReal_mul] using
    congrArg ENNReal.toReal (hπ.mul_timeReversed_apply_singleton x y)

private lemma mul_addReversibilization_real_singleton {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) (x y : S) :
    π.real {x} * ((κ.addReversibilization π) x).real {y} =
      (1 / 2 : ℝ) *
        (π.real {x} * (κ x).real {y} + π.real {x} * ((κ.timeReversed π) x).real {y}) := by
  have := hπ.isMarkovKernel_timeReversed
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by
    rw [one_div, ENNReal.toReal_inv]; norm_num
  simp only [Measure.real_def]
  rw [addReversibilization_apply_singleton,
    ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
      (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, hhalf]
  ring

end AdditiveReversibilization

section NonReversibleCheeger

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Time reversal preserves the quadratic Dirichlet energy for any finite invariant measure
(without reversibility). -/
theorem Invariant.dirichletEnergy_timeReversed {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) (f : S → ℝ) :
    (κ.timeReversed π).dirichletEnergy π f = κ.dirichletEnergy π f := by
  have := hπ.isMarkovKernel_timeReversed
  rw [hπ.timeReversed.dirichletEnergy_eq_half_sum_sq_sub, hπ.dirichletEnergy_eq_half_sum_sq_sub]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_timeReversed_real_singleton hπ x y, sub_sq_comm]

/-- Additive reversibilization preserves the quadratic Dirichlet energy for any finite invariant
measure (without reversibility). -/
theorem Invariant.dirichletEnergy_addReversibilization {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) (f : S → ℝ) :
    (κ.addReversibilization π).dirichletEnergy π f = κ.dirichletEnergy π f := by
  have := hπ.isMarkovKernel_addReversibilization
  have := hπ.isMarkovKernel_timeReversed
  rw [hπ.addReversibilization.dirichletEnergy_eq_half_sum_sq_sub]
  have hsum : (∑ x : S, ∑ y : S,
        π.real {x} * ((κ.addReversibilization π) x).real {y} * (f x - f y) ^ 2) =
      (1 / 2 : ℝ) * (∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * (f x - f y) ^ 2) +
        (1 / 2 : ℝ) * (∑ x : S, ∑ y : S,
          π.real {x} * ((κ.timeReversed π) x).real {y} * (f x - f y) ^ 2) := by
    have hpt (x y : S) :
        π.real {x} * ((κ.addReversibilization π) x).real {y} * (f x - f y) ^ 2 =
          (1 / 2 : ℝ) * (π.real {x} * (κ x).real {y} * (f x - f y) ^ 2) +
            (1 / 2 : ℝ) * (π.real {x} * ((κ.timeReversed π) x).real {y} * (f x - f y) ^ 2) := by
      rw [mul_addReversibilization_real_singleton hπ x y]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum, mul_add]
  have hE1 : (1 / 2 : ℝ) * ((1 / 2 : ℝ) *
      ∑ x : S, ∑ y : S, π.real {x} * (κ x).real {y} * (f x - f y) ^ 2) =
      (1 / 2 : ℝ) * κ.dirichletEnergy π f := by rw [hπ.dirichletEnergy_eq_half_sum_sq_sub]
  have hE2 : (1 / 2 : ℝ) * ((1 / 2 : ℝ) *
      ∑ x : S, ∑ y : S, π.real {x} * ((κ.timeReversed π) x).real {y} * (f x - f y) ^ 2) =
      (1 / 2 : ℝ) * (κ.timeReversed π).dirichletEnergy π f := by
    rw [hπ.timeReversed.dirichletEnergy_eq_half_sum_sq_sub]
  linarith [hπ.dirichletEnergy_timeReversed f]

/-- Time reversal preserves the variational spectral gap `Kernel.spectralGap`. -/
theorem Invariant.spectralGap_timeReversed {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) :
    (κ.timeReversed π).spectralGap π = κ.spectralGap π := by
  classical
  simp only [spectralGap_def]
  split_ifs with hex
  · congr 1; ext r
    exact exists_congr fun f ↦ and_congr_right fun _ ↦ by
      dsimp only; rw [hπ.dirichletEnergy_timeReversed f]
  · rfl

/-- Additive reversibilization preserves the variational spectral gap `Kernel.spectralGap`. -/
theorem Invariant.spectralGap_addReversibilization {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) :
    (κ.addReversibilization π).spectralGap π = κ.spectralGap π := by
  classical
  simp only [spectralGap_def]
  split_ifs with hex
  · congr 1; ext r
    exact exists_congr fun f ↦ and_congr_right fun _ ↦ by
      dsimp only; rw [hπ.dirichletEnergy_addReversibilization f]
  · rfl

/-- Time reversal preserves the boundary cut edge flow `edgeFlow π A Aᶜ`. -/
theorem Invariant.edgeFlow_timeReversed_compl {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) (A : Set S) :
    (κ.timeReversed π).edgeFlow π A Aᶜ = κ.edgeFlow π A Aᶜ := by
  have := hπ.isMarkovKernel_timeReversed
  rw [← hπ.timeReversed.dirichletEnergy_indicator, hπ.dirichletEnergy_timeReversed,
    hπ.dirichletEnergy_indicator]

/-- Additive reversibilization preserves the boundary cut edge flow `edgeFlow π A Aᶜ`. -/
theorem Invariant.edgeFlow_addReversibilization_compl {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) (A : Set S) :
    (κ.addReversibilization π).edgeFlow π A Aᶜ = κ.edgeFlow π A Aᶜ := by
  have := hπ.isMarkovKernel_addReversibilization
  rw [← hπ.addReversibilization.dirichletEnergy_indicator,
    hπ.dirichletEnergy_addReversibilization, hπ.dirichletEnergy_indicator]

/-- Time reversal preserves the bottleneck conductance ratio `Kernel.bottleneckRatio`. -/
theorem Invariant.bottleneckRatio_timeReversed {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) :
    (κ.timeReversed π).bottleneckRatio π = κ.bottleneckRatio π := by
  classical
  simp only [bottleneckRatio_def]
  split_ifs with hne
  · congr 1; ext r
    exact exists_congr fun A ↦ and_congr_right fun _ ↦ by
      simp only [conductanceRatio_def, hπ.edgeFlow_timeReversed_compl A]
  · rfl

/-- Additive reversibilization preserves the bottleneck conductance ratio `Kernel.bottleneckRatio`.
-/
theorem Invariant.bottleneckRatio_addReversibilization {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsFiniteMeasure π] (hπ : κ.Invariant π) :
    (κ.addReversibilization π).bottleneckRatio π = κ.bottleneckRatio π := by
  classical
  simp only [bottleneckRatio_def]
  split_ifs with hne
  · congr 1; ext r
    exact exists_congr fun A ↦ and_congr_right fun _ ↦ by
      simp only [conductanceRatio_def, hπ.edgeFlow_addReversibilization_compl A]
  · rfl

/-- **Non-reversible discrete Cheeger inequalities**: for any finite Markov kernel `κ` with
invariant probability measure `π` (no reversibility required),
$\frac{1}{2}\Phi_*(\kappa, \pi)^2 \le \gamma(\kappa, \pi) \le 2\,\Phi_*(\kappa, \pi)$. -/
theorem Invariant.cheeger_inequality {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π) :
    κ.bottleneckRatio π ^ 2 / 2 ≤ κ.spectralGap π ∧ κ.spectralGap π ≤ 2 * κ.bottleneckRatio π := by
  have := hπ.isMarkovKernel_addReversibilization
  have hc := hπ.isReversible_addReversibilization.cheeger_inequality
  rwa [hπ.bottleneckRatio_addReversibilization, hπ.spectralGap_addReversibilization] at hc

end NonReversibleCheeger

end ProbabilityTheory.Kernel

namespace Matrix

open ProbabilityTheory

section PoincareCheegerBridge

variable {S : Type*} [Fintype S]

private lemma compl_finset_nonempty_of_ne_univ [DecidableEq S] {A : Finset S}
    (h : A ≠ Finset.univ) : Aᶜ.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (by simpa [Finset.compl_eq_empty_iff] using h)

private lemma measureReal_singleton_stationaryDist [Nonempty S] {K : Matrix S S ℝ}
    (hIrr : K.IsIrreducible) [MeasurableSpace S] [MeasurableSingletonClass S] (x : S) :
    (isProbDist_stationaryDist hIrr).toPMF.toMeasure.real {x} = K.stationaryDist x := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
    IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (stationaryDist_pos hIrr x).le]

private lemma matrixVar_eq_stationaryVar [Nonempty S] {K : Matrix S S ℝ}
    (hIrr : K.IsIrreducible) [MeasurableSpace S] [MeasurableSingletonClass S] (f : S → ℝ) :
    matrixVar K f = Kernel.stationaryVar (isProbDist_stationaryDist hIrr).toPMF.toMeasure f := by
  simp only [matrixVar, Kernel.stationaryVar_def, Kernel.stationaryMean_def,
    measureReal_singleton_stationaryDist hIrr]

private lemma matrixDirichlet_eq_dirichletEnergy [Nonempty S] {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (hIrr : K.IsIrreducible) [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (f : S → ℝ) :
    matrixDirichlet K f =
      hK.toKernel.dirichletEnergy (isProbDist_stationaryDist hIrr).toPMF.toMeasure f := by
  have := hK.isMarkovKernel_toKernel
  have hinv := (hK.invariant_toKernel_iff (isProbDist_stationaryDist hIrr)).mpr
    (isStationaryMeasure_stationaryDist hK)
  rw [hinv.dirichletEnergy_eq_half_sum_sq_sub, matrixDirichlet]
  refine congrArg ((1 / 2 : ℝ) * ·)
    (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_)
  rw [measureReal_singleton_stationaryDist hIrr, hK.toKernel_real_singleton]

/-- On any finite nonempty discrete measurable space, `K.poincareConst` coincides with the kernel
variational spectral gap `hK.toKernel.spectralGap`. -/
theorem poincareConst_eq_spectralGap [Nonempty S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {K : Matrix S S ℝ} (hK : IsStochasticMatrix K)
    (hIrr : K.IsIrreducible) :
    K.poincareConst =
      hK.toKernel.spectralGap (isProbDist_stationaryDist hIrr).toPMF.toMeasure := by
  classical
  rw [poincareConst_def, Kernel.spectralGap_def]
  by_cases h1 : ∃ f : S → ℝ, 0 < matrixVar K f <;>
    by_cases h2 : ∃ f : S → ℝ, 0 < Kernel.stationaryVar
      (isProbDist_stationaryDist hIrr).toPMF.toMeasure f
  · rw [ite_eq_left h1, ite_eq_left h2]; congr 1; ext r
    exact exists_congr fun f ↦ and_congr
      (by simp only [matrixVar_eq_stationaryVar hIrr])
      (by simp only [matrixDirichlet_eq_dirichletEnergy hK hIrr, matrixVar_eq_stationaryVar hIrr])
  · exact absurd (by simpa [matrixVar_eq_stationaryVar hIrr] using h1) h2
  · exact absurd (by simpa [← matrixVar_eq_stationaryVar hIrr] using h2) h1
  · rw [ite_eq_right h1, ite_eq_right h2]

private lemma sum_stationaryDist_eq_measureReal [Nonempty S] {K : Matrix S S ℝ}
    (hIrr : K.IsIrreducible) [MeasurableSpace S] [MeasurableSingletonClass S] (A : Finset S) :
    ∑ x ∈ A, K.stationaryDist x =
      (isProbDist_stationaryDist hIrr).toPMF.toMeasure.real (A : Set S) := by
  rw [← Finset.sum_congr rfl (fun x _ ↦ measureReal_singleton_stationaryDist hIrr x),
    MeasureTheory.sum_measureReal_singleton]

private lemma finset_edgeFlow_eq_kernel_edgeFlow [Nonempty S] {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (hIrr : K.IsIrreducible) [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (A : Finset S) :
    ∑ x ∈ A, ∑ y ∈ Aᶜ, K.stationaryDist x * K x y =
      hK.toKernel.edgeFlow (isProbDist_stationaryDist hIrr).toPMF.toMeasure (A : Set S)
        (A : Set S)ᶜ := by
  classical
  rw [Kernel.edgeFlow_def]
  have hpt : ∀ x : S, (∑ y : S, ((A : Set S).indicator (fun x ↦ ((A : Set S)ᶜ).indicator
      (fun y ↦ (isProbDist_stationaryDist hIrr).toPMF.toMeasure.real {x} *
        (hK.toKernel x).real {y}) y) x)) =
      if x ∈ A then ∑ y ∈ Aᶜ, K.stationaryDist x * K x y else 0 := fun x ↦ by
    by_cases hx : x ∈ A
    · simp only [Finset.mem_coe, hx, Set.indicator_of_mem, ↓reduceIte]
      have hterm (y : S) : ((A : Set S)ᶜ).indicator (fun y ↦
          (isProbDist_stationaryDist hIrr).toPMF.toMeasure.real {x} *
            (hK.toKernel x).real {y}) y =
          if y ∈ Aᶜ then K.stationaryDist x * K x y else 0 := by
        by_cases hy : y ∈ A <;>
          simp [hy, measureReal_singleton_stationaryDist hIrr, hK.toKernel_real_singleton]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
    · simp only [Finset.mem_coe, hx, not_false_eq_true, Set.indicator_of_notMem,
        Finset.sum_const_zero, ↓reduceIte]
  simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter]

private lemma cut_finset_of_measureReal [Nonempty S] {K : Matrix S S ℝ} (hIrr : K.IsIrreducible)
    [MeasurableSpace S] (B : Set S)
    (hB0 : 0 < (isProbDist_stationaryDist hIrr).toPMF.toMeasure.real B)
    (hB1 : (isProbDist_stationaryDist hIrr).toPMF.toMeasure.real B ≤ 1 / 2) :
    ∃ A : Finset S, (A : Set S) = B ∧ A.Nonempty ∧ A ≠ Finset.univ := by
  classical
  let A : Finset S := Finset.univ.filter (· ∈ B)
  have hAB : (A : Set S) = B := by ext x; simp [A]
  refine ⟨A, hAB, ?_, ?_⟩
  · by_contra hemp
    have hBe : B = ∅ := by rw [← hAB, Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.coe_empty]
    simp [hBe] at hB0
  · intro huniv
    have hBu : B = Set.univ := by rw [← hAB, huniv, Finset.coe_univ]
    rw [hBu, probReal_univ] at hB1; linarith

private lemma cut_measureReal_of_finset [Nonempty S] {K : Matrix S S ℝ}
    (hIrr : K.IsIrreducible) [MeasurableSpace S] [MeasurableSingletonClass S] {A : Finset S}
    (hAne : A.Nonempty) (hAnu : A ≠ Finset.univ) :
    0 < (isProbDist_stationaryDist hIrr).toPMF.toMeasure.real (A : Set S) ∧
      0 < (isProbDist_stationaryDist hIrr).toPMF.toMeasure.real (A : Set S)ᶜ ∧
      (isProbDist_stationaryDist hIrr).toPMF.toMeasure.real (A : Set S) +
        (isProbDist_stationaryDist hIrr).toPMF.toMeasure.real (A : Set S)ᶜ = 1 := by
  classical
  have hposA : 0 < (isProbDist_stationaryDist hIrr).toPMF.toMeasure.real (A : Set S) := by
    rw [← sum_stationaryDist_eq_measureReal hIrr A]
    exact Finset.sum_pos (fun x _ ↦ stationaryDist_pos hIrr x) hAne
  have hposAc : 0 < (isProbDist_stationaryDist hIrr).toPMF.toMeasure.real (A : Set S)ᶜ := by
    rw [← Finset.coe_compl, ← sum_stationaryDist_eq_measureReal hIrr Aᶜ]
    exact Finset.sum_pos (fun x _ ↦ stationaryDist_pos hIrr x)
      (compl_finset_nonempty_of_ne_univ hAnu)
  have hsum1 : (isProbDist_stationaryDist hIrr).toPMF.toMeasure.real (A : Set S) +
      (isProbDist_stationaryDist hIrr).toPMF.toMeasure.real (A : Set S)ᶜ = 1 := by
    rw [probReal_compl_eq_one_sub (A : Set S).to_countable.measurableSet]; ring
  exact ⟨hposA, hposAc, hsum1⟩

/-- `K.isoperimetricConst` coincides with `hK.toKernel.bottleneckRatio` for any irreducible
stochastic matrix `K`. -/
theorem isoperimetricConst_eq_bottleneckRatio [Nonempty S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {K : Matrix S S ℝ} (hK : IsStochasticMatrix K)
    (hIrr : K.IsIrreducible) :
    K.isoperimetricConst =
      hK.toKernel.bottleneckRatio (isProbDist_stationaryDist hIrr).toPMF.toMeasure := by
  let fCut : Finset S → ℝ := fun A ↦
    (∑ x ∈ A, ∑ y ∈ Aᶜ, K.stationaryDist x * K x y) /
      min (∑ x ∈ A, K.stationaryDist x) (∑ x ∈ Aᶜ, K.stationaryDist x)
  classical
  let π_m := (isProbDist_stationaryDist hIrr).toPMF.toMeasure
  have := hK.isMarkovKernel_toKernel
  have hinv := (hK.invariant_toKernel_iff (isProbDist_stationaryDist hIrr)).mpr
    (isStationaryMeasure_stationaryDist hK)
  have hratio_eq : ∀ A : Finset S, fCut A =
      if π_m.real (A : Set S) ≤ 1 / 2 then hK.toKernel.conductanceRatio π_m (A : Set S)
      else hK.toKernel.conductanceRatio π_m (A : Set S)ᶜ := fun A ↦ by
    have hA_eq : ∑ x ∈ A, K.stationaryDist x = π_m.real (A : Set S) :=
      sum_stationaryDist_eq_measureReal hIrr A
    have hAc_eq : ∑ x ∈ Aᶜ, K.stationaryDist x = π_m.real (A : Set S)ᶜ := by
      rw [sum_stationaryDist_eq_measureReal hIrr Aᶜ, Finset.coe_compl]
    have hsum1 : π_m.real (A : Set S) + π_m.real (A : Set S)ᶜ = 1 := by
      rw [probReal_compl_eq_one_sub (A : Set S).to_countable.measurableSet]; ring
    have hfA : ∑ x ∈ A, ∑ y ∈ Aᶜ, K.stationaryDist x * K x y =
        hK.toKernel.edgeFlow π_m (A : Set S) (A : Set S)ᶜ :=
      finset_edgeFlow_eq_kernel_edgeFlow hK hIrr A
    have hfAc : hK.toKernel.edgeFlow π_m (A : Set S) (A : Set S)ᶜ =
        hK.toKernel.edgeFlow π_m (A : Set S)ᶜ ((A : Set S)ᶜ)ᶜ := by
      rw [compl_compl, hinv.edgeFlow_compl_eq]
    dsimp only [fCut]
    rw [hA_eq, hAc_eq, hfA]
    split_ifs with hle
    · rw [min_eq_left (by linarith), Kernel.conductanceRatio_def]
    · rw [min_eq_right (by linarith), hfAc, Kernel.conductanceRatio_def]
  have hne_iff : ({A : Finset S | A.Nonempty ∧ A ≠ Finset.univ} : Set (Finset S)).Nonempty ↔
      {B : Set S | 0 < π_m.real B ∧ π_m.real B ≤ 1 / 2}.Nonempty := by
    constructor
    · rintro ⟨A, hAne, hAnu⟩
      obtain ⟨hposA, hposAc, hsum1⟩ := cut_measureReal_of_finset hIrr hAne hAnu
      rcases le_total (π_m.real (A : Set S)) (1 / 2) with hle | hle
      · exact ⟨(A : Set S), hposA, hle⟩
      · exact ⟨(A : Set S)ᶜ, hposAc, by linarith⟩
    · rintro ⟨B, hB0, hB1⟩
      obtain ⟨A, -, hAne, hAnu⟩ := cut_finset_of_measureReal hIrr B hB0 hB1
      exact ⟨A, hAne, hAnu⟩
  rw [isoperimetricConst_def K, Kernel.bottleneckRatio_def]
  by_cases hne : ({A : Finset S | A.Nonempty ∧ A ≠ Finset.univ} : Set (Finset S)).Nonempty
  · have hne' : {B : Set S | 0 < π_m.real B ∧ π_m.real B ≤ 1 / 2}.Nonempty := hne_iff.mp hne
    rw [ite_eq_left hne, ite_eq_left hne']
    apply le_antisymm
    · refine le_csInf (Set.Nonempty.image (hK.toKernel.conductanceRatio π_m) hne') ?_
      rintro _ ⟨B, ⟨hB0, hB1⟩, rfl⟩
      obtain ⟨A, hAB, hAne, hAnu⟩ := cut_finset_of_measureReal hIrr B hB0 hB1
      have hle_sInf : sInf (fCut '' {A : Finset S | A.Nonempty ∧ A ≠ Finset.univ}) ≤ fCut A :=
        csInf_le (Set.toFinite _).bddBelow ⟨A, ⟨hAne, hAnu⟩, rfl⟩
      refine hle_sInf.trans_eq ?_
      rw [hratio_eq A, hAB, ite_eq_left hB1]
    · refine le_csInf (Set.Nonempty.image fCut hne) ?_
      rintro _ ⟨A, ⟨hAne, hAnu⟩, rfl⟩
      obtain ⟨hposA, hposAc, hsum1⟩ := cut_measureReal_of_finset hIrr hAne hAnu
      change _ ≤ fCut A; rw [hratio_eq A]
      split_ifs with hle
      · exact csInf_le (Set.toFinite _).bddBelow ⟨(A : Set S), ⟨hposA, hle⟩, rfl⟩
      · exact csInf_le (Set.toFinite _).bddBelow ⟨(A : Set S)ᶜ, ⟨hposAc, by linarith⟩, rfl⟩
  · have hne' : ¬ {B : Set S | 0 < π_m.real B ∧ π_m.real B ≤ 1 / 2}.Nonempty := mt hne_iff.mpr hne
    rw [ite_eq_right hne, ite_eq_right hne']

private lemma with_discrete_invariant [Nonempty S] {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (hIrr : K.IsIrreducible) {P : Prop}
    (h : ∀ [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S],
      IsMarkovKernel hK.toKernel →
      hK.toKernel.Invariant (isProbDist_stationaryDist hIrr).toPMF.toMeasure → P) : P := by
  classical
  let _ : MeasurableSpace S := ⊤
  let _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  exact h hK.isMarkovKernel_toKernel
    ((hK.invariant_toKernel_iff (isProbDist_stationaryDist hIrr)).mpr
      (isStationaryMeasure_stationaryDist hK))

/-- **Non-reversible Cheeger inequalities for irreducible stochastic matrices**:
$\frac{1}{2}\Phi(K)^2 \le \gamma(K) \le 2\,\Phi(K)$. -/
theorem cheeger_inequality_of_isIrreducible [Nonempty S] {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (hIrr : K.IsIrreducible) :
    K.isoperimetricConst ^ 2 / 2 ≤ K.poincareConst ∧
      K.poincareConst ≤ 2 * K.isoperimetricConst :=
  with_discrete_invariant hK hIrr fun _ hinv ↦ by
    rw [poincareConst_eq_spectralGap hK hIrr, isoperimetricConst_eq_bottleneckRatio hK hIrr]
    exact hinv.cheeger_inequality

/-- Nonnegativity of `K.isoperimetricConst`. -/
theorem isoperimetricConst_nonneg [Nonempty S] {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (hIrr : K.IsIrreducible) : 0 ≤ K.isoperimetricConst :=
  with_discrete_invariant hK hIrr fun _ hinv ↦ by
    rw [isoperimetricConst_eq_bottleneckRatio hK hIrr]
    exact hinv.bottleneckRatio_nonneg

/-- Upper bound `K.isoperimetricConst ≤ 1`. -/
theorem isoperimetricConst_le_one [Nonempty S] {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (hIrr : K.IsIrreducible) : K.isoperimetricConst ≤ 1 :=
  with_discrete_invariant hK hIrr fun _ hinv ↦ by
    rw [isoperimetricConst_eq_bottleneckRatio hK hIrr]
    exact hinv.bottleneckRatio_le_one

/-- For any irreducible row-stochastic matrix `K`, `0 < K.isoperimetricConst`. -/
theorem isoperimetricConst_pos_of_isIrreducible {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (hIrr : K.IsIrreducible) : 0 < K.isoperimetricConst := by
  classical
  rw [isoperimetricConst_def K]
  let fCut : Finset S → ℝ := fun A ↦
    (∑ x ∈ A, ∑ y ∈ Aᶜ, K.stationaryDist x * K x y) /
      min (∑ x ∈ A, K.stationaryDist x) (∑ x ∈ Aᶜ, K.stationaryDist x)
  split_ifs with hne
  · obtain ⟨A, hA, hEq⟩ := (Set.Nonempty.image fCut hne).csInf_mem (Set.toFinite _)
    rw [← hEq]
    obtain ⟨y₀, hy₀⟩ := compl_finset_nonempty_of_ne_univ hA.2
    obtain ⟨x₀, hx₀⟩ := hA.1
    have hden_pos : 0 < min (∑ x ∈ A, K.stationaryDist x) (∑ x ∈ Aᶜ, K.stationaryDist x) :=
      lt_min (Finset.sum_pos (fun x _ ↦ stationaryDist_pos hIrr x) hA.1)
        (Finset.sum_pos (fun y _ ↦ stationaryDist_pos hIrr y) ⟨y₀, hy₀⟩)
    have hcross : ∃ a ∈ A, ∃ b ∈ Aᶜ, 0 < K a b := by
      by_contra hnone; push Not at hnone
      have hpow_zero : ∀ k : ℕ, ∀ a ∈ A, ∀ b ∈ Aᶜ, (K ^ k) a b = 0 := fun k ↦ by
        induction k with
        | zero =>
          intro a ha b hb
          simp [show a ≠ b from fun h ↦ (Finset.mem_compl.mp hb) (h ▸ ha)]
        | succ k ih =>
          intro a ha b hb
          rw [pow_succ', Matrix.mul_apply]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          by_cases hz : z ∈ A
          · rw [ih z hz b hb, mul_zero]
          · rw [le_antisymm (hnone a ha z (Finset.mem_compl.mpr hz)) (hK.nonneg a z), zero_mul]
      obtain ⟨k, _, hk⟩ := (isIrreducible_iff_exists_pow_pos hK.nonneg).mp hIrr x₀ y₀
      linarith [hpow_zero k x₀ hx₀ y₀ hy₀]
    obtain ⟨a, ha, b, hb, hKab⟩ := hcross
    have hle_in : K.stationaryDist a * K a b ≤ ∑ y ∈ Aᶜ, K.stationaryDist a * K a y :=
      Finset.single_le_sum
        (fun y _ ↦ mul_nonneg (stationaryDist_pos hIrr a).le (hK.nonneg a y)) hb
    have hle_out : (∑ y ∈ Aᶜ, K.stationaryDist a * K a y) ≤
        ∑ x ∈ A, ∑ y ∈ Aᶜ, K.stationaryDist x * K x y :=
      Finset.single_le_sum (fun x _ ↦ Finset.sum_nonneg fun y _ ↦
        mul_nonneg (stationaryDist_pos hIrr x).le (hK.nonneg x y)) ha
    have hnum_pos : 0 < ∑ x ∈ A, ∑ y ∈ Aᶜ, K.stationaryDist x * K x y :=
      lt_of_lt_of_le (mul_pos (stationaryDist_pos hIrr a) hKab) (hle_in.trans hle_out)
    exact div_pos hnum_pos hden_pos
  · norm_num

/-- Every irreducible row-stochastic matrix `K` has strictly positive Poincaré constant
`0 < K.poincareConst`. -/
theorem poincareConst_pos_of_isIrreducible [Nonempty S] {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (hIrr : K.IsIrreducible) : 0 < K.poincareConst := by
  have hphi := isoperimetricConst_pos_of_isIrreducible hK hIrr
  have hc := (cheeger_inequality_of_isIrreducible hK hIrr).1
  nlinarith [sq_pos_of_pos hphi]

/-- Upper bound `K.poincareConst ≤ 2` for an irreducible row-stochastic matrix `K`. -/
theorem poincareConst_le_two [Nonempty S] {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (hIrr : K.IsIrreducible) : K.poincareConst ≤ 2 :=
  with_discrete_invariant hK hIrr fun _ hinv ↦ by
    rw [poincareConst_eq_spectralGap hK hIrr]; exact hinv.spectralGap_le_two

/-- Variational Poincaré inequality: `K.poincareConst * matrixVar K f ≤ matrixDirichlet K f`. -/
theorem poincareConst_mul_var_le_dirichlet [Nonempty S] {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (hIrr : K.IsIrreducible) (f : S → ℝ) :
    K.poincareConst * K.matrixVar f ≤ K.matrixDirichlet f :=
  with_discrete_invariant hK hIrr fun _ hinv ↦ by
    rw [poincareConst_eq_spectralGap hK hIrr, matrixVar_eq_stationaryVar hIrr,
      matrixDirichlet_eq_dirichletEnergy hK hIrr]
    exact hinv.isPoincareConstant_spectralGap f

/-- Upper bound `K.poincareConst * Var_π(f) ≤ (1/2) ∑ x y π(x) K(x,y) (f x - f y)^2` in explicit
sum form. -/
theorem poincareConst_mul_sum_sq_le [Nonempty S] {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (hIrr : K.IsIrreducible) (f : S → ℝ) :
    K.poincareConst * ∑ x : S, K.stationaryDist x * (f x - ∑ y : S, K.stationaryDist y * f y) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ x : S, ∑ y : S, K.stationaryDist x * K x y * (f x - f y) ^ 2 :=
  poincareConst_mul_var_le_dirichlet hK hIrr f

end PoincareCheegerBridge

end Matrix

/-! ### 3. Non-reversible continuous-time convergence, Lipschitz decay, and window bounds -/

namespace Matrix

/-- Poisson series expansion of `(NormedSpace.exp (t • (K - 1))) x y` for any finite matrix `K`.
-/
theorem hasSum_exp_smul_sub_one_apply {S : Type*} [Fintype S] [DecidableEq S] (K : Matrix S S ℝ)
    (t : ℝ) (x y : S) :
    HasSum (fun n : ℕ ↦ Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * (K ^ n) x y)
      (NormedSpace.exp (t • (K - (1 : Matrix S S ℝ))) x y) := by
  have h := Matrix.hasSum_exp_smul_uniformizedChain_apply (K - (1 : Matrix S S ℝ)) one_ne_zero t x y
  simpa only [one_mul, Matrix.uniformizedChain_sub_one_one] using h

end Matrix

namespace ProbabilityTheory

section ContinuousTimeNonReversible

section MatrixSemigroup

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Lower bound on `(NormedSpace.exp (t • (K - 1))) x y` by any single Poisson term (`0 ≤ t`). -/
theorem IsStochasticMatrix.poisson_term_le_exp_smul_sub_one {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (x y : S) :
    Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * (K ^ n) x y ≤
      NormedSpace.exp (t • (K - (1 : Matrix S S ℝ))) x y := by
  have hsum := K.hasSum_exp_smul_sub_one_apply t x y
  have hnn (m : ℕ) : 0 ≤ Real.exp (-t) * (t ^ m / (m.factorial : ℝ)) * (K ^ m) x y :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg ht m) (Nat.cast_nonneg _)))
      ((hK.pow m).nonneg x y)
  simpa using sum_le_hasSum ({n} : Finset ℕ) (fun m _ ↦ hnn m) hsum

/-- Positivity of every entry `(NormedSpace.exp (t • (K - 1))) x y` for `t > 0` and irreducible
stochastic `K`. -/
theorem IsStochasticMatrix.exp_smul_sub_one_pos_of_isIrreducible {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (hIrr : K.IsIrreducible) {t : ℝ} (ht : 0 < t) (x y : S) :
    0 < NormedSpace.exp (t • (K - (1 : Matrix S S ℝ))) x y := by
  obtain ⟨n, _, hn⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hK.nonneg).mp hIrr x y
  exact (show 0 < Real.exp (-t) * (t ^ n / (n.factorial : ℝ)) * (K ^ n) x y by positivity).trans_le
    (hK.poisson_term_le_exp_smul_sub_one ht.le n x y)

/-- $1$-Lipschitz bound on worst-case continuous-time TV distance:
`|ctmcMaxTvDist (K - 1) π t - ctmcMaxTvDist (K - 1) π s| ≤ |t - s|` for `s, t ≥ 0`. -/
theorem IsStochasticMatrix.abs_ctmcMaxTvDist_sub_le {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) {π : S → ℝ} (hstat : IsStationaryMeasure K π)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |(K - (1 : Matrix S S ℝ)).ctmcMaxTvDist π t -
        (K - (1 : Matrix S S ℝ)).ctmcMaxTvDist π s| ≤ |t - s| := by
  let Q := K - (1 : Matrix S S ℝ)
  have hQ := hK.isMarkovGenerator_sub_one
  have hπQ := hstat.vecMul_sub_one_eq_zero
  have hle : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      Q.ctmcMaxTvDist π a - Q.ctmcMaxTvDist π b ≤ b - a := fun a b ha hab ↦ by
    rw [sub_le_iff_le_add]
    refine Matrix.ctmcMaxTvDist_le_of_forall
      (add_nonneg (sub_nonneg.mpr hab) (Matrix.ctmcMaxTvDist_nonneg Q π b)) fun ν hν ↦ ?_
    have hcomp : ν ᵥ* NormedSpace.exp (b • Q) =
        (ν ᵥ* NormedSpace.exp (a • Q)) ᵥ* NormedSpace.exp ((b - a) • Q) := by
      rw [Matrix.vecMul_vecMul, ← Matrix.exp_add_smul, add_sub_cancel]
    have hstep := Matrix.tvDistVec_vecMul_exp_smul_self_le_mul hQ zero_le_one
      hK.departureRate_sub_one_le_one (sub_nonneg.mpr hab)
      (Matrix.isProbDist_vecMul_exp_smul hQ ha hν)
    rw [one_mul, ← hcomp, tvDistVec_comm] at hstep
    linarith [tvDistVec_triangle (ν ᵥ* NormedSpace.exp (a • Q)) (ν ᵥ* NormedSpace.exp (b • Q)) π,
      Matrix.tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist Q π b hν]
  rcases le_total s t with hst | hts
  · rw [abs_of_nonpos (sub_nonpos.mpr (Matrix.ctmcMaxTvDist_antitone hQ hπQ hst)), neg_sub,
      abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hle s t hs hst
  · rw [abs_of_nonneg (sub_nonneg.mpr (Matrix.ctmcMaxTvDist_antitone hQ hπQ hts)),
      abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
    exact hle t s ht hts

/-- Continuous-time convergence to equilibrium for any irreducible stochastic matrix `K`
(requiring neither reversibility nor discrete-time aperiodicity), via rate-$2$ lazy uniformization.
-/
theorem IsStochasticMatrix.tendsto_ctmcMaxTvDist_of_isIrreducible {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (hIrr : K.IsIrreducible) {π : S → ℝ}
    (hstat : IsStationaryMeasure K π) (hprob : IsProbDist π) :
    Tendsto ((K - (1 : Matrix S S ℝ)).ctmcMaxTvDist π) atTop (𝓝 0) := by
  have hdep : ∀ i, Matrix.departureRate (K - (1 : Matrix S S ℝ)) i ≤ 2 := fun i ↦
    (hK.departureRate_sub_one_le_one i).trans (by norm_num)
  have hPrim : (Matrix.uniformizedChain (K - (1 : Matrix S S ℝ)) 2).IsPrimitive := by
    rw [Matrix.uniformizedChain_sub_one_two]
    exact Matrix.isPrimitive_lazyChain_of_isIrreducible hIrr
  exact Matrix.tendsto_ctmcMaxTvDist_of_isPrimitive hK.isMarkovGenerator_sub_one (by norm_num)
    hdep hPrim hstat.vecMul_sub_one_eq_zero hprob

/-- Existence of a finite continuous-time mixing time for any `ε > 0` and irreducible stochastic
matrix `K`. -/
theorem IsStochasticMatrix.exists_ctmcMaxTvDist_le_of_isIrreducible {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (hIrr : K.IsIrreducible) {π : S → ℝ}
    (hstat : IsStationaryMeasure K π) (hprob : IsProbDist π) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 ≤ t ∧ (K - (1 : Matrix S S ℝ)).ctmcMaxTvDist π t ≤ ε := by
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp
    (hK.tendsto_ctmcMaxTvDist_of_isIrreducible hIrr hstat hprob)) ε hε
  refine ⟨max T 0, le_max_right T 0, ?_⟩
  simpa [Real.dist_eq, abs_of_nonneg (Matrix.ctmcMaxTvDist_nonneg _ _ _)] using
    (hT (max T 0) (le_max_left T 0)).le

/-- Attainment of `ctmcMaxTvDist` at `ctmcMixingTime` for any `ε > 0` and irreducible `K`. -/
theorem IsStochasticMatrix.ctmcMaxTvDist_ctmcMixingTime_le_of_isIrreducible {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (hIrr : K.IsIrreducible) {π : S → ℝ}
    (hstat : IsStationaryMeasure K π) (hprob : IsProbDist π) {ε : ℝ} (hε : 0 < ε) :
    (K - (1 : Matrix S S ℝ)).ctmcMaxTvDist π ((K - (1 : Matrix S S ℝ)).ctmcMixingTime π ε) ≤ ε :=
  Matrix.ctmcMaxTvDist_ctmcMixingTime_le
    (hK.exists_ctmcMaxTvDist_le_of_isIrreducible hIrr hstat hprob hε)

/-- Threshold equivalence `ctmcMixingTime ≤ t ↔ ctmcMaxTvDist ≤ ε` for irreducible `K`. -/
theorem IsStochasticMatrix.ctmcMixingTime_le_iff_of_isIrreducible {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (hIrr : K.IsIrreducible) {π : S → ℝ}
    (hstat : IsStationaryMeasure K π) (hprob : IsProbDist π) {ε t : ℝ} (hε : 0 < ε)
    (ht : 0 ≤ t) :
    (K - (1 : Matrix S S ℝ)).ctmcMixingTime π ε ≤ t ↔
      (K - (1 : Matrix S S ℝ)).ctmcMaxTvDist π t ≤ ε :=
  Matrix.ctmcMixingTime_le_iff hK.isMarkovGenerator_sub_one hstat.vecMul_sub_one_eq_zero
    (hK.exists_ctmcMaxTvDist_le_of_isIrreducible hIrr hstat hprob hε) ht

/-- Exact attainment `ctmcMaxTvDist (ctmcMixingTime ε) = ε` whenever `0 < ε` and
`ε ≤ ctmcMaxTvDist 0`. -/
theorem IsStochasticMatrix.ctmcMaxTvDist_ctmcMixingTime_eq_of_isIrreducible {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (hIrr : K.IsIrreducible) {π : S → ℝ}
    (hstat : IsStationaryMeasure K π) (hprob : IsProbDist π) {ε : ℝ} (hε : 0 < ε)
    (h0 : ε ≤ (K - (1 : Matrix S S ℝ)).ctmcMaxTvDist π 0) :
    (K - (1 : Matrix S S ℝ)).ctmcMaxTvDist π
      ((K - (1 : Matrix S S ℝ)).ctmcMixingTime π ε) = ε := by
  let Q := K - (1 : Matrix S S ℝ)
  let t := Q.ctmcMixingTime π ε
  refine le_antisymm (hK.ctmcMaxTvDist_ctmcMixingTime_le_of_isIrreducible hIrr hstat hprob hε) ?_
  by_contra! hlt
  rcases eq_or_lt_of_le (Matrix.ctmcMixingTime_nonneg Q π ε) with ht0 | ht_pos
  · rw [← ht0] at hlt; linarith
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
      ((Matrix.continuous_ctmcMaxTvDist Q π).continuousAt) ((ε - Q.ctmcMaxTvDist π t) / 2)
      (by linarith)
    set t' := max 0 (t - δ / 2)
    have ht'_dist : dist t' t < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (max_lt ht_pos (by linarith))), neg_sub]
      linarith [le_max_right (0 : ℝ) (t - δ / 2)]
    have hval_lt : Q.ctmcMaxTvDist π t' < ε := by
      have hd := hδ ht'_dist; rw [Real.dist_eq] at hd; linarith [(abs_lt.mp hd).2]
    have htmix_le : t ≤ t' :=
      (hK.ctmcMixingTime_le_iff_of_isIrreducible hIrr hstat hprob hε (le_max_left _ _)).mpr
        hval_lt.le
    linarith [max_lt ht_pos (by linarith : t - δ / 2 < t)]

end MatrixSemigroup

section TimeReversedWindow

variable {S : Type*}

private lemma kernel_pow_real_singleton [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ) (a b : S) :
    ((κ ^ n) a).real {b} = ((κ.toMatrix.map NNReal.toReal) ^ n) a b := by
  have hmap : (κ.toMatrix.map NNReal.toReal) ^ n = (κ ^ n).toMatrix.map NNReal.toReal := by
    rw [Kernel.toMatrix_pow]
    induction n with
    | zero => ext u v; by_cases huv : u = v <;> simp [huv]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      ext u v
      simp [Matrix.mul_apply, Matrix.map_apply, NNReal.coe_sum, NNReal.coe_mul]
  rw [hmap, Matrix.map_apply, Kernel.toMatrix_apply]; rfl

private lemma stationary_mul_pow_timeReversed [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
    [IsFiniteMeasure π] (hπ : κ.Invariant π) (n : ℕ) (x y : S) :
    π.real {x} * ((κ ^ n) x).real {y} = π.real {y} * (((κ.timeReversed π) ^ n) y).real {x} := by
  classical
  have := Fintype.ofFinite S
  have := hπ.isMarkovKernel_timeReversed
  let M : Matrix S S ℝ := κ.toMatrix.map NNReal.toReal
  let M_star : Matrix S S ℝ := (κ.timeReversed π).toMatrix.map NNReal.toReal
  have hflux (a b : S) : π.real {a} * M a b = π.real {b} * M_star b a := by
    have hM : M a b = (κ a).real {b} := by
      dsimp only [M]; rw [Matrix.map_apply, Kernel.toMatrix_apply, Measure.real_def]; rfl
    have hMs : M_star b a = ((κ.timeReversed π) b).real {a} := by
      dsimp only [M_star]; rw [Matrix.map_apply, Kernel.toMatrix_apply, Measure.real_def]; rfl
    rw [hM, hMs]
    simpa only [Measure.real_def, ENNReal.toReal_mul] using
      congrArg ENNReal.toReal (hπ.mul_timeReversed_apply_singleton b a).symm
  rw [kernel_pow_real_singleton, kernel_pow_real_singleton]
  induction n generalizing x y with
  | zero => by_cases hxy : x = y <;> simp [hxy, eq_comm]
  | succ m ih =>
    rw [pow_succ, pow_succ', Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    calc π.real {x} * ((M ^ m) x z * M z y)
        = (π.real {x} * (M ^ m) x z) * M z y := by ring
      _ = (π.real {z} * (M_star ^ m) z x) * M z y := by rw [ih x z]
      _ = (M_star ^ m) z x * (π.real {z} * M z y) := by ring
      _ = (M_star ^ m) z x * (π.real {y} * M_star y z) := by rw [hflux z y]
      _ = π.real {y} * (M_star y z * (M_star ^ m) z x) := by ring

/-- **Time-reversed density evolution**: for any Markov kernel `κ` with invariant probability
measure `π` satisfying `π.real {x} > 0` everywhere (no reversibility required!),
`(μ ᵥ* NormedSpace.exp (s • rateOneGenerator κ)) y =
π.real {y} * poissonSemigroup (κ.timeReversed π) s (fun x ↦ μ x / π.real {x}) y`. -/
theorem vecMul_exp_smul_eq_mul_poissonSemigroup_timeReversed [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (hπ_pos : ∀ x : S, 0 < π.real {x}) (μ : S → ℝ) (s : ℝ) (y : S) :
    (μ ᵥ* NormedSpace.exp (s • rateOneGenerator κ)) y =
      π.real {y} * poissonSemigroup (κ.timeReversed π) s (fun x ↦ μ x / π.real {x}) y := by
  have := hπ.isMarkovKernel_timeReversed
  let Q := rateOneGenerator κ
  let κ_star := κ.timeReversed π
  have hsum := Matrix.hasSum_exp_smul_uniformizedChain_apply Q (by norm_num : (1 : ℝ) ≠ 0) s
  have hunif : Matrix.uniformizedChain Q 1 = κ.toMatrix.map NNReal.toReal := by
    ext i j
    rw [Matrix.uniformizedChain_apply]; dsimp only [Q]
    rw [rateOneGenerator_apply, Matrix.map_apply, Kernel.toMatrix_apply]
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, inv_one, one_mul, add_sub_cancel, Measure.real_def]; rfl
    · rw [Matrix.one_apply_ne hij, sub_zero, zero_add, inv_one, one_mul, Measure.real_def]; rfl
  have hpow_eq (n : ℕ) (a b : S) :
      (Matrix.uniformizedChain Q 1 ^ n) a b = ((κ ^ n) a).real {b} := by
    rw [hunif, kernel_pow_real_singleton]
  have hlhs : (μ ᵥ* NormedSpace.exp (s • Q)) y =
      ∑' n : ℕ, Real.exp (-s) * (s ^ n / (n.factorial : ℝ)) *
        ∑ x : S, μ x * ((κ ^ n) x).real {y} := by
    rw [Matrix.vecMul, dotProduct]
    have hx (x : S) : HasSum (fun n : ℕ ↦
        Real.exp (-s) * (s ^ n / (n.factorial : ℝ)) * (μ x * ((κ ^ n) x).real {y}))
        (μ x * NormedSpace.exp (s • Q) x y) := by
      refine ((hsum x y).mul_left (μ x)).congr_fun fun n ↦ ?_
      rw [one_mul, hpow_eq n x y]; ring
    rw [← (hasSum_sum fun x _ ↦ hx x).tsum_eq]
    refine tsum_congr fun n ↦ ?_; rw [Finset.mul_sum]
  rw [hlhs, poissonSemigroup_apply, mul_left_comm (π.real {y}), ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [← Kernel.stationaryMean_eq_integral ((κ_star ^ n) y) _, Kernel.stationaryMean_def]
  have hsum_eq : ∑ x : S, μ x * ((κ ^ n) x).real {y} =
      π.real {y} * ∑ x : S, ((κ_star ^ n) y).real {x} * (μ x / π.real {x}) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hflux := stationary_mul_pow_timeReversed hπ n x y
    have hxne : π.real {x} ≠ 0 := (hπ_pos x).ne'
    calc μ x * ((κ ^ n) x).real {y}
        = (μ x / π.real {x}) * (π.real {x} * ((κ ^ n) x).real {y}) := by field_simp [hxne]
      _ = (μ x / π.real {x}) * (π.real {y} * ((κ_star ^ n) y).real {x}) := by rw [hflux]
      _ = π.real {y} * (((κ_star ^ n) y).real {x} * (μ x / π.real {x})) := by ring
  rw [hsum_eq]; ring

private lemma stationaryMean_poissonSemigroup_timeReversed [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) (hπ_pos : ∀ x : S, 0 < π.real {x})
    (s : ℝ) (u : S → ℝ) :
    Kernel.stationaryMean π (poissonSemigroup (κ.timeReversed π) s u) =
      Kernel.stationaryMean π u := by
  classical
  rw [Kernel.stationaryMean_def, Kernel.stationaryMean_def]
  have hQ := isMarkovGenerator_toMatrix_sub_one κ
  have hpt (y : S) : π.real {y} * poissonSemigroup (κ.timeReversed π) s u y =
      ((fun x ↦ π.real {x} * u x) ᵥ* NormedSpace.exp (s • rateOneGenerator κ)) y := by
    rw [vecMul_exp_smul_eq_mul_poissonSemigroup_timeReversed hπ hπ_pos (fun x ↦ π.real {x} * u x)
      s y]
    congr 2; ext x; rw [mul_div_cancel_left₀ _ (hπ_pos x).ne']
  simp_rw [hpt, Matrix.vecMul, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.mul_sum, Matrix.sum_exp_smul_row_eq_one hQ.row_sum s, mul_one]

private lemma l1_poissonSemigroup_timeReversed_sub_mean_sq_le [Fintype S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) (hπ_pos : ∀ x : S, 0 < π.real {x})
    (g : S → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (∑ y : S, π.real {y} *
        |poissonSemigroup (κ.timeReversed π) s g y - Kernel.stationaryMean π g|) ^ 2 ≤
      Real.exp (-2 * κ.spectralGap π * s) * Kernel.stationaryVar π g := by
  have := hπ.isMarkovKernel_timeReversed
  let κ_star := κ.timeReversed π
  let m := Kernel.stationaryMean π g
  have hcs : (∑ y : S, π.real {y} * |poissonSemigroup κ_star s g y - m|) ^ 2 ≤
      Kernel.stationaryVar π (poissonSemigroup κ_star s g) := by
    rw [Kernel.stationaryVar_def, stationaryMean_poissonSemigroup_timeReversed hπ hπ_pos s g]
    simpa [MeasureTheory.sum_measureReal_singleton] using
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (r := fun y : S ↦ π.real {y} * |poissonSemigroup κ_star s g y - m|)
        (f := fun y : S ↦ π.real {y})
        (g := fun y : S ↦ π.real {y} * (poissonSemigroup κ_star s g y - m) ^ 2)
        (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
        (fun y _ ↦ le_of_eq (by rw [mul_pow, sq_abs]; ring))
  calc _ ≤ Kernel.stationaryVar π (poissonSemigroup κ_star s g) := hcs
    _ ≤ Real.exp (-2 * κ_star.spectralGap π * s) * Kernel.stationaryVar π g :=
        stationaryVar_poissonSemigroup_le hπ.timeReversed g hs
    _ = Real.exp (-2 * κ.spectralGap π * s) * Kernel.stationaryVar π g := by
        rw [hπ.spectralGap_timeReversed]

/-- **Non-reversible continuous-time $L^2(\pi)$ contraction**: for any finite Markov kernel `κ`
with invariant probability measure `π` satisfying `π.real {x} > 0` everywhere, any initial
probability vector `ν`, and `t ≥ 0`,
`tvDistVec (ν ᵥ* exp (t • rateOneGenerator κ)) π ≤ (1 / 2) * exp (-γ * t) * √(Var_π(ν / π))`.
-/
theorem tvDistVec_vecMul_exp_smul_le_of_invariant [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) (hπ_pos : ∀ x : S, 0 < π.real {x})
    {ν : S → ℝ} (hν : IsProbDist ν) {t : ℝ} (ht : 0 ≤ t) :
    tvDistVec (ν ᵥ* NormedSpace.exp (t • rateOneGenerator κ)) (fun x ↦ π.real {x}) ≤
      (1 / 2 : ℝ) * Real.exp (-(κ.spectralGap π) * t) *
        Real.sqrt (Kernel.stationaryVar π (fun x ↦ ν x / π.real {x})) := by
  let h : S → ℝ := fun x ↦ ν x / π.real {x}
  have hmean_h : Kernel.stationaryMean π h = 1 := by
    rw [Kernel.stationaryMean_def]
    simp_rw [h, mul_div_cancel₀ _ (hπ_pos _).ne', hν.sum_eq_one]
  have htv_eq : tvDistVec (ν ᵥ* NormedSpace.exp (t • rateOneGenerator κ)) (fun x ↦ π.real {x}) =
      (1 / 2 : ℝ) * ∑ y : S,
        π.real {y} * |poissonSemigroup (κ.timeReversed π) t h y - Kernel.stationaryMean π h| := by
    rw [tvDistVec_apply]
    congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [vecMul_exp_smul_eq_mul_poissonSemigroup_timeReversed hπ hπ_pos ν t y, hmean_h,
      ← mul_sub_one, abs_mul, abs_of_pos (hπ_pos y)]
  have hsq : (∑ y : S, π.real {y} *
        |poissonSemigroup (κ.timeReversed π) t h y - Kernel.stationaryMean π h|) ^ 2 ≤
      (Real.exp (-(κ.spectralGap π) * t) * Real.sqrt (Kernel.stationaryVar π h)) ^ 2 := by
    refine (l1_poissonSemigroup_timeReversed_sub_mean_sq_le hπ hπ_pos h ht).trans_eq ?_
    rw [mul_pow, ← Real.exp_nat_mul, Real.sq_sqrt (Kernel.stationaryVar_nonneg π h)]
    congr 2; ring
  rw [htv_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (le_of_sq_le_sq hsq (mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))) (by norm_num)

private lemma sum_compl_relVarentropy_trunc_le' [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] (π : Measure S) {μ₀ : S → ℝ} (hμ₀ : IsProbDist μ₀)
    {ε : ℝ} (hε₀ : 0 < ε) :
    let μ₀_meas : Measure S := hμ₀.toPMF.toMeasure
    let L : S → ℝ := fun x ↦ Real.log (μ₀ x / π.real {x})
    let a : ℝ := (∑ x : S, μ₀ x * L x) +
      Real.sqrt (2 * InformationTheory.relVarentropy μ₀_meas π / ε)
    ∑ x ∈ (Finset.univ.filter fun x ↦ L x ≤ a)ᶜ, μ₀ x ≤ ε / 2 := by
  intro μ₀_meas L a
  have hμ₀_real (x : S) : μ₀_meas.real {x} = μ₀ x := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hμ₀.nonneg x)]
  let v : ℝ := InformationTheory.relVarentropy μ₀_meas π
  let H : ℝ := ∑ x : S, μ₀ x * L x
  let A : Finset S := Finset.univ.filter fun x ↦ L x ≤ a
  have hL_mean : μ₀_meas[L] = H := by
    rw [integral_fintype Integrable.of_finite]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_eq_mul, hμ₀_real x]
  have hAc_sub : ((Aᶜ : Finset S) : Set S) ⊆ {x : S | a < L x} := fun x hx ↦ by
    simpa [A] using Finset.mem_coe.mp hx
  have hmeas_Ac : ENNReal.ofReal (∑ x ∈ Aᶜ, μ₀ x) = μ₀_meas ((Aᶜ : Finset S) : Set S) := by
    rw [← Finset.sum_congr rfl (fun x _ ↦ hμ₀_real x), sum_measureReal_singleton,
      Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μ₀_meas _)]
  have hvar_eq : Var[L; μ₀_meas] = v := by
    dsimp only [v]; rw [InformationTheory.relVarentropy_def]
    exact variance_congr (ae_of_all _ fun x ↦ by simp [L, hμ₀_real x])
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  by_cases hv : v = 0
  · have hevar0 : eVar[L; μ₀_meas] = 0 := by
      rw [← ofReal_variance (MemLp.of_discrete (μ := μ₀_meas) (f := L)), hvar_eq, hv,
        ENNReal.ofReal_zero]
    have hae : L =ᵐ[μ₀_meas] fun _ ↦ H :=
      hL_mean ▸ (evariance_eq_zero_iff Measurable.of_discrete.aemeasurable).mp hevar0
    exact hmeas_Ac.symm ▸ (measure_mono hAc_sub).trans
      ((measure_mono_null (fun x hx ↦ (show H < L x by
        simpa [a, H, v, hv] using hx).ne') hae).le.trans bot_le)
  · have hv_pos : 0 < v :=
      lt_of_le_of_ne (InformationTheory.relVarentropy_nonneg _ _) (Ne.symm hv)
    set c := Real.sqrt (2 * v / ε)
    have hsub : {x : S | a < L x} ⊆ {x : S | c ≤ |L x - μ₀_meas[L]|} := fun x hx ↦ by
      rw [Set.mem_ofPred_eq, hL_mean]
      exact (show c < L x - H by dsimp [a, H, v, c] at hx ⊢; linarith).le.trans (le_abs_self _)
    have hdiv_eq : Var[L; μ₀_meas] / c ^ 2 = ε / 2 := by
      rw [hvar_eq, Real.sq_sqrt (by positivity)]; field_simp [hε₀.ne', hv_pos.ne']
    rw [hmeas_Ac, ← hdiv_eq]
    exact (measure_mono (hAc_sub.trans hsub)).trans
      (meas_ge_le_variance_div_sq (MemLp.of_discrete (μ := μ₀_meas) (f := L))
        (Real.sqrt_pos.mpr (by positivity)))

private lemma tvDistVec_vecMul_exp_smul_split_le_of_invariant [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ]
    {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (hπ_pos : ∀ x : S, 0 < π.real {x}) (μ₀ g r : S → ℝ) {s m : ℝ} (hs_nn : 0 ≤ s)
    (hsplit : (fun x ↦ μ₀ x / π.real {x}) = g + r) (hr_nn : ∀ x, 0 ≤ r x)
    (hm_comp_nn : 0 ≤ 1 - m)
    (hmean_Ps_r : ∑ y : S, π.real {y} * poissonSemigroup (κ.timeReversed π) s r y = 1 - m) :
    tvDistVec (μ₀ ᵥ* NormedSpace.exp (s • rateOneGenerator κ)) (fun x ↦ π.real {x}) ≤
      (1 / 2 : ℝ) * ∑ y : S,
          π.real {y} * |poissonSemigroup (κ.timeReversed π) s g y - m| + (1 - m) := by
  have := hπ.isMarkovKernel_timeReversed
  let κ_star := κ.timeReversed π
  rw [tvDistVec_apply]
  have hpt_abs (y : S) :
      |(μ₀ ᵥ* NormedSpace.exp (s • rateOneGenerator κ)) y - π.real {y}| ≤
        π.real {y} * |poissonSemigroup κ_star s g y - m| +
          π.real {y} * poissonSemigroup κ_star s r y + π.real {y} * (1 - m) := by
    rw [vecMul_exp_smul_eq_mul_poissonSemigroup_timeReversed hπ hπ_pos μ₀ s y, hsplit,
      poissonSemigroup_add_fun κ_star s (isBoundedMeasurable_of_discrete g)
        (isBoundedMeasurable_of_discrete r) y]
    have hPr_nn : 0 ≤ poissonSemigroup κ_star s r y := poissonSemigroup_nonneg κ_star hs_nn hr_nn y
    rw [show π.real {y} * (poissonSemigroup κ_star s g y + poissonSemigroup κ_star s r y) -
          π.real {y} = π.real {y} * (poissonSemigroup κ_star s g y - m) +
        (π.real {y} * poissonSemigroup κ_star s r y - π.real {y} * (1 - m)) by ring]
    calc _ ≤ |π.real {y} * (poissonSemigroup κ_star s g y - m)| +
            |π.real {y} * poissonSemigroup κ_star s r y - π.real {y} * (1 - m)| := abs_add_le _ _
      _ ≤ π.real {y} * |poissonSemigroup κ_star s g y - m| +
            (π.real {y} * poissonSemigroup κ_star s r y + π.real {y} * (1 - m)) := by
          rw [abs_mul, abs_of_pos (hπ_pos y)]
          gcongr
          exact (abs_sub _ _).trans_eq (by
            rw [abs_of_nonneg (mul_nonneg measureReal_nonneg hPr_nn),
              abs_of_nonneg (mul_nonneg measureReal_nonneg hm_comp_nn)])
      _ = _ := by ring
  have htot :
      ∑ y : S, |(μ₀ ᵥ* NormedSpace.exp (s • rateOneGenerator κ)) y - π.real {y}| ≤
        (∑ y : S, π.real {y} * |poissonSemigroup κ_star s g y - m|) + 2 * (1 - m) := by
    calc _ ≤ ∑ y : S, (π.real {y} * |poissonSemigroup κ_star s g y - m| +
            π.real {y} * poissonSemigroup κ_star s r y + π.real {y} * (1 - m)) :=
          Finset.sum_le_sum fun y _ ↦ hpt_abs y
      _ = (∑ y : S, π.real {y} * |poissonSemigroup κ_star s g y - m|) +
            (∑ y : S, π.real {y} * poissonSemigroup κ_star s r y) +
            (∑ y : S, π.real {y}) * (1 - m) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_mul]
      _ = _ := by
          rw [hmean_Ps_r, MeasureTheory.sum_measureReal_singleton, Finset.coe_univ, probReal_univ]
          ring
  linarith

/-- **Non-reversible Salez varentropy mixing-window bound**: for any Markov kernel `κ` with
invariant probability measure `π` (no reversibility needed) satisfying `π.real {x} > 0` and
`0 < κ.spectralGap π`, if $\mu_0 = \nu_0 \exp(t_0 Q)$ satisfies
$d_{\mathrm{TV}}(\mu_0, \pi) \le 1 - \varepsilon$ with $\varepsilon \in (0, 1)$, then for any
$s \ge \frac{1}{\gamma} \bigl(\frac{1}{2}\log(2/\varepsilon) + \log(1/\varepsilon) +
\sqrt{2 V_{\mathrm{rel}}(\mu_0, \pi)/\varepsilon}\bigr)$, we have
$d_{\mathrm{TV}}(\nu_0 \exp((t_0 + s) Q), \pi) \le \varepsilon$. -/
theorem tvDistVec_vecMul_exp_add_le_of_invariant [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [DiscreteMeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S}
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) (hπ_pos : ∀ x : S, 0 < π.real {x})
    {ν₀ : S → ℝ} (hν₀ : IsProbDist ν₀) {t₀ s ε : ℝ} (ht₀ : 0 ≤ t₀) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hγ : 0 < κ.spectralGap π)
    (htv : tvDistVec (ν₀ ᵥ* NormedSpace.exp (t₀ • rateOneGenerator κ))
      (fun x ↦ π.real {x}) ≤ 1 - ε)
    (hs : (1 / κ.spectralGap π) *
        ((1 / 2 : ℝ) * Real.log (2 / ε) + Real.log (1 / ε) +
          Real.sqrt (2 * InformationTheory.relVarentropy
            ((Matrix.isProbDist_vecMul_exp_smul
              (isMarkovGenerator_toMatrix_sub_one κ) ht₀ hν₀).toPMF.toMeasure)
            π / ε)) ≤ s) :
    tvDistVec (ν₀ ᵥ* NormedSpace.exp ((t₀ + s) • rateOneGenerator κ))
      (fun x ↦ π.real {x}) ≤ ε := by
  classical
  let Q := rateOneGenerator κ
  let μ₀ : S → ℝ := ν₀ ᵥ* NormedSpace.exp (t₀ • Q)
  have hμ₀ : IsProbDist μ₀ :=
    Matrix.isProbDist_vecMul_exp_smul (isMarkovGenerator_toMatrix_sub_one κ) ht₀ hν₀
  let μ₀_meas : Measure S := hμ₀.toPMF.toMeasure
  have hμ₀_real (x : S) : μ₀_meas.real {x} = μ₀ x := by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (hμ₀.nonneg x)]
  have hs_nn : 0 ≤ s := by
    have h1 : 0 < Real.log (2 / ε) := Real.log_pos ((one_lt_div hε₀).2 (by linarith))
    have h2 : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε₀).2 hε₁)
    exact le_trans (mul_nonneg (one_div_nonneg.2 hγ.le) (by positivity)) hs
  let v := InformationTheory.relVarentropy μ₀_meas π
  let L : S → ℝ := fun x ↦ Real.log (μ₀ x / π.real {x})
  let H : ℝ := ∑ x : S, μ₀ x * L x
  let a : ℝ := H + Real.sqrt (2 * v / ε)
  let A : Finset S := Finset.univ.filter fun x ↦ L x ≤ a
  have hkl : H ≤ Real.log (2 / ε) + Real.sqrt (2 * v / ε) := by
    have htv' : (1 / 2 : ℝ) * ∑ x : S, |μ₀_meas.real {x} - π.real {x}| ≤ 1 - ε := by
      simpa only [hμ₀_real, tvDistVec_apply] using htv
    simpa only [H, L, hμ₀_real] using
      InformationTheory.kl_le_log_add_sqrt_relVarentropy μ₀_meas π hπ_pos hε₀ hε₁ htv'
  have hAc_mass : ∑ x ∈ Aᶜ, μ₀ x ≤ ε / 2 := sum_compl_relVarentropy_trunc_le' π hμ₀ hε₀
  let h₀ : S → ℝ := fun x ↦ μ₀ x / π.real {x}
  let g : S → ℝ := fun x ↦ if x ∈ A then h₀ x else 0
  let r : S → ℝ := fun x ↦ if x ∈ A then 0 else h₀ x
  have hg_nn (x : S) : 0 ≤ g x := by
    by_cases hx : x ∈ A <;> simp [g, h₀, hx, div_nonneg (hμ₀.nonneg x) (hπ_pos x).le]
  have hr_nn (x : S) : 0 ≤ r x := by
    by_cases hx : x ∈ A <;> simp [r, h₀, hx, div_nonneg (hμ₀.nonneg x) (hπ_pos x).le]
  have hg_le_exp (x : S) : g x ≤ Real.exp a := by
    by_cases hx : x ∈ A
    · rcases eq_or_lt_of_le (hμ₀.nonneg x) with h0 | hpos
      · simp [g, h₀, hx, ← h0, Real.exp_nonneg]
      · simpa [g, h₀, hx] using (Real.exp_log (div_pos hpos (hπ_pos x))).symm.trans_le
          (Real.exp_le_exp.mpr (Finset.mem_filter.mp hx).2)
    · simp [g, hx, (Real.exp_pos a).le]
  have hsum_g : ∑ x : S, π.real {x} * g x = ∑ x ∈ A, μ₀ x := by
    have hpt (x : S) : π.real {x} * g x = if x ∈ A then μ₀ x else 0 := by
      by_cases hx : x ∈ A <;> simp [g, h₀, hx, mul_div_cancel₀ _ (hπ_pos x).ne']
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter]
  have hsum_r : ∑ x : S, π.real {x} * r x = ∑ x ∈ Aᶜ, μ₀ x := by
    have hpt (x : S) : π.real {x} * r x = if x ∈ Aᶜ then μ₀ x else 0 := by
      by_cases hx : x ∈ A <;> simp [r, h₀, hx, mul_div_cancel₀ _ (hπ_pos x).ne']
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter]
  let m : ℝ := Kernel.stationaryMean π g
  have hm_comp : 1 - m = ∑ x ∈ Aᶜ, μ₀ x := by
    have hm_eq : m = ∑ x ∈ A, μ₀ x := by
      dsimp only [m]; rw [Kernel.stationaryMean_def]; exact hsum_g
    linarith [(Finset.sum_add_sum_compl A μ₀).trans hμ₀.sum_eq_one]
  have hvar_g : Kernel.stationaryVar π g ≤ Real.exp a := by
    have h1 : Kernel.stationaryVar π g ≤ ∑ x : S, π.real {x} * g x * g x := by
      rw [Kernel.stationaryVar_eq_sub_sq_mean, Kernel.stationaryInner_def]
      linarith [sq_nonneg (Kernel.stationaryMean π g)]
    have h2 : ∑ x : S, π.real {x} * g x * g x ≤ (∑ x : S, π.real {x} * g x) * Real.exp a := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (hg_le_exp x) (mul_nonneg measureReal_nonneg (hg_nn x))
    have h3 : ∑ x : S, π.real {x} * g x ≤ 1 := by
      rw [hsum_g, ← hμ₀.sum_eq_one]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun _ _ _ ↦ hμ₀.nonneg _
    exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)).trans_eq
      (one_mul _)))
  have hmean_Ps_r : ∑ y : S, π.real {y} * poissonSemigroup (κ.timeReversed π) s r y = 1 - m := by
    rw [← Kernel.stationaryMean_def, stationaryMean_poissonSemigroup_timeReversed hπ hπ_pos s r,
      Kernel.stationaryMean_def, hsum_r, hm_comp]
  have hexp_le : Real.exp (a / 2 - κ.spectralGap π * s) ≤ ε := by
    have hγs := mul_le_mul_of_nonneg_left hs hγ.le
    rw [← mul_assoc, mul_one_div_cancel hγ.ne', one_mul,
      show Real.log (1 / ε) = -Real.log ε by rw [one_div, Real.log_inv]] at hγs
    have hlog_eps : a / 2 - κ.spectralGap π * s ≤ Real.log ε := by dsimp only [a]; linarith
    exact (Real.exp_le_exp.mpr hlog_eps).trans_eq (Real.exp_log hε₀)
  have hL1_g : (1 / 2 : ℝ) * ∑ y : S,
      π.real {y} * |poissonSemigroup (κ.timeReversed π) s g y - m| ≤ ε / 2 := by
    have hbound_sq : (∑ y : S, π.real {y} * |poissonSemigroup (κ.timeReversed π) s g y - m|) ^ 2 ≤
        (Real.exp (a / 2 - κ.spectralGap π * s)) ^ 2 := by
      refine (l1_poissonSemigroup_timeReversed_sub_mean_sq_le hπ hπ_pos g hs_nn).trans ?_
      refine (mul_le_mul_of_nonneg_left hvar_g (Real.exp_nonneg _)).trans_eq ?_
      rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
    linarith [le_of_sq_le_sq hbound_sq (Real.exp_nonneg _), hexp_le]
  have htv_split := tvDistVec_vecMul_exp_smul_split_le_of_invariant hπ hπ_pos μ₀ g r hs_nn
    (by ext x; dsimp only [h₀, g, r]; rw [Pi.add_apply]; split_ifs <;> ring)
    hr_nn (hm_comp ▸ Finset.sum_nonneg fun x _ ↦ hμ₀.nonneg x) hmean_Ps_r
  have hstep_sum : (ν₀ ᵥ* NormedSpace.exp ((t₀ + s) • Q)) = μ₀ ᵥ* NormedSpace.exp (s • Q) := by
    rw [Matrix.exp_add_smul, ← Matrix.vecMul_vecMul]
  rw [show rateOneGenerator κ = Q from rfl, hstep_sum]
  linarith [hm_comp, hAc_mass, hL1_g, htv_split]

/-- **Matrix-level non-reversible Salez mixing-window bound** without transitivity or detailed
balance: for an irreducible stochastic matrix `K` on a nonempty finite space `S`, if
`d_TV(t₀) ≤ 1 - ε` and every initial state `o : S` has relative varentropy at time `t₀` at most
`V`, then for every `s ≥ (1 / K.poincareConst) * ((1/2) log(2/ε) + log(1/ε) + √(2 V / ε))`,
`ctmcMaxTvDist (K - 1) K.stationaryDist (t₀ + s) ≤ ε`. -/
theorem IsStochasticMatrix.ctmcMaxTvDist_add_le_of_relVarentropy [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [DiscreteMeasurableSpace S] {K : Matrix S S ℝ}
    (hK : IsStochasticMatrix K) (hIrr : K.IsIrreducible) {t₀ s ε V : ℝ}
    (ht₀ : 0 ≤ t₀) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (htv : (K - (1 : Matrix S S ℝ)).ctmcMaxTvDist K.stationaryDist t₀ ≤ 1 - ε)
    (hV : ∀ o : S, InformationTheory.relVarentropy
        (ctmcRowMeasure (K - (1 : Matrix S S ℝ)) o t₀)
        (Matrix.isProbDist_stationaryDist hIrr).toPMF.toMeasure ≤ V)
    (hs : (1 / K.poincareConst) * ((1 / 2 : ℝ) * Real.log (2 / ε) + Real.log (1 / ε) +
        Real.sqrt (2 * V / ε)) ≤ s) :
    (K - (1 : Matrix S S ℝ)).ctmcMaxTvDist K.stationaryDist (t₀ + s) ≤ ε := by
  let Q := K - (1 : Matrix S S ℝ)
  let π_prob := Matrix.isProbDist_stationaryDist hIrr
  let π_meas := π_prob.toPMF.toMeasure
  have := hK.isMarkovKernel_toKernel
  have hinv := (hK.invariant_toKernel_iff π_prob).mpr
    (Matrix.isStationaryMeasure_stationaryDist hK)
  have hπ_vec : (fun x ↦ π_meas.real {x}) = K.stationaryDist := by
    ext x
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (Matrix.stationaryDist_pos hIrr x).le]
  have hπ_pos (x : S) : 0 < π_meas.real {x} :=
    (congrFun hπ_vec x).symm ▸ Matrix.stationaryDist_pos hIrr x
  have hγ_eq : hK.toKernel.spectralGap π_meas = K.poincareConst :=
    (Matrix.poincareConst_eq_spectralGap hK hIrr).symm
  have hγ_pos : 0 < hK.toKernel.spectralGap π_meas :=
    hγ_eq ▸ Matrix.poincareConst_pos_of_isIrreducible hK hIrr
  rw [Matrix.ctmcMaxTvDist_eq_sup']
  refine Finset.sup'_le _ _ fun o _ ↦ ?_
  have htv_o : tvDistVec
      (Pi.single o (1 : ℝ) ᵥ* NormedSpace.exp (t₀ • rateOneGenerator hK.toKernel))
      (fun x ↦ π_meas.real {x}) ≤ 1 - ε := by
    rw [hπ_vec, hK.rateOneGenerator_toKernel]
    exact (Matrix.tvDistVec_vecMul_exp_smul_le_ctmcMaxTvDist _ _ t₀ (isProbDist_pi_single o)).trans
      htv
  have hmeas_eq :
      (Matrix.isProbDist_vecMul_exp_smul (isMarkovGenerator_toMatrix_sub_one hK.toKernel)
        ht₀ (isProbDist_pi_single o)).toPMF.toMeasure = ctmcRowMeasure Q o t₀ := by
    refine Measure.ext_iff_singleton.mpr fun y ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y), IsProbDist.toPMF_apply,
      ctmcRowMeasure_apply_singleton]
    congr 1; simp [Q, Matrix.vecMul, dotProduct, Pi.single_apply, hK.rateOneGenerator_toKernel]
  have hs_o : (1 / hK.toKernel.spectralGap π_meas) * ((1 / 2 : ℝ) * Real.log (2 / ε) +
      Real.log (1 / ε) + Real.sqrt (2 * InformationTheory.relVarentropy
        ((Matrix.isProbDist_vecMul_exp_smul (isMarkovGenerator_toMatrix_sub_one hK.toKernel)
          ht₀ (isProbDist_pi_single o)).toPMF.toMeasure) π_meas / ε)) ≤ s := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))
      (one_div_nonneg.mpr hγ_pos.le)) (by rwa [hγ_eq])
    rw [hmeas_eq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hV o) (by norm_num)) hε₀.le
  have hres := tvDistVec_vecMul_exp_add_le_of_invariant hinv hπ_pos (isProbDist_pi_single o)
    ht₀ hε₀ hε₁ hγ_pos htv_o hs_o
  have hrow_res : NormedSpace.exp ((t₀ + s) • Q) o =
      Pi.single o (1 : ℝ) ᵥ* NormedSpace.exp ((t₀ + s) • rateOneGenerator hK.toKernel) := by
    ext y; simp [Q, Matrix.vecMul, dotProduct, Pi.single_apply, hK.rateOneGenerator_toKernel]
  rwa [hrow_res, ← hπ_vec]

end TimeReversedWindow

end ContinuousTimeNonReversible

end ProbabilityTheory
