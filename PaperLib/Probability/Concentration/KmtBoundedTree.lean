module

public import PaperLib.Probability.Concentration.KmtGaussBridge
public import PaperLib.Probability.Concentration.KmtQuantileCoupling
public import PaperLib.Probability.Concentration.KmtRadMoment

/-!
# Stage 1 Bounded Even-Odd Permutation-Averaged KMT Tree Coupling

This module constructs the Stage 1 Markov kernel `boundedTreeKernel ν n` coupling `n` i.i.d.
bounded standardized random variables `X_1, …, X_n ~ ν` (for ANY sample size `n ≥ 1`, even or odd)
to `n` i.i.d. standard Gaussians `W_1, …, W_n ~ N(0, 1)` via an even-odd permutation-averaged
Rademacher-quantile bridge tree plus a 1D Cramér quantile root:

* `boundedTreeBridgeKernel n x`: recursive zero-sum bridge kernel (Dirac `0` for `n ≤ 1`,
  `combineOdd` with an independent Gaussian for odd `n = 2k + 1`, and `combineEven` with a
  permutation-averaged randomized Rademacher quantile for even `n = 2k`).
* `boundedTreeBridgeKernel_perm_avg`: the exact `S_n`-average of `boundedTreeBridgeKernel n (x ∘ σ)`
  equals `gaussBridge n` identically for every `x : Fin n → ℝ`.
* `boundedTreeKernel ν n`: recombines `boundedTreeBridgeKernel n x` with the randomized 1D Gaussian
  quantile root via `addRootVec n`, yielding exact marginal `stdGaussPi n` and uniform endpoint
  exponential moment (`boundedTreeKernel_end_exp_moment`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace ProbabilityTheory

open PaperLib.Probability.Concentration

/-! ### Section 1: Finite Measure Sums, Double-Average Identity, and Tree Permutations -/

section PermAvg

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma lintegral_finset_sum_meas {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]

private lemma lintegral_finset_sum_fun {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measurable_map_of_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ν : Measure β) [SFinite ν] (F : α × β → γ) (hF : Measurable F) :
    Measurable (fun x : α ↦ ν.map (fun y ↦ F (x, y))) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heq : (fun x : α ↦ (ν.map (fun y ↦ F (x, y))) s) =
      fun x ↦ ∫⁻ y : β, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (F (x, y)) ∂ν := by
    ext x
    have hx : Measurable (fun y : β ↦ F (x, y)) := hF.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hx hs, ← setLIntegral_one, ← lintegral_indicator (hx hs)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : F (x, y) ∈ s <;> simp [hy]
  rw [heq]
  exact Measurable.lintegral_prod_right' ((measurable_const.indicator hs).comp hF)

private lemma measure_smul_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) (μ : Measure α) {f : α → β} (hf : Measurable f) :
    (c • μ).map f = c • (μ.map f) := by
  ext s hs
  simp [Measure.map_apply hf hs, smul_apply]

private lemma measurable_addRootVec (n : ℕ) : Measurable (addRootVec n) :=
  (addRootVecCLM n).continuous.measurable

private lemma measurable_combineOdd (k : ℕ) : Measurable (combineOdd k) :=
  (combineOddCLM k).continuous.measurable

private lemma measurable_combineEven (k : ℕ) : Measurable (combineEven k) :=
  (combineEvenCLM k).continuous.measurable

/-- Universal double-average identity on `Equiv.Perm (Fin n)`: for any finite nonempty family
`g : ι → Equiv.Perm (Fin n)`, averaging `F (x ∘ σ)` over `σ` equals averaging the `ι`-average
`((card ι)⁻¹) • ∑ a, F ((x ∘ σ) ∘ g a)` over `σ`. -/
lemma perm_avg_eq_double_avg {α ι : Type*} [MeasurableSpace α] [Fintype ι] [Nonempty ι]
    {n : ℕ} (F : (Fin n → ℝ) → Measure α) (x : Fin n → ℝ) (g : ι → Equiv.Perm (Fin n)) :
    ((Nat.factorial n : ℝ≥0∞)⁻¹) • ∑ σ : Equiv.Perm (Fin n), F (x ∘ σ) =
      ((Nat.factorial n : ℝ≥0∞)⁻¹) • ∑ σ : Equiv.Perm (Fin n),
        ((Fintype.card ι : ℝ≥0∞)⁻¹) • ∑ a : ι, F ((x ∘ σ) ∘ g a) := by
  ext s _
  simp only [smul_apply, measure_finset_sum_apply, smul_eq_mul]
  congr 1
  have hcard0 : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcardT : (Fintype.card ι : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hshift (a : ι) :
      ∑ σ : Equiv.Perm (Fin n), F ((x ∘ σ) ∘ g a) s =
        ∑ σ : Equiv.Perm (Fin n), F (x ∘ σ) s := by
    have hcomp : ∀ σ : Equiv.Perm (Fin n), (x ∘ σ) ∘ g a = x ∘ (σ * g a) := fun σ ↦ by
      ext i; rfl
    simp_rw [hcomp]
    exact Equiv.sum_comp (Equiv.mulRight (g a)) (fun σ ↦ F (x ∘ σ) s)
  simp_rw [hshift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel hcard0 hcardT, one_mul]

/-- Prefix of length `2 * k` of a vector of length `2 * k + 1`. -/
def initVec (k : ℕ) (x : Fin (2 * k + 1) → ℝ) : Fin (2 * k) → ℝ :=
  fun i ↦ x ⟨i.1, by omega⟩

@[simp]
lemma initVec_apply (k : ℕ) (x : Fin (2 * k + 1) → ℝ) (i : Fin (2 * k)) :
    initVec k x i = x ⟨i.1, by omega⟩ := rfl

lemma measurable_initVec (k : ℕ) : Measurable (initVec k) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1, by omega⟩ : Fin (2 * k + 1))

/-- Left half of length `k` of a vector of length `2 * k`. -/
def leftVec (k : ℕ) (x : Fin (2 * k) → ℝ) : Fin k → ℝ :=
  fun i ↦ x ⟨i.1, by omega⟩

@[simp]
lemma leftVec_apply (k : ℕ) (x : Fin (2 * k) → ℝ) (i : Fin k) :
    leftVec k x i = x ⟨i.1, by omega⟩ := rfl

lemma measurable_leftVec (k : ℕ) : Measurable (leftVec k) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨i.1, by omega⟩ : Fin (2 * k))

/-- Right half of length `k` of a vector of length `2 * k`. -/
def rightVec (k : ℕ) (x : Fin (2 * k) → ℝ) : Fin k → ℝ :=
  fun i ↦ x ⟨k + i.1, by omega⟩

@[simp]
lemma rightVec_apply (k : ℕ) (x : Fin (2 * k) → ℝ) (i : Fin k) :
    rightVec k x i = x ⟨k + i.1, by omega⟩ := rfl

lemma measurable_rightVec (k : ℕ) : Measurable (rightVec k) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (⟨k + i.1, by omega⟩ : Fin (2 * k))

/-- Embed a permutation of `Fin (2 * k)` into `Equiv.Perm (Fin (2 * k + 1))` fixing the last
coordinate `2 * k`. -/
def embedLeft (k : ℕ) (σ : Equiv.Perm (Fin (2 * k))) : Equiv.Perm (Fin (2 * k + 1)) where
  toFun i := if hi : i.1 < 2 * k then ⟨(σ ⟨i.1, hi⟩).1, by omega⟩ else i
  invFun i := if hi : i.1 < 2 * k then ⟨(σ.symm ⟨i.1, hi⟩).1, by omega⟩ else i
  left_inv i := by
    by_cases hi : i.1 < 2 * k
    · simp only [hi, dite_true, (σ ⟨i.1, hi⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
    · simp only [hi, dite_false]
  right_inv i := by
    by_cases hi : i.1 < 2 * k
    · simp only [hi, dite_true, (σ.symm ⟨i.1, hi⟩).isLt, Fin.eta, Equiv.apply_symm_apply]
    · simp only [hi, dite_false]

lemma initVec_comp_embedLeft (k : ℕ) (x : Fin (2 * k + 1) → ℝ) (σ : Equiv.Perm (Fin (2 * k))) :
    initVec k (x ∘ embedLeft k σ) = initVec k x ∘ σ := by
  ext i
  simp [initVec, embedLeft, i.isLt]

/-- Embed a pair of permutations `(σL, σR)` of `Fin k` into `Equiv.Perm (Fin (2 * k))` acting
independently on the left and right halves. -/
def embedLR (k : ℕ) (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) : Equiv.Perm (Fin (2 * k)) where
  toFun i :=
    if hi : i.1 < k then ⟨(p.1 ⟨i.1, hi⟩).1, by omega⟩
    else ⟨k + (p.2 ⟨i.1 - k, by omega⟩).1, by omega⟩
  invFun i :=
    if hi : i.1 < k then ⟨(p.1.symm ⟨i.1, hi⟩).1, by omega⟩
    else ⟨k + (p.2.symm ⟨i.1 - k, by omega⟩).1, by omega⟩
  left_inv i := by
    by_cases hi : i.1 < k
    · simp only [hi, dite_true, (p.1 ⟨i.1, hi⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
    · have hge : ¬ (k + (p.2 ⟨i.1 - k, by omega⟩).1 < k) := by omega
      simp only [hi, hge, dite_false]
      ext; dsimp only
      have hsub : k + (p.2 ⟨i.1 - k, by omega⟩).1 - k = (p.2 ⟨i.1 - k, by omega⟩).1 := by omega
      have hfin : (⟨k + (p.2 ⟨i.1 - k, by omega⟩).1 - k, by omega⟩ : Fin k) =
          p.2 ⟨i.1 - k, by omega⟩ := Fin.ext hsub
      rw [hfin, Equiv.symm_apply_apply]; dsimp only; omega
  right_inv i := by
    by_cases hi : i.1 < k
    · simp only [hi, dite_true, (p.1.symm ⟨i.1, hi⟩).isLt, Fin.eta, Equiv.apply_symm_apply]
    · have hge : ¬ (k + (p.2.symm ⟨i.1 - k, by omega⟩).1 < k) := by omega
      simp only [hi, hge, dite_false]
      ext; dsimp only
      have hsub : k + (p.2.symm ⟨i.1 - k, by omega⟩).1 - k = (p.2.symm ⟨i.1 - k, by omega⟩).1 := by
        omega
      have hfin : (⟨k + (p.2.symm ⟨i.1 - k, by omega⟩).1 - k, by omega⟩ : Fin k) =
          p.2.symm ⟨i.1 - k, by omega⟩ := Fin.ext hsub
      rw [hfin, Equiv.apply_symm_apply]; dsimp only; omega

lemma leftVec_comp_embedLR (k : ℕ) (x : Fin (2 * k) → ℝ)
    (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) :
    leftVec k (x ∘ embedLR k p) = leftVec k x ∘ p.1 := by
  ext i
  simp [leftVec, embedLR, i.isLt]

lemma rightVec_comp_embedLR (k : ℕ) (x : Fin (2 * k) → ℝ)
    (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) :
    rightVec k (x ∘ embedLR k p) = rightVec k x ∘ p.2 := by
  ext i
  have hnot : ¬ (k + i.1 < k) := by omega
  simp only [rightVec, Function.comp_apply, embedLR, Equiv.coe_fn_mk, hnot, dite_false]
  congr 1
  ext; dsimp only
  have hsub : k + i.1 - k = i.1 := by omega
  have hfin : (⟨k + i.1 - k, by omega⟩ : Fin k) = i := Fin.ext hsub
  rw [hfin]

/-- Underlying involution function of `swapPerm`. -/
def swapPermFun (k : ℕ) (τ : Equiv.Perm (Fin k)) (b : Fin k → Bool)
    (i : Fin (2 * k)) : Fin (2 * k) :=
  if hi : i.1 < k then
    if b ⟨i.1, hi⟩ then i else ⟨k + (τ ⟨i.1, hi⟩).1, by omega⟩
  else
    if b (τ.symm ⟨i.1 - k, by omega⟩) then i else ⟨(τ.symm ⟨i.1 - k, by omega⟩).1, by omega⟩

lemma swapPermFun_invol (k : ℕ) (τ : Equiv.Perm (Fin k)) (b : Fin k → Bool)
    (i : Fin (2 * k)) :
    swapPermFun k τ b (swapPermFun k τ b i) = i := by
  by_cases hi : i.1 < k
  · by_cases hb : b ⟨i.1, hi⟩ = true
    · simp [swapPermFun, hi, hb]
    · have h1 : swapPermFun k τ b i = ⟨k + (τ ⟨i.1, hi⟩).1, by omega⟩ := by
        simp [swapPermFun, hi, hb]
      rw [h1]
      have hlt : (τ ⟨i.1, hi⟩).1 < k := (τ ⟨i.1, hi⟩).isLt
      have hnot : ¬ (k + (τ ⟨i.1, hi⟩).1 < k) := by omega
      have hfin : (⟨k + (τ ⟨i.1, hi⟩).1 - k, by omega⟩ : Fin k) = τ ⟨i.1, hi⟩ :=
        Fin.ext (by dsimp; omega)
      simp only [swapPermFun, hnot, dite_false, hfin, Equiv.symm_apply_apply, hb]
      exact Fin.ext rfl
  · by_cases hb : b (τ.symm ⟨i.1 - k, by omega⟩) = true
    · simp [swapPermFun, hi, hb]
    · have h1 : swapPermFun k τ b i = ⟨(τ.symm ⟨i.1 - k, by omega⟩).1, by omega⟩ := by
        simp [swapPermFun, hi, hb]
      rw [h1]
      have hlt : (τ.symm ⟨i.1 - k, by omega⟩).1 < k := (τ.symm _).isLt
      have hfin : (⟨(τ.symm ⟨i.1 - k, by omega⟩).1, hlt⟩ : Fin k) =
          τ.symm ⟨i.1 - k, by omega⟩ := Fin.ext rfl
      simp only [swapPermFun, hlt, dite_true, hfin, hb, Equiv.apply_symm_apply]
      exact Fin.ext (by dsimp; omega)

/-- Involution on `Fin (2 * k)` swapping `j` and `k + τ j` whenever `b j = false`. -/
def swapPerm (k : ℕ) (τ : Equiv.Perm (Fin k)) (b : Fin k → Bool) : Equiv.Perm (Fin (2 * k)) where
  toFun := swapPermFun k τ b
  invFun := swapPermFun k τ b
  left_inv := swapPermFun_invol k τ b
  right_inv := swapPermFun_invol k τ b

lemma leftVec_sub_rightVec_swapPerm (k : ℕ) (τ : Equiv.Perm (Fin k)) (b : Fin k → Bool)
    (x : Fin (2 * k) → ℝ) (j : Fin k) :
    leftVec k (x ∘ swapPerm k τ b) j - rightVec k (x ∘ swapPerm k τ b) (τ j) =
      radSign (b j) * (leftVec k x j - rightVec k x (τ j)) := by
  have hj : j.1 < k := j.isLt
  have hτj : (τ j).1 < k := (τ j).isLt
  have hnot : ¬ (k + (τ j).1 < k) := by omega
  have hfin : (⟨k + (τ j).1 - k, by omega⟩ : Fin k) = τ j := Fin.ext (by dsimp; omega)
  have hL : swapPerm k τ b ⟨j.1, by omega⟩ =
      if b j then ⟨j.1, by omega⟩ else ⟨k + (τ j).1, by omega⟩ := by
    change swapPermFun k τ b ⟨j.1, by omega⟩ = _
    simp only [swapPermFun, hj, dite_true, Fin.eta]
  have hR : swapPerm k τ b ⟨k + (τ j).1, by omega⟩ =
      if b j then ⟨k + (τ j).1, by omega⟩ else ⟨j.1, by omega⟩ := by
    change swapPermFun k τ b ⟨k + (τ j).1, by omega⟩ = _
    simp only [swapPermFun, hnot, dite_false, hfin, Equiv.symm_apply_apply]
  simp only [leftVec_apply, rightVec_apply, Function.comp_apply, hL, hR]
  cases b j <;> simp [radSign_true, radSign_false]

/-- Permuting coordinates preserves an i.i.d. product measure `Measure.pi (fun _ : Fin n ↦ ν)`. -/
lemma measurePreserving_comp_perm {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → ℝ ↦ x ∘ σ)
      (Measure.pi fun _ : Fin n ↦ ν) (Measure.pi fun _ : Fin n ↦ ν) := by
  have hmp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n ↦ ν) σ.symm
  have heq : (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ.symm : (Fin n → ℝ) → (Fin n → ℝ)) =
      fun x ↦ x ∘ σ := by
    ext x i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rwa [heq] at hmp

end PermAvg

/-! ### Section 2: `boundedTreeBridgeKernel` and Exact `gaussBridge` Permutation Average -/

section BridgeKernel

/-- Randomized Gaussian quantile law of the paired difference vector for a fixed matching `τ`. -/
noncomputable def evenDiffLawAt (k : ℕ) (xL xR : Fin k → ℝ) (τ : Equiv.Perm (Fin k)) :
    Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).map fun u ↦
    randGaussianQuantile (radSumLaw k (fun j ↦ xL j - xR (τ j))) (2 * k : ℕ)
      (∑ j : Fin k, (xL j - xR (τ j))) u

lemma evenDiffLawAt_def (k : ℕ) (xL xR : Fin k → ℝ) (τ : Equiv.Perm (Fin k)) :
    evenDiffLawAt k xL xR τ =
      (volume.restrict (Ioo (0 : ℝ) 1)).map fun u ↦
        randGaussianQuantile (radSumLaw k (fun j ↦ xL j - xR (τ j))) (2 * k : ℕ)
          (∑ j : Fin k, (xL j - xR (τ j))) u := rfl

instance isProbabilityMeasure_evenDiffLawAt (k : ℕ) (xL xR : Fin k → ℝ)
    (τ : Equiv.Perm (Fin k)) : IsProbabilityMeasure (evenDiffLawAt k xL xR τ) := by
  rw [evenDiffLawAt_def]
  have hu : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := by
    constructor; simp [Real.volume_Ioo]
  have hm : Measurable (fun u : ℝ ↦
      randGaussianQuantile (radSumLaw k (fun j ↦ xL j - xR (τ j))) (2 * k : ℕ)
        (∑ j : Fin k, (xL j - xR (τ j))) u) :=
    (measurable_randGaussianQuantile _ _).comp (measurable_const.prodMk measurable_id)
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hu

lemma measurable_evenDiffLawAt (k : ℕ) (τ : Equiv.Perm (Fin k)) :
    Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ evenDiffLawAt k p.1 p.2 τ) := by
  let F : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ → ℝ := fun q ↦
    randGaussianQuantile (radSumLaw k (fun j ↦ q.1.1 j - q.1.2 (τ j))) (2 * k : ℕ)
      (∑ j : Fin k, (q.1.1 j - q.1.2 (τ j))) q.2
  have hjoint : Measurable F := by
    have h1 : Measurable (fun q : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ ↦
        fun j : Fin k ↦ q.1.1 j - q.1.2 (τ j)) :=
      measurable_pi_iff.mpr fun j ↦
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)).sub
          ((measurable_pi_apply (τ j)).comp (measurable_snd.comp measurable_fst))
    have h2 : Measurable (fun q : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ ↦
        ∑ j : Fin k, (q.1.1 j - q.1.2 (τ j))) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)).sub
          ((measurable_pi_apply (τ j)).comp (measurable_snd.comp measurable_fst))
    have harg : Measurable (fun q : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ ↦
        ((fun j : Fin k ↦ q.1.1 j - q.1.2 (τ j)),
          (∑ j : Fin k, (q.1.1 j - q.1.2 (τ j)), q.2))) :=
      h1.prodMk (h2.prodMk measurable_snd)
    have hcdf : Measurable ((fun r : (Fin k → ℝ) × ℝ × ℝ ↦
          randCdf (radSumLaw k r.1) r.2.1 r.2.2) ∘
        (fun q : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ ↦
          ((fun j : Fin k ↦ q.1.1 j - q.1.2 (τ j)),
            (∑ j : Fin k, (q.1.1 j - q.1.2 (τ j)), q.2)))) :=
      (measurable_randCdf_radSumLaw k).comp harg
    have hquant : Measurable ((gaussianReal 0 (2 * k : ℕ)).quantile ∘
        ((fun r : (Fin k → ℝ) × ℝ × ℝ ↦ randCdf (radSumLaw k r.1) r.2.1 r.2.2) ∘
          (fun q : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ ↦
            ((fun j : Fin k ↦ q.1.1 j - q.1.2 (τ j)),
              (∑ j : Fin k, (q.1.1 j - q.1.2 (τ j)), q.2))))) :=
      (Measure.measurable_quantile (gaussianReal 0 (2 * k : ℕ))).comp hcdf
    have hFeq : F = (gaussianReal 0 (2 * k : ℕ)).quantile ∘
        ((fun r : (Fin k → ℝ) × ℝ × ℝ ↦ randCdf (radSumLaw k r.1) r.2.1 r.2.2) ∘
          (fun q : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ ↦
            ((fun j : Fin k ↦ q.1.1 j - q.1.2 (τ j)),
              (∑ j : Fin k, (q.1.1 j - q.1.2 (τ j)), q.2)))) := by
      funext q
      exact randGaussianQuantile_def _ _ _ _
    rwa [hFeq]
  have heq : (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ evenDiffLawAt k p.1 p.2 τ) =
      fun p ↦ (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u ↦ F (p, u)) :=
    funext fun _ ↦ rfl
  rw [heq]
  exact measurable_map_of_prod (volume.restrict (Ioo (0 : ℝ) 1)) F hjoint

/-- Permutation-averaged randomized Gaussian quantile law of the paired differences
`xL - xR ∘ τ`. -/
noncomputable def evenDiffLaw (k : ℕ) (xL xR : Fin k → ℝ) : Measure ℝ :=
  ((Nat.factorial k : ℝ≥0∞)⁻¹) • ∑ τ : Equiv.Perm (Fin k), evenDiffLawAt k xL xR τ

lemma evenDiffLaw_def (k : ℕ) (xL xR : Fin k → ℝ) :
    evenDiffLaw k xL xR =
      ((Nat.factorial k : ℝ≥0∞)⁻¹) • ∑ τ : Equiv.Perm (Fin k), evenDiffLawAt k xL xR τ := rfl

instance isProbabilityMeasure_evenDiffLaw (k : ℕ) (xL xR : Fin k → ℝ) :
    IsProbabilityMeasure (evenDiffLaw k xL xR) := by
  constructor
  rw [evenDiffLaw_def, smul_apply, measure_finset_sum_apply, smul_eq_mul]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero k)
    (ENNReal.natCast_ne_top _)

lemma measurable_evenDiffLaw (k : ℕ) :
    Measurable (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ evenDiffLaw k p.1 p.2) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have heq : (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ evenDiffLaw k p.1 p.2 s) =
      fun p ↦ ((Nat.factorial k : ℝ≥0∞)⁻¹) *
        ∑ τ : Equiv.Perm (Fin k), evenDiffLawAt k p.1 p.2 τ s := by
    ext p
    simp [evenDiffLaw_def, smul_apply]
  rw [heq]
  exact measurable_const.mul
    (Finset.measurable_sum _ fun τ _ ↦
      (Measure.measurable_coe hs).comp (measurable_evenDiffLawAt k τ))

lemma lintegral_evenDiffLaw (k : ℕ) (xL xR : Fin k → ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v, f v ∂(evenDiffLaw k xL xR) =
      ((Nat.factorial k : ℝ≥0∞)⁻¹) * ∑ τ : Equiv.Perm (Fin k),
        ∫⁻ u in Ioo (0 : ℝ) 1,
          f (randGaussianQuantile (radSumLaw k (fun j ↦ xL j - xR (τ j))) (2 * k : ℕ)
            (∑ j : Fin k, (xL j - xR (τ j))) u) ∂volume := by
  rw [evenDiffLaw_def, lintegral_smul_measure, lintegral_finset_sum_meas, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hm : Measurable (fun u : ℝ ↦
      randGaussianQuantile (radSumLaw k (fun j ↦ xL j - xR (τ j))) (2 * k : ℕ)
        (∑ j : Fin k, (xL j - xR (τ j))) u) :=
    (measurable_randGaussianQuantile _ _).comp (measurable_const.prodMk measurable_id)
  rw [evenDiffLawAt_def, lintegral_map hf hm]

/-- Permuting `xL` and `xR` independently leaves `evenDiffLaw k xL xR` invariant. -/
lemma evenDiffLaw_comp_perm (k : ℕ) (xL xR : Fin k → ℝ)
    (σL σR : Equiv.Perm (Fin k)) :
    evenDiffLaw k (xL ∘ σL) (xR ∘ σR) = evenDiffLaw k xL xR := by
  ext s hs
  simp only [evenDiffLaw_def, smul_apply, measure_finset_sum_apply, smul_eq_mul]
  congr 1
  let e : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) :=
    (Equiv.mulRight σL⁻¹).trans (Equiv.mulLeft σR)
  refine Fintype.sum_equiv e _ _ fun τ ↦ ?_
  have he : e τ = σR * τ * σL⁻¹ := by
    simp [e, mul_assoc]
  have hd_eq : (fun j : Fin k ↦ (xL ∘ σL) j - (xR ∘ σR) (τ j)) =
      (fun j : Fin k ↦ xL j - xR ((e τ) j)) ∘ σL := by
    ext j
    simp [he, Equiv.Perm.mul_apply]
  have hlaw : radSumLaw k (fun j ↦ (xL ∘ σL) j - (xR ∘ σR) (τ j)) =
      radSumLaw k (fun j ↦ xL j - xR ((e τ) j)) := by
    rw [hd_eq]
    exact radSumLaw_comp_perm k _ σL
  have hsum : ∑ j : Fin k, ((xL ∘ σL) j - (xR ∘ σR) (τ j)) =
      ∑ j : Fin k, (xL j - xR ((e τ) j)) := by
    have h1 : ∀ j, (xL ∘ σL) j - (xR ∘ σR) (τ j) =
        ((fun i ↦ xL i - xR ((e τ) i)) ∘ σL) j := fun j ↦ congr_fun hd_eq j
    simp_rw [h1]
    exact Equiv.sum_comp σL (fun i ↦ xL i - xR ((e τ) i))
  rw [evenDiffLawAt_def, evenDiffLawAt_def, hlaw, hsum]

/-- Averaging `evenDiffLawAt` over all `2^k` coordinate-pair sign swaps `swapPerm k τ b` recovers
the exact `gaussianReal 0 (2 * k)` law! -/
lemma evenDiffLawAt_swapPerm_avg {k : ℕ} (_hk : 1 ≤ k) (τ : Equiv.Perm (Fin k))
    (x : Fin (2 * k) → ℝ) :
    (((Fintype.card (Fin k → Bool) : ℝ≥0∞)⁻¹) • ∑ b : Fin k → Bool,
        evenDiffLawAt k (leftVec k (x ∘ swapPerm k τ b))
          (rightVec k (x ∘ swapPerm k τ b)) τ) = gaussianReal 0 (2 * k : ℕ) := by
  set d₀ : Fin k → ℝ := fun j ↦ leftVec k x j - rightVec k x (τ j)
  have hcard : (Fintype.card (Fin k → Bool) : ℝ≥0∞) = (2 ^ k : ℝ≥0∞) := by
    simp
  have hterm (b : Fin k → Bool) :
      evenDiffLawAt k (leftVec k (x ∘ swapPerm k τ b))
          (rightVec k (x ∘ swapPerm k τ b)) τ =
        (volume.restrict (Ioo (0 : ℝ) 1)).map fun u ↦
          randGaussianQuantile (radSumLaw k d₀) (2 * k : ℕ) (radSum k d₀ b) u := by
    rw [evenDiffLawAt_def]
    have hd : (fun j ↦ leftVec k (x ∘ swapPerm k τ b) j -
        rightVec k (x ∘ swapPerm k τ b) (τ j)) = fun j ↦ radSign (b j) * d₀ j := by
      ext j; exact leftVec_sub_rightVec_swapPerm k τ b x j
    rw [hd, radSumLaw_sign_flip, radSum_def]
  simp_rw [hterm]
  ext s hs
  rw [smul_apply, measure_finset_sum_apply, smul_eq_mul, hcard]
  have hmap_eq : gaussianReal 0 (2 * k : ℕ) s =
      ((radSumLaw k d₀).prod (volume.restrict (Ioo (0 : ℝ) 1))).map
        (fun p : ℝ × ℝ ↦ randGaussianQuantile (radSumLaw k d₀) (2 * k : ℕ) p.1 p.2) s := by
    rw [map_randGaussianQuantile (radSumLaw k d₀) (2 * k : ℕ)]
  rw [hmap_eq, Measure.map_apply (measurable_randGaussianQuantile _ _) hs,
    Measure.prod_apply ((measurable_randGaussianQuantile _ _) hs), radSumLaw_def,
    lintegral_map (measurable_measure_prodMk_left ((measurable_randGaussianQuantile _ _) hs))
      (measurable_of_finite _),
    radUnifMeasure_def, lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hmb : Measurable (fun u : ℝ ↦
      randGaussianQuantile (radSumLaw k d₀) (2 * k : ℕ) (radSum k d₀ b) u) :=
    (measurable_randGaussianQuantile _ _).comp (measurable_const.prodMk measurable_id)
  rw [← radUnifMeasure_def, ← radSumLaw_def, Measure.map_apply hmb hs]
  rfl

/-- Variance `2k / (2k + 1)` of the odd-step Gaussian bridge increment. -/
noncomputable def oddBridgeVar (k : ℕ) : ℝ≥0 :=
  ⟨(2 * k : ℝ) / (2 * k + 1 : ℝ), by positivity⟩

lemma coe_oddBridgeVar (k : ℕ) : (oddBridgeVar k : ℝ) = (2 * k : ℝ) / (2 * k + 1 : ℝ) := rfl

/-- Strong-recursive Stage 1 zero-sum bridge kernel `boundedTreeBridgeKernel n x` on `Fin n → ℝ`. -/
noncomputable def boundedTreeBridgeKernel (n : ℕ) (x : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  if hn : n ≤ 1 then
    Measure.dirac (fun _ ↦ 0)
  else if hpar : n % 2 = 0 then
    let k := n / 2
    have hk_eq : 2 * k = n := by omega
    have hk_lt : k < n := by omega
    let x' : Fin (2 * k) → ℝ := x ∘ Fin.cast hk_eq
    let μL := boundedTreeBridgeKernel k (leftVec k x')
    let μR := boundedTreeBridgeKernel k (rightVec k x')
    let μV := evenDiffLaw k (leftVec k x') (rightVec k x')
    (((μL.prod μR).prod μV).map (combineEven k)).map (fun z ↦ z ∘ Fin.cast hk_eq.symm)
  else
    let k := n / 2
    have hk_eq : 2 * k + 1 = n := by omega
    have h2k_lt : 2 * k < n := by omega
    let x' : Fin (2 * k + 1) → ℝ := x ∘ Fin.cast hk_eq
    let μI := boundedTreeBridgeKernel (2 * k) (initVec k x')
    let μG := gaussianReal 0 (oddBridgeVar k)
    ((μI.prod μG).map (combineOdd k)).map (fun z ↦ z ∘ Fin.cast hk_eq.symm)
termination_by n

@[simp]
lemma boundedTreeBridgeKernel_zero (x : Fin 0 → ℝ) :
    boundedTreeBridgeKernel 0 x = Measure.dirac (fun _ ↦ 0) := by
  rw [boundedTreeBridgeKernel]; simp

@[simp]
lemma boundedTreeBridgeKernel_one (x : Fin 1 → ℝ) :
    boundedTreeBridgeKernel 1 x = Measure.dirac (fun _ ↦ 0) := by
  rw [boundedTreeBridgeKernel]; simp

lemma boundedTreeBridgeKernel_even {k : ℕ} (hk : 1 ≤ k) (x : Fin (2 * k) → ℝ) :
    boundedTreeBridgeKernel (2 * k) x =
      (((boundedTreeBridgeKernel k (leftVec k x)).prod
          (boundedTreeBridgeKernel k (rightVec k x))).prod
        (evenDiffLaw k (leftVec k x) (rightVec k x))).map (combineEven k) := by
  rw [boundedTreeBridgeKernel]
  have h1 : ¬ (2 * k ≤ 1) := by omega
  have h2 : (2 * k) % 2 = 0 := by omega
  simp only [h1, h2, dite_false, dite_true]
  have hdiv : (2 * k) / 2 = k := by omega
  have heq_f : ∀ (k' : ℕ) (hk' : k' = k) (hk_eq : 2 * k' = 2 * k),
      ((((boundedTreeBridgeKernel k' (leftVec k' (x ∘ Fin.cast hk_eq))).prod
          (boundedTreeBridgeKernel k' (rightVec k' (x ∘ Fin.cast hk_eq)))).prod
        (evenDiffLaw k' (leftVec k' (x ∘ Fin.cast hk_eq))
          (rightVec k' (x ∘ Fin.cast hk_eq)))).map (combineEven k')).map
        (fun z ↦ z ∘ Fin.cast hk_eq.symm) =
      (((boundedTreeBridgeKernel k (leftVec k x)).prod
          (boundedTreeBridgeKernel k (rightVec k x))).prod
        (evenDiffLaw k (leftVec k x) (rightVec k x))).map (combineEven k) := by
    intro k' hk' hk_eq
    subst hk'
    have hsub : (fun z : Fin (2 * k') → ℝ ↦ z ∘ Fin.cast hk_eq.symm) = id := by ext z i; rfl
    have hx : x ∘ Fin.cast hk_eq = x := by ext i; rfl
    rw [hsub, Measure.map_id, hx]
  exact heq_f ((2 * k) / 2) hdiv (by omega)

lemma boundedTreeBridgeKernel_odd {k : ℕ} (hk : 1 ≤ k) (x : Fin (2 * k + 1) → ℝ) :
    boundedTreeBridgeKernel (2 * k + 1) x =
      ((boundedTreeBridgeKernel (2 * k) (initVec k x)).prod
        (gaussianReal 0 (oddBridgeVar k))).map
        (combineOdd k) := by
  rw [boundedTreeBridgeKernel]
  have h1 : ¬ (2 * k + 1 ≤ 1) := by omega
  have h2 : ¬ ((2 * k + 1) % 2 = 0) := by omega
  simp only [h1, h2, dite_false]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have heq_f : ∀ (k' : ℕ) (hk' : k' = k) (hk_eq : 2 * k' + 1 = 2 * k + 1),
      (((boundedTreeBridgeKernel (2 * k') (initVec k' (x ∘ Fin.cast hk_eq))).prod
        (gaussianReal 0 (oddBridgeVar k'))).map
          (combineOdd k')).map (fun z ↦ z ∘ Fin.cast hk_eq.symm) =
      ((boundedTreeBridgeKernel (2 * k) (initVec k x)).prod
        (gaussianReal 0 (oddBridgeVar k))).map
        (combineOdd k) := by
    intro k' hk' hk_eq
    subst hk'
    have hsub : (fun z : Fin (2 * k' + 1) → ℝ ↦ z ∘ Fin.cast hk_eq.symm) = id := by ext z i; rfl
    have hx : x ∘ Fin.cast hk_eq = x := by ext i; rfl
    rw [hsub, Measure.map_id, hx]
  exact heq_f ((2 * k + 1) / 2) hdiv (by omega)

instance isProbabilityMeasure_boundedTreeBridgeKernel :
    ∀ (n : ℕ) (x : Fin n → ℝ), IsProbabilityMeasure (boundedTreeBridgeKernel n x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x
    by_cases hn1 : n ≤ 1
    · interval_cases n
      · rw [boundedTreeBridgeKernel_zero]; infer_instance
      · rw [boundedTreeBridgeKernel_one]; infer_instance
    · by_cases hpar : n % 2 = 0
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
        have hk : 1 ≤ k := by omega
        rw [boundedTreeBridgeKernel_even hk]
        have := ih k (by omega) (leftVec k x)
        have := ih k (by omega) (rightVec k x)
        exact (Measure.isProbabilityMeasure_map_iff
          (measurable_combineEven k).aemeasurable).mpr inferInstance
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
        have hk : 1 ≤ k := by omega
        rw [boundedTreeBridgeKernel_odd hk]
        have := ih (2 * k) (by omega) (initVec k x)
        exact (Measure.isProbabilityMeasure_map_iff
          (measurable_combineOdd k).aemeasurable).mpr inferInstance

lemma measurable_boundedTreeBridgeKernel :
    ∀ (n : ℕ), Measurable (boundedTreeBridgeKernel n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n ≤ 1
    · interval_cases n
      · have : boundedTreeBridgeKernel 0 = fun _ ↦ Measure.dirac (fun _ ↦ 0) :=
          funext boundedTreeBridgeKernel_zero
        rw [this]; exact measurable_const
      · have : boundedTreeBridgeKernel 1 = fun _ ↦ Measure.dirac (fun _ ↦ 0) :=
          funext boundedTreeBridgeKernel_one
        rw [this]; exact measurable_const
    · by_cases hpar : n % 2 = 0
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
        have hk : 1 ≤ k := by omega
        have hf : boundedTreeBridgeKernel (2 * k) = fun x ↦
            (((boundedTreeBridgeKernel k (leftVec k x)).prod
                (boundedTreeBridgeKernel k (rightVec k x))).prod
              (evenDiffLaw k (leftVec k x) (rightVec k x))).map (combineEven k) :=
          funext (boundedTreeBridgeKernel_even hk)
        rw [hf]
        have hL : Measurable (fun x : Fin (2 * k) → ℝ ↦ boundedTreeBridgeKernel k (leftVec k x)) :=
          (ih k (by omega)).comp (measurable_leftVec k)
        have hR : Measurable (fun x : Fin (2 * k) → ℝ ↦ boundedTreeBridgeKernel k (rightVec k x)) :=
          (ih k (by omega)).comp (measurable_rightVec k)
        have hV : Measurable (fun x : Fin (2 * k) → ℝ ↦
            evenDiffLaw k (leftVec k x) (rightVec k x)) := by
          have hpair : Measurable (fun x : Fin (2 * k) → ℝ ↦ (leftVec k x, rightVec k x)) :=
            (measurable_leftVec k).prodMk (measurable_rightVec k)
          have hcomp : Measurable ((fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ evenDiffLaw k p.1 p.2) ∘
              (fun x : Fin (2 * k) → ℝ ↦ (leftVec k x, rightVec k x))) :=
            (measurable_evenDiffLaw k).comp hpair
          have heq : (fun x : Fin (2 * k) → ℝ ↦ evenDiffLaw k (leftVec k x) (rightVec k x)) =
              (fun p : (Fin k → ℝ) × (Fin k → ℝ) ↦ evenDiffLaw k p.1 p.2) ∘
                (fun x : Fin (2 * k) → ℝ ↦ (leftVec k x, rightVec k x)) :=
            funext fun _ ↦ rfl
          rwa [heq]
        have hprod := measurable_measure_prod (measurable_measure_prod hL hR) hV
        exact (Measure.measurable_map _ (measurable_combineEven k)).comp hprod
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
        have hk : 1 ≤ k := by omega
        have hf : boundedTreeBridgeKernel (2 * k + 1) = fun x ↦
            ((boundedTreeBridgeKernel (2 * k) (initVec k x)).prod
              (gaussianReal 0 (oddBridgeVar k))).map
              (combineOdd k) :=
          funext (boundedTreeBridgeKernel_odd hk)
        rw [hf]
        have hI : Measurable (fun x : Fin (2 * k + 1) → ℝ ↦
            boundedTreeBridgeKernel (2 * k) (initVec k x)) :=
          (ih (2 * k) (by omega)).comp (measurable_initVec k)
        have hprod := measurable_measure_prod hI
          (measurable_const (a := gaussianReal 0 (oddBridgeVar k)))
        exact (Measure.measurable_map _ (measurable_combineOdd k)).comp hprod

private lemma sum_combineOdd {k : ℕ} (hk : 1 ≤ k) (zI : Fin (2 * k) → ℝ) (ζ : ℝ)
    (hsum : ∑ i : Fin (2 * k), zI i = 0) :
    ∑ i : Fin (2 * k + 1), combineOdd k (zI, ζ) i = 0 := by
  rw [Fin.sum_univ_castSucc]
  have h2k : (2 * k : ℝ) ≠ 0 := by positivity
  have hinit : ∑ i : Fin (2 * k), combineOdd k (zI, ζ) i.castSucc =
      (∑ i : Fin (2 * k), zI i) + ζ := by
    have hpt (i : Fin (2 * k)) :
        combineOdd k (zI, ζ) i.castSucc = zI i + ((2 * k : ℝ)⁻¹) * ζ :=
      combineOdd_lt hk (zI, ζ) i.isLt
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc]
    have hmul : ((2 * k : ℕ) : ℝ) * (2 * k : ℝ)⁻¹ = 1 := by
      push_cast; exact mul_inv_cancel₀ h2k
    rw [hmul, one_mul]
  have hlast : combineOdd k (zI, ζ) (Fin.last (2 * k)) = -ζ := combineOdd_last hk (zI, ζ)
  rw [hinit, hlast, hsum]; ring

private lemma sum_combineEven {k : ℕ} (hk : 1 ≤ k) (zL zR : Fin k → ℝ) (v : ℝ)
    (hL : ∑ i : Fin k, zL i = 0) (hR : ∑ i : Fin k, zR i = 0) :
    ∑ i : Fin (2 * k), combineEven k ((zL, zR), v) i = 0 := by
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  have hsplit : ∑ i : Fin (2 * k), combineEven k ((zL, zR), v) i =
      (∑ j : Fin k, combineEven k ((zL, zR), v) ⟨j.1, by omega⟩) +
      (∑ j : Fin k, combineEven k ((zL, zR), v) ⟨k + j.1, by omega⟩) := by
    rw [← Equiv.sum_comp (finCongr (by omega : k + k = 2 * k)), Fin.sum_univ_add]
    congr 1
  have hsumL : ∑ j : Fin k, combineEven k ((zL, zR), v) ⟨j.1, by omega⟩ =
      (∑ j : Fin k, zL j) + v / 2 := by
    have hpt (j : Fin k) :
        combineEven k ((zL, zR), v) ⟨j.1, by omega⟩ = zL j + ((2 * k : ℝ)⁻¹) * v :=
      combineEven_lt ((zL, zR), v) j.isLt
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    congr 1; field_simp [hk_ne]
  have hsumR : ∑ j : Fin k, combineEven k ((zL, zR), v) ⟨k + j.1, by omega⟩ =
      (∑ j : Fin k, zR j) - v / 2 := by
    have hpt (j : Fin k) :
        combineEven k ((zL, zR), v) ⟨k + j.1, by omega⟩ = zR j - ((2 * k : ℝ)⁻¹) * v := by
      have hj : j.1 < k := j.isLt
      have hge : ¬ (k + j.1 < k) := by omega
      have h1 := combineEven_ge ((zL, zR), v) (i := ⟨k + j.1, by omega⟩) hge
      have hfin : (⟨k + j.1 - k, by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
      simpa [hfin] using h1
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    congr 1; field_simp [hk_ne]
  rw [hsplit, hsumL, hsumR, hL, hR]; ring

/-- Every sample from `boundedTreeBridgeKernel n x` has zero coordinate sum almost surely. -/
lemma boundedTreeBridgeKernel_sum_zero_ae :
    ∀ (n : ℕ) (x : Fin n → ℝ), ∀ᵐ z ∂(boundedTreeBridgeKernel n x), ∑ i : Fin n, z i = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x
    by_cases hn1 : n ≤ 1
    · interval_cases n
      · rw [boundedTreeBridgeKernel_zero, ae_dirac_iff (by simp)]; simp
      · have hm1 : MeasurableSet {z : Fin 1 → ℝ | ∑ i : Fin 1, z i = 0} :=
          measurableSet_eq_fun (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
            measurable_const
        rw [boundedTreeBridgeKernel_one, ae_dirac_iff hm1]; simp
    · by_cases hpar : n % 2 = 0
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
        have hk : 1 ≤ k := by omega
        rw [boundedTreeBridgeKernel_even hk]
        refine ae_map_iff (measurable_combineEven k).aemeasurable
          (measurableSet_eq_fun (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
            measurable_const) |>.mpr ?_
        have hL := ih k (by omega) (leftVec k x)
        have hR := ih k (by omega) (rightVec k x)
        have hm1 : MeasurableSet {p : (Fin k → ℝ) × (Fin k → ℝ) |
            ∑ i, p.1 i = 0 ∧ ∑ i, p.2 i = 0} :=
          (measurableSet_eq_fun
            (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst)
            measurable_const).inter
          (measurableSet_eq_fun
            (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd)
            measurable_const)
        have hprodLR : ∀ᵐ p : (Fin k → ℝ) × (Fin k → ℝ)
            ∂((boundedTreeBridgeKernel k (leftVec k x)).prod
              (boundedTreeBridgeKernel k (rightVec k x))),
            ∑ i, p.1 i = 0 ∧ ∑ i, p.2 i = 0 :=
          (Measure.ae_prod_iff_ae_ae hm1).mpr
            (by filter_upwards [hL] with zL hzL; filter_upwards [hR] with zR hzR; exact ⟨hzL, hzR⟩)
        have hm2 : MeasurableSet {q : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ |
            ∑ i, q.1.1 i = 0 ∧ ∑ i, q.1.2 i = 0} := measurable_fst hm1
        have hprod : ∀ᵐ q : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ
            ∂(((boundedTreeBridgeKernel k (leftVec k x)).prod
              (boundedTreeBridgeKernel k (rightVec k x))).prod
              (evenDiffLaw k (leftVec k x) (rightVec k x))),
            ∑ i, q.1.1 i = 0 ∧ ∑ i, q.1.2 i = 0 :=
          (Measure.ae_prod_iff_ae_ae hm2).mpr
            (by filter_upwards [hprodLR] with p hp; exact ae_of_all _ fun _ ↦ hp)
        filter_upwards [hprod] with q ⟨h1, h2⟩
        exact sum_combineEven hk q.1.1 q.1.2 q.2 h1 h2
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
        have hk : 1 ≤ k := by omega
        rw [boundedTreeBridgeKernel_odd hk]
        refine ae_map_iff (measurable_combineOdd k).aemeasurable
          (measurableSet_eq_fun (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
            measurable_const) |>.mpr ?_
        have hI := ih (2 * k) (by omega) (initVec k x)
        have hm : MeasurableSet {q : (Fin (2 * k) → ℝ) × ℝ | ∑ i, q.1 i = 0} :=
          measurableSet_eq_fun
            (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst)
            measurable_const
        have hprod : ∀ᵐ q : (Fin (2 * k) → ℝ) × ℝ
            ∂((boundedTreeBridgeKernel (2 * k) (initVec k x)).prod
              (gaussianReal 0 (oddBridgeVar k))),
            ∑ i, q.1 i = 0 :=
          (Measure.ae_prod_iff_ae_ae hm).mpr
            (by filter_upwards [hI] with zI hzI; exact ae_of_all _ fun _ ↦ hzI)
        filter_upwards [hprod] with q hq
        exact sum_combineOdd hk q.1 q.2 hq

private lemma gaussBridge_one_eq_dirac :
    gaussBridge 1 = Measure.dirac (fun _ : Fin 1 ↦ (0 : ℝ)) := by
  have hconst : centerVec 1 = fun _ : Fin 1 → ℝ ↦ fun _ : Fin 1 ↦ (0 : ℝ) := by
    ext g i
    rw [centerVec_apply, Fin.sum_univ_one]
    have hi : i = 0 := Fin.eq_zero i
    subst hi; simp
  rw [gaussBridge_def, hconst, Measure.map_const, measure_univ, one_smul]

private lemma measure_finset_sum_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ι : Type*} (s : Finset ι) (μ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  ext t ht
  simp only [Measure.map_apply hf ht, measure_finset_sum_apply]

private lemma measure_prod_finset_sum_left {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) (ν : Measure β) [SFinite ν] :
    (∑ i ∈ s, μ i).prod ν = ∑ i ∈ s, (μ i).prod ν := by
  ext t ht
  simp only [Measure.prod_apply ht, measure_finset_sum_apply, lintegral_finset_sum_meas]

private lemma sFinite_add {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    [SFinite μ] [SFinite ν] : SFinite (μ + ν) := inferInstance

private lemma sFinite_finset_sum {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) [∀ i, SFinite (ν i)] :
    SFinite (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; infer_instance
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact @sFinite_add _ _ (ν a) (∑ i ∈ s, ν i) inferInstance ih

private lemma measure_prod_add_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν₁ ν₂ : Measure β) [SFinite ν₁] [SFinite ν₂] :
    μ.prod (ν₁ + ν₂) = μ.prod ν₁ + μ.prod ν₂ := by
  ext t ht
  simp only [Measure.prod_apply ht, add_apply]
  exact lintegral_add_left (measurable_measure_prodMk_left (ν := ν₁) ht) _

private lemma measure_prod_finset_sum_right {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (s : Finset ι) (ν : ι → Measure β) [∀ i, SFinite (ν i)] :
    μ.prod (∑ i ∈ s, ν i) = ∑ i ∈ s, μ.prod (ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,
      @measure_prod_add_right _ _ _ _ μ (ν a) (∑ i ∈ s, ν i) inferInstance
        (sFinite_finset_sum s ν),
      ih, Finset.sum_insert ha]

private lemma measure_prod_smul_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) (μ : Measure α) (ν : Measure β) [SFinite ν] :
    (c • μ).prod ν = c • (μ.prod ν) := by
  ext t ht
  simp only [Measure.prod_apply ht, smul_apply, lintegral_smul_measure]

private lemma measure_prod_smul_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (c : ℝ≥0∞) (ν : Measure β) [SFinite ν] :
    μ.prod (c • ν) = c • (μ.prod ν) := by
  ext t ht
  simp only [Measure.prod_apply ht, smul_apply, smul_eq_mul]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left ht)]

private lemma avg_const_measure {α ι : Type*} [MeasurableSpace α] [Fintype ι] [Nonempty ι]
    (μ : Measure α) :
    ((Fintype.card ι : ℝ≥0∞)⁻¹) • (∑ _a : ι, μ) = μ := by
  ext s _
  simp only [smul_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _), one_mul]

/-- **Exact permutation-average bridge identity**: for EVERY `n ≥ 1` and EVERY deterministic vector
`x : Fin n → ℝ`, the uniform `S_n`-average of `boundedTreeBridgeKernel n (x ∘ σ)` is identically
equal to `gaussBridge n`. -/
theorem boundedTreeBridgeKernel_perm_avg :
    ∀ {n : ℕ}, 1 ≤ n → ∀ (x : Fin n → ℝ),
      ((Nat.factorial n : ℝ≥0∞)⁻¹) • ∑ σ : Equiv.Perm (Fin n),
          boundedTreeBridgeKernel n (x ∘ σ) = gaussBridge n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn x
    by_cases hn1 : n ≤ 1
    · have hne : n = 1 := by omega
      subst hne
      simp only [boundedTreeBridgeKernel_one, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
      have hcard : Fintype.card (Equiv.Perm (Fin 1)) = 1 := by simp
      have hsum : (∑ _σ : Equiv.Perm (Fin 1), Measure.dirac (fun _ : Fin 1 ↦ (0 : ℝ))) =
          Measure.dirac (fun _ : Fin 1 ↦ (0 : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, hcard, one_nsmul]
      rw [hsum, gaussBridge_one_eq_dirac]
    · by_cases hpar : n % 2 = 0
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
        have hk : 1 ≤ k := by omega
        -- Step A: average over `embedLR k` to replace both child bridges by `gaussBridge k`
        rw [perm_avg_eq_double_avg (boundedTreeBridgeKernel (2 * k)) x (embedLR k)]
        have hstepA (y : Fin (2 * k) → ℝ) :
            ((Fintype.card (Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) : ℝ≥0∞)⁻¹) •
              ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
                boundedTreeBridgeKernel (2 * k) (y ∘ embedLR k p) =
              (((gaussBridge k).prod (gaussBridge k)).prod
                (evenDiffLaw k (leftVec k y) (rightVec k y))).map (combineEven k) := by
          have hcard : (Fintype.card (Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) : ℝ≥0∞)⁻¹ =
              ((Nat.factorial k : ℝ≥0∞)⁻¹) * ((Nat.factorial k : ℝ≥0∞)⁻¹) := by
            rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Nat.cast_mul,
              ENNReal.mul_inv (Or.inl (by exact_mod_cast Nat.factorial_ne_zero k))
                (Or.inl (ENNReal.natCast_ne_top _))]
          have hterm (p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k)) :
              boundedTreeBridgeKernel (2 * k) (y ∘ embedLR k p) =
                (((boundedTreeBridgeKernel k (leftVec k y ∘ p.1)).prod
                    (boundedTreeBridgeKernel k (rightVec k y ∘ p.2))).prod
                  (evenDiffLaw k (leftVec k y) (rightVec k y))).map (combineEven k) := by
            rw [boundedTreeBridgeKernel_even hk, leftVec_comp_embedLR, rightVec_comp_embedLR,
              evenDiffLaw_comp_perm]
          simp_rw [hterm]
          rw [← measure_finset_sum_map _ _ (measurable_combineEven k),
            ← measure_smul_map _ _ (measurable_combineEven k),
            ← measure_prod_finset_sum_left, ← measure_prod_smul_left]
          congr 1; congr 1
          rw [Fintype.sum_prod_type]
          simp_rw [← measure_prod_finset_sum_right]
          rw [← measure_prod_finset_sum_left, hcard, mul_smul, ← measure_prod_smul_left,
            ← measure_prod_smul_right, ih k (by omega) hk (leftVec k y),
            ih k (by omega) hk (rightVec k y)]
        simp_rw [hstepA]
        -- Step B: pull `combineEven k` and child bridges outside the `σ`-sum
        rw [← measure_finset_sum_map _ _ (measurable_combineEven k),
          ← measure_smul_map _ _ (measurable_combineEven k),
          ← measure_prod_finset_sum_right, ← measure_prod_smul_right]
        have hV_avg : ((Nat.factorial (2 * k) : ℝ≥0∞)⁻¹) •
            ∑ σ : Equiv.Perm (Fin (2 * k)),
              evenDiffLaw k (leftVec k (x ∘ σ)) (rightVec k (x ∘ σ)) =
            gaussianReal 0 (2 * k : ℕ) := by
          have hswap : ((Nat.factorial (2 * k) : ℝ≥0∞)⁻¹) •
              ∑ σ : Equiv.Perm (Fin (2 * k)),
                evenDiffLaw k (leftVec k (x ∘ σ)) (rightVec k (x ∘ σ)) =
              ((Nat.factorial k : ℝ≥0∞)⁻¹) • ∑ τ : Equiv.Perm (Fin k),
                ((Nat.factorial (2 * k) : ℝ≥0∞)⁻¹) • ∑ σ : Equiv.Perm (Fin (2 * k)),
                  evenDiffLawAt k (leftVec k (x ∘ σ)) (rightVec k (x ∘ σ)) τ := by
            ext s _
            simp only [evenDiffLaw_def, smul_apply, measure_finset_sum_apply, smul_eq_mul]
            rw [← Finset.mul_sum, Finset.sum_comm]
            simp_rw [← Finset.mul_sum]
            rw [← mul_assoc, mul_comm ((Nat.factorial (2 * k) : ℝ≥0∞)⁻¹), mul_assoc]
          rw [hswap]
          have hinner (τ : Equiv.Perm (Fin k)) :
              ((Nat.factorial (2 * k) : ℝ≥0∞)⁻¹) • ∑ σ : Equiv.Perm (Fin (2 * k)),
                evenDiffLawAt k (leftVec k (x ∘ σ)) (rightVec k (x ∘ σ)) τ =
              gaussianReal 0 (2 * k : ℕ) := by
            rw [perm_avg_eq_double_avg
              (fun y ↦ evenDiffLawAt k (leftVec k y) (rightVec k y) τ) x (swapPerm k τ)]
            simp_rw [evenDiffLawAt_swapPerm_avg hk τ]
            have hcard : (Nat.factorial (2 * k) : ℝ≥0∞) =
                (Fintype.card (Equiv.Perm (Fin (2 * k))) : ℝ≥0∞) := by
              simp [Fintype.card_perm, Fintype.card_fin]
            rw [hcard]
            exact avg_const_measure _
          simp_rw [hinner]
          have hcard : (Nat.factorial k : ℝ≥0∞) = (Fintype.card (Equiv.Perm (Fin k)) : ℝ≥0∞) := by
            simp [Fintype.card_perm, Fintype.card_fin]
          rw [hcard]
          exact avg_const_measure _
        rw [hV_avg]
        exact map_combineEven_gaussBridge hk
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
        have hk : 1 ≤ k := by omega
        rw [perm_avg_eq_double_avg (boundedTreeBridgeKernel (2 * k + 1)) x (embedLeft k)]
        have hstep (y : Fin (2 * k + 1) → ℝ) :
            ((Fintype.card (Equiv.Perm (Fin (2 * k))) : ℝ≥0∞)⁻¹) •
              ∑ τ : Equiv.Perm (Fin (2 * k)),
                boundedTreeBridgeKernel (2 * k + 1) (y ∘ embedLeft k τ) =
              gaussBridge (2 * k + 1) := by
          have hterm (τ : Equiv.Perm (Fin (2 * k))) :
              boundedTreeBridgeKernel (2 * k + 1) (y ∘ embedLeft k τ) =
                ((boundedTreeBridgeKernel (2 * k) (initVec k y ∘ τ)).prod
                  (gaussianReal 0 (oddBridgeVar k))).map
                  (combineOdd k) := by
            rw [boundedTreeBridgeKernel_odd hk, initVec_comp_embedLeft]
          simp_rw [hterm]
          rw [← measure_finset_sum_map _ _ (measurable_combineOdd k),
            ← measure_smul_map _ _ (measurable_combineOdd k),
            ← measure_prod_finset_sum_left, ← measure_prod_smul_left]
          have hcard : (Fintype.card (Equiv.Perm (Fin (2 * k))) : ℝ≥0∞) =
              (Nat.factorial (2 * k) : ℝ≥0∞) := by
            simp [Fintype.card_perm, Fintype.card_fin]
          rw [hcard, ih (2 * k) (by omega) (by omega) (initVec k y)]
          exact map_combineOdd_gaussBridge hk
        simp_rw [hstep]
        have hcard : (Nat.factorial (2 * k + 1) : ℝ≥0∞) =
            (Fintype.card (Equiv.Perm (Fin (2 * k + 1))) : ℝ≥0∞) := by
          simp [Fintype.card_perm, Fintype.card_fin]
        rw [hcard]
        exact avg_const_measure _

end BridgeKernel

/-! ### Section 3: Root Recombination (`boundedTreeKernel`), Marginal, and Endpoint Bound -/

section TreeKernel

/-- Randomized 1D Gaussian quantile root law for `kmtSumLaw ν n` evaluated at `∑ i, x i`. -/
noncomputable def rootQuantileLaw (ν : Measure ℝ) (n : ℕ) (x : Fin n → ℝ) : Measure ℝ :=
  (volume.restrict (Ioo (0 : ℝ) 1)).map fun u ↦
    randGaussianQuantile (kmtSumLaw ν n) (n : ℝ≥0) (∑ i : Fin n, x i) u

lemma rootQuantileLaw_def (ν : Measure ℝ) (n : ℕ) (x : Fin n → ℝ) :
    rootQuantileLaw ν n x =
      (volume.restrict (Ioo (0 : ℝ) 1)).map fun u ↦
        randGaussianQuantile (kmtSumLaw ν n) (n : ℝ≥0) (∑ i : Fin n, x i) u := rfl

instance isProbabilityMeasure_rootQuantileLaw (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (n : ℕ) (x : Fin n → ℝ) : IsProbabilityMeasure (rootQuantileLaw ν n x) := by
  rw [rootQuantileLaw_def]
  have hu : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := by
    constructor; simp [Real.volume_Ioo]
  have hm : Measurable (fun u : ℝ ↦
      randGaussianQuantile (kmtSumLaw ν n) (n : ℝ≥0) (∑ i : Fin n, x i) u) :=
    (measurable_randGaussianQuantile _ _).comp (measurable_const.prodMk measurable_id)
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hu

lemma measurable_rootQuantileLaw (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    Measurable (rootQuantileLaw ν n) := by
  let F : (Fin n → ℝ) × ℝ → ℝ := fun q ↦
    randGaussianQuantile (kmtSumLaw ν n) (n : ℝ≥0) (∑ i : Fin n, q.1 i) q.2
  have hjoint : Measurable F := by
    have hsum : Measurable (fun q : (Fin n → ℝ) × ℝ ↦ ∑ i : Fin n, q.1 i) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst
    have harg : Measurable (fun q : (Fin n → ℝ) × ℝ ↦ (∑ i : Fin n, q.1 i, q.2)) :=
      hsum.prodMk measurable_snd
    have hcomp : Measurable ((fun p : ℝ × ℝ ↦
          randGaussianQuantile (kmtSumLaw ν n) (n : ℝ≥0) p.1 p.2) ∘
        (fun q : (Fin n → ℝ) × ℝ ↦ (∑ i : Fin n, q.1 i, q.2))) :=
      (measurable_randGaussianQuantile (kmtSumLaw ν n) (n : ℝ≥0)).comp harg
    have hFeq : F = (fun p : ℝ × ℝ ↦
          randGaussianQuantile (kmtSumLaw ν n) (n : ℝ≥0) p.1 p.2) ∘
        (fun q : (Fin n → ℝ) × ℝ ↦ (∑ i : Fin n, q.1 i, q.2)) :=
      funext fun _ ↦ rfl
    rwa [hFeq]
  have heq : rootQuantileLaw ν n =
      fun x ↦ (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u ↦ F (x, u)) :=
    funext fun _ ↦ rfl
  rw [heq]
  exact measurable_map_of_prod (volume.restrict (Ioo (0 : ℝ) 1)) F hjoint

/-- Complete Stage 1 Markov kernel coupling `x : Fin n → ℝ` to a standard Gaussian vector
`w : Fin n → ℝ` via `boundedTreeBridgeKernel n x` plus `rootQuantileLaw ν n x`. -/
noncomputable def boundedTreeKernel (ν : Measure ℝ) (n : ℕ) (x : Fin n → ℝ) :
    Measure (Fin n → ℝ) :=
  ((boundedTreeBridgeKernel n x).prod (rootQuantileLaw ν n x)).map (addRootVec n)

lemma boundedTreeKernel_def (ν : Measure ℝ) (n : ℕ) (x : Fin n → ℝ) :
    boundedTreeKernel ν n x =
      ((boundedTreeBridgeKernel n x).prod (rootQuantileLaw ν n x)).map (addRootVec n) := rfl

instance isProbabilityMeasure_boundedTreeKernel (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (n : ℕ) (x : Fin n → ℝ) : IsProbabilityMeasure (boundedTreeKernel ν n x) := by
  rw [boundedTreeKernel_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_addRootVec n).aemeasurable).mpr inferInstance

lemma measurable_boundedTreeKernel (ν : Measure ℝ) [IsProbabilityMeasure ν] (n : ℕ) :
    Measurable (boundedTreeKernel ν n) := by
  have hf : boundedTreeKernel ν n = fun x ↦
      ((boundedTreeBridgeKernel n x).prod (rootQuantileLaw ν n x)).map (addRootVec n) :=
    funext fun _ ↦ rfl
  rw [hf]
  exact (Measure.measurable_map _ (measurable_addRootVec n)).comp
    (measurable_measure_prod (measurable_boundedTreeBridgeKernel n)
      (measurable_rootQuantileLaw ν n))

/-- The marginal law of `boundedTreeKernel ν n` under `Measure.pi (fun _ : Fin n ↦ ν)` is
identically `stdGaussPi n` for every `n ≥ 1`. -/
theorem boundedTreeKernel_marginal_eq_stdGaussPi {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 1 ≤ n) :
    (Measure.pi fun _ : Fin n ↦ ν).bind (boundedTreeKernel ν n) = stdGaussPi n := by
  have havg_bind :
      (Measure.pi fun _ : Fin n ↦ ν).bind (boundedTreeKernel ν n) =
        (Measure.pi fun _ : Fin n ↦ ν).bind
          (fun x ↦ ((gaussBridge n).prod (rootQuantileLaw ν n x)).map (addRootVec n)) := by
    ext s hs
    rw [Measure.bind_apply hs (measurable_boundedTreeKernel ν n).aemeasurable]
    have hmeas_rhs : Measurable (fun x : Fin n → ℝ ↦
        ((gaussBridge n).prod (rootQuantileLaw ν n x)).map (addRootVec n)) :=
      (Measure.measurable_map _ (measurable_addRootVec n)).comp
        (measurable_measure_prod measurable_const (measurable_rootQuantileLaw ν n))
    rw [Measure.bind_apply hs hmeas_rhs.aemeasurable]
    have hperm_eq (σ : Equiv.Perm (Fin n)) :
        ∫⁻ x, boundedTreeKernel ν n x s ∂(Measure.pi fun _ : Fin n ↦ ν) =
          ∫⁻ x, boundedTreeKernel ν n (x ∘ σ) s ∂(Measure.pi fun _ : Fin n ↦ ν) := by
      have hmp := measurePreserving_comp_perm (ν := ν) n σ
      have hcomp_meas : Measurable (fun x : Fin n → ℝ ↦ x ∘ σ) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i)
      conv_lhs => rw [← hmp.map_eq]
      exact lintegral_map ((Measure.measurable_coe hs).comp
        (measurable_boundedTreeKernel ν n)) hcomp_meas
    have hcard0 : (Nat.factorial n : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hcardT : (Nat.factorial n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    calc ∫⁻ x, boundedTreeKernel ν n x s ∂(Measure.pi fun _ : Fin n ↦ ν)
        = ((Nat.factorial n : ℝ≥0∞)⁻¹) * ∑ σ : Equiv.Perm (Fin n),
            ∫⁻ x, boundedTreeKernel ν n (x ∘ σ) s ∂(Measure.pi fun _ : Fin n ↦ ν) := by
          simp_rw [← hperm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
            Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hcard0 hcardT,
            one_mul]
      _ = ∫⁻ x, (((Nat.factorial n : ℝ≥0∞)⁻¹) • ∑ σ : Equiv.Perm (Fin n),
            boundedTreeKernel ν n (x ∘ σ)) s ∂(Measure.pi fun _ : Fin n ↦ ν) := by
          have hm_sig (σ : Equiv.Perm (Fin n)) :
              Measurable (fun x : Fin n → ℝ ↦ boundedTreeKernel ν n (x ∘ σ) s) :=
            ((Measure.measurable_coe hs).comp (measurable_boundedTreeKernel ν n)).comp
              (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i))
          rw [← lintegral_finset_sum_fun _ _ _ fun σ _ ↦ hm_sig σ,
            ← lintegral_const_mul _ (Finset.measurable_sum _ fun σ _ ↦ hm_sig σ)]
          refine lintegral_congr fun x ↦ ?_
          simp [smul_apply]
      _ = ∫⁻ x, (((gaussBridge n).prod (rootQuantileLaw ν n x)).map (addRootVec n)) s
            ∂(Measure.pi fun _ : Fin n ↦ ν) := by
          refine lintegral_congr fun x ↦ ?_
          congr 1
          have hroot_inv (σ : Equiv.Perm (Fin n)) :
              rootQuantileLaw ν n (x ∘ σ) = rootQuantileLaw ν n x := by
            rw [rootQuantileLaw_def, rootQuantileLaw_def]
            simp only [Function.comp_apply, Equiv.sum_comp]
          have hterm (σ : Equiv.Perm (Fin n)) :
              boundedTreeKernel ν n (x ∘ σ) =
                ((boundedTreeBridgeKernel n (x ∘ σ)).prod (rootQuantileLaw ν n x)).map
                  (addRootVec n) := by
            rw [boundedTreeKernel_def, hroot_inv]
          simp_rw [hterm]
          rw [← measure_finset_sum_map _ _ (measurable_addRootVec n),
            ← measure_smul_map _ _ (measurable_addRootVec n),
            ← measure_prod_finset_sum_left, ← measure_prod_smul_left,
            boundedTreeBridgeKernel_perm_avg hn x]
  rw [havg_bind]
  -- Evaluate the `x`-bind on `rootQuantileLaw ν n x`: by `map_randGaussianQuantile`, it is `N(0,n)`
  have hroot_bind :
      (Measure.pi fun _ : Fin n ↦ ν).bind (rootQuantileLaw ν n) = gaussianReal 0 (n : ℝ≥0) := by
    ext t ht
    rw [Measure.bind_apply ht (measurable_rootQuantileLaw ν n).aemeasurable]
    have hsum_law : (Measure.pi fun _ : Fin n ↦ ν).map (fun x : Fin n → ℝ ↦ ∑ i, x i) =
        kmtSumLaw ν n := by
      rw [kmtSumLaw_def]
    have hmap_eq : gaussianReal 0 (n : ℝ≥0) t =
        ((kmtSumLaw ν n).prod (volume.restrict (Ioo (0 : ℝ) 1))).map
          (fun p : ℝ × ℝ ↦ randGaussianQuantile (kmtSumLaw ν n) (n : ℝ≥0) p.1 p.2) t := by
      rw [map_randGaussianQuantile (kmtSumLaw ν n) (n : ℝ≥0)]
    rw [hmap_eq, Measure.map_apply (measurable_randGaussianQuantile _ _) ht,
      Measure.prod_apply ((measurable_randGaussianQuantile _ _) ht), ← hsum_law,
      lintegral_map (measurable_measure_prodMk_left ((measurable_randGaussianQuantile _ _) ht))
        (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)]
    refine lintegral_congr fun x ↦ ?_
    have hmx : Measurable (fun u : ℝ ↦
        randGaussianQuantile (kmtSumLaw ν n) (n : ℝ≥0) (∑ i : Fin n, x i) u) :=
      (measurable_randGaussianQuantile _ _).comp (measurable_const.prodMk measurable_id)
    rw [rootQuantileLaw_def, Measure.map_apply hmx ht, hsum_law]
    rfl
  rw [← map_addRootVec_gaussBridge hn]
  ext s hs
  have hmeas_rhs : Measurable (fun x : Fin n → ℝ ↦
      ((gaussBridge n).prod (rootQuantileLaw ν n x)).map (addRootVec n)) :=
    (Measure.measurable_map _ (measurable_addRootVec n)).comp
      (measurable_measure_prod measurable_const (measurable_rootQuantileLaw ν n))
  rw [Measure.bind_apply hs hmeas_rhs.aemeasurable,
    Measure.map_apply (measurable_addRootVec n) hs]
  have hs' : MeasurableSet (addRootVec n ⁻¹' s) := measurable_addRootVec n hs
  rw [Measure.prod_apply_symm hs', ← hroot_bind,
    Measure.lintegral_bind (measurable_rootQuantileLaw ν n).aemeasurable
      (measurable_measure_prodMk_right hs').aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [Measure.map_apply (measurable_addRootVec n) hs, Measure.prod_apply_symm hs']

/-- Uniform endpoint exponential-moment bound for `boundedTreeKernel ν n`, valid across ALL
`n ≥ 1`. -/
theorem boundedTreeKernel_end_exp_moment {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1)
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hexp : Integrable (fun x : ℝ ↦ Real.exp (t₀ * |x|)) ν) :
    ∃ (lam₀ C₁ : ℝ), 0 < lam₀ ∧ 1 ≤ C₁ ∧
      ∀ {n : ℕ}, 1 ≤ n →
        ∫⁻ x : Fin n → ℝ,
          (∫⁻ w : Fin n → ℝ,
            ENNReal.ofReal (Real.exp (lam₀ * |(∑ i : Fin n, x i) - (∑ i : Fin n, w i)|))
            ∂(boundedTreeKernel ν n x))
          ∂(Measure.pi fun _ : Fin n ↦ ν) ≤ ENNReal.ofReal C₁ := by
  obtain ⟨lam₀, C₁, hlam₀, hC₁, hquant⟩ := kmt_quantile_exp_moment_uniform hmean hvar ht₀ hexp
  refine ⟨lam₀, C₁, hlam₀, hC₁, fun {n} hn ↦ ?_⟩
  have hn_ne : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinner (x : Fin n → ℝ) :
      ∫⁻ w : Fin n → ℝ,
          ENNReal.ofReal (Real.exp (lam₀ * |(∑ i : Fin n, x i) - (∑ i : Fin n, w i)|))
          ∂(boundedTreeKernel ν n x) =
        ∫⁻ u in Ioo (0 : ℝ) 1,
          ENNReal.ofReal (Real.exp (lam₀ * |(∑ i : Fin n, x i) -
            randGaussianQuantile (kmtSumLaw ν n) (n : ℝ≥0) (∑ i : Fin n, x i) u|)) ∂volume := by
    have hf_w : Measurable (fun w : Fin n → ℝ ↦
        ENNReal.ofReal (Real.exp (lam₀ * |(∑ i : Fin n, x i) - (∑ i : Fin n, w i)|))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul (continuous_abs.measurable.comp
          (measurable_const.sub (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)))))
    rw [boundedTreeKernel_def, lintegral_map hf_w (measurable_addRootVec n)]
    have hsum_add (z : Fin n → ℝ) (w₀ : ℝ) (hz : ∑ i : Fin n, z i = 0) :
        ∑ i : Fin n, addRootVec n (z, w₀) i = w₀ := by
      simp only [addRootVec_apply, Finset.sum_add_distrib, hz, zero_add, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn_real,
        one_mul]
    have hae : ∀ᵐ p : (Fin n → ℝ) × ℝ
        ∂((boundedTreeBridgeKernel n x).prod (rootQuantileLaw ν n x)),
        ENNReal.ofReal (Real.exp (lam₀ * |(∑ i, x i) - ∑ i, addRootVec n p i|)) =
          ENNReal.ofReal (Real.exp (lam₀ * |(∑ i, x i) - p.2|)) := by
      have hz0 := boundedTreeBridgeKernel_sum_zero_ae n x
      have hm : MeasurableSet {p : (Fin n → ℝ) × ℝ | ∑ i, p.1 i = 0} :=
        measurableSet_eq_fun
          (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_fst)
          measurable_const
      have hprod : ∀ᵐ p : (Fin n → ℝ) × ℝ
          ∂((boundedTreeBridgeKernel n x).prod (rootQuantileLaw ν n x)), ∑ i, p.1 i = 0 :=
        (Measure.ae_prod_iff_ae_ae hm).mpr
          (by filter_upwards [hz0] with z hz; exact ae_of_all _ fun _ ↦ hz)
      filter_upwards [hprod] with p hp
      rw [hsum_add p.1 p.2 hp]
    rw [lintegral_congr_ae hae, lintegral_prod _ (by fun_prop)]
    simp only [lintegral_const, measure_univ, mul_one]
    have hmu : Measurable (fun u : ℝ ↦
        randGaussianQuantile (kmtSumLaw ν n) (n : ℝ≥0) (∑ i : Fin n, x i) u) :=
      (measurable_randGaussianQuantile _ _).comp (measurable_const.prodMk measurable_id)
    rw [rootQuantileLaw_def, lintegral_map (by fun_prop) hmu]
  simp_rw [hinner]
  have hsum_law : (Measure.pi fun _ : Fin n ↦ ν).map (fun x : Fin n → ℝ ↦ ∑ i, x i) =
      kmtSumLaw ν n := by rw [kmtSumLaw_def]
  have hF_meas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (lam₀ * |p.1 -
        randGaussianQuantile (kmtSumLaw ν n) (n : ℝ≥0) p.1 p.2|))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul (continuous_abs.measurable.comp
        (measurable_fst.sub (measurable_randGaussianQuantile _ _)))))
  let G : ℝ → ℝ≥0∞ := fun s ↦
    ∫⁻ u in Ioo (0 : ℝ) 1,
      ENNReal.ofReal (Real.exp (lam₀ * |s -
        randGaussianQuantile (kmtSumLaw ν n) (n : ℝ≥0) s u|)) ∂volume
  have hG_meas : Measurable G := Measurable.lintegral_prod_right' hF_meas
  have houter :
      ∫⁻ x : Fin n → ℝ, G (∑ i : Fin n, x i) ∂(Measure.pi fun _ : Fin n ↦ ν) =
        ∫⁻ s : ℝ, G s ∂(kmtSumLaw ν n) := by
    rw [← hsum_law, lintegral_map hG_meas (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)]
  change ∫⁻ x : Fin n → ℝ, G (∑ i : Fin n, x i) ∂(Measure.pi fun _ : Fin n ↦ ν) ≤ _
  rw [houter]
  have hprod_eq :
      ∫⁻ s : ℝ, G s ∂(kmtSumLaw ν n) =
        ∫⁻ p : ℝ × ℝ,
          ENNReal.ofReal (Real.exp (lam₀ * |p.1 -
            randGaussianQuantile (kmtSumLaw ν n) (n : ℝ≥0) p.1 p.2|))
          ∂((kmtSumLaw ν n).prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
    (lintegral_prod _ hF_meas.aemeasurable).symm
  rw [hprod_eq,
    lintegral_sub_randGaussianQuantile (kmtSumLaw ν n) hn_ne
      (f := fun t ↦ ENNReal.ofReal (Real.exp (lam₀ * |t|))) (by fun_prop)]
  exact (hquant n hn).1

end TreeKernel

end ProbabilityTheory
