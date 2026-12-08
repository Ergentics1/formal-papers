module

public import PaperLib.Combinatorics.PermutationPattern.Inflation
public import PaperLib.Combinatorics.PermutationPattern.SeparableInflate
public import PaperLib.Probability.Permuton.Empirical
public import PaperLib.Probability.Permuton.Wasserstein

import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Permuton Pattern-Density Continuity and Empirical Comparison

This module develops finite pattern densities on `ProbabilityTheory.Permuton`, annealed sampled
permutation laws, weak/Wasserstein continuity, and quantitative comparison with empirical
permutons under standard Lean axioms:

1. **Permuton pattern densities (`Permuton.patternDensity`) and annealed sample laws
   (`Permuton.annealedSampledPermLaw`)**: `[0, 1]` bounds, partition of unity, evaluations on
   `Permuton.id` and `Permuton.antiId`, vertical reflection duality, weak/Wasserstein continuity
   (`continuous_patternDensity`), and Giry measurability (`measurable_sampledPermLaw`).
2. **Empirical comparison (`abs_patternDensity_empiricalPermuton_sub_le`)**: explicit
   `C(|π|, 2) / |σ|` bound and limit transfer
   (`tendsto_patternDensity_of_tendsto_empiricalPermuton`).

## Main declarations

* `PatternPerm.{instDiscreteMeasurableSpace, measurable_empiricalPermuton}`
* `ProbabilityTheory.Permuton.{patternDensity, continuous_patternDensity,
  measurable_sampledPermLaw, annealedSampledPermLaw}`
* `ProbabilityTheory.{abs_patternDensity_empiricalPermuton_sub_le,
  tendsto_patternDensity_of_tendsto_empiricalPermuton}`
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace PatternPerm

/-- Every subset of `PatternPerm` is measurable under its countable discrete σ-algebra. -/
instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace PatternPerm :=
  ⟨fun s ↦ s.to_countable.measurableSet⟩

/-- The canonical empirical-permuton map `σ ↦ empiricalPermuton σ.perm` is measurable. -/
theorem measurable_empiricalPermuton :
    Measurable (fun σ : PatternPerm ↦ ProbabilityTheory.empiricalPermuton σ.perm) := .of_discrete

end PatternPerm

namespace ProbabilityTheory

private lemma integrable_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    (hbdd : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable 1 <| .of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hbdd ω).1]; exact (hbdd ω).2

private lemma measure_ext_of_permsOfSize {k : ℕ} {μ ν : Measure PatternPerm}
    (hμ : μ (PatternPerm.permsOfSize k : Set PatternPerm)ᶜ = 0)
    (hν : ν (PatternPerm.permsOfSize k : Set PatternPerm)ᶜ = 0)
    (heq : ∀ π ∈ PatternPerm.permsOfSize k, μ {π} = ν {π}) : μ = ν := by
  refine Measure.ext_of_singleton fun π ↦ ?_
  by_cases h : π.size = k
  · exact heq π (PatternPerm.mem_permsOfSize.mpr h)
  · have hm : ({π} : Set PatternPerm) ⊆ (PatternPerm.permsOfSize k : Set PatternPerm)ᶜ := by
      simpa using h
    rw [measure_mono_null hm hμ, measure_mono_null hm hν]

private lemma measure_eq_sum_dirac_of_permsOfSize {k : ℕ} (ν : Measure PatternPerm)
    [IsProbabilityMeasure ν] (hsupp : ν (PatternPerm.permsOfSize k : Set PatternPerm)ᶜ = 0) :
    ν = ∑ σ ∈ PatternPerm.permsOfSize k, ENNReal.ofReal (ν.real {σ}) • Measure.dirac σ := by
  refine measure_ext_of_permsOfSize hsupp ?_ fun σ hσ ↦ ?_
  · rw [sum_apply]; exact Finset.sum_eq_zero fun ρ hρ ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ .of_discrete,
        Set.indicator_of_notMem (by simp [hρ]), mul_zero]
  · rw [sum_apply, Finset.sum_eq_single σ (fun ρ _ hρσ ↦ by
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ .of_discrete,
          Set.indicator_of_notMem (by simpa using hρσ), mul_zero])
      (fun hnot ↦ absurd hσ hnot)]; simp [ofReal_measureReal]

private lemma integral_finsetSum_ofReal_dirac {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (s : Finset ι) (w : ι → ℝ) (g : ι → PatternPerm)
    (f : PatternPerm → E) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (g i)) =
      ∑ i ∈ s, w i • f (g i) := by
  rw [integral_finsetSum_measure fun _ _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i hi)]

/-! ### 1. Permuton Pattern Density, Continuity, and Annealed Sample Laws -/

namespace Permuton

/-- The **permuton pattern density** `μ.patternDensity π` of `π : PatternPerm` in `μ : Permuton`,
defined as the probability that `π.size` independent draws from `μ` induce `π`. -/
def patternDensity (π : PatternPerm) (μ : Permuton) : ℝ :=
  (μ.sampledPermLaw π.size π.size_pos).real {π}

/-- Definitional unfolding of `Permuton.patternDensity`. -/
theorem patternDensity_def (π : PatternPerm) (μ : Permuton) :
    μ.patternDensity π = (μ.sampledPermLaw π.size π.size_pos).real {π} := by rfl

/-- Permuton pattern densities are nonnegative. -/
@[simp]
theorem patternDensity_nonneg (π : PatternPerm) (μ : Permuton) : 0 ≤ μ.patternDensity π :=
  measureReal_nonneg

/-- Permuton pattern densities are bounded above by `1`. -/
theorem patternDensity_le_one (π : PatternPerm) (μ : Permuton) : μ.patternDensity π ≤ 1 :=
  measureReal_le_one

/-- Every permuton pattern density lies in `[0, 1]`. -/
theorem patternDensity_mem_Icc (π : PatternPerm) (μ : Permuton) :
    μ.patternDensity π ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨μ.patternDensity_nonneg π, μ.patternDensity_le_one π⟩

/-- Singleton mass of `μ.sampledPermLaw k hk` in terms of `Permuton.patternDensity`. -/
theorem sampledPermLaw_real_singleton (μ : Permuton) {k : ℕ} (hk : 0 < k) (π : PatternPerm) :
    (μ.sampledPermLaw k hk).real {π} = if π.size = k then μ.patternDensity π else 0 := by
  split_ifs with hsz
  · subst hsz; rfl
  · rw [measureReal_def, measure_mono_null (Set.singleton_subset_iff.mpr fun hm ↦
      hsz (PatternPerm.mem_permsOfSize.mp hm)) (μ.sampledPermLaw_mem_permsOfSize k hk),
      ENNReal.toReal_zero]

/-- Decomposition of `μ.sampledPermLaw k hk` as a finite Dirac combination weighted by
`μ.patternDensity`. -/
theorem sampledPermLaw_eq_sum_dirac (μ : Permuton) (k : ℕ) (hk : 0 < k) :
    μ.sampledPermLaw k hk =
      ∑ π ∈ PatternPerm.permsOfSize k, ENNReal.ofReal (μ.patternDensity π) • Measure.dirac π := by
  rw [measure_eq_sum_dirac_of_permsOfSize _ (μ.sampledPermLaw_mem_permsOfSize k hk)]
  exact Finset.sum_congr rfl fun π hπ ↦ by
    rw [μ.sampledPermLaw_real_singleton hk π,
      ite_eq_left_iff.mpr fun h ↦ absurd (PatternPerm.mem_permsOfSize.mp hπ) h]

/-- Integral against `μ.sampledPermLaw k hk` as a finite sum over `PatternPerm.permsOfSize k`. -/
theorem integral_sampledPermLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Permuton) {k : ℕ} (hk : 0 < k) (f : PatternPerm → E) :
    ∫ π, f π ∂(μ.sampledPermLaw k hk) =
      ∑ π ∈ PatternPerm.permsOfSize k, μ.patternDensity π • f π := by
  rw [μ.sampledPermLaw_eq_sum_dirac k hk]
  exact integral_finsetSum_ofReal_dirac _ _ _ _ fun π _ ↦ μ.patternDensity_nonneg π

/-- Partition of unity: the pattern densities of size-`k` permutations in `μ` sum to `1`. -/
@[simp]
theorem sum_patternDensity_permsOfSize (μ : Permuton) {k : ℕ} (hk : 0 < k) :
    ∑ π ∈ PatternPerm.permsOfSize k, μ.patternDensity π = 1 := by
  have h := μ.integral_sampledPermLaw hk (fun _ : PatternPerm ↦ (1 : ℝ))
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h; exact h.symm

/-- Pattern density of `π` in the identity permuton `Permuton.id`. -/
@[simp, grind =]
theorem patternDensity_id (π : PatternPerm) :
    Permuton.id.patternDensity π =
      if π = PatternPerm.increasingPerm π.size π.size_pos then 1 else 0 := by
  rw [patternDensity_def, sampledPermLaw_id, measureReal_def, Measure.dirac_apply' _ .of_discrete]
  split_ifs with h
  · rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr h.symm), Pi.one_apply, ENNReal.toReal_one]
  · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm h)), ENNReal.toReal_zero]

/-- Pattern density of `π` in the anti-identity permuton `Permuton.antiId`. -/
@[simp, grind =]
theorem patternDensity_antiId (π : PatternPerm) :
    Permuton.antiId.patternDensity π =
      if π = PatternPerm.decreasingPerm π.size π.size_pos then 1 else 0 := by
  rw [patternDensity_def, sampledPermLaw_antiId, measureReal_def,
    Measure.dirac_apply' _ .of_discrete]
  split_ifs with h
  · rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr h.symm), Pi.one_apply, ENNReal.toReal_one]
  · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm h)), ENNReal.toReal_zero]

/-- Vertical reflection `Permuton.reflectSnd` pushes `sampledPermLaw` forward by
`PatternPerm.complement`. -/
theorem sampledPermLaw_reflectSnd (μ : Permuton) (k : ℕ) (hk : 0 < k) :
    μ.reflectSnd.sampledPermLaw k hk = (μ.sampledPermLaw k hk).map PatternPerm.complement := by
  let R : (Fin k → ℝ × ℝ) → (Fin k → ℝ × ℝ) := fun x i ↦ ((x i).1, 1 - (x i).2)
  have hpi : Measure.pi (fun _ : Fin k ↦ μ.reflectSnd.toMeasure) =
      (Measure.pi (fun _ : Fin k ↦ μ.toMeasure)).map R := by
    simp only [toMeasure_reflectSnd]
    exact (Measure.pi_map_pi fun _ ↦ (by fun_prop : Measurable fun p : ℝ × ℝ ↦
      (p.1, 1 - p.2)).aemeasurable).symm
  rw [sampledPermLaw_def, sampledPermLaw_def, hpi,
    Measure.map_map (measurable_inducedPatternPerm hk) (Measurable.of_eval fun _ ↦ by fun_prop),
    Measure.map_map .of_discrete (measurable_inducedPatternPerm hk)]
  refine Measure.map_congr <| (ae_isDistinctCoords μ k).mono fun x hx ↦ ?_
  have hxR : IsDistinctCoords (R x) := (isDistinctCoords_def (R x)).mpr
    ⟨hx.fst, fun _ _ hij ↦ hx.snd (by dsimp [R] at hij; linarith)⟩
  let σ := inducedPatternPerm hk x; have hsz : σ.complement.size = k := by simp [σ]
  obtain ⟨τ, hτ_mono, hiso⟩ := (inducedPatternPerm_eq_iff_of_isDistinctCoords hk hx
    (size_inducedPatternPerm hk x)).mp rfl
  refine (inducedPatternPerm_eq_iff_of_isDistinctCoords hk hxR hsz).mpr ⟨τ, hτ_mono, fun i j ↦ ?_⟩
  have hcv : ∀ (ρ : PatternPerm) (hρ : ρ.size = k) (hρc : ρ.complement.size = k) (u : Fin k),
      (ρ.complement.perm (u.cast hρc.symm)).val = ((ρ.perm (u.cast hρ.symm)).rev).val := by
    rintro ⟨n, hn, p⟩ rfl _ u; rfl
  change (σ.complement.perm (i.cast hsz.symm)).val < (σ.complement.perm (j.cast hsz.symm)).val ↔
    1 - (x (τ i)).2 < 1 - (x (τ j)).2
  rw [hcv σ (size_inducedPatternPerm hk x) hsz i, hcv σ (size_inducedPatternPerm hk x) hsz j,
    ← Fin.lt_def, Fin.rev_lt_rev, sub_lt_sub_iff_left]; exact hiso j i

/-- Vertical reflection of a permuton complements pattern densities. -/
@[simp, grind =]
theorem patternDensity_reflectSnd (π : PatternPerm) (μ : Permuton) :
    μ.reflectSnd.patternDensity π = μ.patternDensity π.complement := by
  rw [patternDensity_def, sampledPermLaw_reflectSnd,
    map_measureReal_apply .of_discrete .of_discrete, show PatternPerm.complement ⁻¹' {π} =
      {π.complement} from Set.ext fun ρ ↦
        ⟨fun h ↦ by simpa using congrArg PatternPerm.complement h,
         fun h ↦ by simpa using h ▸ PatternPerm.complement_complement π⟩,
    μ.sampledPermLaw_real_singleton π.size_pos π.complement,
    ite_eq_left_iff.mpr fun h ↦ absurd (PatternPerm.size_complement π) h]

private def openPatternSet (π : PatternPerm) : Set (Fin π.size → ℝ × ℝ) :=
  ⋃ τ : Equiv.Perm (Fin π.size),
    (⋂ p : {p : Fin π.size × Fin π.size // p.1 < p.2},
      {x : Fin π.size → ℝ × ℝ | (x (τ p.1.1)).1 < (x (τ p.1.2)).1}) ∩
    (⋂ p : {p : Fin π.size × Fin π.size // π.perm p.1 < π.perm p.2},
      {x : Fin π.size → ℝ × ℝ | (x (τ p.1.1)).2 < (x (τ p.1.2)).2})

private lemma isOpen_openPatternSet (π : PatternPerm) : IsOpen (openPatternSet π) :=
  isOpen_iUnion fun τ ↦
    (isOpen_iInter_of_finite fun p ↦ isOpen_lt (continuous_fst.comp (continuous_apply (τ p.1.1)))
      (continuous_fst.comp (continuous_apply (τ p.1.2)))).inter
    (isOpen_iInter_of_finite fun p ↦ isOpen_lt (continuous_snd.comp (continuous_apply (τ p.1.1)))
      (continuous_snd.comp (continuous_apply (τ p.1.2))))

private lemma mem_openPatternSet_iff (π : PatternPerm) (x : Fin π.size → ℝ × ℝ) :
    x ∈ openPatternSet π ↔ IsDistinctCoords x ∧ inducedPatternPerm π.size_pos x = π := by
  simp only [openPatternSet, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨hx, heq⟩ ↦ ?_⟩
  · rintro ⟨τ, h1, h2⟩; let ψ : Equiv.Perm (Fin π.size) := π.perm.symm.trans τ
    have hm1 : StrictMono (fun i ↦ (x (τ i)).1) := fun _ _ hij ↦ h1 ⟨(_, _), hij⟩
    have hm2 : StrictMono (fun r ↦ (x (ψ r)).2) := fun _ _ hrs ↦
      h2 ⟨(π.perm.symm _, π.perm.symm _), by simpa using hrs⟩
    have hx : IsDistinctCoords x := (isDistinctCoords_def x).mpr
      ⟨fun _ _ hab ↦ τ.symm.injective <| hm1.injective <| by simpa using hab,
       fun _ _ hab ↦ ψ.symm.injective <| hm2.injective <| by simpa using hab⟩
    refine ⟨hx, (inducedPatternPerm_eq_iff_of_isDistinctCoords π.size_pos hx rfl).mpr
      ⟨τ, hm1, fun i j ↦ ⟨fun hij ↦ h2 ⟨(i, j), hij⟩, fun hij ↦ ?_⟩⟩⟩
    rcases lt_trichotomy (π.perm i) (π.perm j) with h | h | h
    · exact h
    · exact absurd (π.perm.injective h) fun he ↦ hij.ne (by rw [he])
    · exact absurd (h2 ⟨(j, i), h⟩) (lt_asymm hij)
  · obtain ⟨τ, hm, hiso⟩ :=
      (inducedPatternPerm_eq_iff_of_isDistinctCoords π.size_pos hx rfl).mp heq
    exact ⟨τ, fun p ↦ hm p.2, fun p ↦ (hiso p.1.1 p.1.2).mp p.2⟩

private lemma frontier_openPatternSet_subset (π : PatternPerm) :
    frontier (openPatternSet π) ⊆ {x : Fin π.size → ℝ × ℝ | ¬ IsDistinctCoords x} := by
  intro x hfr hx; rw [frontier, (isOpen_openPatternSet π).interior_eq] at hfr
  rcases hρ : inducedPatternPerm π.size_pos x with ⟨k, hk, p⟩
  have hsz : k = π.size := (congrArg PatternPerm.size hρ).symm.trans (size_inducedPatternPerm _ x)
  subst hsz; let ρ : PatternPerm := ⟨π.size, hk, p⟩
  have hne : ρ ≠ π := fun h ↦ hfr.2 ((mem_openPatternSet_iff π x).mpr ⟨hx, hρ.trans h⟩)
  obtain ⟨y, hyρ, hyπ⟩ := mem_closure_iff.mp hfr.1 (openPatternSet ρ)
    (isOpen_openPatternSet ρ) ((mem_openPatternSet_iff ρ x).mpr ⟨hx, hρ⟩)
  exact hne (((mem_openPatternSet_iff ρ y).mp hyρ).2.symm.trans
    ((mem_openPatternSet_iff π y).mp hyπ).2)

/-- **Weak / Wasserstein continuity of permuton pattern densities**: for every finite pattern
`π : PatternPerm`, `μ ↦ μ.patternDensity π` is continuous on `Permuton`. -/
theorem continuous_patternDensity (π : PatternPerm) :
    Continuous (fun μ : Permuton ↦ μ.patternDensity π) := by
  let Φ : Permuton → ProbabilityMeasure (Fin π.size → ℝ × ℝ) :=
    fun μ ↦ ProbabilityMeasure.pi (fun _ : Fin π.size ↦ μ.toProbMeasure)
  have heq : ∀ μ : Permuton, μ.patternDensity π = ((Φ μ : ProbabilityMeasure _) :
      Measure _).real (openPatternSet π) := fun μ ↦ by
    dsimp only [Φ]; rw [ProbabilityMeasure.toMeasure_pi, patternDensity_def, sampledPermLaw_def,
      toMeasure_toProbMeasure,
      map_measureReal_apply (measurable_inducedPatternPerm π.size_pos) .of_discrete]
    exact measureReal_congr ((ae_isDistinctCoords μ π.size).mono fun x hx ↦
      ⟨fun h ↦ (mem_openPatternSet_iff π x).mpr ⟨hx, h⟩,
       fun h ↦ ((mem_openPatternSet_iff π x).mp h).2⟩)
  simp_rw [heq, continuous_iff_continuousAt]; intro μ
  have h0 : ((Φ μ : ProbabilityMeasure _) : Measure _) (frontier (openPatternSet π)) = 0 := by
    dsimp only [Φ]; rw [ProbabilityMeasure.toMeasure_pi, toMeasure_toProbMeasure]
    exact measure_mono_null (frontier_openPatternSet_subset π)
      (ae_iff.mp (ae_isDistinctCoords μ π.size))
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      ((ProbabilityMeasure.continuous_pi.comp
        (continuous_pi fun _ ↦ isClosedEmbedding_toProbMeasure.continuous)).tendsto μ) h0)

/-- Borel measurability of `μ ↦ μ.patternDensity π` on `Permuton`. -/
theorem measurable_patternDensity (π : PatternPerm) :
    Measurable (fun μ : Permuton ↦ μ.patternDensity π) := (continuous_patternDensity π).measurable

/-- Giry measurability of the sampled `k`-point permutation law `μ ↦ μ.sampledPermLaw k hk`. -/
theorem measurable_sampledPermLaw (k : ℕ) (hk : 0 < k) :
    Measurable (fun μ : Permuton ↦ μ.sampledPermLaw k hk) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  rw [show (fun μ : Permuton ↦ μ.sampledPermLaw k hk s) = fun μ ↦
      ∑ π ∈ (PatternPerm.permsOfSize k).filter (· ∈ s),
        ENNReal.ofReal (μ.patternDensity π) from funext fun μ ↦ by
    rw [μ.sampledPermLaw_eq_sum_dirac k hk, sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ .of_discrete]
    by_cases h : π ∈ s <;> simp [h]]
  exact Finset.measurable_sum _ fun π _ ↦ (measurable_patternDensity π).ennreal_ofReal

/-- The **annealed sampled `k`-permutation law** `annealedSampledPermLaw P μ k hk` of a random
permuton `μ : Ω → Permuton` under `P : Measure Ω`. -/
def annealedSampledPermLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : Ω → Permuton) (k : ℕ) (hk : 0 < k) : Measure PatternPerm :=
  P.bind (fun ω ↦ (μ ω).sampledPermLaw k hk)

/-- Definitional unfolding of `Permuton.annealedSampledPermLaw`. -/
theorem annealedSampledPermLaw_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : Ω → Permuton) (k : ℕ) (hk : 0 < k) :
    annealedSampledPermLaw P μ k hk = P.bind (fun ω ↦ (μ ω).sampledPermLaw k hk) := by rfl

/-- `annealedSampledPermLaw P μ k hk` is a probability measure when `P` is a probability measure
and `μ` is measurable. -/
theorem isProbabilityMeasure_annealedSampledPermLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Ω → Permuton} (hμ : Measurable μ)
    (k : ℕ) (hk : 0 < k) : IsProbabilityMeasure (annealedSampledPermLaw P μ k hk) :=
  isProbabilityMeasure_bind ((measurable_sampledPermLaw k hk).comp hμ).aemeasurable
    (.of_forall fun _ ↦ inferInstance)

/-- `annealedSampledPermLaw P μ k hk` gives `(PatternPerm.permsOfSize k)ᶜ` measure zero. -/
theorem annealedSampledPermLaw_mem_permsOfSize {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Ω → Permuton} (hμ : Measurable μ) (k : ℕ) (hk : 0 < k) :
    annealedSampledPermLaw P μ k hk (PatternPerm.permsOfSize k : Set PatternPerm)ᶜ = 0 := by
  have hm : AEMeasurable (fun ω ↦ (μ ω).sampledPermLaw k hk) P :=
    ((measurable_sampledPermLaw k hk).comp hμ).aemeasurable
  rw [annealedSampledPermLaw_def, Measure.bind_apply .of_discrete hm]
  simp [sampledPermLaw_mem_permsOfSize]

/-- Singleton mass of `annealedSampledPermLaw P μ k hk` equals the expected pattern density
`∫ ω, (μ ω).patternDensity π ∂P` when `π.size = k` (and `0` otherwise). -/
theorem annealedSampledPermLaw_real_singleton {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Ω → Permuton} (hμ : Measurable μ)
    {k : ℕ} (hk : 0 < k) (π : PatternPerm) :
    (annealedSampledPermLaw P μ k hk).real {π} =
      if π.size = k then ∫ ω, (μ ω).patternDensity π ∂P else 0 := by
  have := isProbabilityMeasure_annealedSampledPermLaw (P := P) hμ k hk
  split_ifs with hsz
  · subst hsz
    have hint : Integrable (fun ω ↦ (μ ω).patternDensity π) P := integrable_of_mem_Icc
      ((measurable_patternDensity π).comp hμ) fun ω ↦ (μ ω).patternDensity_mem_Icc π
    have hm : AEMeasurable (fun ω ↦ (μ ω).sampledPermLaw π.size π.size_pos) P :=
      ((measurable_sampledPermLaw π.size π.size_pos).comp hμ).aemeasurable
    rw [measureReal_def, annealedSampledPermLaw_def, Measure.bind_apply .of_discrete hm,
      show (fun ω ↦ (μ ω).sampledPermLaw π.size π.size_pos {π}) = fun ω ↦
        ENNReal.ofReal ((μ ω).patternDensity π) from funext fun ω ↦ by
          rw [patternDensity_def, ofReal_measureReal],
      ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ω ↦
        (μ ω).patternDensity_nonneg π),
      ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ (μ ω).patternDensity_nonneg π)]
  · rw [measureReal_def, measure_mono_null (Set.singleton_subset_iff.mpr fun h ↦
      hsz (PatternPerm.mem_permsOfSize.mp h)) (annealedSampledPermLaw_mem_permsOfSize hμ k hk),
      ENNReal.toReal_zero]

/-- Fubini/disintegration identity for integrals against `annealedSampledPermLaw P μ k hk`. -/
theorem integral_annealedSampledPermLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Ω → Permuton} (hμ : Measurable μ)
    {k : ℕ} (hk : 0 < k) (f : PatternPerm → ℝ) :
    ∫ π, f π ∂(annealedSampledPermLaw P μ k hk) =
      ∫ ω, (∫ π, f π ∂((μ ω).sampledPermLaw k hk)) ∂P := by
  have := isProbabilityMeasure_annealedSampledPermLaw (P := P) hμ k hk
  rw [measure_eq_sum_dirac_of_permsOfSize _ (annealedSampledPermLaw_mem_permsOfSize hμ k hk),
    integral_finsetSum_ofReal_dirac _ _ _ _ fun _ _ ↦ measureReal_nonneg]
  have hint : ∀ π ∈ PatternPerm.permsOfSize k,
      Integrable (fun ω ↦ (μ ω).patternDensity π * f π) P := fun π _ ↦
    (integrable_of_mem_Icc ((measurable_patternDensity π).comp hμ)
      fun ω ↦ (μ ω).patternDensity_mem_Icc π).mul_const (f π)
  rw [Finset.sum_congr rfl fun π hπ ↦ by
      rw [smul_eq_mul, annealedSampledPermLaw_real_singleton hμ hk π,
        ite_eq_left_iff.mpr fun h ↦ absurd (PatternPerm.mem_permsOfSize.mp hπ) h,
        ← integral_mul_const],
    ← integral_finsetSum _ hint]
  exact integral_congr_ae (.of_forall fun ω ↦ by
    dsimp only; rw [(μ ω).integral_sampledPermLaw hk f]; simp [smul_eq_mul])

end Permuton

/-! ### 2. Approximation of Finite Pattern Densities by `empiricalPermuton` -/

private def empCellAff (σ : PatternPerm) (i : Fin σ.size) (u : ℝ × ℝ) : ℝ × ℝ :=
  Prod.map (fun t : ℝ ↦ (σ.size : ℝ)⁻¹ * t + (i : ℝ) / σ.size)
    (fun t : ℝ ↦ (σ.size : ℝ)⁻¹ * t + (σ.perm i : ℝ) / σ.size) u

private lemma measurable_empCellAff (σ : PatternPerm) (i : Fin σ.size) :
    Measurable (empCellAff σ i) := by unfold empCellAff Prod.map; fun_prop

private lemma map_empCellAff_eq (σ : PatternPerm) (i : Fin σ.size) :
    ENNReal.ofReal (σ.size : ℝ)⁻¹ •
        (unitUniformMeasure.prod unitUniformMeasure).map (empCellAff σ i) =
      ENNReal.ofReal (σ.size : ℝ) • volume.restrict (empiricalCell σ.size i (σ.perm i)) := by
  have hn : (0 : ℝ) < σ.size := Nat.cast_pos.mpr σ.size_pos
  have h1d : ∀ j : Fin σ.size,
      unitUniformMeasure.map (fun t : ℝ ↦ (σ.size : ℝ)⁻¹ * t + (j : ℝ) / σ.size) =
        ENNReal.ofReal (σ.size : ℝ) •
          volume.restrict (Set.Icc ((j : ℝ) / σ.size) (((j : ℝ) + 1) / σ.size)) := fun j ↦ by
    have ha := smul_map_unitUniformMeasure_affine (inv_nonneg.mpr hn.le) ((j : ℝ) / σ.size)
    rw [show (j : ℝ) / σ.size + (σ.size : ℝ)⁻¹ = ((j : ℝ) + 1) / σ.size by
      field_simp [hn.ne']] at ha
    have hsc := congrArg (ENNReal.ofReal (σ.size : ℝ) • ·) ha
    rwa [smul_smul, ← ENNReal.ofReal_mul hn.le, mul_inv_cancel₀ hn.ne', ENNReal.ofReal_one,
      one_smul] at hsc
  have hp := (Measure.map_prod_map unitUniformMeasure unitUniformMeasure (by fun_prop)
    (by fun_prop) (f := fun t : ℝ ↦ (σ.size : ℝ)⁻¹ * t + (i : ℝ) / σ.size)
    (g := fun t : ℝ ↦ (σ.size : ℝ)⁻¹ * t + (σ.perm i : ℝ) / σ.size)).symm
  change (unitUniformMeasure.prod unitUniformMeasure).map (empCellAff σ i) = _ at hp
  rw [hp, h1d i, h1d (σ.perm i), Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_restrict, ← Measure.volume_eq_prod, ← empiricalCell_def, smul_smul, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne', ENNReal.ofReal_one,
    one_mul]

private lemma pi_sum_fintype {k : ℕ} {ι : Type*} [Fintype ι]
    (ν : Fin k → ι → Measure (ℝ × ℝ)) [∀ r i, IsFiniteMeasure (ν r i)] :
    Measure.pi (fun r : Fin k ↦ ∑ i : ι, ν r i) =
      ∑ idx : Fin k → ι, Measure.pi (fun r : Fin k ↦ ν r (idx r)) := by
  have : ∀ r, IsFiniteMeasure (∑ i : ι, ν r i) := fun r ↦
    ⟨by rw [sum_apply]; exact ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _⟩
  refine Measure.pi_eq (μ := fun r ↦ ∑ i : ι, ν r i) fun s _ ↦ ?_
  rw [sum_apply]; simp_rw [Measure.pi_pi, sum_apply]
  exact (Fintype.prod_sum fun r i ↦ ν r i (s r)).symm

private lemma pi_smul_of_ne_top {k : ℕ} {c : ℝ≥0∞} (hc : c ≠ ⊤) (μ : Fin k → Measure (ℝ × ℝ))
    [∀ r, IsFiniteMeasure (μ r)] :
    Measure.pi (fun r : Fin k ↦ c • μ r) = (c ^ k) • Measure.pi μ := by
  have : ∀ r, IsFiniteMeasure (c • μ r) := fun r ↦
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  refine Measure.pi_eq (μ := fun r ↦ c • μ r) fun s _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.pi_pi]; simp_rw [smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private def injSubperm {π σ : PatternPerm} {idx : Fin π.size → Fin σ.size}
    (hidx : Function.Injective idx) : PatternPerm :=
  σ.subperm (Finset.univ.image idx) (Finset.card_pos.mp
    (by rw [Finset.card_image_of_injective _ hidx, Finset.card_fin]; exact π.size_pos))

private lemma inducedPatternPerm_empCellAff_of_injective {π σ : PatternPerm}
    {idx : Fin π.size → Fin σ.size} (hidx : Function.Injective idx) {u : Fin π.size → ℝ × ℝ}
    (hu : ∀ r : Fin π.size, (u r).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (u r).2 ∈ Set.Ioo (0 : ℝ) 1) :
    inducedPatternPerm π.size_pos (fun r ↦ empCellAff σ (idx r) (u r)) = injSubperm hidx := by
  let S : Finset (Fin σ.size) := Finset.univ.image idx
  have hc : S.card = π.size := by rw [Finset.card_image_of_injective _ hidx, Finset.card_fin]
  have hSne : S.Nonempty := Finset.card_pos.mp (hc ▸ π.size_pos)
  have hn : (0 : ℝ) < σ.size := Nat.cast_pos.mpr σ.size_pos
  have hgrid : ∀ (a b : Fin σ.size) (ua ub : ℝ), ua ∈ Set.Ioo (0 : ℝ) 1 →
      ub ∈ Set.Ioo (0 : ℝ) 1 → a < b →
        (σ.size : ℝ)⁻¹ * ua + (a : ℝ) / σ.size < (σ.size : ℝ)⁻¹ * ub + (b : ℝ) / σ.size := by
    intro a b ua ub hua hub hab
    have hab' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
    rw [show (σ.size : ℝ)⁻¹ * ua + (a : ℝ) / σ.size = (ua + a) / σ.size by field_simp [hn.ne'],
      show (σ.size : ℝ)⁻¹ * ub + (b : ℝ) / σ.size = (ub + b) / σ.size by field_simp [hn.ne']]
    exact div_lt_div_of_pos_right (by linarith [hua.2, hub.1]) hn
  let iso := S.orderIsoOfFin hc
  let f : Fin π.size → Fin π.size := fun r ↦ iso.symm ⟨idx r, Finset.mem_image_of_mem _ (by simp)⟩
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp fun _ _ h ↦
    hidx (congrArg Subtype.val (iso.symm.injective h))
  let fEquiv := Equiv.ofBijective f hf_bij
  let τ := fEquiv.symm
  have hτ : ∀ i : Fin π.size, idx (τ i) = PatternPerm.enumFinset S (i.cast hc.symm) := fun i ↦ by
    have he : ∀ (k : ℕ) (hk : S.card = k) (j : Fin k),
        (S.orderIsoOfFin hk j).1 = PatternPerm.enumFinset S (j.cast hk.symm) := by
      rintro _ rfl j
      rw [PatternPerm.enumFinset_eq_orderEmbOfFin, Finset.coe_orderIsoOfFin_apply]; rfl
    have hv : idx (τ i) = (iso i).1 := by
      have h1 := congrArg (fun r ↦ (iso r).1) (fEquiv.apply_symm_apply i)
      change (iso (iso.symm ⟨idx (τ i), _⟩)).1 = (iso i).1 at h1
      rwa [iso.apply_symm_apply] at h1
    exact hv.trans (he π.size hc i)
  have hm1 : StrictMono (fun i ↦ (empCellAff σ (idx (τ i)) (u (τ i))).1) := fun _ _ hi ↦
    hgrid _ _ _ _ (hu _).1 (hu _).1
      (by rw [hτ _, hτ _]; exact (PatternPerm.enumFinset S).strictMono hi)
  have hdis : IsDistinctCoords (fun r ↦ empCellAff σ (idx r) (u r)) :=
    (isDistinctCoords_def _).mpr ⟨fun _ _ h ↦ τ.symm.injective <| hm1.injective <| by
        simpa using h, fun r₁ r₂ h ↦ by
      rcases lt_trichotomy (σ.perm (idx r₁)) (σ.perm (idx r₂)) with h' | h' | h'
      · exact absurd (hgrid _ _ _ _ (hu r₁).2 (hu r₂).2 h') h.not_lt
      · exact hidx (σ.perm.injective h')
      · exact absurd (hgrid _ _ _ _ (hu r₂).2 (hu r₁).2 h') h.symm.not_lt⟩
  have hsz : (injSubperm hidx).size = π.size := by simp [injSubperm, S, hc]
  refine (inducedPatternPerm_eq_iff_of_isDistinctCoords π.size_pos hdis hsz).mpr
    ⟨τ, hm1, fun i₁ i₂ ↦ ?_⟩
  have hiso := σ.isOrderIsomorphic_subperm S hSne (i₁.cast hc.symm) (i₂.cast hc.symm)
  change (σ.subperm S hSne).perm (i₁.cast hsz.symm) < (σ.subperm S hSne).perm (i₂.cast hsz.symm) ↔
    (empCellAff σ (idx (τ i₁)) (u (τ i₁))).2 < (empCellAff σ (idx (τ i₂)) (u (τ i₂))).2
  rw [show ((σ.subperm S hSne).perm (i₁.cast hsz.symm) <
      (σ.subperm S hSne).perm (i₂.cast hsz.symm)) ↔ σ.perm (idx (τ i₁)) < σ.perm (idx (τ i₂)) by
    rw [hτ i₁, hτ i₂]; exact hiso]
  refine ⟨fun h ↦ hgrid _ _ _ _ (hu _).2 (hu _).2 h, fun hlt ↦ ?_⟩
  rcases lt_trichotomy (σ.perm (idx (τ i₁))) (σ.perm (idx (τ i₂))) with h | h | h
  · exact h
  · exact absurd (τ.injective (hidx (σ.perm.injective h))) fun hij ↦ lt_irrefl _ (hij ▸ hlt)
  · exact absurd (hgrid _ _ _ _ (hu _).2 (hu _).2 h) (lt_asymm hlt)

private lemma card_injective_subperm_eq (π σ : PatternPerm) :
    (Finset.univ.filter fun idx : Fin π.size → Fin σ.size ↦
      ∃ hidx : Function.Injective idx, injSubperm hidx = π).card =
      PatternPerm.embeddingCount π σ * π.size.factorial := by
  classical
  rw [PatternPerm.embeddingCount_eq_card]
  conv_rhs => rw [← Fintype.card_fin π.size, ← Fintype.card_perm, ← Fintype.card_prod,
    ← Finset.card_univ]
  refine (Finset.card_bij
    (fun (p : PatternEmbedding π σ × Equiv.Perm (Fin π.size)) _ ↦ fun r ↦ p.1 (p.2 r))
    (fun ⟨g, α⟩ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.injective.comp α.injective, by
      have himg : Finset.univ.image (fun r ↦ g (α r)) = g.img := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, PatternEmbedding.mem_img]
        exact ⟨fun ⟨r, hr⟩ ↦ ⟨α r, hr⟩, fun ⟨i, hi⟩ ↦ ⟨α.symm i, by simpa using hi⟩⟩
      have hc : ∀ (S₁ S₂ : Finset (Fin σ.size)) (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty),
          S₁ = S₂ → σ.subperm S₁ h₁ = σ.subperm S₂ h₂ := by rintro _ _ _ _ rfl; rfl
      exact (hc _ g.img _ g.img_nonempty himg).trans (PatternPerm.subperm_img_eq g)⟩)
    (fun ⟨g₁, α₁⟩ _ ⟨g₂, α₂⟩ _ heq ↦ by
      have hg : g₁ = g₂ := PatternEmbedding.eq_of_img_eq (by
        ext x; simp only [PatternEmbedding.mem_img]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨α₂ (α₁.symm i), hi ▸ (congrFun heq (α₁.symm i)).symm.trans
            (by simp)⟩,
          fun ⟨i, hi⟩ ↦ ⟨α₁ (α₂.symm i), hi ▸ (congrFun heq (α₂.symm i)).trans (by simp)⟩⟩)
      subst hg; exact Prod.ext rfl (Equiv.ext fun r ↦ g₁.injective (congrFun heq r)))
    fun idx hmem ↦ ?_).symm
  obtain ⟨hidx, hsub⟩ := (Finset.mem_filter.mp hmem).2
  let S : Finset (Fin σ.size) := Finset.univ.image idx
  have hSne : S.Nonempty := Finset.card_pos.mp
    (by rw [Finset.card_image_of_injective _ hidx, Finset.card_fin]; exact π.size_pos)
  obtain ⟨g, hg⟩ : ∃ g : PatternEmbedding π σ, g.img = S :=
    hsub ▸ ⟨σ.subpermEmbedding S hSne, σ.img_subpermEmbedding S hSne⟩
  have hmg : ∀ r : Fin π.size, ∃ i : Fin π.size, g i = idx r := fun r ↦
    PatternEmbedding.mem_img.mp (hg ▸ Finset.mem_image_of_mem idx (Finset.mem_univ r))
  exact ⟨(g, Equiv.ofBijective (fun r ↦ Classical.choose (hmg r))
      (Finite.injective_iff_bijective.mp fun r₁ r₂ h ↦ hidx ((Classical.choose_spec
        (hmg r₁)).symm.trans ((congrArg g h).trans (Classical.choose_spec (hmg r₂)))))),
    Finset.mem_univ _, funext fun r ↦ Classical.choose_spec (hmg r)⟩

private lemma one_sub_descFactorial_div_pow_le {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    1 - (n.descFactorial k : ℝ) / (n : ℝ) ^ k ≤ (k.choose 2 : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow : (n : ℝ) ^ k - (n.descFactorial k : ℝ) ≤ (k.choose 2 : ℝ) * (n : ℝ) ^ (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; clear hk
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Nat.succ_sub_one] at ih ⊢
      by_cases hmn : n ≤ m + 1
      · have hch : n ≤ (m + 2).choose 2 := by
          rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
          exact (by omega : n * 2 ≤ 2 * (m + 1)).trans (Nat.mul_le_mul_right _ (by omega))
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, sub_zero, pow_succ']
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hch) (pow_nonneg hn_pos.le _)
      · push Not at hmn; rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hmn.le]
        have hd : (n.descFactorial (m + 1) : ℝ) ≤ (n : ℝ) ^ (m + 1) := by
          exact_mod_cast Nat.descFactorial_le_pow n (m + 1)
        have hch : ((m + 2).choose 2 : ℝ) = ((m + 1).choose 2 : ℝ) + ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right, add_comm] :
            (m + 2).choose 2 = (m + 1).choose 2 + (m + 1))
        calc (n : ℝ) ^ (m + 2) - ((n : ℝ) - ((m + 1 : ℕ) : ℝ)) * (n.descFactorial (m + 1) : ℝ)
            = (n : ℝ) * ((n : ℝ) ^ (m + 1) - (n.descFactorial (m + 1) : ℝ)) +
                ((m + 1 : ℕ) : ℝ) * (n.descFactorial (m + 1) : ℝ) := by ring
          _ ≤ (n : ℝ) * (((m + 1).choose 2 : ℝ) * (n : ℝ) ^ m) +
                ((m + 1 : ℕ) : ℝ) * (n : ℝ) ^ (m + 1) := add_le_add
              (mul_le_mul_of_nonneg_left ih hn_pos.le)
              (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
          _ = ((m + 2).choose 2 : ℝ) * (n : ℝ) ^ (m + 1) := by rw [hch, pow_succ']; ring
  have hdiv := div_le_div_of_nonneg_right hpow (pow_nonneg hn_pos.le k)
  rw [sub_div, div_self (pow_ne_zero k hn_pos.ne')] at hdiv
  refine hdiv.trans_eq ?_; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.succ_sub_one, pow_succ]; field_simp [hn_pos.ne']

/-- **Quantitative approximation of finite pattern densities by `empiricalPermuton`**: for all
finite nonempty permutations `π σ : PatternPerm`,
`|(empiricalPermuton σ.perm).patternDensity π - π.patternDensity σ| ≤ C(|π|, 2) / |σ|`. -/
theorem abs_patternDensity_empiricalPermuton_sub_le (π σ : PatternPerm) :
    |(empiricalPermuton σ.perm).patternDensity π - π.patternDensity σ| ≤
      (π.size.choose 2 : ℝ) / (σ.size : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < σ.size := Nat.cast_pos.mpr σ.size_pos
  by_cases hle : π.size ≤ σ.size
  · let uProd := unitUniformMeasure.prod unitUniformMeasure
    let Λ := Measure.pi fun _ : Fin π.size ↦ uProd
    let cellMap (idx : Fin π.size → Fin σ.size) (u : Fin π.size → ℝ × ℝ) (r : Fin π.size) :=
      empCellAff σ (idx r) (u r)
    have hm_c : ∀ idx, Measurable (cellMap idx) := fun _ ↦
      Measurable.of_eval fun r ↦ (measurable_empCellAff σ _).comp (measurable_pi_apply r)
    have hprob_aff : ∀ i, IsProbabilityMeasure (uProd.map (empCellAff σ i)) := fun i ↦
      (Measure.isProbabilityMeasure_map_iff (measurable_empCellAff σ i).aemeasurable).mpr
        inferInstance
    have hprob_c : ∀ idx, IsProbabilityMeasure (Λ.map (cellMap idx)) := fun idx ↦
      (Measure.isProbabilityMeasure_map_iff (hm_c idx).aemeasurable).mpr inferInstance
    have hpi_decomp : Measure.pi (fun _ : Fin π.size ↦ (empiricalPermuton σ.perm).toMeasure) =
        ∑ idx : Fin π.size → Fin σ.size,
          (ENNReal.ofReal (σ.size : ℝ)⁻¹ ^ π.size) • (Λ.map (cellMap idx)) := by
      have hemp_sum : (empiricalPermuton σ.perm).toMeasure =
          ∑ i : Fin σ.size, ENNReal.ofReal (σ.size : ℝ)⁻¹ • (uProd.map (empCellAff σ i)) := by
        rw [toMeasure_empiricalPermuton, empiricalPermutonMeasure_def]
        exact Finset.sum_congr rfl fun i _ ↦ (map_empCellAff_eq σ i).symm
      have : ∀ i, IsFiniteMeasure (ENNReal.ofReal (σ.size : ℝ)⁻¹ •
          (uProd.map (empCellAff σ i))) := fun i ↦ ⟨by
        have := hprob_aff i; rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
      simp_rw [hemp_sum]; rw [pi_sum_fintype]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
      have : ∀ r, IsFiniteMeasure (uProd.map (empCellAff σ (idx r))) :=
        fun r ↦ by have := hprob_aff (idx r); infer_instance
      rw [pi_smul_of_ne_top ENNReal.ofReal_ne_top]
      exact congrArg _ (Measure.pi_map_pi fun r ↦ (measurable_empCellAff σ _).aemeasurable).symm
    let E : Set (Fin π.size → ℝ × ℝ) := inducedPatternPerm π.size_pos ⁻¹' {π}
    let c : (Fin π.size → Fin σ.size) → ℝ := fun idx ↦ (Λ.map (cellMap idx)).real E
    have hemp_dens : (empiricalPermuton σ.perm).patternDensity π =
        ((σ.size : ℝ) ^ π.size)⁻¹ * ∑ idx : Fin π.size → Fin σ.size, c idx := by
      rw [Permuton.patternDensity_def, Permuton.sampledPermLaw_def,
        map_measureReal_apply (measurable_inducedPatternPerm π.size_pos) .of_discrete,
        measureReal_def, hpi_decomp, sum_apply, ENNReal.toReal_sum fun idx _ ↦ by
          have := hprob_c idx; rw [smul_apply, smul_eq_mul]
          exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
            (measure_ne_top _ _), Finset.mul_sum]
      exact Finset.sum_congr rfl fun idx _ ↦ by
        rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ← ENNReal.ofReal_pow (by positivity),
          ENNReal.toReal_ofReal (by positivity), inv_pow]; rfl
    have hc_inj : ∀ (idx : Fin π.size → Fin σ.size) (hidx : Function.Injective idx),
        c idx = if injSubperm hidx = π then 1 else 0 := fun idx hidx ↦ by
      have := hprob_c idx
      have hae : ∀ᵐ u ∂Λ, ∀ r : Fin π.size,
          (u r).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (u r).2 ∈ Set.Ioo (0 : ℝ) 1 := ae_all_iff.mpr fun r ↦
        (measurePreserving_eval (fun _ : Fin π.size ↦ uProd) r).quasiMeasurePreserving.ae <| by
          dsimp only [uProd]; rw [← Permuton.indep_def]; exact Permuton.indep.ae_mem_Ioo
      dsimp only [c, E]; rw [map_measureReal_apply (hm_c idx)
        (MeasurableSet.preimage .of_discrete (measurable_inducedPatternPerm π.size_pos))]
      by_cases hsub : injSubperm hidx = π
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsub h]
        exact (measureReal_congr (ae_eq_univ.mpr <| hae.mono fun u hu ↦
          (inducedPatternPerm_empCellAff_of_injective hidx hu).trans hsub)).trans probReal_univ
      · have hsubE : cellMap idx ⁻¹' E ⊆ {u | ¬ ∀ r : Fin π.size,
            (u r).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ (u r).2 ∈ Set.Ioo (0 : ℝ) 1} := fun u hu hioo ↦
          hsub <| (inducedPatternPerm_empCellAff_of_injective hidx hioo).symm.trans hu
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsub, measureReal_def,
          measure_mono_null hsubE (ae_iff.mp hae), ENNReal.toReal_zero]
    let Inj := Finset.univ.filter fun idx : Fin π.size → Fin σ.size ↦ Function.Injective idx
    let Bad := Finset.univ.filter fun idx : Fin π.size → Fin σ.size ↦ ¬ Function.Injective idx
    have hsum_inj : ∑ idx ∈ Inj, c idx =
        (PatternPerm.embeddingCount π σ * π.size.factorial : ℕ) := by
      have hc_eq : ∀ idx ∈ Inj, c idx =
          if ∃ hidx : Function.Injective idx, injSubperm hidx = π then 1 else 0 := fun idx hm ↦ by
        have hidx := (Finset.mem_filter.mp hm).2; rw [hc_inj idx hidx]
        by_cases h1 : injSubperm hidx = π <;> simp [h1, hidx]
      rw [Finset.sum_congr rfl hc_eq, Finset.sum_boole, show
        (Inj.filter fun idx ↦ ∃ hidx : Function.Injective idx, injSubperm hidx = π) =
          Finset.univ.filter fun idx ↦ ∃ hidx : Function.Injective idx, injSubperm hidx = π from
          Finset.ext fun idx ↦ by simp only [Inj, Finset.mem_filter, Finset.mem_univ, true_and]
                                  exact ⟨fun ⟨_, hex⟩ ↦ hex, fun ⟨hidx, h⟩ ↦ ⟨hidx, hidx, h⟩⟩,
        card_injective_subperm_eq]
    have hcard_inj : Inj.card = σ.size.descFactorial π.size := by
      rw [show Inj.card = Fintype.card (Fin π.size ↪ Fin σ.size) from by
        rw [← Finset.card_univ]; exact Finset.card_bij
          (fun idx hm ↦ ⟨idx, (Finset.mem_filter.mp hm).2⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg DFunLike.coe h)
          (fun e _ ↦ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩, rfl⟩),
        Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
    have hcard_bad : (Bad.card : ℝ) =
        (σ.size : ℝ) ^ π.size - (σ.size.descFactorial π.size : ℝ) := by
      have htot : Inj.card + Bad.card = σ.size ^ π.size := by
        simpa [Inj, Bad] using Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin π.size → Fin σ.size)))
          (p := fun i ↦ Function.Injective i)
      linarith [show (σ.size.descFactorial π.size : ℝ) + Bad.card = (σ.size : ℝ) ^ π.size from by
        exact_mod_cast hcard_inj ▸ htot]
    let pinj : ℝ := (σ.size.descFactorial π.size : ℝ) / (σ.size : ℝ) ^ π.size
    have hpow_pos : (0 : ℝ) < (σ.size : ℝ) ^ π.size := pow_pos hn_pos π.size
    have hinj_term : ((σ.size : ℝ) ^ π.size)⁻¹ * (∑ idx ∈ Inj, c idx) =
        pinj * π.patternDensity σ := by
      have hch : (0 : ℝ) < σ.size.choose π.size := by exact_mod_cast Nat.choose_pos hle
      have hfac : (0 : ℝ) < π.size.factorial := by exact_mod_cast Nat.factorial_pos π.size
      have hd : (σ.size.descFactorial π.size : ℝ) =
          (π.size.factorial : ℝ) * (σ.size.choose π.size : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose σ.size π.size
      rw [hsum_inj, Nat.cast_mul, PatternPerm.patternDensity_def,
        ite_eq_left_iff.mpr fun h ↦ absurd hle h]
      dsimp only [pinj]; rw [hd]; field_simp [hpow_pos.ne', hch.ne', hfac.ne']
    have hbad_le : ((σ.size : ℝ) ^ π.size)⁻¹ * (∑ idx ∈ Bad, c idx) ≤ 1 - pinj :=
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun idx _ ↦ by
            have := hprob_c idx; exact measureReal_le_one)
          (inv_nonneg.mpr hpow_pos.le)).trans_eq <| by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_bad]; dsimp [pinj]
        field_simp [hpow_pos.ne']
    have hbad_nn : 0 ≤ ((σ.size : ℝ) ^ π.size)⁻¹ * (∑ idx ∈ Bad, c idx) :=
      mul_nonneg (inv_nonneg.mpr hpow_pos.le)
        (Finset.sum_nonneg fun idx _ ↦ by have := hprob_c idx; exact measureReal_nonneg)
    have hdiff : (empiricalPermuton σ.perm).patternDensity π - π.patternDensity σ =
        ((σ.size : ℝ) ^ π.size)⁻¹ * (∑ idx ∈ Bad, c idx) - (1 - pinj) * π.patternDensity σ := by
      rw [hemp_dens, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun idx ↦ Function.Injective idx) c, mul_add, hinj_term]; ring
    exact (by rw [hdiff, abs_le]; constructor <;>
        linarith [mul_nonneg (hbad_nn.trans hbad_le) (π.patternDensity_nonneg σ),
          mul_le_of_le_one_right (hbad_nn.trans hbad_le) (π.patternDensity_le_one σ)] :
      |(empiricalPermuton σ.perm).patternDensity π - π.patternDensity σ| ≤ 1 - pinj).trans
      (one_sub_descFactorial_div_pow_le σ.size_pos π.size_pos)
  · push Not at hle; rw [PatternPerm.patternDensity_of_size_lt hle, sub_zero,
      abs_of_nonneg ((empiricalPermuton σ.perm).patternDensity_nonneg π)]
    refine ((empiricalPermuton σ.perm).patternDensity_le_one π).trans ?_
    rw [le_div_iff₀ hn_pos, one_mul]; exact_mod_cast (by
      rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      exact (by omega : σ.size * 2 ≤ 2 * (π.size - 1)).trans
        (Nat.mul_le_mul_right _ (by have := σ.size_pos; omega)) : σ.size ≤ π.size.choose 2)

/-- If `(σ m)` is a family of finite permutations along a filter `F` with `(σ m).size → ∞` and
`empiricalPermuton (σ m).perm → μ` in `Permuton`, then `π.patternDensity (σ m) →
μ.patternDensity π` for every pattern `π`. -/
theorem tendsto_patternDensity_of_tendsto_empiricalPermuton {ι : Type*} {F : Filter ι}
    (π : PatternPerm) {σ : ι → PatternPerm} {μ : Permuton}
    (hsz : Tendsto (fun m ↦ (σ m).size) F atTop)
    (hemp : Tendsto (fun m ↦ empiricalPermuton (σ m).perm) F (𝓝 μ)) :
    Tendsto (fun m ↦ π.patternDensity (σ m)) F (𝓝 (μ.patternDensity π)) := by
  have hd := ((Permuton.continuous_patternDensity π).tendsto μ).comp hemp
  have herr : Tendsto (fun m ↦ (π.size.choose 2 : ℝ) / ((σ m).size : ℝ)) F (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hsz)).const_mul
        (π.size.choose 2 : ℝ)
  have hsub : Tendsto (fun m ↦ π.patternDensity (σ m) -
      (empiricalPermuton (σ m).perm).patternDensity π) F (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds herr (fun _ ↦ norm_nonneg _)
        fun m ↦ by
          rw [Real.norm_eq_abs, abs_sub_comm]
          exact abs_patternDensity_empiricalPermuton_sub_le π _
  simpa only [Function.comp_apply, add_sub_cancel, add_zero] using hd.add hsub

end ProbabilityTheory
