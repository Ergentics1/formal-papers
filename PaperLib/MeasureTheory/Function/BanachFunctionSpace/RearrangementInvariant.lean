module

public import PaperLib.MeasureTheory.Function.BanachFunctionSpace.Associate
public import PaperLib.MeasureTheory.Function.Equimeasurable
public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import PaperLib.MeasureTheory.Measure.AtomlessTransport
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort

/-!
# Rearrangement-Invariant Banach Function Spaces and Resonant Duality

Over a measure space $(\Omega, \Sigma, \mu)$, this module develops the rearrangement-invariant
theory of Köthe and Banach function spaces under standard Lean axioms:
1. **Decreasing rearrangement supplements**: monotone convergence
   `Measure.decreasingRearrangement_iSup` (with almost-everywhere `Tendsto` corollaries), disjoint
   signed-indicator rearrangement `Measure.decreasingRearrangement_enorm_indicator_sub_indicator`,
   pointwise finiteness on $(0, \infty)$ over finite measure spaces, and self-rearrangement of
   antitone right-continuous profiles on $(0, \infty)$.
2. **Equal-mass purely atomic measures (`IsEqualMassAtomic`)**: class definition, scalar-multiple
   stability, instances for `Measure.count` and uniform probability measures on `Fin n`, finite
   equal-mass atom decomposition over finite measure spaces (yielding quantized set measures and
   almost-everywhere constancy on each atom), and unified measurable subset splitting across
   `IsAtomless μ ∨ IsEqualMassAtomic μ`.
3. **Rearrangement-invariant Köthe spaces (`IsRearrangementInvariant`)**: equimeasurable lifting
   (`ofEquimeasurableENorm`), norm invariance `norm_eq_of_equimeasurableENorm`, and canonical
   `Lp ℝ p μ` instances over arbitrary measure spaces.
4. **Nested level-set attainment and Luxemburg–Hardy–Littlewood–Hölder inequality**: over finite
   measure spaces satisfying `IsAtomless μ ∨ IsEqualMassAtomic μ`, monotone finite chains of
   measurable sets admit measure-preserving realignments attaining `∫₀^{\mu(E_j)} w^*`, yielding
   integrability and the Hardy–Littlewood–Hölder sandwich
   `∫ ω, |h ω * f ω| ∂μ ≤ ∫_{(0, ∞)} |f|^* |h|^* ≤ ‖h‖_{X'} ‖f‖_X`.

## Main declarations

- `MeasureTheory.Measure.decreasingRearrangement_iSup`,
  `MeasureTheory.Measure.tendsto_decreasingRearrangement_of_ae_tendsto`,
  `MeasureTheory.Measure.tendsto_decreasingRearrangement_enorm_of_ae_abs_tendsto`,
  `MeasureTheory.Measure.decreasingRearrangement_enorm_indicator_sub_indicator`.
- `MeasureTheory.IsEqualMassAtomic`, `MeasureTheory.isEqualMassAtomic_iff`,
  `MeasureTheory.instIsEqualMassAtomicCount`, `MeasureTheory.instIsEqualMassAtomicUniformFin`,
  `MeasureTheory.IsEqualMassAtomic.exists_fin_isAtom_partition`.
- `MeasureTheory.IsRearrangementInvariant`, `MeasureTheory.isRearrangementInvariant_iff`,
  `MeasureTheory.ofEquimeasurableENorm`, `MeasureTheory.toAEEqFun_ofEquimeasurableENorm`,
  `MeasureTheory.norm_ofEquimeasurableENorm`, `MeasureTheory.norm_eq_of_equimeasurableENorm`,
  `MeasureTheory.Lp.instIsRearrangementInvariant`.
- `MeasureTheory.exists_monotone_measure_eq_and_setLIntegral_eq`,
  `MeasureTheory.integrableOn_decreasingRearrangement_mul`,
  `MeasureTheory.integral_decreasingRearrangement_mul_le`,
  `MeasureTheory.integral_abs_mul_le_integral_decreasingRearrangement_mul_and_le`.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Decreasing Rearrangement Supplements -/

namespace Measure

section RearrangementSupplements
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- **Monotone convergence for decreasing rearrangements**: for any monotone sequence
`f : ℕ → Ω → ℝ≥0∞`, taking the pointwise supremum commutes with `μ.decreasingRearrangement`. -/
theorem decreasingRearrangement_iSup {f : ℕ → Ω → ℝ≥0∞} (hf : Monotone f) (s : ℝ) :
    μ.decreasingRearrangement (fun x ↦ ⨆ n, f n x) s =
      ⨆ n, μ.decreasingRearrangement (f n) s := by
  refine eq_of_forall_lt_iff fun c ↦ ?_
  rw [μ.lt_decreasingRearrangement_iff,
    show {x | c < ⨆ n, f n x} = ⋃ n, {x | c < f n x} by ext x; simp [lt_iSup_iff],
    (show Monotone fun n ↦ {x | c < f n x} from
      fun _ _ hmn _ hx ↦ hx.trans_le (hf hmn _)).measure_iUnion,
    lt_iSup_iff, lt_iSup_iff]
  exact exists_congr fun n ↦ (μ.lt_decreasingRearrangement_iff).symm

/-- Almost-everywhere monotone convergence for `μ.decreasingRearrangement`: if `n ↦ f n x` is
monotone and converges to `g x` for `μ`-a.e. `x`, then `μ.decreasingRearrangement (f n) s`
converges to `μ.decreasingRearrangement g s`. -/
theorem tendsto_decreasingRearrangement_of_ae_tendsto {f : ℕ → Ω → ℝ≥0∞} {g : Ω → ℝ≥0∞}
    (hmono : ∀ᵐ x ∂μ, Monotone fun n ↦ f n x)
    (htend : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) (s : ℝ) :
    Tendsto (fun n ↦ μ.decreasingRearrangement (f n) s) atTop
      (𝓝 (μ.decreasingRearrangement g s)) := by
  let f' : ℕ → Ω → ℝ≥0∞ := fun n x ↦ ⨆ k ≤ n, f k x
  have hf'_mono : Monotone f' := fun m n hmn x ↦
    iSup₂_le fun k hk ↦ le_iSup₂_of_le k (hk.trans hmn) le_rfl
  have hf'_ae : ∀ n, f' n =ᵐ[μ] f n := fun n ↦ hmono.mono fun x hx ↦
    le_antisymm (iSup₂_le fun k hk ↦ hx hk) (le_iSup₂_of_le n le_rfl le_rfl)
  have hg_ae : g =ᵐ[μ] fun x ↦ ⨆ n, f' n x := by
    filter_upwards [hmono, htend] with x hx_mono hx_tend
    have heq : ∀ n, f' n x = f n x := fun n ↦
      le_antisymm (iSup₂_le fun k hk ↦ hx_mono hk) (le_iSup₂_of_le n le_rfl le_rfl)
    simp_rw [heq]
    exact tendsto_nhds_unique hx_tend (tendsto_atTop_iSup hx_mono)
  rw [μ.decreasingRearrangement_congr_ae hg_ae, μ.decreasingRearrangement_iSup hf'_mono s]
  refine (tendsto_atTop_iSup fun m n hmn ↦
    μ.decreasingRearrangement_mono (hf'_mono hmn) s).congr fun n ↦ ?_
  exact μ.decreasingRearrangement_congr_ae (hf'_ae n) ▸ rfl

/-- Almost-everywhere monotone absolute-value convergence for real-valued functions implies
pointwise convergence of the extended-norm decreasing rearrangements. -/
theorem tendsto_decreasingRearrangement_enorm_of_ae_abs_tendsto {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hmono : ∀ᵐ x ∂μ, Monotone fun n ↦ |f n x|)
    (htend : ∀ᵐ x ∂μ, Tendsto (fun n ↦ |f n x|) atTop (𝓝 |g x|)) (s : ℝ) :
    Tendsto (fun n ↦ μ.decreasingRearrangement (‖f n ·‖ₑ) s) atTop
      (𝓝 (μ.decreasingRearrangement (‖g ·‖ₑ) s)) := by
  refine μ.tendsto_decreasingRearrangement_of_ae_tendsto ?_ ?_ s
  · exact hmono.mono fun x hx m n hmn ↦ by
      simpa only [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hx hmn)
  · exact htend.mono fun x hx ↦ by
      have hc : Tendsto (fun n ↦ ENNReal.ofReal |f n x|) atTop (𝓝 (ENNReal.ofReal |g x|)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx
      simpa only [Real.eNorm_eq_ofReal_abs] using hc

/-- For `μ`-almost-disjoint sets `A, B ⊆ Ω`, the extended norm of the signed indicator
`1_A - 1_B : Ω → ℝ` has the same decreasing rearrangement as the unsigned indicator `1_{A ∪ B}`. -/
theorem decreasingRearrangement_enorm_indicator_sub_indicator_of_aeDisjoint {A B : Set Ω}
    (hAB : AEDisjoint μ A B) :
    μ.decreasingRearrangement
      (fun x ↦ ‖A.indicator (1 : Ω → ℝ) x - B.indicator (1 : Ω → ℝ) x‖ₑ) =
      μ.decreasingRearrangement ((A ∪ B).indicator 1) := by
  refine μ.decreasingRearrangement_congr_ae ?_
  have hae : ∀ᵐ x ∂μ, x ∉ A ∩ B := by
    rw [ae_iff, show {x : Ω | ¬ x ∉ A ∩ B} = A ∩ B by ext; simp]
    exact hAB
  filter_upwards [hae] with x hx
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
  · exact (hx ⟨hxA, hxB⟩).elim
  all_goals simp [hxA, hxB]

/-- **Disjoint signed-indicator rearrangement identity**: for disjoint sets `A, B ⊆ Ω`,
`μ.decreasingRearrangement (fun x ↦ ‖A.indicator 1 x - B.indicator 1 x‖ₑ)` equals
`μ.decreasingRearrangement ((A ∪ B).indicator 1)`. -/
theorem decreasingRearrangement_enorm_indicator_sub_indicator {A B : Set Ω} (hAB : Disjoint A B) :
    μ.decreasingRearrangement
      (fun x ↦ ‖A.indicator (1 : Ω → ℝ) x - B.indicator (1 : Ω → ℝ) x‖ₑ) =
      μ.decreasingRearrangement ((A ∪ B).indicator 1) :=
  μ.decreasingRearrangement_enorm_indicator_sub_indicator_of_aeDisjoint hAB.aedisjoint

/-- Over a finite measure space, the decreasing rearrangement of any measurable function finite
everywhere is strictly less than `∞` at every positive argument `s > 0`. -/
theorem decreasingRearrangement_lt_top_of_pos [IsFiniteMeasure μ] {w : Ω → ℝ≥0∞}
    (hw : Measurable w) (hfin : ∀ ω, w ω < ∞) {s : ℝ} (hs : 0 < s) :
    μ.decreasingRearrangement w s < ∞ := by
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  let S : ℕ → Set Ω := fun n ↦ {ω | (n : ℝ≥0∞) < w ω}
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦ measurableSet_lt measurable_const hw
  have hS_anti : Antitone S := fun m n hmn ω (hω : (n : ℝ≥0∞) < w ω) ↦
    (Nat.cast_le.mpr hmn).trans_lt hω
  have hS_inter : (⋂ n, S n) = ∅ := by
    ext ω; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
      not_lt, S]
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hfin ω).ne
    exact ⟨n, hn.le⟩
  have htend : Tendsto (fun n ↦ μ (S n)) atTop (𝓝 0) := by
    change Tendsto (μ ∘ S) atTop (𝓝 0)
    simpa only [hS_inter, measure_empty] using tendsto_measure_iInter_atTop
      (fun n ↦ (hS_meas n).nullMeasurableSet) hS_anti ⟨0, measure_ne_top μ (S 0)⟩
  have hge : ∀ n, ENNReal.ofReal s ≤ μ (S n) := fun n ↦ by
    have hn : (n : ℝ≥0∞) < μ.decreasingRearrangement w s := htop ▸ ENNReal.natCast_lt_top n
    exact (μ.lt_decreasingRearrangement_iff.mp hn).le
  exact (ENNReal.ofReal_pos.mpr hs).not_ge (ge_of_tendsto htend (Eventually.of_forall hge))

/-- An antitone function `p : ℝ → ℝ≥0∞` that is right-continuous at `s > 0` equals its own
decreasing rearrangement with respect to restricted Lebesgue measure on `(0, ∞)` at `s`. -/
theorem decreasingRearrangement_Ioi_of_antitone {p : ℝ → ℝ≥0∞} (hp_anti : Antitone p) {s : ℝ}
    (hs : 0 < s) (hp_cont : ContinuousWithinAt p (Ici s) s) :
    (volume.restrict (Ioi (0 : ℝ))).decreasingRearrangement p s = p s := by
  refine le_antisymm ?_ (le_of_forall_lt fun c hc ↦ ?_)
  · rw [decreasingRearrangement_le_iff, restrict_apply' measurableSet_Ioi]
    have hsub : {t : ℝ | p s < p t} ∩ Ioi 0 ⊆ Ioo 0 s := fun t ⟨hpt, ht0⟩ ↦
      ⟨ht0, by_contra fun hts ↦ hpt.not_ge (hp_anti (not_lt.mp hts))⟩
    exact (measure_mono hsub).trans_eq (by rw [Real.volume_Ioo, sub_zero])
  · rw [lt_decreasingRearrangement_iff]
    have hev : {t : ℝ | c < p t} ∈ 𝓝[≥] s := hp_cont.eventually (lt_mem_nhds hc)
    rw [Metric.mem_nhdsWithin_iff] at hev
    obtain ⟨δ, hδ_pos, hδ⟩ := hev
    have hsub : Ioo 0 (s + δ / 2) ⊆ {t : ℝ | c < p t} ∩ Ioi 0 := fun t ⟨ht0, hts⟩ ↦ by
      refine ⟨?_, ht0⟩
      rcases lt_or_ge t s with hlt | hge
      · exact hc.trans_le (hp_anti hlt.le)
      · refine hδ ⟨?_, hge⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
        linarith
    rw [restrict_apply' measurableSet_Ioi]
    calc ENNReal.ofReal s < ENNReal.ofReal (s + δ / 2) :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      _ = volume (Ioo 0 (s + δ / 2)) := by rw [Real.volume_Ioo, sub_zero]
      _ ≤ volume ({t : ℝ | c < p t} ∩ Ioi 0) := measure_mono hsub

end RearrangementSupplements

end Measure

/-! ### 2. Equal-Mass Purely Atomic Measures (`IsEqualMassAtomic`) -/

section EqualMassAtomic
variable {Ω : Type*} [MeasurableSpace Ω]

/-- A measure `μ` is *equal-mass purely atomic* if it is purely atomic (`IsPurelyAtomic μ`) and
every pair of `μ`-atoms has equal measure. -/
class IsEqualMassAtomic (μ : Measure Ω) : Prop extends IsPurelyAtomic μ where
  /-- Any two `μ`-atoms carry the same mass. -/
  measure_eq_of_isAtom : ∀ ⦃A B : Set Ω⦄, μ.IsAtom A → μ.IsAtom B → μ A = μ B

/-- Defining equivalence for `MeasureTheory.IsEqualMassAtomic`. -/
@[simp, grind =]
theorem isEqualMassAtomic_iff {μ : Measure Ω} :
    IsEqualMassAtomic μ ↔
      (∀ ⦃A : Set Ω⦄, MeasurableSet A → 0 < μ A → ∃ B, B ⊆ A ∧ μ.IsAtom B) ∧
        ∀ ⦃A B : Set Ω⦄, μ.IsAtom A → μ.IsAtom B → μ A = μ B :=
  ⟨fun h ↦ ⟨h.exists_isAtom_subset, h.measure_eq_of_isAtom⟩,
    fun ⟨h₁, h₂⟩ ↦ { exists_isAtom_subset := h₁, measure_eq_of_isAtom := h₂ }⟩

/-- The zero measure is equal-mass purely atomic. -/
instance instIsEqualMassAtomicZero : IsEqualMassAtomic (0 : Measure Ω) where
  measure_eq_of_isAtom _ _ hA _ := (lt_irrefl 0 hA.pos).elim

/-- Every Dirac point mass `Measure.dirac x` is equal-mass purely atomic. -/
instance instIsEqualMassAtomicDirac (x : Ω) : IsEqualMassAtomic (Measure.dirac x) where
  measure_eq_of_isAtom A B hA hB := by
    have h1 : ∀ {C : Set Ω}, (Measure.dirac x).IsAtom C → Measure.dirac x C = 1 := fun {C} hC ↦ by
      rcases hC with ⟨hCm, hCpos, _⟩
      have hxC : x ∈ C := by_contra fun hx ↦ by simp [Measure.dirac_apply' x hCm, hx] at hCpos
      exact Measure.dirac_apply_of_mem hxC
    exact (h1 hA).trans (h1 hB).symm

/-- Scaling an equal-mass purely atomic measure by any finite scalar `c ≠ ∞` preserves
`IsEqualMassAtomic`. -/
theorem IsEqualMassAtomic.smul {μ : Measure Ω} [IsEqualMassAtomic μ] {c : ℝ≥0∞} (hc : c ≠ ∞) :
    IsEqualMassAtomic (c • μ) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [zero_smul]; infer_instance
  · have hatom_iff : ∀ {D : Set Ω}, (c • μ).IsAtom D ↔ μ.IsAtom D := fun {D} ↦ by
      simp only [Measure.isAtom_iff, smul_apply, smul_eq_mul, ENNReal.mul_pos_iff,
        pos_iff_ne_zero.mpr hc0, true_and, mul_eq_zero, hc0, false_or,
        ENNReal.mul_right_inj hc0 hc]
    refine {
      exists_isAtom_subset := fun A hA hpos ↦ ?_
      measure_eq_of_isAtom := fun A B hA hB ↦ ?_ }
    · rw [smul_apply, smul_eq_mul, ENNReal.mul_pos_iff] at hpos
      obtain ⟨B, hBA, hB⟩ := IsPurelyAtomic.exists_isAtom_subset hA hpos.2
      exact ⟨B, hBA, hatom_iff.mpr hB⟩
    · simp only [smul_apply, smul_eq_mul]
      exact congrArg (c * ·) (IsEqualMassAtomic.measure_eq_of_isAtom
        (hatom_iff.mp hA) (hatom_iff.mp hB))

/-- Scaling an equal-mass purely atomic measure by `c : ℝ≥0` preserves `IsEqualMassAtomic`. -/
instance instIsEqualMassAtomicNNRealSMul {μ : Measure Ω} [IsEqualMassAtomic μ] (c : ℝ≥0) :
    IsEqualMassAtomic (c • μ) :=
  IsEqualMassAtomic.smul (c := (c : ℝ≥0∞)) ENNReal.coe_ne_top

/-- Counting measure on any measurable space with measurable singletons (in particular on `Fin n`)
is equal-mass purely atomic, with every atom having measure `1`. -/
instance instIsEqualMassAtomicCount [MeasurableSingletonClass Ω] :
    IsEqualMassAtomic (Measure.count : Measure Ω) where
  exists_isAtom_subset A _ hpos := by
    have hne : A.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ by simp [h0] at hpos
    obtain ⟨x, hx⟩ := hne
    refine ⟨{x}, singleton_subset_iff.mpr hx,
      ⟨measurableSet_singleton x, by simp, fun B hBx _ ↦ ?_⟩⟩
    rcases subset_singleton_iff_eq.mp hBx with rfl | rfl
    · exact Or.inl measure_empty
    · exact Or.inr rfl
  measure_eq_of_isAtom A B hA hB := by
    have h1 : ∀ {C : Set Ω}, (Measure.count : Measure Ω).IsAtom C → Measure.count C = 1 :=
      fun {C} hC ↦ by
        rcases hC with ⟨_, hCpos, hCsub⟩
        obtain ⟨x, hx⟩ : C.Nonempty := nonempty_iff_ne_empty.mpr fun h0 ↦ by
          rw [h0, measure_empty] at hCpos; exact (lt_irrefl 0 hCpos).elim
        have hx1 : Measure.count ({x} : Set Ω) = 1 := Measure.count_singleton x
        rcases hCsub {x} (singleton_subset_iff.mpr hx) (measurableSet_singleton x) with h0 | hfull
        · exact absurd (hx1.symm.trans h0) one_ne_zero
        · exact hfull.symm.trans hx1
    exact (h1 hA).trans (h1 hB).symm

/-- Counting measure on `Fin n` satisfies `IsEqualMassAtomic`. -/
theorem isEqualMassAtomic_count_fin (n : ℕ) :
    IsEqualMassAtomic (Measure.count : Measure (Fin n)) :=
  inferInstance

/-- The uniform probability measure `(n : ℝ≥0∞)⁻¹ • Measure.count` on `Fin n` (`[NeZero n]`)
satisfies `IsEqualMassAtomic`. -/
instance instIsEqualMassAtomicUniformFin (n : ℕ) [NeZero n] :
    IsEqualMassAtomic ((n : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin n))) :=
  IsEqualMassAtomic.smul (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne n)))

private noncomputable def atomRemAux (μ : Measure Ω) [IsPurelyAtomic μ] :
    ℕ → {R : Set Ω // MeasurableSet R}
  | 0 => ⟨univ, MeasurableSet.univ⟩
  | k + 1 =>
    let R := atomRemAux μ k
    if h : 0 < μ R.1 then
      let B := (IsPurelyAtomic.exists_isAtom_subset R.2 h).choose
      have hBm : MeasurableSet B :=
        (IsPurelyAtomic.exists_isAtom_subset R.2 h).choose_spec.2.measurableSet
      ⟨R.1 \ B, R.2.diff hBm⟩
    else R

private noncomputable def atomPieceAux (μ : Measure Ω) [IsPurelyAtomic μ] (k : ℕ) : Set Ω :=
  let R := atomRemAux μ k
  if h : 0 < μ R.1 then (IsPurelyAtomic.exists_isAtom_subset R.2 h).choose else ∅

private lemma atomPieceAux_spec_of_pos (μ : Measure Ω) [IsPurelyAtomic μ] {k : ℕ}
    (hk : 0 < μ (atomRemAux μ k).1) :
    atomPieceAux μ k ⊆ (atomRemAux μ k).1 ∧ μ.IsAtom (atomPieceAux μ k) ∧
      (atomRemAux μ (k + 1)).1 = (atomRemAux μ k).1 \ atomPieceAux μ k := by
  dsimp only [atomPieceAux, atomRemAux]
  split_ifs
  exact ⟨(IsPurelyAtomic.exists_isAtom_subset (atomRemAux μ k).2 hk).choose_spec.1,
    (IsPurelyAtomic.exists_isAtom_subset (atomRemAux μ k).2 hk).choose_spec.2, rfl⟩

/-- **Finite equal-mass atom decomposition**: over a nonzero finite measure space `(Ω, μ)` with
`[IsEqualMassAtomic μ]`, there exist `n ≥ 1`, a common atom mass `0 < a < ∞`, and pairwise disjoint
`μ`-atoms `A : Fin n → Set Ω` of measure `a` exhausting `Ω` up to a `μ`-null set. Consequently,
every measurable set `M` has quantized measure `#{i | μ (M ∩ A i) = a} * a`. -/
theorem IsEqualMassAtomic.exists_fin_isAtom_partition (μ : Measure Ω) [IsFiniteMeasure μ]
    [IsEqualMassAtomic μ] (hμ : μ ≠ 0) :
    ∃ (n : ℕ) (a : ℝ≥0∞) (A : Fin n → Set Ω),
      1 ≤ n ∧ 0 < a ∧ a < ∞ ∧ Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
      (∀ i, μ.IsAtom (A i)) ∧ (∀ i, μ (A i) = a) ∧ μ (univ \ ⋃ i, A i) = 0 ∧
      ∀ ⦃M : Set Ω⦄, MeasurableSet M →
        μ M = (Finset.univ.filter fun i ↦ μ (M ∩ A i) = a).card * a := by
  classical
  have huniv_pos : 0 < μ univ := Measure.measure_univ_pos.mpr hμ
  obtain ⟨A₀, -, hA₀⟩ := IsPurelyAtomic.exists_isAtom_subset MeasurableSet.univ huniv_pos
  let a : ℝ≥0∞ := μ A₀
  have ha_pos : 0 < a := hA₀.pos
  have ha_lt_top : a < ∞ := measure_lt_top μ A₀
  have hmass : ∀ {B : Set Ω}, μ.IsAtom B → μ B = a := fun hB ↦
    IsEqualMassAtomic.measure_eq_of_isAtom hB hA₀
  have hsum_rem : ∀ k : ℕ, (∀ j < k, 0 < μ (atomRemAux μ j).1) →
      μ (atomRemAux μ k).1 + (k : ℝ≥0∞) * a = μ univ := by
    intro k
    induction k with
    | zero => intro _; simp [atomRemAux]
    | succ k ih =>
      intro hall
      have hk : 0 < μ (atomRemAux μ k).1 := hall k (Nat.lt_succ_self k)
      obtain ⟨hsub, hatom, hrem_eq⟩ := atomPieceAux_spec_of_pos μ hk
      have hBm : MeasurableSet (atomPieceAux μ k) := hatom.measurableSet
      have hsplit : μ ((atomRemAux μ k).1 \ atomPieceAux μ k) + μ (atomPieceAux μ k) =
          μ (atomRemAux μ k).1 := by
        rw [← measure_union disjoint_sdiff_self_left hBm, sdiff_union_of_subset hsub]
      rw [← hrem_eq, hmass hatom] at hsplit
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc,
        show μ (atomRemAux μ (k + 1)).1 + (k : ℝ≥0∞) * a + a =
          (μ (atomRemAux μ (k + 1)).1 + a) + (k : ℝ≥0∞) * a by ac_rfl, hsplit]
      exact ih fun j hj ↦ hall j (Nat.lt_succ_of_lt hj)
  have hex_zero : ∃ m : ℕ, μ (atomRemAux μ m).1 = 0 := by
    by_contra hno; push Not at hno
    have hall : ∀ j : ℕ, 0 < μ (atomRemAux μ j).1 := fun j ↦ pos_iff_ne_zero.mpr (hno j)
    obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt
      (ENNReal.div_lt_top (measure_ne_top μ univ) ha_pos.ne').ne
    rw [ENNReal.div_lt_iff (Or.inl ha_pos.ne') (Or.inl ha_lt_top.ne)] at hK
    have hle : (K : ℝ≥0∞) * a ≤ μ univ := by
      rw [← hsum_rem K fun j _ ↦ hall j]; exact le_add_self
    exact hK.not_ge hle
  let n : ℕ := Nat.find hex_zero
  have hn_zero : μ (atomRemAux μ n).1 = 0 := Nat.find_spec hex_zero
  have hn_pos_before : ∀ j < n, 0 < μ (atomRemAux μ j).1 := fun j hj ↦
    pos_iff_ne_zero.mpr (Nat.find_min hex_zero hj)
  have hn_ge_one : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun hn0 ↦
    huniv_pos.ne' (by simpa [hn0, atomRemAux] using hn_zero)
  let A : Fin n → Set Ω := fun i ↦ atomPieceAux μ i.1
  have hA_atom : ∀ i, μ.IsAtom (A i) := fun i ↦
    (atomPieceAux_spec_of_pos μ (hn_pos_before i.1 i.2)).2.1
  have hA_mass : ∀ i, μ (A i) = a := fun i ↦ hmass (hA_atom i)
  have hrem_anti : ∀ j₁ j₂, j₁ ≤ j₂ → (atomRemAux μ j₂).1 ⊆ (atomRemAux μ j₁).1 := by
    intro j₁ j₂ hle
    induction hle with
    | refl => exact Subset.rfl
    | @step m _ ih =>
      refine Subset.trans ?_ ih
      dsimp only [atomRemAux]
      split_ifs <;> simp [sdiff_subset]
  have hA_disj : Pairwise (fun i j ↦ Disjoint (A i) (A j)) := by
    refine Pairwise.of_lt fun i j hij ↦ ?_
    have hi_spec := atomPieceAux_spec_of_pos μ (hn_pos_before i.1 i.2)
    have hj_spec := atomPieceAux_spec_of_pos μ (hn_pos_before j.1 j.2)
    have hj_sub : A j ⊆ (atomRemAux μ i.1).1 \ A i :=
      hj_spec.1.trans ((hrem_anti (i.1 + 1) j.1 hij).trans_eq hi_spec.2.2)
    exact disjoint_sdiff_self_right.mono_right hj_sub
  have hrem_eq_sdiff : ∀ k ≤ n,
      (atomRemAux μ k).1 = univ \ ⋃ j ∈ Finset.range k, atomPieceAux μ j := by
    intro k hk
    induction k with
    | zero => simp [atomRemAux]
    | succ k ih =>
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      obtain ⟨_, _, hstep⟩ := atomPieceAux_spec_of_pos μ (hn_pos_before k hk_lt)
      rw [hstep, ih hk_lt.le, Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
      ext ω; simp only [Set.mem_sdiff, mem_union]; tauto
  have huniv_sdiff : μ (univ \ ⋃ i, A i) = 0 := by
    have heq : (univ \ ⋃ i : Fin n, A i) = (atomRemAux μ n).1 := by
      rw [hrem_eq_sdiff n le_rfl]
      congr 1; ext ω; simp only [mem_iUnion, Finset.mem_range, A]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨j, hj, hω⟩ ↦ ⟨⟨j, hj⟩, hω⟩⟩
    rw [heq, hn_zero]
  refine ⟨n, a, A, hn_ge_one, ha_pos, ha_lt_top, hA_disj, hA_atom, hA_mass, huniv_sdiff,
    fun M hM ↦ ?_⟩
  have hM_null : μ (M \ ⋃ i, A i) = 0 :=
    measure_mono_null (Set.sdiff_subset_sdiff_left (Set.subset_univ M)) huniv_sdiff
  have hM_split : M = (M ∩ ⋃ i, A i) ∪ (M \ ⋃ i, A i) := (Set.inter_union_sdiff M _).symm
  have hAm : ∀ i, MeasurableSet (A i) := fun i ↦ (hA_atom i).measurableSet
  have h_lhs : μ M = μ ((M ∩ ⋃ i, A i) ∪ (M \ ⋃ i, A i)) := congrArg μ hM_split
  have h_disj : Disjoint (M ∩ ⋃ i, A i) (M \ ⋃ i, A i) :=
    Set.disjoint_iff.mpr fun _ ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ h2 h1
  rw [h_lhs, measure_union h_disj (hM.diff (MeasurableSet.iUnion hAm)),
    hM_null, add_zero, inter_iUnion,
    measure_iUnion (fun i j hij ↦ (hA_disj hij).mono inter_subset_right inter_subset_right)
      (fun i ↦ hM.inter (hAm i)),
    tsum_fintype]
  have hterm : ∀ i : Fin n,
      μ (M ∩ A i) = if μ (M ∩ A i) = a then a else 0 := fun i ↦ by
    rcases (hA_atom i).measure_eq_zero_or_eq' (M ∩ A i) inter_subset_right (hM.inter (hAm i)) with
      h0 | hfull
    · rw [h0]; split_ifs with h0a; exacts [h0a, rfl]
    · rw [hfull, hA_mass i]; split_ifs with h_eq; exacts [rfl, (h_eq rfl).elim]
  have hsum_eq : (∑ i : Fin n, μ (M ∩ A i)) =
      ∑ i : Fin n, if μ (M ∩ A i) = a then a else 0 := Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hsum_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

/-- Every `μ`-a.e.-measurable map into a standard Borel space is `μ`-a.e. constant on every finite
`μ`-atom. -/
theorem exists_ae_eq_const_restrict_of_isAtom {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Set Ω} (hA : μ.IsAtom A) {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    {g : Ω → Y} (hg : AEMeasurable g μ) :
    ∃ c : Y, g =ᵐ[μ.restrict A] fun _ ↦ c :=
  hg.restrict.exists_ae_eq_const_restrict_of_atom (measure_ne_top μ A) hA

/-- **Unified measurable subset splitting on resonant finite measure spaces**: if `(Ω, μ)` is a
finite measure space satisfying `IsAtomless μ ∨ IsEqualMassAtomic μ`, and `U, W, E ⊆ Ω` are
measurable sets with `U ⊆ W` and `μ U ≤ μ E ≤ μ W`, there exists a measurable subset `Δ ⊆ W \ U`
such that `μ Δ = μ E - μ U` (hence `μ (U ∪ Δ) = μ E`). -/
private lemma exists_subset_sdiff_measure_eq {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ) {U W E : Set Ω} (hUm : MeasurableSet U)
    (hWm : MeasurableSet W) (hEm : MeasurableSet E) (hUW : U ⊆ W) (hUE : μ U ≤ μ E)
    (hEW : μ E ≤ μ W) :
    ∃ Δ, MeasurableSet Δ ∧ Δ ⊆ W \ U ∧ μ Δ = μ E - μ U := by
  classical
  rcases hμ with h_atomless | h_atomic
  · have hdiff : μ E - μ U ≤ μ (W \ U) := by
      rw [measure_sdiff hUW hUm.nullMeasurableSet (measure_ne_top μ U)]
      exact tsub_le_tsub_right hEW (μ U)
    exact h_atomless.exists_subset_measure_eq (hWm.diff hUm) hdiff
  · by_cases hμ0 : μ = 0
    · exact ⟨∅, MeasurableSet.empty, empty_subset _, by simp [hμ0]⟩
    · obtain ⟨n, a, A, _, ha_pos, ha_lt, hA_disj, hA_atom, _, _, hquant⟩ :=
        IsEqualMassAtomic.exists_fin_isAtom_partition μ hμ0
      let S : Set Ω → Finset (Fin n) := fun M ↦ Finset.univ.filter fun i ↦ μ (M ∩ A i) = a
      have hSU_sub : S U ⊆ S W := fun i hi ↦ by
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.mem_univ i, ?_⟩
        have hpos : 0 < μ (W ∩ A i) :=
          ha_pos.trans_le (hi.2.symm.trans_le (measure_mono (inter_subset_inter_left _ hUW)))
        rcases (hA_atom i).measure_eq_zero_or_eq' (W ∩ A i) inter_subset_right
          (hWm.inter (hA_atom i).measurableSet) with h0 | hfull
        · exact (hpos.ne' h0).elim
        · exact hfull.trans (by
            have hU_le := (measure_mono (inter_subset_inter_left (A i) hUW)).trans_eq hfull
            exact le_antisymm ((hA_atom i).measure_eq_zero_or_eq' (U ∩ A i) inter_subset_right
              (hUm.inter (hA_atom i).measurableSet)
              |>.resolve_left (hi.2 ▸ ha_pos.ne') |>.symm.trans hi.2).le
              (hi.2 ▸ hU_le))
      have hcard_UE : (S U).card ≤ (S E).card := by
        have h1 := hUE; rw [hquant hUm, hquant hEm] at h1
        exact Nat.cast_le.mp ((ENNReal.mul_le_mul_iff_left ha_pos.ne' ha_lt.ne).mp h1)
      have hcard_EW : (S E).card ≤ (S W).card := by
        have h1 := hEW; rw [hquant hEm, hquant hWm] at h1
        exact Nat.cast_le.mp ((ENNReal.mul_le_mul_iff_left ha_pos.ne' ha_lt.ne).mp h1)
      have hk_le : (S E).card - (S U).card ≤ (S W \ S U).card := by
        rw [Finset.card_sdiff_of_subset hSU_sub]
        exact Nat.sub_le_sub_right hcard_EW _
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hk_le
      have hAm : ∀ i, MeasurableSet (A i) := fun i ↦ (hA_atom i).measurableSet
      let Δ : Set Ω := ⋃ i ∈ T, (W \ U) ∩ A i
      have hΔm : MeasurableSet Δ :=
        Finset.measurableSet_biUnion T fun i _ ↦ (hWm.diff hUm).inter (hAm i)
      have hΔ_sub : Δ ⊆ W \ U := iUnion₂_subset fun _ _ ↦ inter_subset_left
      refine ⟨Δ, hΔm, hΔ_sub, ?_⟩
      have hΔ_disj : (T : Set (Fin n)).PairwiseDisjoint fun i ↦ (W \ U) ∩ A i :=
        fun i _ j _ hij ↦ (hA_disj hij).mono inter_subset_right inter_subset_right
      rw [measure_biUnion_finset hΔ_disj fun i _ ↦ (hWm.diff hUm).inter (hAm i)]
      have hTi : ∀ i ∈ T, μ ((W \ U) ∩ A i) = a := fun i hi ↦ by
        have hi_mem := Finset.mem_sdiff.mp (hT_sub hi)
        have hiW : μ (W ∩ A i) = a := (Finset.mem_filter.mp hi_mem.1).2
        have hiU_ne : μ (U ∩ A i) ≠ a := fun h ↦
          hi_mem.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        have hiU0 : μ (U ∩ A i) = 0 := by
          rcases (hA_atom i).measure_eq_zero_or_eq' (U ∩ A i) inter_subset_right
            (hUm.inter (hAm i)) with h0 | hfull
          · exact h0
          · have hAi_eq : μ (A i) = a := by
              rcases (hA_atom i).measure_eq_zero_or_eq' (W ∩ A i) inter_subset_right
                (hWm.inter (hAm i)) with h0' | hfull'
              · exact (ha_pos.ne' (hiW.symm.trans h0')).elim
              · exact hfull'.symm.trans hiW
            exact (hiU_ne (hfull.trans hAi_eq)).elim
        have hsdiff : (W \ U) ∩ A i = (W ∩ A i) \ (U ∩ A i) := by
          ext ω; simp only [mem_inter_iff, Set.mem_sdiff]; tauto
        rw [hsdiff, measure_sdiff (inter_subset_inter_left _ hUW)
          (hUm.inter (hAm i)).nullMeasurableSet (by simp [hiU0]), hiW, hiU0, tsub_zero]
      have hcast : (↑((S E).card - (S U).card) : ℝ≥0∞) =
          (↑(S E).card : ℝ≥0∞) - (↑(S U).card : ℝ≥0∞) := by
        have hadd : ((S E).card - (S U).card + (S U).card : ℕ) = (S E).card :=
          Nat.sub_add_cancel hcard_UE
        have hcast_add : (((S E).card - (S U).card : ℕ) : ℝ≥0∞) + ((S U).card : ℝ≥0∞) =
            ((S E).card : ℝ≥0∞) := by
          rw [← Nat.cast_add, hadd]
        exact ENNReal.eq_sub_of_add_eq (ENNReal.natCast_ne_top _) hcast_add
      rw [Finset.sum_congr rfl hTi, Finset.sum_const, nsmul_eq_mul, hT_card, hcast,
        ENNReal.sub_mul (fun _ _ ↦ ha_lt.ne), ← hquant hEm, ← hquant hUm]

end EqualMassAtomic

/-! ### 3. Rearrangement-Invariant Köthe and Banach Function Spaces -/

section RearrangementInvariantDefs
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Type*)
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [KoetheFunctionSpace μ X]

/-- A Köthe function space `X` over `(Ω, μ)` is *rearrangement-invariant* if whenever `f : X` and
`g : Ω →ₘ[μ] ℝ` are norm-equimeasurable (`EquimeasurableENorm g μ (toAEEqFun f) μ`), `g` belongs to
the range of `toAEEqFun` with equal norm `‖h‖ = ‖f‖`. -/
class IsRearrangementInvariant : Prop where
  /-- Every `g ∈ L⁰(μ)` norm-equimeasurable with `toAEEqFun f` lifts to `h : X` with `‖h‖ = ‖f‖`. -/
  exists_toAEEqFun_eq_and_norm_eq : ∀ (f : X) (g : Ω →ₘ[μ] ℝ),
    EquimeasurableENorm g μ (KoetheFunctionSpace.toAEEqFun (μ := μ) f) μ →
    ∃ h : X, KoetheFunctionSpace.toAEEqFun (μ := μ) h = g ∧ ‖h‖ = ‖f‖

/-- Defining equivalence for `MeasureTheory.IsRearrangementInvariant`. -/
@[grind =]
theorem isRearrangementInvariant_iff :
    IsRearrangementInvariant μ X ↔
      ∀ (f : X) (g : Ω →ₘ[μ] ℝ),
        EquimeasurableENorm g μ (KoetheFunctionSpace.toAEEqFun (μ := μ) f) μ →
        ∃ h : X, KoetheFunctionSpace.toAEEqFun (μ := μ) h = g ∧ ‖h‖ = ‖f‖ :=
  ⟨fun h ↦ h.exists_toAEEqFun_eq_and_norm_eq, fun h ↦ ⟨h⟩⟩

end RearrangementInvariantDefs

section RearrangementInvariantAPI
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [KoetheFunctionSpace μ X] [IsRearrangementInvariant μ X]

/-- Construct the preimage in `X` of `g : Ω →ₘ[μ] ℝ` given that `g` is norm-equimeasurable with
`toAEEqFun f`. -/
@[expose] def ofEquimeasurableENorm {f : X} {g : Ω →ₘ[μ] ℝ}
    (h : EquimeasurableENorm g μ (KoetheFunctionSpace.toAEEqFun (μ := μ) f) μ) : X :=
  (IsRearrangementInvariant.exists_toAEEqFun_eq_and_norm_eq f g h).choose

/-- Defining identity for `MeasureTheory.ofEquimeasurableENorm`. -/
theorem ofEquimeasurableENorm_def {f : X} {g : Ω →ₘ[μ] ℝ}
    (h : EquimeasurableENorm g μ (KoetheFunctionSpace.toAEEqFun (μ := μ) f) μ) :
    ofEquimeasurableENorm h =
      (IsRearrangementInvariant.exists_toAEEqFun_eq_and_norm_eq f g h).choose :=
  rfl

/-- The `L⁰(μ)` class of `ofEquimeasurableENorm h` equals `g`. -/
@[simp, grind =]
theorem toAEEqFun_ofEquimeasurableENorm {f : X} {g : Ω →ₘ[μ] ℝ}
    (h : EquimeasurableENorm g μ (KoetheFunctionSpace.toAEEqFun (μ := μ) f) μ) :
    KoetheFunctionSpace.toAEEqFun (μ := μ) (ofEquimeasurableENorm h) = g :=
  (IsRearrangementInvariant.exists_toAEEqFun_eq_and_norm_eq f g h).choose_spec.1

/-- The norm of `ofEquimeasurableENorm h` equals `‖f‖`. -/
@[simp, grind =]
theorem norm_ofEquimeasurableENorm {f : X} {g : Ω →ₘ[μ] ℝ}
    (h : EquimeasurableENorm g μ (KoetheFunctionSpace.toAEEqFun (μ := μ) f) μ) :
    ‖ofEquimeasurableENorm h‖ = ‖f‖ :=
  (IsRearrangementInvariant.exists_toAEEqFun_eq_and_norm_eq f g h).choose_spec.2

/-- Norm-equimeasurable elements of a rearrangement-invariant Köthe function space have equal
norms. -/
theorem norm_eq_of_equimeasurableENorm {f g : X}
    (h : EquimeasurableENorm (KoetheFunctionSpace.toAEEqFun (μ := μ) f) μ
      (KoetheFunctionSpace.toAEEqFun (μ := μ) g) μ) :
    ‖f‖ = ‖g‖ := by
  have hf_eq : f = ofEquimeasurableENorm h :=
    KoetheFunctionSpace.ext (toAEEqFun_ofEquimeasurableENorm h).symm
  exact hf_eq ▸ norm_ofEquimeasurableENorm h

end RearrangementInvariantAPI

namespace Lp

/-- Over an arbitrary measure space `(Ω, μ)`, `Lp ℝ p μ` (`1 ≤ p ≤ ∞`) is rearrangement-invariant.
-/
instance instIsRearrangementInvariant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] : IsRearrangementInvariant μ (Lp ℝ p μ) where
  exists_toAEEqFun_eq_and_norm_eq f g h := by
    have heLp : eLpNorm g p μ = eLpNorm f p μ :=
      h.eLpNorm_eq g.aestronglyMeasurable (Lp.aestronglyMeasurable f) p
    refine ⟨⟨g, Lp.mem_Lp_iff_eLpNorm_lt_top.mpr (heLp.trans_lt (Lp.eLpNorm_lt_top f))⟩, rfl, ?_⟩
    simp only [Lp.norm_def]
    exact congrArg ENNReal.toReal heLp

end Lp

/-! ### 4. Nested Level-Set Attainment and Luxemburg–Hardy–Littlewood–Hölder Inequality -/

section NestedLevelSetAndHolder
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma measure_le_measure_setOf_decreasingRearrangement_le [IsFiniteMeasure μ]
    {w : Ω → ℝ≥0∞} (hw : Measurable w) (hfin : ∀ ω, w ω < ∞) {L : Set Ω} (hL_pos : 0 < μ L) :
    μ L ≤ μ {ω | μ.decreasingRearrangement w (μ.real L) ≤ w ω} := by
  let r : ℝ := μ.real L
  have hr_pos : 0 < r := ENNReal.toReal_pos hL_pos.ne' (measure_ne_top μ L)
  have hofReal_r : ENNReal.ofReal r = μ L := ENNReal.ofReal_toReal (measure_ne_top μ L)
  let c : ℝ≥0∞ := μ.decreasingRearrangement w r
  rcases eq_or_ne c 0 with hc0 | hc_ne
  · simp only [r, c] at hc0
    rw [hc0]
    exact (measure_mono (subset_univ L)).trans_eq (congrArg μ (by ext ω; simp))
  · have hc_lt_top : c < ∞ := μ.decreasingRearrangement_lt_top_of_pos hw hfin hr_pos
    have hc_real_pos : 0 < c.toReal := ENNReal.toReal_pos hc_ne hc_lt_top.ne
    let d : ℕ → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (c.toReal - 1 / ((m : ℝ) + 1))
    let S : ℕ → Set Ω := fun m ↦ {ω | d m < w ω}
    have hS_meas : ∀ m, MeasurableSet (S m) := fun m ↦ measurableSet_lt measurable_const hw
    have hd_mono : Monotone d := fun m₁ m₂ hm ↦ ENNReal.ofReal_le_ofReal <| by gcongr
    have hS_anti : Antitone S := fun m₁ m₂ hm ω (hω : d m₂ < w ω) ↦
      (hd_mono hm).trans_lt hω
    have hL_le_S : ∀ m, μ L ≤ μ (S m) := fun m ↦ by
      have hd_lt_c : d m < c := by
        rw [← ENNReal.ofReal_toReal hc_lt_top.ne]
        refine (ENNReal.ofReal_lt_ofReal_iff hc_real_pos).mpr ?_
        linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
      exact hofReal_r ▸ (μ.lt_decreasingRearrangement_iff.mp hd_lt_c).le
    have hd_tend : Tendsto d atTop (𝓝 c) := by
      have h1 : Tendsto (fun m : ℕ ↦ c.toReal - 1 / ((m : ℝ) + 1)) atTop (𝓝 (c.toReal - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at h1
      have hc_tend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (c.toReal - 1 / ((m : ℝ) + 1))) atTop
          (𝓝 (ENNReal.ofReal c.toReal)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
      simpa only [ENNReal.ofReal_toReal hc_lt_top.ne] using hc_tend
    have hinter_sub : (⋂ m, S m) ⊆ {ω | c ≤ w ω} := fun ω hω ↦
      le_of_tendsto hd_tend (Eventually.of_forall fun m ↦ (mem_iInter.mp hω m).le)
    have htend : Tendsto (fun m ↦ μ (S m)) atTop (𝓝 (μ (⋂ m, S m))) :=
      tendsto_measure_iInter_atTop (fun m ↦ (hS_meas m).nullMeasurableSet) hS_anti
        ⟨0, measure_ne_top μ (S 0)⟩
    exact (ge_of_tendsto htend (Eventually.of_forall hL_le_S)).trans (measure_mono hinter_sub)

private lemma setLIntegral_eq_lintegral_decreasingRearrangement_of_sandwich [IsFiniteMeasure μ]
    {w : Ω → ℝ≥0∞} (hw : Measurable w) {D L : Set Ω} (hDm : MeasurableSet D)
    (hDL : μ D = μ L) (hsub_lt : {ω | μ.decreasingRearrangement w (μ.real L) < w ω} ⊆ D)
    (hsub_le : D ⊆ {ω | μ.decreasingRearrangement w (μ.real L) ≤ w ω}) :
    ∫⁻ ω in D, w ω ∂μ = ∫⁻ t in Ioc 0 (μ.real L), μ.decreasingRearrangement w t := by
  let r : ℝ := μ.real L
  let c : ℝ≥0∞ := μ.decreasingRearrangement w r
  rw [μ.lintegral_decreasingRearrangement_eq_lintegral_sub hw.aemeasurable r]
  have hofReal_r : ENNReal.ofReal r = μ D :=
    (ENNReal.ofReal_toReal (measure_ne_top μ L)).trans hDL.symm
  have hind : (fun ω ↦ w ω - c) = D.indicator fun ω ↦ w ω - c := by
    ext ω
    by_cases hω : ω ∈ D
    · simp [hω]
    · have hle : w ω ≤ c := not_lt.mp fun hlt ↦ hω (hsub_lt hlt)
      simp [hω, tsub_eq_zero_of_le hle]
  rw [hind, lintegral_indicator hDm, hofReal_r, mul_comm, ← setLIntegral_const D c,
    ← lintegral_add_right _ measurable_const]
  exact setLIntegral_congr_fun hDm fun ω hω ↦ (tsub_add_cancel_of_le (hsub_le hω)).symm

private lemma exists_monotone_chain_aux [IsFiniteMeasure μ]
    (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ) {w : Ω → ℝ≥0∞} (hw : Measurable w)
    (hfin : ∀ ω, w ω < ∞) :
    ∀ (m : ℕ) (E : Fin m → Set Ω), (∀ j, MeasurableSet (E j)) → Monotone E →
      ∃ E' : Fin m → Set Ω,
        (∀ j, MeasurableSet (E' j)) ∧ Monotone E' ∧ (∀ j, μ (E' j) = μ (E j)) ∧
        (∀ j, ∫⁻ ω in E' j, w ω ∂μ =
          ∫⁻ t in Ioc 0 (μ.real (E j)), μ.decreasingRearrangement w t) ∧
        ∀ j, (μ (E j) = 0 → E' j = ∅) ∧
          (0 < μ (E j) →
            {ω | μ.decreasingRearrangement w (μ.real (E j)) < w ω} ⊆ E' j ∧
              E' j ⊆ {ω | μ.decreasingRearrangement w (μ.real (E j)) ≤ w ω})
  | 0, _, _, _ =>
    ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0,
      fun j ↦ j.elim0⟩
  | k + 1, E, hEm, hEmono => by
    obtain ⟨prev, hpm, hpmono, hpeq, hpint, hpsand⟩ :=
      exists_monotone_chain_aux hμ hw hfin k (fun i ↦ E i.castSucc) (fun i ↦ hEm i.castSucc)
        (fun i₁ i₂ hi ↦ hEmono (Fin.castSucc_le_castSucc_iff.mpr hi))
    let L : Set Ω := E (Fin.last k)
    have hLm : MeasurableSet L := hEm (Fin.last k)
    rcases eq_zero_or_pos (μ L) with hL0 | hL_pos
    · have hprev_empty : ∀ i : Fin k, prev i = ∅ := fun i ↦
        (hpsand i).1 (le_antisymm ((measure_mono (hEmono (Fin.le_last _))).trans_eq hL0) zero_le)
      refine ⟨Fin.snoc prev ∅, ?_, ?_, ?_, ?_, ?_⟩
      · intro j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · rw [Fin.snoc_last]; exact MeasurableSet.empty
        · simpa only [Fin.snoc_castSucc] using hpm i
      · intro j₁ j₂ hj
        refine Fin.lastCases (fun hj_last ↦ ?_) (fun i₁ hj_cast ↦ ?_) j₁ hj
        · have hj₂ : j₂ = Fin.last k := le_antisymm (Fin.le_last j₂) hj_last
          subst hj₂; simp
        · refine Fin.lastCases (fun _ ↦ ?_) (fun i₂ h12 ↦ ?_) j₂ hj_cast
          · simp [hprev_empty i₁]
          · simp only [Fin.snoc_castSucc]
            exact hpmono (Fin.castSucc_le_castSucc_iff.mp h12)
      · intro j; refine Fin.lastCases (by simp [L, hL0]) (fun i ↦ ?_) j
        simpa only [Fin.snoc_castSucc] using hpeq i
      · intro j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · have hr0 : μ.real L = 0 := by simp [measureReal_def, hL0]
          simp [L, hr0]
        · simpa only [Fin.snoc_castSucc] using hpint i
      · intro j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp [L, hL0]
        · simpa only [Fin.snoc_castSucc] using hpsand i
    · let r : ℝ := μ.real L
      let c : ℝ≥0∞ := μ.decreasingRearrangement w r
      let P : Set Ω := if hk : 0 < k then prev ⟨k - 1, by omega⟩ else ∅
      have hPm : MeasurableSet P := by
        dsimp only [P]; split_ifs with hk; exacts [hpm _, MeasurableSet.empty]
      let U : Set Ω := P ∪ {ω | c < w ω}
      let W : Set Ω := {ω | c ≤ w ω}
      have hUm : MeasurableSet U := hPm.union (measurableSet_lt measurable_const hw)
      have hWm : MeasurableSet W := measurableSet_le measurable_const hw
      have hUW_and_UE : U ⊆ W ∧ μ U ≤ μ L := by
        by_cases hk : 0 < k
        · let i₀ : Fin k := ⟨k - 1, by omega⟩
          have hP_eq : P = prev i₀ := by dsimp only [P]; split_ifs; rfl
          rcases eq_zero_or_pos (μ (E i₀.castSucc)) with hi0 | hipos
          · have hp0 : P = ∅ := hP_eq.trans ((hpsand i₀).1 hi0)
            have hU_eq : U = {ω | c < w ω} := by simp [U, hp0]
            refine ⟨hU_eq ▸ fun _ (h : c < w _) ↦ h.le, hU_eq ▸ ?_⟩
            exact (μ.measure_setOf_decreasingRearrangement_lt_le w r).trans_eq
              (ENNReal.ofReal_toReal (measure_ne_top μ L))
          · obtain ⟨hsub1, hsub2⟩ := (hpsand i₀).2 hipos
            have hr_le : μ.real (E i₀.castSucc) ≤ r :=
              measureReal_mono (hEmono (Fin.le_last _)) (measure_ne_top μ L)
            have hc_le : c ≤ μ.decreasingRearrangement w (μ.real (E i₀.castSucc)) :=
              μ.antitone_decreasingRearrangement w hr_le
            rcases eq_or_lt_of_le hc_le with hceq | hclt
            · have hU_eq : U = P := union_eq_left.mpr (hP_eq ▸ hceq ▸ hsub1)
              refine ⟨hU_eq ▸ hP_eq ▸ hsub2.trans fun _ h ↦ hc_le.trans h, ?_⟩
              rw [hU_eq, hP_eq, hpeq i₀]
              exact measure_mono (hEmono (Fin.le_last _))
            · have hP_sub_lt : P ⊆ {ω | c < w ω} := hP_eq ▸ fun ω hω ↦ hclt.trans_le (hsub2 hω)
              have hU_eq : U = {ω | c < w ω} := union_eq_right.mpr hP_sub_lt
              refine ⟨hU_eq ▸ fun _ (h : c < w _) ↦ h.le, hU_eq ▸ ?_⟩
              exact (μ.measure_setOf_decreasingRearrangement_lt_le w r).trans_eq
                (ENNReal.ofReal_toReal (measure_ne_top μ L))
        · have hp0 : P = ∅ := by dsimp only [P]; split_ifs; rfl
          have hU_eq : U = {ω | c < w ω} := by simp [U, hp0]
          refine ⟨hU_eq ▸ fun _ (h : c < w _) ↦ h.le, hU_eq ▸ ?_⟩
          exact (μ.measure_setOf_decreasingRearrangement_lt_le w r).trans_eq
            (ENNReal.ofReal_toReal (measure_ne_top μ L))
      have hLW : μ L ≤ μ W := measure_le_measure_setOf_decreasingRearrangement_le hw hfin hL_pos
      obtain ⟨Δ, hΔm, hΔ_sub, hΔ_eq⟩ :=
        exists_subset_sdiff_measure_eq hμ hUm hWm hLm hUW_and_UE.1 hUW_and_UE.2 hLW
      let topSet : Set Ω := U ∪ Δ
      have htop_m : MeasurableSet topSet := hUm.union hΔm
      have htop_eq : μ topSet = μ L := by
        rw [measure_union (disjoint_sdiff_right.mono_right hΔ_sub) hΔm, hΔ_eq,
          add_tsub_cancel_of_le hUW_and_UE.2]
      have htop_lt : {ω | c < w ω} ⊆ topSet := subset_union_right.trans subset_union_left
      have htop_le : topSet ⊆ W := union_subset hUW_and_UE.1 (hΔ_sub.trans sdiff_subset)
      have htop_int : ∫⁻ ω in topSet, w ω ∂μ = ∫⁻ t in Ioc 0 r, μ.decreasingRearrangement w t :=
        setLIntegral_eq_lintegral_decreasingRearrangement_of_sandwich hw htop_m htop_eq
          htop_lt htop_le
      have hprev_sub_top : ∀ i : Fin k, prev i ⊆ topSet := fun i ↦ by
        have hk : 0 < k := Nat.zero_lt_of_lt i.2
        have hi_le : i ≤ ⟨k - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
        have hP_eq : P = prev ⟨k - 1, by omega⟩ := by dsimp only [P]; split_ifs; rfl
        exact (hpmono hi_le).trans
          (hP_eq.symm.subset.trans (subset_union_left.trans subset_union_left))
      refine ⟨Fin.snoc prev topSet, ?_, ?_, ?_, ?_, ?_⟩
      · intro j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · rw [Fin.snoc_last]; exact htop_m
        · simpa only [Fin.snoc_castSucc] using hpm i
      · intro j₁ j₂ hj
        refine Fin.lastCases (fun hj_last ↦ ?_) (fun i₁ hj_cast ↦ ?_) j₁ hj
        · have hj₂ : j₂ = Fin.last k := le_antisymm (Fin.le_last j₂) hj_last
          subst hj₂; simp
        · refine Fin.lastCases (fun _ ↦ ?_) (fun i₂ h12 ↦ ?_) j₂ hj_cast
          · simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hprev_sub_top i₁
          · simp only [Fin.snoc_castSucc]
            exact hpmono (Fin.castSucc_le_castSucc_iff.mp h12)
      · intro j; refine Fin.lastCases (by simpa only [Fin.snoc_last] using htop_eq) (fun i ↦ ?_) j
        simpa only [Fin.snoc_castSucc] using hpeq i
      · intro j; refine Fin.lastCases (by simpa only [Fin.snoc_last] using htop_int) (fun i ↦ ?_) j
        simpa only [Fin.snoc_castSucc] using hpint i
      · intro j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
        · simp only [Fin.snoc_last]
          exact ⟨fun h0 ↦ (hL_pos.ne' h0).elim, fun _ ↦ ⟨htop_lt, htop_le⟩⟩
        · simpa only [Fin.snoc_castSucc] using hpsand i

/-- **Resonant nested level-set attainment** with sandwich inclusions: over a finite measure space
`(Ω, μ)` satisfying `IsAtomless μ ∨ IsEqualMassAtomic μ`, for any measurable `w : Ω → ℝ≥0∞` finite
everywhere and any monotone finite chain `E : Fin m → Set Ω` of measurable sets, there exists a
monotone chain `E' : Fin m → Set Ω` of measurable sets with `μ (E' j) = μ (E j)`,
`∫⁻ ω in E' j, w ω ∂μ = ∫⁻ t in Ioc 0 (μ.real (E j)), μ.decreasingRearrangement w t`, and
`E' j ⊆ {ω | w^* (μ.real (E j)) ≤ w ω}` whenever `0 < μ (E j)`. -/
theorem exists_monotone_measure_eq_and_setLIntegral_eq_sandwich [IsFiniteMeasure μ]
    (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ) {w : Ω → ℝ≥0∞} (hw : Measurable w)
    (hfin : ∀ ω, w ω < ∞) {m : ℕ} {E : Fin m → Set Ω} (hEm : ∀ j, MeasurableSet (E j))
    (hEmono : Monotone E) :
    ∃ E' : Fin m → Set Ω,
      (∀ j, MeasurableSet (E' j)) ∧ Monotone E' ∧ (∀ j, μ (E' j) = μ (E j)) ∧
      (∀ j, ∫⁻ ω in E' j, w ω ∂μ =
        ∫⁻ t in Ioc 0 (μ.real (E j)), μ.decreasingRearrangement w t) ∧
      ∀ j, (μ (E j) = 0 → E' j = ∅) ∧
        (0 < μ (E j) → E' j ⊆ {ω | μ.decreasingRearrangement w (μ.real (E j)) ≤ w ω}) := by
  obtain ⟨E', h1, h2, h3, h4, h5⟩ := exists_monotone_chain_aux hμ hw hfin m E hEm hEmono
  exact ⟨E', h1, h2, h3, h4, fun j ↦ ⟨(h5 j).1, fun hj ↦ ((h5 j).2 hj).2⟩⟩

/-- **Resonant nested level-set attainment**: over a finite measure space `(Ω, μ)` satisfying
`IsAtomless μ ∨ IsEqualMassAtomic μ`, for any measurable `w : Ω → ℝ≥0∞` finite everywhere and any
monotone finite chain `E : Fin m → Set Ω` of measurable sets, there exists a monotone chain
`E' : Fin m → Set Ω` of measurable sets with `μ (E' j) = μ (E j)` and
`∫⁻ ω in E' j, w ω ∂μ = ∫⁻ t in Ioc 0 (μ.real (E j)), μ.decreasingRearrangement w t` for all `j`.
-/
theorem exists_monotone_measure_eq_and_setLIntegral_eq [IsFiniteMeasure μ]
    (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ) {w : Ω → ℝ≥0∞} (hw : Measurable w)
    (hfin : ∀ ω, w ω < ∞) {m : ℕ} {E : Fin m → Set Ω} (hEm : ∀ j, MeasurableSet (E j))
    (hEmono : Monotone E) :
    ∃ E' : Fin m → Set Ω,
      (∀ j, MeasurableSet (E' j)) ∧ Monotone E' ∧ (∀ j, μ (E' j) = μ (E j)) ∧
      ∀ j, ∫⁻ ω in E' j, w ω ∂μ = ∫⁻ t in Ioc 0 (μ.real (E j)), μ.decreasingRearrangement w t := by
  obtain ⟨E', h1, h2, h3, h4, -⟩ := exists_monotone_chain_aux hμ hw hfin m E hEm hEmono
  exact ⟨E', h1, h2, h3, h4⟩

/-- Telescoping evaluation of a monotone-chain step function: if `v : Fin m → ℝ` is antitone and
nonnegative, `α j = v j - v (j + 1)` (with `v m = 0`), and `F : Fin m → Set α` is monotone, then
at any point `x` belonging to some `F j`, `∑ j, (F j).indicator (fun _ ↦ α j) x = v j₀` where `j₀`
is the minimum index with `x ∈ F j₀`. -/
lemma sum_indicator_monotone_chain_eq_min {α : Type*} {m : ℕ} {v : Fin m → ℝ}
    {F : Fin m → Set α} (hF : Monotone F) {x : α} [DecidablePred (fun j : Fin m ↦ x ∈ F j)]
    (hne : (Finset.univ.filter fun j : Fin m ↦ x ∈ F j).Nonempty) :
    (∑ j : Fin m, (F j).indicator
      (fun _ ↦ v j - (if hj : j.1 + 1 < m then v ⟨j.1 + 1, hj⟩ else 0)) x) =
      v ((Finset.univ.filter fun j : Fin m ↦ x ∈ F j).min' hne) := by
  let S := Finset.univ.filter fun j : Fin m ↦ x ∈ F j
  let j₀ : Fin m := S.min' hne
  have hmem_iff : ∀ j : Fin m, x ∈ F j ↔ j₀ ≤ j := fun j ↦
    ⟨fun hj ↦ Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩),
      fun hj ↦ hF hj (Finset.mem_filter.mp (Finset.min'_mem S hne)).2⟩
  let vExt : ℕ → ℝ := fun k ↦ if hk : k < m then v ⟨k, hk⟩ else 0
  have hterm : ∀ j : Fin m, (F j).indicator
      (fun _ ↦ v j - (if hj : j.1 + 1 < m then v ⟨j.1 + 1, hj⟩ else 0)) x =
      if j₀.1 ≤ j.1 then vExt j.1 - vExt (j.1 + 1) else 0 := fun j ↦ by
    by_cases hj : x ∈ F j
    · rw [indicator_of_mem hj]
      have hle : j₀.1 ≤ j.1 := Fin.le_iff_val_le_val.mp ((hmem_iff j).mp hj)
      dsimp only [vExt]
      by_cases hj1 : j.1 + 1 < m
      · simp only [hj1, ↓reduceDIte, hle, ↓reduceIte, j.2]
      · simp only [hj1, ↓reduceDIte, hle, ↓reduceIte, j.2]
    · rw [indicator_of_notMem hj]
      have hnot : ¬ j₀.1 ≤ j.1 := fun hle ↦ hj ((hmem_iff j).mpr (Fin.le_iff_val_le_val.mpr hle))
      simp only [hnot, ↓reduceIte]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if j₀.1 ≤ k then vExt k - vExt (k + 1) else 0) m]
  have hsplit : ∑ k ∈ Finset.range m, (if j₀.1 ≤ k then vExt k - vExt (k + 1) else 0) =
      ∑ k ∈ Finset.Ico j₀.1 m, (vExt k - vExt (k + 1)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; exact and_comm
  rw [hsplit, Finset.sum_Ico_eq_sub _ j₀.2.le]
  have htel : ∀ k : ℕ, ∑ i ∈ Finset.range k, (vExt i - vExt (i + 1)) = vExt 0 - vExt k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  rw [htel m, htel j₀.1]
  have hv_m : vExt m = 0 := by
    dsimp only [vExt]; split_ifs with h; exacts [(lt_irrefl m h).elim, rfl]
  have hv_j₀ : vExt j₀.1 = v j₀ := by
    dsimp only [vExt]; split_ifs with h; exacts [rfl, (h j₀.2).elim]
  linarith

/-- Superlevel set characterization for a monotone-chain step function with nonnegatively
decreasing heights `v : Fin m → ℝ`. -/
lemma setOf_lt_enorm_sum_indicator_monotone_chain {α : Type*} {m : ℕ} {v : Fin m → ℝ}
    (hv_anti : Antitone v) (hv_nn : ∀ j, 0 ≤ v j) {F : Fin m → Set α} (hF : Monotone F)
    (c : ℝ≥0∞) :
    {x : α | c < ‖∑ j : Fin m, (F j).indicator
      (fun _ ↦ v j - (if hj : j.1 + 1 < m then v ⟨j.1 + 1, hj⟩ else 0)) x‖ₑ} =
      if h : (Finset.univ.filter fun j : Fin m ↦ c < ‖v j‖ₑ).Nonempty then
        F ((Finset.univ.filter fun j : Fin m ↦ c < ‖v j‖ₑ).max' h)
      else ∅ := by
  classical
  let step : α → ℝ := fun x ↦ ∑ j : Fin m, (F j).indicator
    (fun _ ↦ v j - (if hj : j.1 + 1 < m then v ⟨j.1 + 1, hj⟩ else 0)) x
  let T := Finset.univ.filter fun j : Fin m ↦ c < ‖v j‖ₑ
  ext x
  simp only [mem_ofPred_eq]
  by_cases hne : (Finset.univ.filter fun j : Fin m ↦ x ∈ F j).Nonempty
  · have hval : step x = v ((Finset.univ.filter fun j : Fin m ↦ x ∈ F j).min' hne) :=
      sum_indicator_monotone_chain_eq_min hF hne
    let j₀ := (Finset.univ.filter fun j : Fin m ↦ x ∈ F j).min' hne
    rw [show ∑ j : Fin m, (F j).indicator
        (fun _ ↦ v j - (if hj : j.1 + 1 < m then v ⟨j.1 + 1, hj⟩ else 0)) x = step x from rfl,
      hval]
    split_ifs with hT
    · let j_max := T.max' hT
      constructor
      · intro hcx
        have hj₀_le : j₀ ≤ j_max :=
          Finset.le_max' T j₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hcx⟩)
        exact hF hj₀_le (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
      · intro hx_max
        have hj₀_le : j₀ ≤ j_max :=
          Finset.min'_le _ j_max (Finset.mem_filter.mpr ⟨Finset.mem_univ j_max, hx_max⟩)
        have hle_enorm : ‖v j_max‖ₑ ≤ ‖v j₀‖ₑ := by
          rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (hv_nn j_max), abs_of_nonneg (hv_nn j₀)]
          exact ENNReal.ofReal_le_ofReal (hv_anti hj₀_le)
        exact (Finset.mem_filter.mp (Finset.max'_mem T hT)).2.trans_le hle_enorm
    · simp only [mem_empty_iff_false, iff_false]
      exact fun hcx ↦ hT ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hcx⟩⟩
  · have h0 : step x = 0 := Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem
      (fun hj ↦ hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩) _
    rw [show ∑ j : Fin m, (F j).indicator
        (fun _ ↦ v j - (if hj : j.1 + 1 < m then v ⟨j.1 + 1, hj⟩ else 0)) x = step x from rfl,
      h0, eNorm_zero]
    split_ifs with hT
    · simp only [not_lt_zero, false_iff]
      exact fun hx ↦ hne ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    · simp

section HolderTheorem
variable [IsFiniteMeasure μ] {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X] [IsRearrangementInvariant μ X]

/-- Lower-integral Luxemburg–Hardy–Littlewood–Hölder bound on `(0, ∞)` over resonant finite measure
spaces (`IsAtomless μ ∨ IsEqualMassAtomic μ`). -/
theorem lintegral_decreasingRearrangement_mul_le (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ)
    (h : AssociateSpace μ X) (f : X) :
    (∫⁻ t in Ioi 0,
      μ.decreasingRearrangement (‖KoetheFunctionSpace.toAEEqFun (μ := μ) f ·‖ₑ) t *
        μ.decreasingRearrangement (‖h.val ·‖ₑ) t) ≤ ENNReal.ofReal (‖h‖ * ‖f‖) := by
  classical
  let F : Ω → ℝ := KoetheFunctionSpace.toAEEqFun (μ := μ) f
  let w : Ω → ℝ≥0∞ := fun ω ↦ ‖h.val ω‖ₑ
  have hw_meas : Measurable w := h.val.measurable.eNorm
  have hw_fin : ∀ ω, w ω < ∞ := fun ω ↦ by simp [w, Real.eNorm_eq_ofReal_abs]
  let sf : ℕ → SimpleFunc Ω ℝ≥0∞ := SimpleFunc.eapprox (‖F ·‖ₑ)
  have hsn_bound : ∀ n : ℕ,
      (∫⁻ t in Ioi 0, μ.decreasingRearrangement (sf n) t * μ.decreasingRearrangement w t) ≤
        ENNReal.ofReal (‖h‖ * ‖f‖) := fun n ↦ by
    let φ : SimpleFunc Ω ℝ≥0 := (sf n).map ENNReal.toNNReal
    have hφ_coe : ∀ ω, (φ ω : ℝ≥0∞) = sf n ω := fun ω ↦
      ENNReal.coe_toNNReal (SimpleFunc.eapprox_lt_top _ n ω).ne
    let S : Finset ℝ≥0 := φ.range
    let m : ℕ := S.card
    let v : Fin m → ℝ := fun j ↦ ((S.orderEmbOfFin rfl j.rev : ℝ≥0) : ℝ)
    have hv_strict : StrictAnti v := fun i j hij ↦
      NNReal.coe_lt_coe.mpr ((S.orderEmbOfFin rfl).strictMono (Fin.rev_lt_rev.mpr hij))
    have hv_anti : Antitone v := hv_strict.antitone
    have hv_nn : ∀ j, 0 ≤ v j := fun _ ↦ NNReal.coe_nonneg _
    let α : Fin m → ℝ := fun j ↦ v j - (if hj : j.1 + 1 < m then v ⟨j.1 + 1, hj⟩ else 0)
    have hα_nn : ∀ j, 0 ≤ α j := fun j ↦ by
      dsimp only [α]; split_ifs with hj
      · exact sub_nonneg.mpr (hv_anti (Fin.mk_le_mk.mpr (Nat.le_succ _)))
      · simp [hv_nn j]
    let E : Fin m → Set Ω := fun j ↦ {ω | v j ≤ (φ ω : ℝ)}
    have hEm : ∀ j, MeasurableSet (E j) := fun j ↦
      measurableSet_le measurable_const (measurable_coe_nnreal_real.comp φ.measurable)
    have hE_mono : Monotone E := fun j₁ j₂ hj ω hω ↦ (hv_anti hj).trans hω
    have hφ_eq_step : ∀ ω, (φ ω : ℝ) = ∑ j : Fin m, (E j).indicator (fun _ ↦ α j) ω := fun ω ↦ by
      have hmem : φ ω ∈ Set.range (S.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact φ.mem_range_self ω
      obtain ⟨i, hi⟩ := hmem
      let k : Fin m := i.rev
      have hvk : v k = (φ ω : ℝ) := by simp [v, k, hi]
      have hne : (Finset.univ.filter fun j : Fin m ↦ ω ∈ E j).Nonempty :=
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hvk.le⟩⟩
      rw [sum_indicator_monotone_chain_eq_min hE_mono hne]
      have hmin : (Finset.univ.filter fun j : Fin m ↦ ω ∈ E j).min' hne = k := by
        refine le_antisymm
          (Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hvk.le⟩)) ?_
        have hk_le : v ((Finset.univ.filter fun j : Fin m ↦ ω ∈ E j).min' hne) ≤ v k := by
          have hmem_min : ω ∈ E ((Finset.univ.filter fun j : Fin m ↦ ω ∈ E j).min' hne) :=
            (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
          exact hmem_min.trans_eq hvk.symm
        exact hv_strict.le_iff_ge.mp hk_le
      rw [hmin, hvk]
    obtain ⟨E', hE'm, hE'mono, hE'eq, hE'int⟩ :=
      exists_monotone_measure_eq_and_setLIntegral_eq hμ hw_meas hw_fin hEm hE_mono
    let ψ : Ω → ℝ := fun ω ↦ ∑ j : Fin m, (E' j).indicator (fun _ ↦ α j) ω
    have hψ_meas : Measurable ψ :=
      Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator (hE'm j)
    have hψ_nn : ∀ ω, 0 ≤ ψ ω := fun ω ↦
      Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ hα_nn j) ω
    have hψ_equi : EquimeasurableENorm ψ μ (fun ω ↦ (φ ω : ℝ)) μ :=
      equimeasurableENorm_iff.mpr fun c ↦ by
        have h_lhs : μ {ω | c < ‖ψ ω‖ₑ} =
            μ {ω | c < ‖∑ j : Fin m, (E' j).indicator (fun _ ↦ α j) ω‖ₑ} := rfl
        have h_rhs : μ {ω | c < ‖(φ ω : ℝ)‖ₑ} =
            μ {ω | c < ‖∑ j : Fin m, (E j).indicator (fun _ ↦ α j) ω‖ₑ} := by
          simp_rw [hφ_eq_step]
        rw [h_lhs, h_rhs,
          setOf_lt_enorm_sum_indicator_monotone_chain hv_anti hv_nn hE'mono c,
          setOf_lt_enorm_sum_indicator_monotone_chain hv_anti hv_nn hE_mono c]
        split_ifs <;> simp [hE'eq]
    let I : Fin m → Set ℝ := fun j ↦ Ioo 0 (μ.real (E j))
    have hI_mono : Monotone I := fun j₁ j₂ hj ↦
      Ioo_subset_Ioo_right (measureReal_mono (hE_mono hj) (measure_ne_top μ _))
    let χ : ℝ → ℝ := fun t ↦ ∑ j : Fin m, (I j).indicator (fun _ ↦ α j) t
    have hχ_nn : ∀ t, 0 ≤ χ t := fun t ↦
      Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ hα_nn j) t
    have hχ_equi : Equimeasurable (‖χ ·‖ₑ) (volume.restrict (Ioi 0)) (sf n) μ :=
      equimeasurable_iff.mpr fun c ↦ by
        have hsn_enorm : (fun ω ↦ ‖(φ ω : ℝ)‖ₑ) = sf n := by
          ext ω; rw [← hφ_coe ω, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (NNReal.coe_nonneg _),
            ENNReal.ofReal_coe_nnreal]
        have h_lhs : volume.restrict (Ioi 0) {t | c < ‖χ t‖ₑ} =
            volume.restrict (Ioi 0)
              {t | c < ‖∑ j : Fin m, (I j).indicator (fun _ ↦ α j) t‖ₑ} := rfl
        have h_rhs : μ {ω | c < sf n ω} =
            μ {ω | c < ‖∑ j : Fin m, (E j).indicator (fun _ ↦ α j) ω‖ₑ} := by
          rw [← hsn_enorm]; simp_rw [← hφ_eq_step]
        rw [h_lhs, h_rhs,
          setOf_lt_enorm_sum_indicator_monotone_chain hv_anti hv_nn hI_mono c,
          setOf_lt_enorm_sum_indicator_monotone_chain hv_anti hv_nn hE_mono c]
        split_ifs with hT
        · rw [Measure.restrict_apply measurableSet_Ioo,
            inter_eq_left.mpr Ioo_subset_Ioi_self, Real.volume_Ioo, sub_zero,
            measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
        · simp
    let χ₀ : ℝ → ℝ≥0∞ := fun s ↦
      ‖∑ j : Fin m, (Iio (μ.real (E j))).indicator (fun _ ↦ α j) s‖ₑ
    have hχ₀_anti : Antitone χ₀ := fun s₁ s₂ hs ↦ by
      dsimp only [χ₀]
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ hα_nn j) s₂),
        abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ hα_nn j) s₁)]
      refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun j _ ↦ ?_)
      by_cases h2 : s₂ ∈ Iio (μ.real (E j))
      · have h1 : s₁ ∈ Iio (μ.real (E j)) := lt_of_le_of_lt hs h2
        simp [h1, h2]
      · by_cases h1 : s₁ ∈ Iio (μ.real (E j)) <;> simp [h1, h2, hα_nn j]
    have hχ_eq_Ioi : EqOn (fun s ↦ ‖χ s‖ₑ) χ₀ (Ioi 0) := fun s hs ↦ by
      dsimp only [χ, χ₀, I]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hlt : s < μ.real (E j)
      · have hmem1 : s ∈ Ioo 0 (μ.real (E j)) := ⟨hs, hlt⟩
        have hmem2 : s ∈ Iio (μ.real (E j)) := hlt
        simp [hmem1, hmem2]
      · have hn1 : s ∉ Ioo 0 (μ.real (E j)) := fun h ↦ hlt h.2
        have hn2 : s ∉ Iio (μ.real (E j)) := hlt
        simp [hn1, hn2]
    have hχ_rearr : ∀ t ∈ Ioi (0 : ℝ), ‖χ t‖ₑ = μ.decreasingRearrangement (sf n) t := by
      intro t ht
      have hχ₀_cont : ContinuousWithinAt χ₀ (Ici t) t := by
        have hconst : ∀ᶠ s in 𝓝[≥] t, χ₀ s = χ₀ t := by
          let B : Finset ℝ := Finset.univ.image fun j : Fin m ↦ μ.real (E j)
          let B_gt := B.filter (t < ·)
          by_cases hB : B_gt.Nonempty
          · let b₀ := B_gt.min' hB
            have hb₀ : t < b₀ := (Finset.mem_filter.mp (Finset.min'_mem B_gt hB)).2
            filter_upwards [Ico_mem_nhdsGE hb₀] with s ⟨hts, hsb₀⟩
            dsimp only [χ₀]
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rcases lt_or_ge t (μ.real (E j)) with hlt | hge
            · have hmem_mem : μ.real (E j) ∈ B_gt :=
                Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hlt⟩
              have hsb : s < μ.real (E j) := hsb₀.trans_le (Finset.min'_le B_gt _ hmem_mem)
              simp [hlt, hsb]
            · have hn_t : t ∉ Iio (μ.real (E j)) := not_lt.mpr hge
              have hn_s : s ∉ Iio (μ.real (E j)) := not_lt.mpr (hge.trans hts)
              simp [hn_t, hn_s]
          · refine eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) ↦ ?_
            have hle_all : ∀ j : Fin m, μ.real (E j) ≤ t := fun j ↦ by
              by_contra hlt
              exact hB ⟨μ.real (E j), Finset.mem_filter.mpr
                ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), not_le.mp hlt⟩⟩
            dsimp only [χ₀]
            congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hn_t : t ∉ Iio (μ.real (E j)) := not_lt.mpr (hle_all j)
            have hn_s : s ∉ Iio (μ.real (E j)) := not_lt.mpr ((hle_all j).trans hs)
            simp [hn_t, hn_s]
        exact continuousWithinAt_const.congr_of_eventuallyEq hconst rfl
      have heq_dr := hχ_equi.decreasingRearrangement_eq
      rw [← congrFun heq_dr t]
      have hdr1 : (volume.restrict (Ioi (0 : ℝ))).decreasingRearrangement (‖χ ·‖ₑ) t =
          (volume.restrict (Ioi (0 : ℝ))).decreasingRearrangement χ₀ t :=
        congrFun (Measure.decreasingRearrangement_congr_ae (volume.restrict (Ioi (0 : ℝ)))
          (ae_restrict_of_forall_mem measurableSet_Ioi hχ_eq_Ioi)) t
      exact (hχ_eq_Ioi ht).trans
        (hdr1.trans (Measure.decreasingRearrangement_Ioi_of_antitone hχ₀_anti ht hχ₀_cont)).symm
    have hl_step1 : (∫⁻ t in Ioi 0, μ.decreasingRearrangement (sf n) t *
          μ.decreasingRearrangement w t) =
        ∑ j : Fin m, ENNReal.ofReal (α j) *
          ∫⁻ t in Ioc 0 (μ.real (E j)), μ.decreasingRearrangement w t := by
      have hcongr :
          EqOn (fun t ↦ μ.decreasingRearrangement (sf n) t * μ.decreasingRearrangement w t)
            (fun t ↦ ∑ j : Fin m, ((I j).indicator (fun _ ↦ ENNReal.ofReal (α j)) t) *
              μ.decreasingRearrangement w t) (Ioi 0) := fun t ht ↦ by
        dsimp only
        rw [← hχ_rearr t ht, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hχ_nn t)]
        dsimp only [χ]
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ hα_nn j) t,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases htj : t ∈ I j <;> simp [htj]
      rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
      have hsum_int :
          (∫⁻ x in Ioi 0, ∑ j : Fin m, (I j).indicator (fun _ ↦ ENNReal.ofReal (α j)) x *
            μ.decreasingRearrangement w x) =
          ∑ j : Fin m, ∫⁻ x in Ioi 0, (I j).indicator (fun _ ↦ ENNReal.ofReal (α j)) x *
            μ.decreasingRearrangement w x :=
        lintegral_finsetSum _ fun j _ ↦
          ((measurable_const.indicator measurableSet_Ioo).mul
            (μ.measurable_decreasingRearrangement w))
      rw [hsum_int]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h_eq : (fun t ↦ ((I j).indicator (fun _ ↦ ENNReal.ofReal (α j)) t) *
            μ.decreasingRearrangement w t) =
          (I j).indicator (fun t ↦ ENNReal.ofReal (α j) * μ.decreasingRearrangement w t) := by
        ext t; by_cases ht : t ∈ I j <;> simp [ht]
      rw [h_eq, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
        lintegral_const_mul _ (μ.measurable_decreasingRearrangement w),
        setLIntegral_congr Ioo_ae_eq_Ioc]
    have hl_step2 : (∑ j : Fin m, ENNReal.ofReal (α j) *
          ∫⁻ t in Ioc 0 (μ.real (E j)), μ.decreasingRearrangement w t) =
        ∫⁻ ω, ‖ψ ω‖ₑ * w ω ∂μ := by
      have hψ_enorm : ∀ ω, ‖ψ ω‖ₑ =
          ∑ j : Fin m, (E' j).indicator (fun _ ↦ ENNReal.ofReal (α j)) ω := fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hψ_nn ω)]
        dsimp only [ψ]
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ hα_nn j) ω]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : ω ∈ E' j <;> simp [hj]
      simp_rw [hψ_enorm, Finset.sum_mul]
      have hsum_int :
          (∫⁻ ω, ∑ j : Fin m, (E' j).indicator (fun _ ↦ ENNReal.ofReal (α j)) ω * w ω ∂μ) =
          ∑ j : Fin m, ∫⁻ ω, (E' j).indicator (fun _ ↦ ENNReal.ofReal (α j)) ω * w ω ∂μ :=
        lintegral_finsetSum _ fun j _ ↦
          ((measurable_const.indicator (hE'm j)).mul hw_meas)
      rw [hsum_int]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h_eq : (fun ω ↦ ((E' j).indicator (fun _ ↦ ENNReal.ofReal (α j)) ω) * w ω) =
          (E' j).indicator (fun ω ↦ ENNReal.ofReal (α j) * w ω) := by
        ext ω; by_cases hω : ω ∈ E' j <;> simp [hω]
      rw [h_eq, lintegral_indicator (hE'm j), lintegral_const_mul _ hw_meas, hE'int j]
    have hsn_le : ∀ ω, (φ ω : ℝ) ≤ |F ω| := fun ω ↦ by
      have h1 : sf n ω ≤ ‖F ω‖ₑ := by
        change SimpleFunc.eapprox (‖F ·‖ₑ) n ω ≤ ‖F ω‖ₑ
        have := SimpleFunc.iSup_eapprox_apply
          (KoetheFunctionSpace.toAEEqFun (μ := μ) f).measurable.eNorm ω
        exact this ▸ le_iSup (fun k ↦ (SimpleFunc.eapprox (‖F ·‖ₑ) k : Ω → ℝ≥0∞) ω) n
      rw [← hφ_coe ω, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp h1
    have hφ_dom : |AEEqFun.mk (fun ω ↦ (φ ω : ℝ))
        (measurable_coe_nnreal_real.comp φ.measurable).aestronglyMeasurable| ≤
        |KoetheFunctionSpace.toAEEqFun (μ := μ) f| := by
      rw [← AEEqFun.coeFn_le]
      filter_upwards [AEEqFun.coeFn_abs (AEEqFun.mk (fun ω ↦ (φ ω : ℝ))
          (measurable_coe_nnreal_real.comp φ.measurable).aestronglyMeasurable),
        AEEqFun.coeFn_mk (fun ω ↦ (φ ω : ℝ))
          (measurable_coe_nnreal_real.comp φ.measurable).aestronglyMeasurable,
        AEEqFun.coeFn_abs (KoetheFunctionSpace.toAEEqFun (μ := μ) f)] with ω ha1 hmk ha2
      rw [ha1, hmk, abs_of_nonneg (NNReal.coe_nonneg _), ha2]
      exact hsn_le ω
    let u₁ : X := KoetheFunctionSpace.ofAbsLe hφ_dom
    have hu₁_norm : ‖u₁‖ ≤ ‖f‖ := KoetheFunctionSpace.norm_ofAbsLe_le hφ_dom
    have hu₁_eq : KoetheFunctionSpace.toAEEqFun (μ := μ) u₁ =
        AEEqFun.mk (fun ω ↦ (φ ω : ℝ))
          (measurable_coe_nnreal_real.comp φ.measurable).aestronglyMeasurable :=
      KoetheFunctionSpace.toAEEqFun_ofAbsLe hφ_dom
    have hψ_equi_ae : EquimeasurableENorm (AEEqFun.mk ψ hψ_meas.aestronglyMeasurable : Ω →ₘ[μ] ℝ)
        μ (KoetheFunctionSpace.toAEEqFun (μ := μ) u₁) μ := by
      rw [hu₁_eq]
      exact hψ_equi.congr_ae (AEEqFun.coeFn_mk ψ _).symm (AEEqFun.coeFn_mk _ _).symm
    let s_tilde : X := ofEquimeasurableENorm hψ_equi_ae
    have hs_tilde_norm : ‖s_tilde‖ ≤ ‖f‖ :=
      (norm_ofEquimeasurableENorm hψ_equi_ae).trans_le hu₁_norm
    have hs_tilde_ae : (KoetheFunctionSpace.toAEEqFun (μ := μ) s_tilde : Ω → ℝ) =ᵐ[μ] ψ := by
      rw [toAEEqFun_ofEquimeasurableENorm]
      exact AEEqFun.coeFn_mk _ _
    have hprod_ae : (fun ω ↦ ‖ψ ω‖ₑ * w ω) =ᵐ[μ]
        fun ω ↦ ENNReal.ofReal |h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) s_tilde ω| := by
      filter_upwards [hs_tilde_ae] with ω hω
      dsimp only [w]
      rw [← eNorm_mul, mul_comm, hω, Real.eNorm_eq_ofReal_abs]
    have hl_int : ∫⁻ ω, ‖ψ ω‖ₑ * w ω ∂μ =
        ENNReal.ofReal (∫ ω, |h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) s_tilde ω| ∂μ) := by
      rw [lintegral_congr_ae hprod_ae,
        ofReal_integral_eq_lintegral_ofReal (AssociateSpace.integrable_abs_mul h s_tilde)
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    rw [hl_step1, hl_step2, hl_int]
    refine ENNReal.ofReal_le_ofReal ((AssociateSpace.integral_abs_mul_le h s_tilde).trans ?_)
    exact mul_le_mul_of_nonneg_left hs_tilde_norm (norm_nonneg h)
  have hsup : (fun t ↦ μ.decreasingRearrangement (‖F ·‖ₑ) t * μ.decreasingRearrangement w t) =
      fun t ↦ ⨆ n, μ.decreasingRearrangement (sf n) t * μ.decreasingRearrangement w t := by
    ext t
    have hF_enorm_meas : Measurable (fun ω ↦ ‖F ω‖ₑ) :=
      (KoetheFunctionSpace.toAEEqFun (μ := μ) f).measurable.eNorm
    have h_eq : (fun ω ↦ ‖F ω‖ₑ) = fun ω ↦ ⨆ n, sf n ω := by
      ext ω; exact (SimpleFunc.iSup_eapprox_apply hF_enorm_meas ω).symm
    rw [h_eq, μ.decreasingRearrangement_iSup (SimpleFunc.monotone_eapprox _) t, ENNReal.iSup_mul]
  rw [show (fun t ↦ μ.decreasingRearrangement (‖KoetheFunctionSpace.toAEEqFun (μ := μ) f ·‖ₑ) t *
      μ.decreasingRearrangement (‖h.val ·‖ₑ) t) =
      fun t ↦ μ.decreasingRearrangement (‖F ·‖ₑ) t * μ.decreasingRearrangement w t from rfl, hsup]
  have hiSup := lintegral_iSup
    (f := fun n t ↦ μ.decreasingRearrangement (sf n) t * μ.decreasingRearrangement w t)
    (μ := volume.restrict (Ioi 0))
    (fun n ↦ (μ.measurable_decreasingRearrangement (sf n)).mul
      (μ.measurable_decreasingRearrangement w))
    (fun m n hmn t ↦ mul_le_mul_left
      (μ.decreasingRearrangement_mono (SimpleFunc.monotone_eapprox _ hmn) t) _)
  rw [hiSup]
  exact iSup_le hsn_bound

/-- **Integrability of rearrangement products** on `(0, ∞)` over resonant finite measure spaces:
for `f : X` and `h : AssociateSpace μ X`,
`t ↦ (|f|^* t).toReal * (|h|^* t).toReal` is `IntegrableOn` `Set.Ioi 0` with respect to `volume`.
-/
theorem integrableOn_decreasingRearrangement_mul (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ)
    (h : AssociateSpace μ X) (f : X) :
    IntegrableOn
      (fun t ↦
        (μ.decreasingRearrangement (‖KoetheFunctionSpace.toAEEqFun (μ := μ) f ·‖ₑ) t).toReal *
        (μ.decreasingRearrangement (‖h.val ·‖ₑ) t).toReal)
      (Ioi 0) volume := by
  let drf := μ.decreasingRearrangement (‖KoetheFunctionSpace.toAEEqFun (μ := μ) f ·‖ₑ)
  let drh := μ.decreasingRearrangement (‖h.val ·‖ₑ)
  have hmeas_f : Measurable drf := μ.measurable_decreasingRearrangement _
  have hmeas_h : Measurable drh := μ.measurable_decreasingRearrangement _
  have hae_fin_f : ∀ᵐ t ∂(volume.restrict (Ioi 0)), drf t < ∞ :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      μ.decreasingRearrangement_lt_top_of_pos
        (KoetheFunctionSpace.toAEEqFun (μ := μ) f).measurable.eNorm
        (fun ω ↦ by simp [Real.eNorm_eq_ofReal_abs]) ht
  have hae_fin_h : ∀ᵐ t ∂(volume.restrict (Ioi 0)), drh t < ∞ :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      μ.decreasingRearrangement_lt_top_of_pos h.val.measurable.eNorm
        (fun ω ↦ by simp [Real.eNorm_eq_ofReal_abs]) ht
  have hbound : (∫⁻ t in Ioi 0, ‖(drf t).toReal * (drh t).toReal‖ₑ) < ∞ := by
    have h_eq : (fun t ↦ ‖(drf t).toReal * (drh t).toReal‖ₑ) =ᵐ[volume.restrict (Ioi 0)]
        fun t ↦ drf t * drh t := by
      filter_upwards [hae_fin_f, hae_fin_h] with t hf_lt hh_lt
      rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hf_lt.ne, ENNReal.ofReal_toReal hh_lt.ne]
    rw [lintegral_congr_ae h_eq]
    exact (lintegral_decreasingRearrangement_mul_le hμ h f).trans_lt ENNReal.ofReal_lt_top
  exact ⟨(hmeas_f.ennreal_toReal.mul hmeas_h.ennreal_toReal).aestronglyMeasurable, hbound⟩

/-- **Luxemburg–Hardy–Littlewood–Hölder inequality** (upper rearrangement bound): over a resonant
finite measure space `(Ω, μ)` (`IsAtomless μ ∨ IsEqualMassAtomic μ`), for every `f : X` and
`h : AssociateSpace μ X`,
`∫ t in Ioi 0, (|f|^* t).toReal * (|h|^* t).toReal ≤ ‖h‖ * ‖f‖`. -/
theorem integral_decreasingRearrangement_mul_le (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ)
    (h : AssociateSpace μ X) (f : X) :
    (∫ t in Ioi 0,
      (μ.decreasingRearrangement (‖KoetheFunctionSpace.toAEEqFun (μ := μ) f ·‖ₑ) t).toReal *
      (μ.decreasingRearrangement (‖h.val ·‖ₑ) t).toReal) ≤ ‖h‖ * ‖f‖ := by
  let drf := μ.decreasingRearrangement (‖KoetheFunctionSpace.toAEEqFun (μ := μ) f ·‖ₑ)
  let drh := μ.decreasingRearrangement (‖h.val ·‖ₑ)
  have hint := integrableOn_decreasingRearrangement_mul hμ h f
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t ↦ (drf t).toReal * (drh t).toReal :=
    Eventually.of_forall fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hofReal : ENNReal.ofReal (∫ t in Ioi 0, (drf t).toReal * (drh t).toReal) ≤
      ENNReal.ofReal (‖h‖ * ‖f‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
    have hae_le :
        (fun t ↦ ENNReal.ofReal ((drf t).toReal * (drh t).toReal)) ≤ᵐ[volume.restrict (Ioi 0)]
        fun t ↦ drf t * drh t :=
      Eventually.of_forall fun t ↦ by
        dsimp only
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg]
        exact mul_le_mul' ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le
    exact (lintegral_mono_ae hae_le).trans (lintegral_decreasingRearrangement_mul_le hμ h f)
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg h) (norm_nonneg f))).mp hofReal

/-- **Combined Hardy–Littlewood–Hölder sandwich** over resonant finite measure spaces: for every
`f : X` and `h : AssociateSpace μ X`,
`∫ ω, |h.val ω * toAEEqFun f ω| ∂μ ≤ ∫ t in Ioi 0, (|f|^* t).toReal * (|h|^* t).toReal ≤ ‖h‖ * ‖f‖`.
-/
theorem integral_abs_mul_le_integral_decreasingRearrangement_mul_and_le
    (hμ : IsAtomless μ ∨ IsEqualMassAtomic μ) (h : AssociateSpace μ X) (f : X) :
    (∫ ω, |h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω| ∂μ ≤
      ∫ t in Ioi 0,
        (μ.decreasingRearrangement (‖KoetheFunctionSpace.toAEEqFun (μ := μ) f ·‖ₑ) t).toReal *
        (μ.decreasingRearrangement (‖h.val ·‖ₑ) t).toReal) ∧
      (∫ t in Ioi 0,
        (μ.decreasingRearrangement (‖KoetheFunctionSpace.toAEEqFun (μ := μ) f ·‖ₑ) t).toReal *
        (μ.decreasingRearrangement (‖h.val ·‖ₑ) t).toReal ≤ ‖h‖ * ‖f‖) := by
  refine ⟨?_, integral_decreasingRearrangement_mul_le hμ h f⟩
  let drf := μ.decreasingRearrangement (‖KoetheFunctionSpace.toAEEqFun (μ := μ) f ·‖ₑ)
  let drh := μ.decreasingRearrangement (‖h.val ·‖ₑ)
  have hl_int : ENNReal.ofReal (∫ ω, |h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω| ∂μ) ≤
      ENNReal.ofReal (∫ t in Ioi 0, (drf t).toReal * (drh t).toReal) := by
    rw [ofReal_integral_eq_lintegral_ofReal (AssociateSpace.integrable_abs_mul h f)
        (Eventually.of_forall fun _ ↦ abs_nonneg _),
      ofReal_integral_eq_lintegral_ofReal (integrableOn_decreasingRearrangement_mul hμ h f)
        (Eventually.of_forall fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    have hae_lhs :
        (fun ω ↦ ENNReal.ofReal |h.val ω * KoetheFunctionSpace.toAEEqFun (μ := μ) f ω|) =
        fun ω ↦ ‖KoetheFunctionSpace.toAEEqFun (μ := μ) f ω‖ₑ * ‖h.val ω‖ₑ := by
      ext ω; rw [mul_comm, ← Real.eNorm_eq_ofReal_abs, eNorm_mul]
    have hae_rhs :
        (fun t ↦ ENNReal.ofReal ((drf t).toReal * (drh t).toReal)) =ᵐ[volume.restrict (Ioi 0)]
        fun t ↦ drf t * drh t := by
      have hae_fin_f : ∀ᵐ t ∂(volume.restrict (Ioi 0)), drf t < ∞ :=
        ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          μ.decreasingRearrangement_lt_top_of_pos
            (KoetheFunctionSpace.toAEEqFun (μ := μ) f).measurable.eNorm
            (fun ω ↦ by simp [Real.eNorm_eq_ofReal_abs]) ht
      have hae_fin_h : ∀ᵐ t ∂(volume.restrict (Ioi 0)), drh t < ∞ :=
        ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          μ.decreasingRearrangement_lt_top_of_pos h.val.measurable.eNorm
            (fun ω ↦ by simp [Real.eNorm_eq_ofReal_abs]) ht
      filter_upwards [hae_fin_f, hae_fin_h] with t hf_lt hh_lt
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hf_lt.ne, ENNReal.ofReal_toReal hh_lt.ne]
    rw [hae_lhs, lintegral_congr_ae hae_rhs]
    exact lintegral_enorm_mul_le_lintegral_decreasingRearrangement_mul
      (KoetheFunctionSpace.toAEEqFun (μ := μ) f).aestronglyMeasurable h.val.aestronglyMeasurable
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ mul_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg)).mp hl_int

end HolderTheorem

end NestedLevelSetAndHolder

end MeasureTheory
