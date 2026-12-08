module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import TauCeti.MeasureTheory.Function.DecreasingRearrangement
public import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel

-- Proof-only: layer-cake identities, right-continuity of superlevel measures, and Lᵖ density.
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.SchwarzRearrangement

/-!
# Alvino–Trombetti Pseudo-Rearrangement

For measurable `u : α → ℝ` on a finite atomless standard Borel space `(α, μ)`, the superlevel sets
`{x | t < |u x|}` are interpolated across plateaus by a nested measurable family `D : ℝ → Set α`
with `μ.real (D s) = s` (`IsPseudoRearrangementFamily μ u D`). For integrable `f : α → ℝ`, its
**pseudo-rearrangement** `pseudoRearrangement μ D f` is the Radon–Nikodym density of the pushforward
of `f dμ` along `rankOfFamily μ D`, satisfying `∫ t in Ioo 0 s, F t = ∫ x in D s, f x ∂μ`.

## Main declarations

* `distributionFun`, `decreasingRearrangementReal`, `antitone_distributionFun`,
  `continuousWithinAt_distributionFun_Ici`, `antitoneOn_decreasingRearrangementReal`,
  `integral_abs_eq_integral_decreasingRearrangementReal`.
* `IsPseudoRearrangementFamily`, `exists_isPseudoRearrangementFamily`, `rankOfFamily`,
  `measurePreserving_rankOfFamily`, `pseudoRearrangement`, `setIntegral_pseudoRearrangement_Ioo`,
  `exists_pseudoRearrangement`, `eLpNorm_pseudoRearrangement_le`,
  `integral_mul_pseudoRearrangement_le`,
  `pseudoRearrangement_ae_eq_decreasingRearrangementReal_of_integral_eq`.
-/

@[expose] public noncomputable section

open Filter Set Topology
open scoped ENNReal unitInterval

namespace MeasureTheory

/-! ### Distribution function and real-valued decreasing rearrangement -/

section DistributionAndRearrangement

variable {α : Type*} [MeasurableSpace α] (μ : Measure α)

/-- The **distribution function** `t ↦ μ.real {x | t < |u x|}` of `u : α → ℝ`. -/
def distributionFun (u : α → ℝ) (t : ℝ) : ℝ := μ.real {x | t < |u x|}

theorem distributionFun_def (u : α → ℝ) (t : ℝ) :
    distributionFun μ u t = μ.real {x | t < |u x|} := rfl

/-- The **real-valued decreasing rearrangement** of `u : α → ℝ` with respect to `μ`. -/
def decreasingRearrangementReal (u : α → ℝ) (s : ℝ) : ℝ :=
  (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |u x|) s).toReal

theorem decreasingRearrangementReal_def (u : α → ℝ) (s : ℝ) :
    decreasingRearrangementReal μ u s =
      (μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |u x|) s).toReal := rfl

theorem distributionFun_nonneg (u : α → ℝ) (t : ℝ) : 0 ≤ distributionFun μ u t := measureReal_nonneg

theorem decreasingRearrangementReal_nonneg (u : α → ℝ) (s : ℝ) :
    0 ≤ decreasingRearrangementReal μ u s := ENNReal.toReal_nonneg

@[fun_prop]
theorem measurable_decreasingRearrangementReal (u : α → ℝ) :
    Measurable (decreasingRearrangementReal μ u) :=
  (μ.measurable_decreasingRearrangement _).ennreal_toReal

theorem distributionFun_congr_ae {u v : α → ℝ} (h : u =ᵐ[μ] v) :
    distributionFun μ u = distributionFun μ v :=
  funext fun _ ↦ measureReal_congr (h.mono fun _ hx ↦ by simp [hx])

theorem decreasingRearrangementReal_congr_ae {u v : α → ℝ} (h : u =ᵐ[μ] v) :
    decreasingRearrangementReal μ u = decreasingRearrangementReal μ v :=
  funext fun s ↦ congrArg ENNReal.toReal <|
    congrFun (μ.decreasingRearrangement_congr_ae (h.mono fun _ hx ↦ by simp [hx])) s

theorem distributionFun_of_neg (u : α → ℝ) {t : ℝ} (ht : t < 0) :
    distributionFun μ u t = μ.real univ := by
  rw [distributionFun_def, show {x | t < |u x|} = univ from
    eq_univ_of_forall fun x ↦ ht.trans_le (abs_nonneg (u x))]

omit [MeasurableSpace α] in
private lemma setOf_ofReal_lt_ofReal_abs (u : α → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    {y | ENNReal.ofReal t < ENNReal.ofReal |u y|} = {y | t < |u y|} :=
  ext fun _ ↦ by simp only [mem_ofPred_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht]

/-- When `|u|` is essentially bounded, `decreasingRearrangementReal μ u` is globally antitone. -/
theorem antitone_decreasingRearrangementReal_of_essSup_ne_top {u : α → ℝ}
    (hbdd : essSup (fun x ↦ ENNReal.ofReal |u x|) μ ≠ ∞) :
    Antitone (decreasingRearrangementReal μ u) := fun s₁ _ hle ↦
  ENNReal.toReal_mono
    ((μ.decreasingRearrangement_le_essSup _ s₁).trans_lt (lt_top_iff_ne_top.2 hbdd)).ne
    (μ.antitone_decreasingRearrangement _ hle)

/-- The real-valued decreasing rearrangement of an integrable function is integrable on
`(0, μ.real Set.univ)`. -/
theorem integrableOn_decreasingRearrangementReal {u : α → ℝ} (hu : Integrable u μ) :
    IntegrableOn (decreasingRearrangementReal μ u) (Ioo 0 (μ.real univ)) volume := by
  refine ⟨(measurable_decreasingRearrangementReal μ u).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  calc ∫⁻ s in Ioo 0 (μ.real univ), ‖decreasingRearrangementReal μ u s‖ₑ
      ≤ ∫⁻ s in Ioo 0 (μ.real univ),
          μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |u x|) s :=
        setLIntegral_mono_ae (μ.measurable_decreasingRearrangement _).aemeasurable
          (Eventually.of_forall fun s _ ↦ by
            rw [Real.eNorm_eq_ofReal (decreasingRearrangementReal_nonneg μ u s),
              decreasingRearrangementReal_def]; exact ENNReal.ofReal_toReal_le)
    _ ≤ ∫⁻ s in Ioi 0, μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |u x|) s :=
        lintegral_mono_set Ioo_subset_Ioi_self
    _ = ∫⁻ x, ENNReal.ofReal |u x| ∂μ :=
        μ.lintegral_decreasingRearrangement
          (ENNReal.measurable_ofReal.comp_aemeasurable hu.aemeasurable.norm)
    _ < ∞ := by
        have hfi := hu.hasFiniteIntegral
        rw [HasFiniteIntegral] at hfi
        simpa only [← Real.eNorm_eq_ofReal_abs] using hfi

variable [IsFiniteMeasure μ]

theorem distributionFun_le_measureReal_univ (u : α → ℝ) (t : ℝ) :
    distributionFun μ u t ≤ μ.real univ := measureReal_mono (subset_univ _)

theorem antitone_distributionFun (u : α → ℝ) : Antitone (distributionFun μ u) :=
  fun _ _ hst ↦ measureReal_mono fun _ hx ↦ hst.trans_lt hx

@[fun_prop]
theorem measurable_distributionFun (u : α → ℝ) : Measurable (distributionFun μ u) :=
  (antitone_distributionFun μ u).measurable

/-- The distribution function is right-continuous at every `t : ℝ`. -/
theorem continuousWithinAt_distributionFun_Ici (u : α → ℝ) (t : ℝ) :
    ContinuousWithinAt (distributionFun μ u) (Ici t) t := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun _ hc ↦
    eventually_nhdsWithin_of_forall fun _ (hs : t ≤ _) ↦
      (antitone_distributionFun μ u hs).trans_lt hc⟩
  rcases lt_or_ge c 0 with hc0 | hc0
  · exact Eventually.of_forall fun _ ↦ hc0.trans_le (distributionFun_nonneg μ u _)
  · rcases lt_or_ge t 0 with ht | ht
    · refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [Iio_mem_nhds ht] with s hs
      rwa [distributionFun_of_neg μ u hs, ← distributionFun_of_neg μ u ht]
    · have hlt : ENNReal.ofReal c < μ {x | ENNReal.ofReal t < ENNReal.ofReal |u x|} := by
        rw [setOf_ofReal_lt_ofReal_abs u ht]
        exact (ENNReal.ofReal_lt_iff_lt_toReal hc0 (measure_ne_top μ _)).2 hc
      obtain ⟨r, htr, hr⟩ := TauCeti.exists_lt_lt_measure_setOf_lt μ hlt
      have hrtop : r ≠ ∞ := by rintro rfl; simp at hr
      have hr_lt : c < distributionFun μ u r.toReal := by
        rw [distributionFun_def, Measure.real,
          ← setOf_ofReal_lt_ofReal_abs u ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hrtop]
        exact (ENNReal.ofReal_lt_iff_lt_toReal hc0 (measure_ne_top μ _)).1 hr
      filter_upwards [nhdsWithin_le_nhds
        (Iio_mem_nhds ((ENNReal.ofReal_lt_iff_lt_toReal ht hrtop).1 htr))] with _ hs
      exact hr_lt.trans_le (antitone_distributionFun μ u hs.le)

theorem tendsto_distributionFun_atTop {u : α → ℝ} (hu : AEMeasurable u μ) :
    Tendsto (distributionFun μ u) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ μ {x | (n : ℝ) < |u x|}) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (s := fun n : ℕ ↦ {x | (n : ℝ) < |u x|})
      (fun _ ↦ hu.norm.nullMeasurable measurableSet_Ioi)
      (fun _ _ hmn _ (hx : (_ : ℝ) < |u _|) ↦ (Nat.cast_le.2 hmn).trans_lt hx)
      ⟨0, measure_ne_top μ _⟩
    rwa [show ⋂ n : ℕ, {x | (n : ℝ) < |u x|} = ∅ from eq_empty_of_forall_notMem fun x hx ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge |u x|; exact (mem_iInter.1 hx n).not_ge hn,
      measure_empty] at h
  have hlimR : Tendsto (fun n : ℕ ↦ distributionFun μ u n) atTop (𝓝 0) := by
    simpa only [distributionFun_def, Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim
  refine tendsto_order.2 ⟨fun _ hc ↦ Eventually.of_forall fun _ ↦
      hc.trans_le (distributionFun_nonneg μ u _), fun c hc ↦ ?_⟩
  obtain ⟨N, hN⟩ := ((tendsto_order.1 hlimR).2 c hc).exists
  filter_upwards [Ici_mem_atTop (N : ℝ)] with _ ht
  exact (antitone_distributionFun μ u ht).trans_lt hN

/-- For a finite measure and `μ`-a.e. measurable `u`, the extended decreasing rearrangement of
`ENNReal.ofReal |u|` is finite at every `s > 0`. -/
theorem decreasingRearrangement_ofReal_abs_lt_top {u : α → ℝ} (hu : AEMeasurable u μ)
    {s : ℝ} (hs : 0 < s) :
    μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |u x|) s < ∞ := by
  obtain ⟨t, hts, ht0⟩ := (((tendsto_order.1 (tendsto_distributionFun_atTop μ hu)).2 s hs).and
    (Ici_mem_atTop (0 : ℝ))).exists
  refine lt_of_le_of_lt ?_ ENNReal.ofReal_lt_top (b := ENNReal.ofReal t)
  rw [Measure.decreasingRearrangement_le_iff, setOf_ofReal_lt_ofReal_abs u ht0,
    ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal hts.le

theorem decreasingRearrangementReal_of_measureReal_univ_le (u : α → ℝ)
    {s : ℝ} (hs : μ.real univ ≤ s) : decreasingRearrangementReal μ u s = 0 := by
  have h0 : μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |u x|) s ≤ 0 := by
    rw [Measure.decreasingRearrangement_le_iff]
    exact (measure_mono (subset_univ _)).trans
      ((ENNReal.ofReal_toReal (measure_ne_top μ _)).symm.trans_le (ENNReal.ofReal_le_ofReal hs))
  simp [decreasingRearrangementReal_def, nonpos_iff_eq_zero.1 h0]

/-- On `(0, ∞)`, the real-valued decreasing rearrangement is antitone. -/
theorem antitoneOn_decreasingRearrangementReal {u : α → ℝ} (hu : AEMeasurable u μ) :
    AntitoneOn (decreasingRearrangementReal μ u) (Ioi 0) := fun _ hs₁ _ _ hle ↦
  ENNReal.toReal_mono (decreasingRearrangement_ofReal_abs_lt_top μ hu hs₁).ne
    (μ.antitone_decreasingRearrangement _ hle)

/-- Galois connection between `decreasingRearrangementReal` and `distributionFun`. -/
theorem lt_decreasingRearrangementReal_iff {u : α → ℝ} (hu : AEMeasurable u μ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    t < decreasingRearrangementReal μ u s ↔ s < distributionFun μ u t := by
  rw [decreasingRearrangementReal_def,
    ← ENNReal.ofReal_lt_iff_lt_toReal ht (decreasingRearrangement_ofReal_abs_lt_top μ hu hs).ne,
    Measure.lt_decreasingRearrangement_iff, setOf_ofReal_lt_ofReal_abs u ht,
    distributionFun_def, Measure.real,
    ENNReal.ofReal_lt_iff_lt_toReal hs.le (measure_ne_top μ _)]

/-- Closed Galois connection between `decreasingRearrangementReal` and `distributionFun`. -/
theorem decreasingRearrangementReal_le_iff {u : α → ℝ} (hu : AEMeasurable u μ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    decreasingRearrangementReal μ u s ≤ t ↔ distributionFun μ u t ≤ s := by
  simpa only [not_lt] using (lt_decreasingRearrangementReal_iff μ hu hs ht).not

/-- Generalized-inverse bound `u*(μ_u(t)) ≤ t` for all `t ≥ 0`. -/
theorem decreasingRearrangementReal_distributionFun_le (u : α → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    decreasingRearrangementReal μ u (distributionFun μ u t) ≤ t := by
  have hle : μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |u x|) (distributionFun μ u t) ≤
      ENNReal.ofReal t := by
    rw [Measure.decreasingRearrangement_le_iff, setOf_ofReal_lt_ofReal_abs u ht,
      distributionFun_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal ht)

/-- Generalized-inverse bound `μ_u(u*(s)) ≤ s` for all `s > 0`. -/
theorem distributionFun_decreasingRearrangementReal_le {u : α → ℝ} (hu : AEMeasurable u μ)
    {s : ℝ} (hs : 0 < s) : distributionFun μ u (decreasingRearrangementReal μ u s) ≤ s :=
  (decreasingRearrangementReal_le_iff μ hu hs (decreasingRearrangementReal_nonneg μ u s)).1 le_rfl

/-- Lower-measure bound for closed superlevel sets: for `0 < s ≤ μ.real Set.univ`,
`s ≤ μ.real {x | u*(s) ≤ |u x|}`. -/
theorem le_measureReal_setOf_decreasingRearrangementReal_le {u : α → ℝ} (hu : AEMeasurable u μ)
    {s : ℝ} (hs0 : 0 < s) (hsM : s ≤ μ.real univ) :
    s ≤ μ.real {x | decreasingRearrangementReal μ u s ≤ |u x|} := by
  set t := decreasingRearrangementReal μ u s
  rcases eq_or_lt_of_le (decreasingRearrangementReal_nonneg μ u s) with ht0 | htpos
  · simpa [show {x | t ≤ |u x|} = univ from eq_univ_of_forall fun _ ↦
      by simp only [mem_ofPred_eq, t, ← ht0]; exact abs_nonneg _] using hsM
  · let a : ℕ → ℝ := fun n ↦ max 0 (t - 1 / ((n : ℝ) + 1))
    have hlim : Tendsto (fun n : ℕ ↦ μ {x | a n < |u x|}) atTop (𝓝 (μ {x | t ≤ |u x|})) := by
      have h := tendsto_measure_iInter_atTop (s := fun n : ℕ ↦ {x | a n < |u x|})
        (fun _ ↦ hu.norm.nullMeasurable measurableSet_Ioi)
        (fun _ _ hmn _ (hx : a _ < |u _|) ↦ (max_le_max_left 0 <| sub_le_sub_left
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1))
          t).trans_lt hx) ⟨0, measure_ne_top μ _⟩
      rwa [show ⋂ n : ℕ, {x | a n < |u x|} = {x | t ≤ |u x|} from ext fun x ↦ by
        simp only [mem_iInter, mem_ofPred_eq]
        refine ⟨fun hx ↦ ?_, fun hx _ ↦ (max_lt htpos (sub_lt_self t (by positivity))).trans_le hx⟩
        by_contra hlt; push Not at hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
        exact ((le_max_right 0 _).trans_lt (hx n)).not_gt (by linarith)] at h
    exact ge_of_tendsto ((ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hlim)
      (Eventually.of_forall fun _ ↦ ((lt_decreasingRearrangementReal_iff μ hu hs0
        (le_max_left 0 _)).1 (max_lt htpos (sub_lt_self t (by positivity)))).le)

/-- `L¹` equimeasurability: `∫ x, |u x| ∂μ = ∫ s in Ioo 0 (μ.real univ), u*(s)`. -/
theorem integral_abs_eq_integral_decreasingRearrangementReal {u : α → ℝ} (hu : Integrable u μ) :
    ∫ x, |u x| ∂μ = ∫ s in Ioo 0 (μ.real univ), decreasingRearrangementReal μ u s := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
      hu.abs.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ decreasingRearrangementReal_nonneg μ u _)
      (measurable_decreasingRearrangementReal μ u).aestronglyMeasurable]
  congr 1
  have hEq : ∫⁻ s in Ioi (0 : ℝ), μ.decreasingRearrangement (fun x ↦ ENNReal.ofReal |u x|) s =
      ∫⁻ x, ENNReal.ofReal |u x| ∂μ :=
    μ.lintegral_decreasingRearrangement
      (ENNReal.measurable_ofReal.comp_aemeasurable hu.abs.aemeasurable)
  rw [← hEq,
    show Ioi (0 : ℝ) = Ioo 0 (μ.real univ) ∪ (Ici (μ.real univ) ∩ Ioi 0) from ext fun s ↦ by
      simp only [mem_Ioi, mem_union, mem_Ioo, mem_inter_iff, mem_Ici]
      exact ⟨fun hs ↦ (lt_or_ge s (μ.real univ)).imp (⟨hs, ·⟩) (⟨·, hs⟩),
        fun h ↦ h.elim And.left And.right⟩,
    lintegral_union (measurableSet_Ici.inter measurableSet_Ioi)
      (disjoint_left.2 fun _ (h1 : _ ∈ Ioo _ _) (h2 : _ ∈ Ici _ ∩ Ioi _) ↦ h1.2.not_ge h2.1),
    setLIntegral_eq_zero (measurableSet_Ici.inter measurableSet_Ioi) fun _ hs ↦
      nonpos_iff_eq_zero.1 <| (Measure.decreasingRearrangement_le_iff μ).2 <|
        (measure_mono (subset_univ _)).trans
          ((ENNReal.ofReal_toReal (measure_ne_top μ _)).symm.trans_le
            (ENNReal.ofReal_le_ofReal hs.1)), add_zero]
  exact setLIntegral_congr_fun measurableSet_Ioo fun _ hs ↦ by
    rw [decreasingRearrangementReal_def,
      ENNReal.ofReal_toReal (decreasingRearrangement_ofReal_abs_lt_top μ hu.aemeasurable hs.1).ne]

end DistributionAndRearrangement

/-! ### Alvino–Trombetti nested family of measurable sets -/

section NestedFamily

variable {α : Type*} [MeasurableSpace α]

/-- An **Alvino–Trombetti pseudo-rearrangement family** for `u : α → ℝ` on `(α, μ)` is a nested
family `D : ℝ → Set α` of measurable sets parameterized by `s ∈ [0, μ.real Set.univ]` with
`μ.real (D s) = s` and `D (distributionFun μ u t) =ᵐ[μ] {x | t < |u x|}` for every `t ≥ 0`. -/
def IsPseudoRearrangementFamily (μ : Measure α) (u : α → ℝ) (D : ℝ → Set α) : Prop :=
  (∀ s ∈ Icc 0 (μ.real univ), MeasurableSet (D s)) ∧
  (∀ s ∈ Icc 0 (μ.real univ), μ.real (D s) = s) ∧
  (∀ s₁ ∈ Icc 0 (μ.real univ), ∀ s₂ ∈ Icc 0 (μ.real univ), s₁ ≤ s₂ → D s₁ ⊆ D s₂) ∧
  (∀ t ≥ 0, D (distributionFun μ u t) =ᵐ[μ] {x | t < |u x|})

/-- Definitional unfolding of `MeasureTheory.IsPseudoRearrangementFamily`. -/
theorem isPseudoRearrangementFamily_def (μ : Measure α) (u : α → ℝ) (D : ℝ → Set α) :
    IsPseudoRearrangementFamily μ u D =
      ((∀ s ∈ Icc 0 (μ.real univ), MeasurableSet (D s)) ∧
      (∀ s ∈ Icc 0 (μ.real univ), μ.real (D s) = s) ∧
      (∀ s₁ ∈ Icc 0 (μ.real univ), ∀ s₂ ∈ Icc 0 (μ.real univ), s₁ ≤ s₂ → D s₁ ⊆ D s₂) ∧
      (∀ t ≥ 0, D (distributionFun μ u t) =ᵐ[μ] {x | t < |u x|})) :=
  (rfl)

@[simp, grind =]
theorem isPseudoRearrangementFamily_iff {μ : Measure α} {u : α → ℝ} {D : ℝ → Set α} :
    IsPseudoRearrangementFamily μ u D ↔
      (∀ s ∈ Icc 0 (μ.real univ), MeasurableSet (D s)) ∧
      (∀ s ∈ Icc 0 (μ.real univ), μ.real (D s) = s) ∧
      (∀ s₁ ∈ Icc 0 (μ.real univ), ∀ s₂ ∈ Icc 0 (μ.real univ), s₁ ≤ s₂ → D s₁ ⊆ D s₂) ∧
      (∀ t ≥ 0, D (distributionFun μ u t) =ᵐ[μ] {x | t < |u x|}) :=
  Iff.rfl

namespace IsPseudoRearrangementFamily

variable {μ : Measure α} {u : α → ℝ} {D : ℝ → Set α}

theorem measurableSet (hD : IsPseudoRearrangementFamily μ u D)
    {s : ℝ} (hs : s ∈ Icc 0 (μ.real univ)) : MeasurableSet (D s) := hD.1 s hs

theorem measureReal_eq (hD : IsPseudoRearrangementFamily μ u D)
    {s : ℝ} (hs : s ∈ Icc 0 (μ.real univ)) : μ.real (D s) = s := hD.2.1 s hs

theorem measure_eq [IsFiniteMeasure μ] (hD : IsPseudoRearrangementFamily μ u D)
    {s : ℝ} (hs : s ∈ Icc 0 (μ.real univ)) : μ (D s) = ENNReal.ofReal s := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (D s))]; exact congrArg _ (hD.measureReal_eq hs)

theorem mono (hD : IsPseudoRearrangementFamily μ u D)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc 0 (μ.real univ)) (hs₂ : s₂ ∈ Icc 0 (μ.real univ))
    (hle : s₁ ≤ s₂) : D s₁ ⊆ D s₂ := hD.2.2.1 s₁ hs₁ s₂ hs₂ hle

theorem ae_eq_superlevel (hD : IsPseudoRearrangementFamily μ u D) {t : ℝ} (ht : 0 ≤ t) :
    D (distributionFun μ u t) =ᵐ[μ] {x | t < |u x|} := hD.2.2.2 t ht

theorem congr_ae {v : α → ℝ} (huv : u =ᵐ[μ] v) :
    IsPseudoRearrangementFamily μ u D ↔ IsPseudoRearrangementFamily μ v D := by
  simp only [isPseudoRearrangementFamily_iff, distributionFun_congr_ae μ huv]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun t _ ↦ ?_
  have hset : ({x | t < |u x|} : Set α) =ᵐ[μ] {x | t < |v x|} := huv.mono fun _ hx ↦ by simp [hx]
  exact ⟨(·.trans hset), (·.trans hset.symm)⟩

/-- Any superlevel set `{x | t < |u x|}` of measure at most `s` is contained `μ`-a.e. in `D s`. -/
theorem subset_of_distributionFun_le [IsFiniteMeasure μ] (hD : IsPseudoRearrangementFamily μ u D)
    {s : ℝ} (hs : s ∈ Icc 0 (μ.real univ)) {t : ℝ} (ht : 0 ≤ t)
    (hle : distributionFun μ u t ≤ s) : ({x | t < |u x|} : Set α) ≤ᵐ[μ] D s :=
  (hD.ae_eq_superlevel ht).symm.subset.trans <| Eventually.of_forall fun _ hx ↦
    hD.mono ⟨distributionFun_nonneg μ u t, distributionFun_le_measureReal_univ μ u t⟩ hs hle hx

/-- Whenever `s ≤ distributionFun μ u t`, `D s` is contained `μ`-a.e. in `{x | t < |u x|}`. -/
theorem ae_subset_superlevel [IsFiniteMeasure μ] (hD : IsPseudoRearrangementFamily μ u D)
    {s : ℝ} (hs : s ∈ Icc 0 (μ.real univ)) {t : ℝ} (ht : 0 ≤ t)
    (hle : s ≤ distributionFun μ u t) : D s ≤ᵐ[μ] {x | t < |u x|} := by
  have hsub : D s ≤ᵐ[μ] D (distributionFun μ u t) := Eventually.of_forall fun _ hx ↦
    hD.mono hs ⟨distributionFun_nonneg μ u t, distributionFun_le_measureReal_univ μ u t⟩ hle hx
  exact hsub.trans (hD.ae_eq_superlevel ht).subset

theorem ae_eq_empty_zero [IsFiniteMeasure μ] (hD : IsPseudoRearrangementFamily μ u D) :
    D 0 =ᵐ[μ] (∅ : Set α) := by
  rw [ae_eq_empty, hD.measure_eq ⟨le_rfl, measureReal_nonneg⟩, ENNReal.ofReal_zero]

theorem ae_eq_univ_measureReal_univ [IsFiniteMeasure μ] (hD : IsPseudoRearrangementFamily μ u D) :
    D (μ.real univ) =ᵐ[μ] (univ : Set α) := by
  rw [ae_eq_univ,
    measure_compl (hD.measurableSet ⟨measureReal_nonneg, le_rfl⟩) (measure_ne_top μ _),
    hD.measure_eq ⟨measureReal_nonneg, le_rfl⟩, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top μ _), tsub_self]

end IsPseudoRearrangementFamily

/-! #### Unconditional existence on finite atomless standard Borel spaces -/

private theorem unitInterval_volume_Ioc {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (h1 : r₂ ≤ 1) :
    (volume : Measure I) {y : I | r₁ < (y : ℝ) ∧ (y : ℝ) ≤ r₂} = ENNReal.ofReal (r₂ - r₁) := by
  rw [show (volume : Measure I) = Measure.comap Subtype.val volume from rfl,
    MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe measurableSet_Icc),
    show Subtype.val '' {y : I | r₁ < (y : ℝ) ∧ (y : ℝ) ≤ r₂} = Ioc r₁ r₂ from
      ext fun x ↦ ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy,
        fun hx ↦ ⟨⟨x, h0.trans hx.1.le, hx.2.trans h1⟩, hx, rfl⟩⟩,
    Real.volume_Ioc]

private theorem unitInterval_volume_le_zero :
    (volume : Measure I) {y : I | (y : ℝ) ≤ 0} = 0 := by
  rw [show (volume : Measure I) = Measure.comap Subtype.val volume from rfl,
    MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtype_coe measurableSet_Icc),
    show Subtype.val '' {y : I | (y : ℝ) ≤ 0} = {0} from ext fun x ↦
      ⟨fun ⟨y, hy0, h⟩ ↦ h ▸ le_antisymm hy0 y.2.1,
        fun h ↦ by subst h; exact ⟨⟨0, le_rfl, zero_le_one⟩, show (0 : ℝ) ≤ 0 from le_rfl, rfl⟩⟩,
    Real.volume_singleton]

private theorem plateau_measureReal_ge (μ : Measure α) [IsFiniteMeasure μ]
    {u : α → ℝ} (hu : Measurable u) {s : ℝ} (hs0 : 0 < s) (hsM : s ≤ μ.real univ) :
    s - distributionFun μ u (decreasingRearrangementReal μ u s) ≤
      μ.real {x | |u x| = decreasingRearrangementReal μ u s} := by
  set t := decreasingRearrangementReal μ u s
  have hB := le_measureReal_setOf_decreasingRearrangementReal_le μ hu.aemeasurable hs0 hsM
  have hdisj : Disjoint {x | t < |u x|} {x | |u x| = t} :=
    disjoint_left.2 fun _ h1 h2 ↦ h1.ne' h2
  have hadd : μ.real {x | t ≤ |u x|} = distributionFun μ u t + μ.real {x | |u x| = t} := by
    rw [show {x | t ≤ |u x|} = {x | t < |u x|} ∪ {x | |u x| = t} from
        ext fun _ ↦ by simp [le_iff_lt_or_eq, eq_comm],
      measureReal_union hdisj (measurableSet_eq_fun hu.norm measurable_const)]; rfl
  linarith

private theorem continuousOn_Icc_of_monotone_lip {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hmono : Monotone g)
    (hlip : ∀ r₁ ∈ Icc (0 : ℝ) 1, ∀ r₂ ∈ Icc (0 : ℝ) 1, r₁ ≤ r₂ → g r₂ - g r₁ ≤ M * (r₂ - r₁)) :
    ContinuousOn g (Icc 0 1) := by
  refine (LipschitzOnWith.continuousOn (K := Real.toNNReal M) fun r₁ hr₁ r₂ hr₂ ↦ ?_)
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal M hM,
    ← ENNReal.ofReal_mul hM]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.dist_eq, Real.dist_eq]
  rcases le_total r₁ r₂ with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.2 (hmono hle)), abs_of_nonpos (sub_nonpos.2 hle),
      neg_sub, neg_sub]
    exact hlip r₁ hr₁ r₂ hr₂ hle
  · rw [abs_of_nonneg (sub_nonneg.2 (hmono hle)), abs_of_nonneg (sub_nonneg.2 hle)]
    exact hlip r₂ hr₂ r₁ hr₁ hle

private theorem sInf_Icc_ge_spec {g : ℝ → ℝ} (hcont : ContinuousOn g (Icc 0 1))
    (hg0 : g 0 = 0) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ g 1) :
    let r := sInf {r ∈ Icc (0 : ℝ) 1 | y ≤ g r}
    r ∈ Icc (0 : ℝ) 1 ∧ g r = y := by
  set S : Set ℝ := {r ∈ Icc (0 : ℝ) 1 | y ≤ g r}
  have hmem : sInf S ∈ S :=
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨1, ⟨zero_le_one, le_rfl⟩, hy1⟩ ⟨0, fun _ hr ↦ hr.1.1⟩
  refine ⟨hmem.1, le_antisymm ?_ hmem.2⟩
  rcases eq_or_lt_of_le hmem.1.1 with hr0 | hrpos
  · rw [← hr0, hg0]; exact hy0
  · by_contra hgt; push Not at hgt
    obtain ⟨δ, hδpos, hδ⟩ :=
      Metric.mem_nhdsWithin_iff.1 ((hcont _ hmem.1).eventually (Ioi_mem_nhds hgt))
    let r' := max 0 (sInf S - δ / 2)
    have hr'I : r' ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left 0 _, max_le zero_le_one ((sub_le_self _ (by positivity)).trans hmem.1.2)⟩
    have hr'lt : r' < sInf S := max_lt hrpos (by linarith)
    exact hr'lt.not_ge (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨hr'I, (hδ ⟨Metric.mem_ball.2 (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hr'lt), neg_sub]
      linarith [le_max_right (0 : ℝ) (sInf S - δ / 2)]), hr'I⟩).le⟩)

/-- **Unconditional existence of an Alvino–Trombetti nested family** on any finite atomless
standard Borel space `(α, μ)` for any measurable function `u : α → ℝ`. -/
theorem exists_isPseudoRearrangementFamily [StandardBorelSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] [NullSingletonClass μ]
    {u : α → ℝ} (hu : Measurable u) :
    ∃ D : ℝ → Set α, IsPseudoRearrangementFamily μ u D := by
  set M := μ.real univ with hM_def
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := univ)) with hM0 | hMpos
  · have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.1 <| by
      have h := ENNReal.ofReal_toReal (measure_ne_top μ univ)
      rw [← Measure.real, ← hM0, ENNReal.ofReal_zero] at h; exact h.symm
    exact ⟨fun _ ↦ ∅, fun _ _ ↦ MeasurableSet.empty,
      fun _ hs ↦ by simp [le_antisymm (hs.2.trans_eq hM0.symm) hs.1],
      fun _ _ _ _ _ ↦ Subset.rfl, fun _ _ ↦ by rw [hμ0, ae_eq_set]; simp⟩
  · have hμ0 : μ univ ≠ 0 := fun h ↦ by simp [Measure.real, h] at hMpos
    let ν : Measure α := (μ univ)⁻¹ • μ
    have : IsProbabilityMeasure ν :=
      ⟨by simp [ν, ENNReal.inv_mul_cancel hμ0 (measure_ne_top μ univ)]⟩
    have : NullSingletonClass ν := ⟨fun _ ↦ by simp [ν, measure_singleton]⟩
    obtain ⟨φ, _, hφmp, _, _, _⟩ := Measure.exists_mpModNull_equiv_unitInterval ν
    have hμ_of_ν : ∀ s : Set α, μ s = μ univ * ν s := fun _ ↦ by
      simp [ν, ← mul_assoc, ENNReal.mul_inv_cancel hμ0 (measure_ne_top μ univ)]
    have hφ_meas : Measurable fun x ↦ (φ x : ℝ) := measurable_subtype_coe.comp hφmp.measurable
    let h : ℝ → ℝ → ℝ := fun t r ↦ μ.real {x | |u x| = t ∧ (φ x : ℝ) ≤ r}
    have hh_zero : ∀ t, h t 0 = 0 := fun t ↦ by
      have hm0 : μ {x | |u x| = t ∧ (φ x : ℝ) ≤ 0} = 0 := measure_mono_null (fun _ hx ↦ hx.2) <| by
        rw [hμ_of_ν, hφmp.measure_preimage
          (measurableSet_le measurable_subtype_coe measurable_const).nullMeasurableSet,
          unitInterval_volume_le_zero, mul_zero]
      simp [h, Measure.real, hm0]
    have hh_one : ∀ t, h t 1 = μ.real {x | |u x| = t} := fun t ↦ by
      simp [h, show {x | |u x| = t ∧ (φ x : ℝ) ≤ 1} = {x | |u x| = t} from
        ext fun x ↦ by simp [(φ x).2.2]]
    have hh_cont : ∀ t, ContinuousOn (h t) (Icc 0 1) := fun t ↦ by
      refine continuousOn_Icc_of_monotone_lip hMpos.le
        (fun _ _ hle ↦ measureReal_mono fun _ hx ↦ ⟨hx.1, hx.2.trans hle⟩)
        fun r₁ hr₁ r₂ hr₂ hle ↦ ?_
      have hsub1 : {x | |u x| = t ∧ (φ x : ℝ) ≤ r₁} ⊆ {x | |u x| = t ∧ (φ x : ℝ) ≤ r₂} :=
        fun _ hx ↦ ⟨hx.1, hx.2.trans hle⟩
      rw [← measureReal_sdiff (μ := μ) hsub1
        ((measurableSet_eq_fun hu.norm measurable_const).inter
          (measurableSet_le hφ_meas measurable_const))]
      calc μ.real ({x | |u x| = t ∧ (φ x : ℝ) ≤ r₂} \ {x | |u x| = t ∧ (φ x : ℝ) ≤ r₁})
          ≤ μ.real (φ ⁻¹' {y : I | r₁ < (y : ℝ) ∧ (y : ℝ) ≤ r₂}) :=
            measureReal_mono fun _ ⟨⟨hx1, hx2⟩, hnot⟩ ↦ ⟨lt_of_not_ge fun h' ↦ hnot ⟨hx1, h'⟩, hx2⟩
        _ = M * (r₂ - r₁) := by
            have hms : MeasurableSet {y : I | r₁ < (y : ℝ) ∧ (y : ℝ) ≤ r₂} :=
              (measurableSet_lt measurable_const measurable_subtype_coe).inter
                (measurableSet_le measurable_subtype_coe measurable_const)
            rw [Measure.real, hμ_of_ν, hφmp.measure_preimage hms.nullMeasurableSet,
              unitInterval_volume_Ioc hr₁.1 hr₂.2, ENNReal.toReal_mul,
              ENNReal.toReal_ofReal (sub_nonneg.2 hle)]; rfl
    let rSel : ℝ → ℝ → ℝ := fun t y ↦ sInf {r ∈ Icc (0 : ℝ) 1 | y ≤ h t r}
    let D : ℝ → Set α := fun s ↦
      if s ≤ 0 then ∅ else if M ≤ s then univ
      else let t := decreasingRearrangementReal μ u s
        {x | t < |u x|} ∪ {x | |u x| = t ∧ (φ x : ℝ) ≤ rSel t (s - distributionFun μ u t)}
    have hD_measReal : ∀ s ∈ Icc 0 M, μ.real (D s) = s := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.1 with rfl | hs0; · simp [D]
      rcases eq_or_lt_of_le hs.2 with rfl | hsM
      · simp only [D, hs0.not_ge, le_refl, ↓reduceIte]; exact hM_def.symm
      · simp only [D, hs0.not_ge, hsM.not_ge, ↓reduceIte]
        set t := decreasingRearrangementReal μ u s
        have hdisj : Disjoint {x | t < |u x|}
            {x | |u x| = t ∧ (φ x : ℝ) ≤ rSel t (s - distributionFun μ u t)} :=
          disjoint_left.2 fun _ h1 h2 ↦ h1.ne' h2.1
        rw [measureReal_union hdisj
          ((measurableSet_eq_fun hu.norm measurable_const).inter
            (measurableSet_le hφ_meas measurable_const))]
        have hspec := sInf_Icc_ge_spec (hh_cont t) (hh_zero t)
          (sub_nonneg.2 (distributionFun_decreasingRearrangementReal_le μ hu.aemeasurable hs0))
          ((plateau_measureReal_ge μ hu hs0 hs.2).trans_eq (hh_one t).symm)
        change distributionFun μ u t + h t (rSel t (s - distributionFun μ u t)) = s
        linarith [hspec.2]
    refine ⟨D, fun s _ ↦ ?_, hD_measReal, fun s₁ hs₁ s₂ hs₂ hle ↦ ?_, fun t₀ ht₀ ↦ ?_⟩
    · by_cases hs0 : s ≤ 0; · simp [D, hs0]
      by_cases hsM : M ≤ s; · simp [D, hs0, hsM]
      simp only [D, hs0, hsM, ↓reduceIte]
      exact (measurableSet_lt measurable_const hu.norm).union
        ((measurableSet_eq_fun hu.norm measurable_const).inter
          (measurableSet_le hφ_meas measurable_const))
    · change s₁ ∈ Icc 0 M at hs₁; change s₂ ∈ Icc 0 M at hs₂
      rcases eq_or_lt_of_le hs₁.1 with rfl | hs₁0; · simp [D]
      rcases eq_or_lt_of_le hs₂.2 with rfl | hs₂M; · simp [D, (hs₁0.trans_le hle).not_ge]
      have hs₁M : s₁ < M := hle.trans_lt hs₂M
      have hs₂0 : 0 < s₂ := hs₁0.trans_le hle
      simp only [D, hs₁0.not_ge, hs₁M.not_ge, hs₂0.not_ge, hs₂M.not_ge, ↓reduceIte]
      set t₁ := decreasingRearrangementReal μ u s₁
      set t₂ := decreasingRearrangementReal μ u s₂
      have ht_le : t₂ ≤ t₁ :=
        antitoneOn_decreasingRearrangementReal μ hu.aemeasurable hs₁0 hs₂0 hle
      rcases eq_or_lt_of_le ht_le with ht_eq | ht_lt
      · rw [ht_eq]
        exact union_subset_union_right _ fun _ hx ↦ ⟨hx.1, hx.2.trans <|
          csInf_le_csInf ⟨0, fun _ hr ↦ hr.1.1⟩
            ⟨1, ⟨zero_le_one, le_rfl⟩, by
              rw [hh_one t₁, ← ht_eq]; exact plateau_measureReal_ge μ hu hs₂0 hs₂.2⟩
            fun _ hr ↦ ⟨hr.1, (sub_le_sub_right hle _).trans hr.2⟩⟩
      · exact fun _ hx ↦ Or.inl (hx.elim (ht_lt.trans ·) (fun h' ↦ ht_lt.trans_eq h'.1.symm))
    · set s := distributionFun μ u t₀
      have hs0 : 0 ≤ s := distributionFun_nonneg μ u t₀
      have hsM : s ≤ M := distributionFun_le_measureReal_univ μ u t₀
      have hmeasE : MeasurableSet {x | t₀ < |u x|} := measurableSet_lt measurable_const hu.norm
      rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
      · rw [show D s = ∅ by simp [D, ← hs_zero]]
        exact (ae_eq_empty.2 <| by
          have h := ENNReal.ofReal_toReal (measure_ne_top μ {x | t₀ < |u x|})
          change ENNReal.ofReal s = _ at h
          rw [← hs_zero, ENNReal.ofReal_zero] at h; exact h.symm).symm
      · rcases eq_or_lt_of_le hsM with hs_top | hs_lt
        · rw [show D s = univ by simp [D, hs_pos.not_ge, hs_top.ge]]
          refine (ae_eq_univ.2 ?_).symm
          rw [measure_compl hmeasE (measure_ne_top μ _),
            ← ENNReal.ofReal_toReal (measure_ne_top μ univ),
            ← ENNReal.ofReal_toReal (measure_ne_top μ {x | t₀ < |u x|})]
          change ENNReal.ofReal M - ENNReal.ofReal s = 0; rw [hs_top, tsub_self]
        · have hsub : {x | t₀ < |u x|} ⊆ D s := fun _ hx ↦ by
            simp only [D, hs_pos.not_ge, hs_lt.not_ge, ↓reduceIte]
            exact Or.inl ((decreasingRearrangementReal_distributionFun_le μ u ht₀).trans_lt hx)
          exact ae_eq_set.2 ⟨by
            rw [measure_sdiff hsub hmeasE.nullMeasurableSet (measure_ne_top μ _),
              ← ENNReal.ofReal_toReal (measure_ne_top μ (D s)),
              ← ENNReal.ofReal_toReal (measure_ne_top μ {x | t₀ < |u x|})]
            change ENNReal.ofReal (μ.real (D s)) - ENNReal.ofReal s = 0
            rw [hD_measReal s ⟨hs0, hsM⟩, tsub_self],
            by rw [sdiff_eq_empty.2 hsub, measure_empty]⟩

end NestedFamily

/-! ### Rank map and pseudo-rearrangement density -/

section RankAndPseudoRearrangement

variable {α : Type*} [MeasurableSpace α]

/-- The **rank map** associated to a nested family `D : ℝ → Set α` on `(α, μ)`. -/
def rankOfFamily (μ : Measure α) (D : ℝ → Set α) (x : α) : ℝ :=
  sInf {s ∈ Icc 0 (μ.real univ) | x ∈ D s}

/-- Definitional unfolding of `MeasureTheory.rankOfFamily`. -/
theorem rankOfFamily_def (μ : Measure α) (D : ℝ → Set α) (x : α) :
    rankOfFamily μ D x = sInf {s ∈ Icc 0 (μ.real univ) | x ∈ D s} :=
  (rfl)

private lemma bddBelow_rankSet (μ : Measure α) (D : ℝ → Set α) (x : α) :
    BddBelow {s ∈ Icc 0 (μ.real univ) | x ∈ D s} :=
  ⟨0, fun _ h ↦ h.1.1⟩

theorem rankOfFamily_nonneg (μ : Measure α) (D : ℝ → Set α) (x : α) :
    0 ≤ rankOfFamily μ D x :=
  Real.sInf_nonneg fun _ hs ↦ hs.1.1

theorem rankOfFamily_le_measureReal_univ (μ : Measure α) (D : ℝ → Set α) (x : α) :
    rankOfFamily μ D x ≤ μ.real univ := by
  by_cases hne : {s ∈ Icc 0 (μ.real univ) | x ∈ D s}.Nonempty
  · obtain ⟨s, hs⟩ := hne; exact (csInf_le (bddBelow_rankSet μ D x) hs).trans hs.1.2
  · rw [rankOfFamily_def, Set.not_nonempty_iff_eq_empty.1 hne, Real.sInf_empty]
    exact measureReal_nonneg

theorem rankOfFamily_le_of_mem {μ : Measure α} {D : ℝ → Set α} {x : α} {s : ℝ}
    (hs : s ∈ Icc 0 (μ.real univ)) (hx : x ∈ D s) :
    rankOfFamily μ D x ≤ s :=
  csInf_le (bddBelow_rankSet μ D x) ⟨hs, hx⟩

/-- For an Alvino–Trombetti nested family `D`, `rankOfFamily μ D` is Borel measurable. -/
theorem measurable_rankOfFamily {μ : Measure α} {u : α → ℝ} {D : ℝ → Set α}
    (hD : IsPseudoRearrangementFamily μ u D) :
    Measurable (rankOfFamily μ D) := by
  set M := μ.real univ
  refine measurable_of_Iio fun c ↦ ?_
  change MeasurableSet {x | rankOfFamily μ D x < c}
  rcases le_or_gt c 0 with hc0 | hc0
  · rw [show {x | rankOfFamily μ D x < c} = ∅ from eq_empty_of_forall_notMem fun x hx ↦
      hx.not_ge (hc0.trans (rankOfFamily_nonneg μ D x))]; exact MeasurableSet.empty
  · rcases lt_or_ge M c with hMc | hcM
    · rw [show {x | rankOfFamily μ D x < c} = univ from eq_univ_of_forall fun x ↦
        (rankOfFamily_le_measureReal_univ μ D x).trans_lt hMc]
      exact MeasurableSet.univ
    · rw [show {x | rankOfFamily μ D x < c} =
        (D M)ᶜ ∪ ⋃ (q : ℚ) (_ : (0 : ℝ) ≤ q ∧ (q : ℝ) < c), D q from ext fun x ↦ by
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_iUnion]
        by_cases hxM : x ∈ D M
        · simp only [hxM, not_true_eq_false, false_or]
          refine ⟨fun hlt ↦ ?_, fun ⟨q, hq, hxq⟩ ↦
            (rankOfFamily_le_of_mem ⟨hq.1, hq.2.le.trans hcM⟩ hxq).trans_lt hq.2⟩
          obtain ⟨r, ⟨hrI, hxr⟩, hrc⟩ :=
            (csInf_lt_iff (bddBelow_rankSet μ D x) ⟨M, ⟨measureReal_nonneg, le_rfl⟩, hxM⟩).1 hlt
          obtain ⟨q, hrq, hqc⟩ := exists_rat_btwn hrc
          exact ⟨q, ⟨hrI.1.trans hrq.le, hqc⟩,
            hD.mono hrI ⟨hrI.1.trans hrq.le, hqc.le.trans hcM⟩ hrq.le hxr⟩
        · have hemp : {s ∈ Icc 0 (μ.real univ) | x ∈ D s} = ∅ := eq_empty_of_forall_notMem
            fun _ ⟨hs, hxs⟩ ↦ hxM (hD.mono hs ⟨measureReal_nonneg, le_rfl⟩ hs.2 hxs)
          simp only [hxM, not_false_eq_true, true_or, iff_true, rankOfFamily_def, hemp,
            Real.sInf_empty]; exact hc0]
      exact (hD.measurableSet ⟨measureReal_nonneg, le_rfl⟩).compl.union <|
        MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun hq ↦
          hD.measurableSet ⟨hq.1, hq.2.le.trans hcM⟩

theorem rankOfFamily_lt_ae_eq {μ : Measure α} [IsFiniteMeasure μ] {u : α → ℝ} {D : ℝ → Set α}
    (hD : IsPseudoRearrangementFamily μ u D) {s : ℝ} (hs : s ∈ Icc 0 (μ.real univ)) :
    {x | rankOfFamily μ D x < s} =ᵐ[μ] D s := by
  set M := μ.real univ
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [show {x | rankOfFamily μ D x < 0} = ∅ from eq_empty_of_forall_notMem fun x hx ↦
      hx.not_ge (rankOfFamily_nonneg μ D x)]
    exact hD.ae_eq_empty_zero.symm
  · let a : ℕ → ℝ := fun n ↦ max 0 (s - 1 / ((n : ℝ) + 1))
    have haI : ∀ n, a n ∈ Icc 0 M := fun _ ↦
      ⟨le_max_left 0 _, max_le measureReal_nonneg ((sub_le_self _ (by positivity)).trans hs.2)⟩
    have halt : ∀ n, a n < s := fun _ ↦ max_lt hs0 (sub_lt_self s (by positivity))
    have hU_sub : (⋃ n : ℕ, D (a n)) ⊆ D s := iUnion_subset fun n ↦ hD.mono (haI n) hs (halt n).le
    have hlim_a : Tendsto a atTop (𝓝 s) := by
      simpa only [a, Function.comp_def, id_eq, sub_zero, max_eq_right hs0.le] using
        (((continuous_const (y := (0 : ℝ))).max continuous_id).tendsto (s - 0)).comp
          (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
    have hμU : μ (⋃ n : ℕ, D (a n)) = μ (D s) := by
      have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (a n)) atTop (𝓝 (μ (⋃ n : ℕ, D (a n)))) :=
        (tendsto_measure_iUnion_atTop fun m n hmn ↦ hD.mono (haI m) (haI n) <|
          max_le_max_left 0 <| sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hmn 1)) s).congr fun n ↦ hD.measure_eq (haI n)
      rw [tendsto_nhds_unique hlim ((ENNReal.continuous_ofReal.tendsto s).comp hlim_a),
        hD.measure_eq hs]
    have hU_ae : (⋃ n : ℕ, D (a n)) =ᵐ[μ] D s := ae_eq_set.2
      ⟨by rw [sdiff_eq_empty.2 hU_sub, measure_empty],
        by rw [measure_sdiff hU_sub
          (MeasurableSet.iUnion fun n ↦ hD.measurableSet (haI n)).nullMeasurableSet
          (measure_ne_top μ _), hμU, tsub_self]⟩
    refine Filter.EventuallySubset.antisymm ?_ (hU_ae.symm.subset.trans <|
      Eventually.of_forall fun _ hx ↦ by
        obtain ⟨n, hn⟩ := mem_iUnion.1 hx
        exact (rankOfFamily_le_of_mem (haI n) hn).trans_lt (halt n))
    filter_upwards [hD.ae_eq_univ_measureReal_univ] with x hx hlt
    obtain ⟨r, ⟨hrI, hxr⟩, hrs⟩ := (csInf_lt_iff (bddBelow_rankSet μ D x)
      ⟨M, ⟨measureReal_nonneg, le_rfl⟩, hx.mpr trivial⟩).1 hlt
    exact hD.mono hrI hs hrs.le hxr

theorem rankOfFamily_le_ae_eq {μ : Measure α} [IsFiniteMeasure μ] {u : α → ℝ} {D : ℝ → Set α}
    (hD : IsPseudoRearrangementFamily μ u D) {s : ℝ} (hs : s ∈ Icc 0 (μ.real univ)) :
    {x | rankOfFamily μ D x ≤ s} =ᵐ[μ] D s := by
  set M := μ.real univ
  rcases eq_or_lt_of_le hs.2 with rfl | hsM
  · rw [show {x | rankOfFamily μ D x ≤ μ.real univ} = univ from
      eq_univ_of_forall fun x ↦ rankOfFamily_le_measureReal_univ μ D x]
    exact hD.ae_eq_univ_measureReal_univ.symm
  · let b : ℕ → ℝ := fun n ↦ min M (s + 1 / ((n : ℝ) + 1))
    have hbI : ∀ n, b n ∈ Icc 0 M := fun _ ↦
      ⟨le_min measureReal_nonneg (add_nonneg hs.1 (by positivity)), min_le_left M _⟩
    have hgt : ∀ n, s < b n := fun _ ↦ lt_min hsM (lt_add_of_pos_right s (by positivity))
    have hD_sub : D s ⊆ ⋂ n : ℕ, D (b n) := subset_iInter fun n ↦ hD.mono hs (hbI n) (hgt n).le
    have hlim_b : Tendsto b atTop (𝓝 s) := by
      simpa only [b, Function.comp_def, id_eq, add_zero, min_eq_right hsM.le] using
        (((continuous_const (y := M)).min continuous_id).tendsto (s + 0)).comp
          (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
    have hμI : μ (⋂ n : ℕ, D (b n)) = μ (D s) := by
      have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (b n)) atTop (𝓝 (μ (⋂ n : ℕ, D (b n)))) :=
        (tendsto_measure_iInter_atTop (fun n ↦ (hD.measurableSet (hbI n)).nullMeasurableSet)
          (fun m n hmn ↦ hD.mono (hbI n) (hbI m) <| min_le_min_left M <| add_le_add le_rfl
            (one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right hmn 1)))
          ⟨0, measure_ne_top μ _⟩).congr fun n ↦ hD.measure_eq (hbI n)
      rw [tendsto_nhds_unique hlim ((ENNReal.continuous_ofReal.tendsto s).comp hlim_b),
        hD.measure_eq hs]
    have hI_ae : (⋂ n : ℕ, D (b n)) =ᵐ[μ] D s := ae_eq_set.2
      ⟨by rw [measure_sdiff hD_sub (hD.measurableSet hs).nullMeasurableSet (measure_ne_top μ _),
          hμI, tsub_self], by rw [sdiff_eq_empty.2 hD_sub, measure_empty]⟩
    refine Filter.EventuallySubset.antisymm (Filter.EventuallySubset.trans ?_ hI_ae.subset)
      (Eventually.of_forall fun _ hx ↦ rankOfFamily_le_of_mem hs hx)
    filter_upwards [hD.ae_eq_univ_measureReal_univ] with x hx hle
    refine mem_iInter.2 fun n ↦ ?_
    obtain ⟨r, ⟨hrI, hxr⟩, hrb⟩ := (csInf_lt_iff (bddBelow_rankSet μ D x)
      ⟨M, ⟨measureReal_nonneg, le_rfl⟩, hx.mpr trivial⟩).1 (hle.trans_lt (hgt n))
    exact hD.mono hrI (hbI n) hrb.le hxr

/-- The rank map `rankOfFamily μ D` is measure-preserving from `(α, μ)` to
`volume.restrict (Set.Ioo 0 (μ.real Set.univ))`. -/
theorem measurePreserving_rankOfFamily {μ : Measure α} [IsFiniteMeasure μ] {u : α → ℝ}
    {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u D) :
    MeasurePreserving (rankOfFamily μ D) μ (volume.restrict (Ioo 0 (μ.real univ))) := by
  set M := μ.real univ
  have hmeas := measurable_rankOfFamily hD
  refine ⟨hmeas, Measure.ext_of_Iic _ _ fun s ↦ ?_⟩
  rw [Measure.map_apply hmeas measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge s 0 with hs0 | hs0
  · rw [show rankOfFamily μ D ⁻¹' Iic s = ∅ from eq_empty_of_forall_notMem fun x hx ↦
        (hs0.trans_le (rankOfFamily_nonneg μ D x)).not_ge hx,
      show Iic s ∩ Ioo 0 M = ∅ from eq_empty_of_forall_notMem fun _ ⟨(h1 : _ ≤ s), h2, _⟩ ↦
        by linarith, measure_empty, measure_empty]
  · rcases le_or_gt s M with hsM | hMs
    · rw [show μ (rankOfFamily μ D ⁻¹' Iic s) = ENNReal.ofReal s from by
        change μ {x | rankOfFamily μ D x ≤ s} = ENNReal.ofReal s
        rw [measure_congr (rankOfFamily_le_ae_eq hD ⟨hs0, hsM⟩), hD.measure_eq ⟨hs0, hsM⟩]]
      rcases eq_or_lt_of_le hsM with rfl | hlt
      · rw [inter_eq_right.2 fun _ (hy : _ ∈ Ioo 0 M) ↦ hy.2.le, Real.volume_Ioo, sub_zero]
      · rw [show Iic s ∩ Ioo 0 M = Ioc 0 s from ext fun _ ↦
            ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt hlt⟩⟩,
          Real.volume_Ioc, sub_zero]
    · rw [show rankOfFamily μ D ⁻¹' Iic s = univ from eq_univ_of_forall fun x ↦
          (rankOfFamily_le_measureReal_univ μ D x).trans hMs.le,
        inter_eq_right.2 fun _ (hy : _ ∈ Ioo 0 M) ↦ hy.2.le.trans hMs.le,
        Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_toReal (measure_ne_top μ univ)]; rfl

/-- The canonical **Alvino–Trombetti pseudo-rearrangement** of `f : α → ℝ` with respect to `D`. -/
def pseudoRearrangement (μ : Measure α) (D : ℝ → Set α) (f : α → ℝ) (s : ℝ) : ℝ :=
  ((Measure.map (rankOfFamily μ D) (μ.withDensity fun x ↦ ENNReal.ofReal (f x))).rnDeriv
      (volume.restrict (Ioo 0 (μ.real univ))) s).toReal -
  ((Measure.map (rankOfFamily μ D) (μ.withDensity fun x ↦ ENNReal.ofReal (-f x))).rnDeriv
      (volume.restrict (Ioo 0 (μ.real univ))) s).toReal

/-- Definitional unfolding of `MeasureTheory.pseudoRearrangement`. -/
theorem pseudoRearrangement_def (μ : Measure α) (D : ℝ → Set α) (f : α → ℝ) (s : ℝ) :
    pseudoRearrangement μ D f s =
      ((Measure.map (rankOfFamily μ D) (μ.withDensity fun x ↦ ENNReal.ofReal (f x))).rnDeriv
          (volume.restrict (Ioo 0 (μ.real univ))) s).toReal -
      ((Measure.map (rankOfFamily μ D) (μ.withDensity fun x ↦ ENNReal.ofReal (-f x))).rnDeriv
          (volume.restrict (Ioo 0 (μ.real univ))) s).toReal :=
  (rfl)

@[fun_prop]
theorem measurable_pseudoRearrangement (μ : Measure α) (D : ℝ → Set α) (f : α → ℝ) :
    Measurable (pseudoRearrangement μ D f) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal.sub
    (Measure.measurable_rnDeriv _ _).ennreal_toReal

private theorem withDensity_map_ac_and_integral {μ : Measure α} [IsFiniteMeasure μ]
    {u : α → ℝ} {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u D)
    {g : α → ℝ} (hg : Integrable g μ) (hg0 : 0 ≤ᵐ[μ] g) {h : ℝ → ℝ} (hh : Measurable h)
    (hhg : Integrable (fun x ↦ h (rankOfFamily μ D x) * g x) μ) :
    Integrable (fun s ↦
      ((Measure.map (rankOfFamily μ D) (μ.withDensity fun x ↦ ENNReal.ofReal (g x))).rnDeriv
        (volume.restrict (Ioo 0 (μ.real univ))) s).toReal * h s)
      (volume.restrict (Ioo 0 (μ.real univ))) ∧
    ∫ s, ((Measure.map (rankOfFamily μ D) (μ.withDensity fun x ↦ ENNReal.ofReal (g x))).rnDeriv
        (volume.restrict (Ioo 0 (μ.real univ))) s).toReal * h s
        ∂(volume.restrict (Ioo 0 (μ.real univ))) =
      ∫ x, h (rankOfFamily μ D x) * g x ∂μ := by
  set ρ := rankOfFamily μ D
  set μI := volume.restrict (Ioo 0 (μ.real univ))
  set μg := μ.withDensity fun x ↦ ENNReal.ofReal (g x)
  set ν := Measure.map ρ μg
  have hmp := measurePreserving_rankOfFamily hD
  have : IsFiniteMeasure μg := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono fun _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt
      hg.hasFiniteIntegral⟩
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μg ρ
  have hac : ν ≪ μI := Measure.AbsolutelyContinuous.mk fun B hB hB0 ↦ by
    rw [Measure.map_apply hmp.measurable hB, withDensity_apply _ (hmp.measurable hB),
      Measure.restrict_eq_zero.2 (by rw [hmp.measure_preimage hB.nullMeasurableSet, hB0]),
      lintegral_zero_measure]
  have hμg_eq : μg = μ.withDensity (fun x ↦ ((g x).toNNReal : ℝ≥0∞)) := by
    simp only [μg, ENNReal.ofReal]
  have hg_nn : AEMeasurable (fun x ↦ (g x).toNNReal) μ := hg.aemeasurable.real_toNNReal
  have hhg_μg : Integrable h ν := by
    rw [integrable_map_measure hh.aestronglyMeasurable hmp.measurable.aemeasurable, hμg_eq,
      integrable_withDensity_iff_integrable_smul₀ hg_nn]
    exact hhg.congr (hg0.mono fun _ hx ↦ by
      simp [ρ, NNReal.smul_def, Real.coe_toNNReal _ hx, mul_comm])
  refine ⟨(integrable_toReal_rnDeriv_mul_iff hac).2 hhg_μg, ?_⟩
  rw [integral_toReal_rnDeriv_mul hac, integral_map hmp.measurable.aemeasurable
      hh.aestronglyMeasurable, hμg_eq, integral_withDensity_eq_integral_smul₀ hg_nn]
  exact integral_congr_ae (hg0.mono fun _ hx ↦ by
    simp [ρ, NNReal.smul_def, Real.coe_toNNReal _ hx, mul_comm])

omit [MeasurableSpace α] in
private lemma ofReal_eq_ofReal_posPart (f : α → ℝ) :
    (fun x ↦ ENNReal.ofReal (f x)) = fun x ↦ ENNReal.ofReal (max (f x) 0) :=
  funext fun x ↦ by rcases le_total (f x) 0 with h | h <;> simp [ENNReal.ofReal_of_nonpos, h]

/-- Tower / change-of-variables identity for the pseudo-rearrangement. -/
theorem integral_mul_pseudoRearrangement {μ : Measure α} [IsFiniteMeasure μ]
    {u : α → ℝ} {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u D)
    {f : α → ℝ} (hf : Integrable f μ) {g : ℝ → ℝ} (hg : Measurable g)
    (hfg : Integrable (fun x ↦ g (rankOfFamily μ D x) * f x) μ) :
    ∫ s in Ioo 0 (μ.real univ), g s * pseudoRearrangement μ D f s =
      ∫ x, g (rankOfFamily μ D x) * f x ∂μ := by
  set ρ := rankOfFamily μ D
  set μI := volume.restrict (Ioo 0 (μ.real univ))
  have hf_neg : Integrable (fun x ↦ max (-f x) 0) μ := hf.neg.pos_part
  have hfg_pos : Integrable (fun x ↦ g (ρ x) * max (f x) 0) μ :=
    hfg.norm.mono' ((hg.comp (measurable_rankOfFamily hD)).aestronglyMeasurable.mul
      hf.pos_part.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right (f x) 0),
          Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (abs_nonneg _))
  have hfg_neg : Integrable (fun x ↦ g (ρ x) * max (-f x) 0) μ :=
    hfg.norm.mono' ((hg.comp (measurable_rankOfFamily hD)).aestronglyMeasurable.mul
      hf_neg.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right (-f x) 0),
          Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (max_le (neg_le_abs _) (abs_nonneg _)) (abs_nonneg _))
  obtain ⟨hi1, heq1⟩ := withDensity_map_ac_and_integral hD hf.pos_part
    (Eventually.of_forall fun _ ↦ le_max_right _ 0) hg hfg_pos
  obtain ⟨hi2, heq2⟩ := withDensity_map_ac_and_integral hD hf_neg
    (Eventually.of_forall fun _ ↦ le_max_right _ 0) hg hfg_neg
  have hrew : (fun s ↦ g s * pseudoRearrangement μ D f s) = fun s ↦
      ((Measure.map ρ (μ.withDensity fun x ↦ ENNReal.ofReal (max (f x) 0))).rnDeriv μI s).toReal *
        g s -
      ((Measure.map ρ (μ.withDensity fun x ↦ ENNReal.ofReal (max (-f x) 0))).rnDeriv μI s).toReal *
        g s := funext fun _ ↦ by
    rw [pseudoRearrangement_def, ofReal_eq_ofReal_posPart f,
      ofReal_eq_ofReal_posPart (fun x ↦ -f x)]; ring
  rw [hrew, integral_sub hi1 hi2, heq1, heq2, ← integral_sub hfg_pos hfg_neg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rcases le_total 0 (f x) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), mul_zero, sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), mul_zero, zero_sub, mul_neg, neg_neg]

/-- The pseudo-rearrangement of an integrable function is integrable on `(0, μ.real Set.univ)`. -/
theorem integrableOn_pseudoRearrangement {μ : Measure α} [IsFiniteMeasure μ]
    {u : α → ℝ} {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u D)
    {f : α → ℝ} (hf : Integrable f μ) :
    IntegrableOn (pseudoRearrangement μ D f) (Ioo 0 (μ.real univ)) volume := by
  obtain ⟨hi1, _⟩ := withDensity_map_ac_and_integral hD hf.pos_part
    (Eventually.of_forall fun _ ↦ le_max_right _ 0) (h := fun _ ↦ (1 : ℝ)) measurable_const
    (by simpa using hf.pos_part)
  obtain ⟨hi2, _⟩ := withDensity_map_ac_and_integral hD hf.neg.pos_part
    (Eventually.of_forall fun _ ↦ le_max_right _ 0) (h := fun _ ↦ (1 : ℝ)) measurable_const
    (by simpa using hf.neg.pos_part)
  exact (hi1.sub hi2).congr (Eventually.of_forall fun _ ↦ by
    simp [pseudoRearrangement_def, ofReal_eq_ofReal_posPart f,
      ofReal_eq_ofReal_posPart (fun x ↦ -f x)])

/-- For every measurable `B ⊆ ℝ`, `∫ s in B ∩ Ioo 0 M, pseudoRearrangement μ D f s =
∫ x in rankOfFamily μ D ⁻¹' B, f x ∂μ`. -/
theorem setIntegral_pseudoRearrangement_preimage {μ : Measure α} [IsFiniteMeasure μ]
    {u : α → ℝ} {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u D)
    {f : α → ℝ} (hf : Integrable f μ) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫ s in B, pseudoRearrangement μ D f s ∂(volume.restrict (Ioo 0 (μ.real univ))) =
      ∫ x in rankOfFamily μ D ⁻¹' B, f x ∂μ := by
  let g : ℝ → ℝ := B.indicator fun _ ↦ 1
  have hpre : (fun x ↦ g (rankOfFamily μ D x) * f x) = (rankOfFamily μ D ⁻¹' B).indicator f :=
    funext fun x ↦ by by_cases hx : rankOfFamily μ D x ∈ B <;> simp [g, hx]
  have hmain := integral_mul_pseudoRearrangement hD hf (measurable_const.indicator hB)
    (hpre ▸ hf.indicator (measurable_rankOfFamily hD hB))
  have hlhs : (fun s ↦ g s * pseudoRearrangement μ D f s) =
      B.indicator (pseudoRearrangement μ D f) :=
    funext fun s ↦ by by_cases hs : s ∈ B <;> simp [g, hs]
  rw [hlhs, integral_indicator hB, hpre,
    integral_indicator (measurable_rankOfFamily hD hB)] at hmain
  exact hmain

/-- Defining set-integral identity: for every `s ∈ [0, μ.real Set.univ]`,
`∫ t in Set.Ioo 0 s, pseudoRearrangement μ D f t = ∫ x in D s, f x ∂μ`. -/
theorem setIntegral_pseudoRearrangement_Ioo {μ : Measure α} [IsFiniteMeasure μ]
    {u : α → ℝ} {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u D)
    {f : α → ℝ} (hf : Integrable f μ) {s : ℝ} (hs : s ∈ Icc 0 (μ.real univ)) :
    ∫ t in Ioo 0 s, pseudoRearrangement μ D f t = ∫ x in D s, f x ∂μ := by
  have h := setIntegral_pseudoRearrangement_preimage hD hf measurableSet_Iio (B := Iio s)
  rw [Measure.restrict_restrict measurableSet_Iio,
    show Iio s ∩ Ioo 0 (μ.real univ) = Ioo 0 s from ext fun _ ↦
      ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_le hs.2⟩⟩] at h
  exact h.trans (setIntegral_congr_set (rankOfFamily_lt_ae_eq hD hs))

/-- Nonnegativity preservation: `0 ≤ᵐ[μ] f → 0 ≤ᵐ[volume.restrict (Ioo 0 M)] F`. -/
theorem pseudoRearrangement_nonneg_ae {μ : Measure α} [IsFiniteMeasure μ]
    {u : α → ℝ} {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u D)
    {f : α → ℝ} (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 (μ.real univ)), 0 ≤ pseudoRearrangement μ D f s :=
  ae_nonneg_of_forall_setIntegral_nonneg (integrableOn_pseudoRearrangement hD hf) fun B hB _ ↦ by
    rw [setIntegral_pseudoRearrangement_preimage hD hf hB]; exact setIntegral_nonneg_of_ae hf0

/-- Essential upper-bound preservation: `f ≤ᵐ[μ] c → F ≤ᵐ[volume.restrict (Ioo 0 M)] c`. -/
theorem pseudoRearrangement_le_ae {μ : Measure α} [IsFiniteMeasure μ]
    {u : α → ℝ} {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u D)
    {f : α → ℝ} (hf : Integrable f μ) {c : ℝ} (hfc : ∀ᵐ x ∂μ, f x ≤ c) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 (μ.real univ)), pseudoRearrangement μ D f s ≤ c := by
  have hmp := measurePreserving_rankOfFamily hD
  refine ae_le_of_forall_setIntegral_le (integrableOn_pseudoRearrangement hD hf)
    (integrable_const c) fun B hB _ ↦ ?_
  rw [setIntegral_pseudoRearrangement_preimage hD hf hB]
  calc ∫ x in rankOfFamily μ D ⁻¹' B, f x ∂μ
      ≤ ∫ _ in rankOfFamily μ D ⁻¹' B, c ∂μ :=
        setIntegral_mono_ae_restrict hf.integrableOn (integrableOn_const (measure_ne_top μ _))
          (ae_restrict_of_ae hfc)
    _ = ∫ _ in B, c ∂(volume.restrict (Ioo 0 (μ.real univ))) := by
        simp [Measure.real, hmp.measure_preimage hB.nullMeasurableSet]

/-- Existence of a measurable, integrable pseudo-rearrangement satisfying the set-integral
identity, nonnegativity preservation, and essential upper-bound preservation. -/
theorem exists_pseudoRearrangement {μ : Measure α} [IsFiniteMeasure μ]
    {u : α → ℝ} {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u D)
    {f : α → ℝ} (hf : Integrable f μ) :
    ∃ F : ℝ → ℝ, Measurable F ∧ IntegrableOn F (Ioo 0 (μ.real univ)) volume ∧
      (∀ s ∈ Icc 0 (μ.real univ), ∫ t in Ioo 0 s, F t = ∫ x in D s, f x ∂μ) ∧
      (0 ≤ᵐ[μ] f → ∀ᵐ s ∂volume.restrict (Ioo 0 (μ.real univ)), 0 ≤ F s) ∧
      (∀ c : ℝ, (∀ᵐ x ∂μ, f x ≤ c) →
        ∀ᵐ s ∂volume.restrict (Ioo 0 (μ.real univ)), F s ≤ c) :=
  ⟨pseudoRearrangement μ D f, measurable_pseudoRearrangement μ D f,
    integrableOn_pseudoRearrangement hD hf,
    fun _ hs ↦ setIntegral_pseudoRearrangement_Ioo hD hf hs,
    fun hf0 ↦ pseudoRearrangement_nonneg_ae hD hf hf0,
    fun _ hfc ↦ pseudoRearrangement_le_ae hD hf hfc⟩

private lemma integrable_mul_of_bdd {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {g φ : β → ℝ} {C : ℝ} (hg : Measurable g) (hφ : Integrable φ ν) (hbdd : ∀ x, |g x| ≤ C) :
    Integrable (fun x ↦ g x * φ x) ν :=
  (hφ.norm.const_mul C).mono' (hg.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by
      simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_right (hbdd _) (abs_nonneg _))

/-- `Lᵖ` contraction of the pseudo-rearrangement for `1 ≤ p < ∞`. -/
theorem eLpNorm_pseudoRearrangement_le {μ : Measure α} [IsFiniteMeasure μ]
    {u : α → ℝ} {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u D)
    {f : α → ℝ} {p : ℝ} (hp : 1 ≤ p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    eLpNorm (pseudoRearrangement μ D f) (ENNReal.ofReal p)
        (volume.restrict (Ioo 0 (μ.real univ))) ≤
      eLpNorm f (ENNReal.ofReal p) μ := by
  set F := pseudoRearrangement μ D f
  set μI := volume.restrict (Ioo 0 (μ.real univ))
  set ρ := rankOfFamily μ D
  have hmp := measurePreserving_rankOfFamily hD
  have hF_meas := measurable_pseudoRearrangement μ D f
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hf_int : Integrable f μ :=
    hf.integrable (by simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hF_meas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by linarith)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have htrunc : ∀ N : ℕ,
      ∫⁻ s, ENNReal.ofReal (min |F s| (N : ℝ) ^ p) ∂μI ≤ ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := fun N ↦ by
    let m : ℝ → ℝ := fun s ↦ min |F s| (N : ℝ)
    have hm_meas : Measurable m := hF_meas.norm.min measurable_const
    have hm_nn : ∀ s, 0 ≤ m s := fun _ ↦ le_min (abs_nonneg _) (Nat.cast_nonneg N)
    let h : ℝ → ℝ := fun s ↦ m s ^ (p - 1) * (if 0 ≤ F s then 1 else -1)
    have hh_meas : Measurable h := (hm_meas.pow_const (p - 1)).mul <|
      measurable_const.ite (measurableSet_le measurable_const hF_meas) measurable_const
    have hh_abs : ∀ s, |h s| = m s ^ (p - 1) := fun s ↦ by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hm_nn s) _)]; split_ifs <;> simp
    have hh_bdd : ∀ s, |h s| ≤ (N : ℝ) ^ (p - 1) := fun s ↦ by
      rw [hh_abs]; exact Real.rpow_le_rpow (hm_nn s) (min_le_right _ _) (sub_nonneg.2 hp)
    have hfh_int : Integrable (fun x ↦ h (ρ x) * f x) μ :=
      integrable_mul_of_bdd (hh_meas.comp hmp.measurable) hf_int fun _ ↦ hh_bdd _
    have hmp_int : Integrable (fun s ↦ m s ^ p) μI :=
      (integrable_const ((N : ℝ) ^ p)).mono' (hm_meas.pow_const p).aestronglyMeasurable
        (Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hm_nn s) _)]
          exact Real.rpow_le_rpow (hm_nn s) (min_le_right _ _) (by linarith))
    have hFh_int : Integrable (fun s ↦ h s * F s) μI :=
      integrable_mul_of_bdd hh_meas (integrableOn_pseudoRearrangement hD hf_int) hh_bdd
    have hfh_abs_int : Integrable (fun x ↦ |h (ρ x)| * |f x|) μ := by
      simpa only [abs_mul] using hfh_int.abs
    have hstep1 : ∫ s, m s ^ p ∂μI ≤ ∫ x, |h (ρ x)| * |f x| ∂μ := calc
      ∫ s, m s ^ p ∂μI ≤ ∫ s, h s * F s ∂μI := integral_mono hmp_int hFh_int fun s ↦ by
          have hsgn : (if 0 ≤ F s then (1 : ℝ) else -1) * F s = |F s| := by
            split_ifs with h0; · rw [one_mul, abs_of_nonneg h0]
            · push Not at h0; rw [neg_one_mul, abs_of_neg h0]
          calc m s ^ p = m s ^ (p - 1) * m s := by
                rw [← Real.rpow_add_one' (hm_nn s) (by linarith), sub_add_cancel]
            _ ≤ m s ^ (p - 1) * |F s| :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg (hm_nn s) _)
            _ = h s * F s := by rw [← hsgn, mul_assoc]
      _ = ∫ x, h (ρ x) * f x ∂μ := integral_mul_pseudoRearrangement hD hf_int hh_meas hfh_int
      _ ≤ ∫ x, |h (ρ x)| * |f x| ∂μ :=
          integral_mono hfh_int hfh_abs_int fun x ↦ by
            simpa [abs_mul] using le_abs_self (h (ρ x) * f x)
    have hstep2 : ∫⁻ s, ENNReal.ofReal (m s ^ p) ∂μI ≤
        ∫⁻ x, ENNReal.ofReal |h (ρ x)| * ‖f x‖ₑ ∂μ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hmp_int
        (Eventually.of_forall fun s ↦ Real.rpow_nonneg (hm_nn s) _)]
      exact (ENNReal.ofReal_le_ofReal hstep1).trans_eq <|
        (ofReal_integral_eq_lintegral_ofReal hfh_abs_int
          (Eventually.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans
          (lintegral_congr fun _ ↦ by
            rw [ENNReal.ofReal_mul (abs_nonneg _), Real.eNorm_eq_ofReal_abs])
    rcases eq_or_lt_of_le hp with rfl | hp1
    · refine hstep2.trans (lintegral_mono fun x ↦ ?_)
      have h1 : ENNReal.ofReal |h (ρ x)| ≤ 1 := by
        simpa using ENNReal.ofReal_le_ofReal (show |h (ρ x)| ≤ 1 by simpa using hh_bdd (ρ x))
      simpa using mul_le_mul_left h1 ‖f x‖ₑ
    · set q := p / (p - 1)
      have hpq : p.HolderConjugate q := Real.holderConjugate_iff.2
        ⟨hp1, by simp only [q]; field_simp [show p - 1 ≠ 0 by linarith]; ring⟩
      have hq_eq : ∫⁻ x, ENNReal.ofReal |h (ρ x)| ^ q ∂μ = ∫⁻ s, ENNReal.ofReal (m s ^ p) ∂μI := by
        simp_rw [show ∀ s, ENNReal.ofReal |h s| ^ q = ENNReal.ofReal (m s ^ p) from fun s ↦ by
          rw [hh_abs s, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hm_nn s) _)
            hpq.symm.nonneg, ← Real.rpow_mul (hm_nn s),
            show (p - 1) * q = p by simp only [q]; field_simp [show p - 1 ≠ 0 by linarith]]]
        exact hmp.lintegral_comp (ENNReal.measurable_ofReal.comp (hm_meas.pow_const p))
      set Ival := ∫⁻ s, ENNReal.ofReal (m s ^ p) ∂μI
      set Jval := ∫⁻ x, ‖f x‖ₑ ^ p ∂μ
      have hIJ : Ival ≤ Jval ^ (1 / p) * Ival ^ (1 / q) := hstep2.trans <| by
        rw [← hq_eq, show (fun x ↦ ENNReal.ofReal |h (ρ x)| * ‖f x‖ₑ) =
          (fun x ↦ ‖f x‖ₑ * ENNReal.ofReal |h (ρ x)|) from funext fun _ ↦ mul_comm _ _]
        exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf.aestronglyMeasurable.eNorm
          (ENNReal.measurable_ofReal.comp (hh_meas.norm.comp hmp.measurable)).aemeasurable
      rcases eq_or_ne Ival 0 with hI0 | hI0; · simp [hI0]
      have hI_ne_top : Ival ≠ ∞ := by
        dsimp only [Ival]
        rw [← ofReal_integral_eq_lintegral_ofReal hmp_int
          (Eventually.of_forall fun s ↦ Real.rpow_nonneg (hm_nn s) _)]
        exact ENNReal.ofReal_ne_top
      have hIq0 : Ival ^ (1 / q) ≠ 0 := by
        rw [ne_eq, ENNReal.rpow_eq_zero_iff]; rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hI0 h1
        · exact hI_ne_top h1
      have hI1p : Ival ^ (1 / p) ≤ Jval ^ (1 / p) :=
        (ENNReal.mul_le_mul_iff_left hIq0
          (ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hpq.symm.pos).le hI_ne_top)).1 <| by
          rw [← ENNReal.rpow_add _ _ hI0 hI_ne_top, one_div, one_div,
            hpq.inv_add_inv_eq_one, ENNReal.rpow_one]
          simpa only [one_div] using hIJ
      calc Ival = (Ival ^ (1 / p)) ^ p := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]
        _ ≤ (Jval ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow hI1p (by linarith)
        _ = Jval := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith), ENNReal.rpow_one]
  have hmeas_N : ∀ N : ℕ, Measurable (fun s ↦ ENNReal.ofReal (min |F s| (N : ℝ) ^ p)) := fun _ ↦
    ENNReal.measurable_ofReal.comp ((hF_meas.norm.min measurable_const).pow_const p)
  rw [show (fun s ↦ ‖F s‖ₑ ^ p) = fun s ↦ ⨆ N : ℕ, ENNReal.ofReal (min |F s| (N : ℝ) ^ p) from
      funext fun s ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]
        refine le_antisymm ?_ (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal <|
          Real.rpow_le_rpow (le_min (abs_nonneg _) (Nat.cast_nonneg _)) (min_le_left _ _)
            (by linarith))
        obtain ⟨N, hN⟩ := exists_nat_ge |F s|; exact le_iSup_of_le N (by rw [min_eq_left hN]),
    lintegral_iSup hmeas_N (fun m n hmn _ ↦ ENNReal.ofReal_le_ofReal <| Real.rpow_le_rpow
      (le_min (abs_nonneg _) (Nat.cast_nonneg m)) (min_le_min_left _ (Nat.cast_le.2 hmn))
      (by linarith))]
  exact iSup_le htrunc

/-! ### Hardy–Littlewood domination and equality characterization -/

private lemma measurePreserving_sub_left_Ioo (a b M : ℝ) :
    MeasurePreserving (fun s ↦ M - s) (volume.restrict (Ioo a b))
      (volume.restrict (Ioo (M - b) (M - a))) := by
  have hmp := volume.measurePreserving_sub_left M
  have hpre : (fun s ↦ M - s) ⁻¹' Ioo (M - b) (M - a) = Ioo a b := ext fun _ ↦ by
    simp only [mem_preimage, mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨hmp.measurable, ?_⟩
  rw [← hpre, ← Measure.restrict_map hmp.measurable measurableSet_Ioo, hmp.map_eq]

private def clampSub (g : ℝ → ℝ) (M s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if M ≤ s then g M - g 0 else g s - g 0

private lemma clampSub_props {g : ℝ → ℝ} {M : ℝ} (hM : 0 < M) (hg : MonotoneOn g (Icc 0 M)) :
    Monotone (clampSub g M) ∧ (∀ s, 0 ≤ clampSub g M s) ∧
      (∀ s, clampSub g M s ≤ g M - g 0) ∧ (∀ s ∈ Ioo 0 M, g s = clampSub g M s + g 0) := by
  have hg0M : 0 ≤ g M - g 0 := sub_nonneg.2 (hg ⟨le_rfl, hM.le⟩ ⟨hM.le, le_rfl⟩ hM.le)
  have hnn : ∀ s, 0 ≤ clampSub g M s := fun s ↦ by
    unfold clampSub; split_ifs with h1 h2
    · exact le_rfl
    · exact hg0M
    · exact sub_nonneg.2 (hg ⟨le_rfl, hM.le⟩ ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩ (not_le.1 h1).le)
  have hle : ∀ s, clampSub g M s ≤ g M - g 0 := fun s ↦ by
    unfold clampSub; split_ifs with h1 h2
    · exact hg0M
    · exact le_rfl
    · exact sub_le_sub_right
        (hg ⟨(not_le.1 h1).le, (not_le.1 h2).le⟩ ⟨hM.le, le_rfl⟩ (not_le.1 h2).le) _
  refine ⟨fun s₁ s₂ hs ↦ ?_, hnn, hle, fun s hs ↦ by
    simp only [clampSub, hs.1.not_ge, hs.2.not_ge, ↓reduceIte, sub_add_cancel]⟩
  by_cases h1 : s₁ ≤ 0
  · simp only [clampSub, h1, ↓reduceIte]; exact hnn s₂
  · by_cases h2 : M ≤ s₂
    · have h2' : ¬ s₂ ≤ 0 := fun hs2 ↦ h1 (hs.trans hs2)
      simp only [clampSub, h2', h2, ↓reduceIte]; exact hle s₁
    · have h1' : ¬ M ≤ s₁ := fun hM1 ↦ h2 (hM1.trans hs)
      have h2' : ¬ s₂ ≤ 0 := fun hs2 ↦ h1 (hs.trans hs2)
      simp only [clampSub, h1, h1', h2', h2, ↓reduceIte]
      exact sub_le_sub_right (hg ⟨(not_le.1 h1).le, (not_le.1 h1').le⟩
        ⟨(not_le.1 h2').le, (not_le.1 h2).le⟩ hs) _

private lemma lintegral_mul_monotone_eq {M C : ℝ} {φ h : ℝ → ℝ}
    (hφ_meas : Measurable φ) (hφ_nn : 0 ≤ᵐ[volume.restrict (Ioo 0 M)] φ)
    (hφ_int : IntegrableOn φ (Ioo 0 M) volume)
    (hh_mono : Monotone h) (hh_nn : ∀ s, 0 ≤ h s) (hh_le : ∀ s, h s ≤ C) :
    ENNReal.ofReal (∫ s in Ioo 0 M, h s * φ s) =
      ∫⁻ a in Ioi (0 : ℝ), ∫⁻ s in {s | a < h s}, ENNReal.ofReal (φ s)
        ∂(volume.restrict (Ioo 0 M)) := by
  set μI := volume.restrict (Ioo 0 M)
  have hhφ_int : Integrable (fun s ↦ h s * φ s) μI :=
    integrable_mul_of_bdd hh_mono.measurable hφ_int fun s ↦ by
      rw [abs_of_nonneg (hh_nn s)]; exact hh_le s
  have hwd : ∫⁻ s, ENNReal.ofReal (φ s) * ENNReal.ofReal (h s) ∂μI =
      ∫⁻ s, ENNReal.ofReal (h s) ∂(μI.withDensity fun s ↦ ENNReal.ofReal (φ s)) :=
    (lintegral_withDensity_eq_lintegral_mul μI (ENNReal.measurable_ofReal.comp hφ_meas)
      (ENNReal.measurable_ofReal.comp hh_mono.measurable)).symm
  rw [ofReal_integral_eq_lintegral_ofReal hhφ_int (hφ_nn.mono fun _ h0 ↦ mul_nonneg (hh_nn _) h0),
    show (fun s ↦ ENNReal.ofReal (h s * φ s)) =
      fun s ↦ ENNReal.ofReal (φ s) * ENNReal.ofReal (h s) from
      funext fun _ ↦ by rw [mul_comm, ENNReal.ofReal_mul' (hh_nn _)], hwd,
    lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hh_nn) hh_mono.measurable.aemeasurable]
  exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦
    withDensity_apply _ (measurableSet_lt measurable_const hh_mono.measurable)

private lemma setOf_monotone_gt_ae_eq_Ioo {h : ℝ → ℝ} (hh : Monotone h) {M : ℝ} (hM : 0 < M)
    (a : ℝ) : ∃ c ∈ Icc 0 M, ({s | a < h s} ∩ Ioo 0 M : Set ℝ) =ᵐ[volume] Ioo c M := by
  set S : Set ℝ := {s ∈ Ioo 0 M | a < h s} ∪ {M}
  set c := sInf S
  have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.elim (fun h1 ↦ h1.1.1.le) (fun h1 ↦ h1 ▸ hM.le)⟩
  have hc0 : 0 ≤ c := le_csInf ⟨M, Or.inr rfl⟩ fun _ hx ↦
    hx.elim (fun h1 ↦ h1.1.1.le) (fun h1 ↦ h1 ▸ hM.le)
  have hsub : Ioo c M ⊆ {s | a < h s} ∩ Ioo 0 M := fun s ⟨hcs, hsM⟩ ↦ by
    obtain ⟨r, hrS, hrs⟩ := (csInf_lt_iff hS_bdd ⟨M, Or.inr rfl⟩).1 hcs
    rcases hrS with ⟨_, hra⟩ | rfl
    · exact ⟨hra.trans_le (hh hrs.le), hc0.trans_lt hcs, hsM⟩
    · exact (hrs.trans hsM).false.elim
  have hdiff : ({s | a < h s} ∩ Ioo 0 M) \ Ioo c M ⊆ {c} := fun s ⟨⟨hs1, hs2⟩, hnot⟩ ↦
    le_antisymm (le_of_not_gt fun hlt ↦ hnot ⟨hlt, hs2.2⟩) (csInf_le hS_bdd (Or.inl ⟨hs2, hs1⟩))
  exact ⟨c, ⟨hc0, csInf_le hS_bdd (Or.inr rfl)⟩,
    ae_eq_set.2 ⟨measure_mono_null hdiff Real.volume_singleton,
      by rw [sdiff_eq_empty.2 hsub, measure_empty]⟩⟩

private lemma setIntegral_pseudoRearrangement_Ioo_univ {μ : Measure α} [IsFiniteMeasure μ]
    {u : α → ℝ} {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u D)
    {f : α → ℝ} (hf : Integrable f μ) :
    ∫ s in Ioo 0 (μ.real univ), pseudoRearrangement μ D f s = ∫ x, f x ∂μ :=
  (setIntegral_pseudoRearrangement_Ioo hD hf ⟨measureReal_nonneg, le_rfl⟩).trans
    ((setIntegral_congr_set hD.ae_eq_univ_measureReal_univ).trans setIntegral_univ)

private lemma lintegral_Ioo_pseudoRearrangement_le {μ : Measure α} [IsFiniteMeasure μ]
    {u : α → ℝ} {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u D)
    {f : α → ℝ} (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    {c : ℝ} (hc : c ∈ Icc 0 (μ.real univ)) :
    ∫⁻ s in Ioo c (μ.real univ), ENNReal.ofReal (pseudoRearrangement μ D f s) ≤
      ∫⁻ s in Ioo c (μ.real univ),
        ENNReal.ofReal (decreasingRearrangementReal μ f (μ.real univ - s)) := by
  set M := μ.real univ
  set F := pseudoRearrangement μ D f
  have hF_int := integrableOn_pseudoRearrangement hD hf
  have hF_nn := pseudoRearrangement_nonneg_ae hD hf hf0
  have hsub : Ioo c M ⊆ Ioo 0 M := Ioo_subset_Ioo_left hc.1
  have hlhs : ∫⁻ s in Ioo c M, ENNReal.ofReal (F s) = ∫⁻ x in (D c)ᶜ, ENNReal.ofReal (f x) ∂μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hF_int.mono_set hsub)
        (ae_restrict_of_ae_restrict_of_subset hsub hF_nn),
      ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_restrict_of_ae hf0)]
    congr 1
    have hadd_F : (∫ s in Ioo 0 c, F s) + (∫ s in Ioo c M, F s) = ∫ s in Ioo 0 M, F s := by
      rcases eq_or_lt_of_le hc.1 with rfl | hc0; · simp
      rcases eq_or_lt_of_le hc.2 with rfl | hcM; · simp
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_union
        (disjoint_left.2 fun _ (h1 : _ ∈ Ioc _ _) (h2 : _ ∈ Ioo _ _) ↦ h2.1.not_ge h1.2)
        measurableSet_Ioo (hF_int.mono_set (Ioc_subset_Ioo_right hcM)) (hF_int.mono_set hsub),
        Ioc_union_Ioo_eq_Ioo hc0.le hcM]
    have hadd_f : (∫ x in D c, f x ∂μ) + (∫ x in (D c)ᶜ, f x ∂μ) = ∫ x, f x ∂μ := by
      rw [← setIntegral_union disjoint_compl_right (hD.measurableSet hc).compl hf.integrableOn
        hf.integrableOn, union_compl_self, setIntegral_univ]
    linarith [setIntegral_pseudoRearrangement_Ioo hD hf hc,
      setIntegral_pseudoRearrangement_Ioo_univ hD hf]
  have hrhs : ∫⁻ s in Ioo c M, ENNReal.ofReal (decreasingRearrangementReal μ f (M - s)) =
      ∫⁻ t in Ioo 0 (M - c), ENNReal.ofReal (decreasingRearrangementReal μ f t) := by
    have hmp := measurePreserving_sub_left_Ioo c M M; rw [sub_self] at hmp
    exact hmp.lintegral_comp
      (ENNReal.measurable_ofReal.comp (measurable_decreasingRearrangementReal μ f))
  rw [hlhs, hrhs, lintegral_eq_lintegral_meas_lt _ (ae_restrict_of_ae hf0) hf.aemeasurable.restrict,
    lintegral_eq_lintegral_meas_lt _
      (Eventually.of_forall fun _ ↦ decreasingRearrangementReal_nonneg μ f _)
      (measurable_decreasingRearrangementReal μ f).aemeasurable]
  refine setLIntegral_mono_ae' measurableSet_Ioi <| Eventually.of_forall fun b hb ↦ ?_
  rw [Measure.restrict_apply
      (measurableSet_lt measurable_const (measurable_decreasingRearrangementReal μ f)),
    show {t | b < decreasingRearrangementReal μ f t} ∩ Ioo 0 (M - c) =
      Ioo 0 (min (M - c) (distributionFun μ f b)) from ext fun t ↦ by
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, lt_min_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3,
          (lt_decreasingRearrangementReal_iff μ hf.aemeasurable h2 hb.le).1 h1⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨(lt_decreasingRearrangementReal_iff μ hf.aemeasurable h1 hb.le).2 h3,
          h1, h2⟩⟩,
    Real.volume_Ioo, sub_zero, Monotone.map_min (fun _ _ ↦ ENNReal.ofReal_le_ofReal)]
  have hμDc : μ (D c)ᶜ = ENNReal.ofReal (M - c) := by
    rw [measure_compl (hD.measurableSet hc) (measure_ne_top μ _), hD.measure_eq hc,
      ← ENNReal.ofReal_toReal (measure_ne_top μ univ), ENNReal.ofReal_sub _ hc.1]; rfl
  have hμb : μ {x | b < f x} = ENNReal.ofReal (distributionFun μ f b) := by
    rw [measure_congr (hf0.mono fun _ hx ↦ by simp [abs_of_nonneg hx] :
      ({x | b < f x} : Set α) =ᵐ[μ] {x | b < |f x|}),
      ← ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
  rw [← hμDc, ← hμb, Measure.restrict_apply' (hD.measurableSet hc).compl]
  exact le_min (measure_mono inter_subset_right) (measure_mono inter_subset_left)

private lemma integrableOn_decreasingRearrangementReal_sub_left {μ : Measure α}
    {f : α → ℝ} (hf : Integrable f μ) :
    IntegrableOn (fun s ↦ decreasingRearrangementReal μ f (μ.real univ - s))
      (Ioo 0 (μ.real univ)) volume := by
  have hmp := measurePreserving_sub_left_Ioo 0 (μ.real univ) (μ.real univ)
  rw [sub_self, sub_zero] at hmp
  exact hmp.integrable_comp_of_integrable (integrableOn_decreasingRearrangementReal μ hf)

private lemma integral_decreasingRearrangementReal_sub_left {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f) :
    ∫ s in Ioo 0 (μ.real univ), decreasingRearrangementReal μ f (μ.real univ - s) =
      ∫ x, f x ∂μ := by
  have hmp := measurePreserving_sub_left_Ioo 0 (μ.real univ) (μ.real univ)
  rw [sub_self, sub_zero] at hmp
  rw [hmp.integral_comp (MeasurableEquiv.subLeft (μ.real univ)).measurableEmbedding _,
    ← integral_abs_eq_integral_decreasingRearrangementReal μ hf]
  exact integral_congr_ae (hf0.mono fun _ hx ↦ abs_of_nonneg hx)

private lemma integral_mul_clampSub_shift {M : ℝ} (hM : 0 < M) {g φ : ℝ → ℝ}
    (hg : MonotoneOn g (Icc 0 M)) (hφ : IntegrableOn φ (Ioo 0 M) volume) :
    ∫ s in Ioo 0 M, g s * φ s =
      (∫ s in Ioo 0 M, clampSub g M s * φ s) + g 0 * ∫ s in Ioo 0 M, φ s := by
  obtain ⟨hmono, hnn, hle, heq⟩ := clampSub_props hM hg
  have h1 := integrable_mul_of_bdd hmono.measurable hφ fun s ↦ by
    rw [abs_of_nonneg (hnn s)]; exact hle s
  rw [show ∫ s in Ioo 0 M, g s * φ s = ∫ s in Ioo 0 M, (clampSub g M s * φ s + g 0 * φ s) from
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [heq s hs]; ring,
    integral_add h1 (hφ.const_mul _), integral_const_mul]

/-- **Hardy–Littlewood domination for the pseudo-rearrangement**: for any nonnegative integrable
`f : α → ℝ` and any monotone weight `g` on `[0, μ.real Set.univ]`,
`∫ s in (0, M), g s * pseudoRearrangement μ D f s ≤ ∫ s in (0, M), g s * f*(M - s)`. -/
theorem integral_mul_pseudoRearrangement_le {μ : Measure α} [IsFiniteMeasure μ]
    {u : α → ℝ} {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u D)
    {f : α → ℝ} (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    {g : ℝ → ℝ} (hg : MonotoneOn g (Icc 0 (μ.real univ))) :
    ∫ s in Ioo 0 (μ.real univ), g s * pseudoRearrangement μ D f s ≤
      ∫ s in Ioo 0 (μ.real univ), g s * decreasingRearrangementReal μ f (μ.real univ - s) := by
  set M := μ.real univ; set F := pseudoRearrangement μ D f
  set fRev : ℝ → ℝ := fun s ↦ decreasingRearrangementReal μ f (M - s)
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := univ)) with hM0 | hMpos
  · simp [M, ← hM0]
  · obtain ⟨hg0_mono, hg0_nn, hg0_le, _⟩ := clampSub_props hMpos hg
    set g0 := clampSub g M
    have hfRev_meas : Measurable fRev :=
      (measurable_decreasingRearrangementReal μ f).comp (measurable_const.sub measurable_id)
    change ∫ s in Ioo 0 M, g s * F s ≤ ∫ s in Ioo 0 M, g s * fRev s
    rw [integral_mul_clampSub_shift hMpos hg (integrableOn_pseudoRearrangement hD hf),
      integral_mul_clampSub_shift hMpos hg (integrableOn_decreasingRearrangementReal_sub_left hf),
      setIntegral_pseudoRearrangement_Ioo_univ hD hf,
      integral_decreasingRearrangementReal_sub_left hf hf0, add_le_add_iff_right,
      ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦
        mul_nonneg (hg0_nn _) (decreasingRearrangementReal_nonneg μ f _)),
      lintegral_mul_monotone_eq (measurable_pseudoRearrangement μ D f)
        (pseudoRearrangement_nonneg_ae hD hf hf0) (integrableOn_pseudoRearrangement hD hf)
        hg0_mono hg0_nn hg0_le,
      lintegral_mul_monotone_eq hfRev_meas (Eventually.of_forall fun _ ↦
        decreasingRearrangementReal_nonneg μ f _)
        (integrableOn_decreasingRearrangementReal_sub_left hf) hg0_mono hg0_nn hg0_le]
    refine setLIntegral_mono_ae' measurableSet_Ioi <| Eventually.of_forall fun a _ ↦ ?_
    obtain ⟨c, hc, hae⟩ := setOf_monotone_gt_ae_eq_Ioo hg0_mono hMpos a
    rw [Measure.restrict_restrict (measurableSet_lt measurable_const hg0_mono.measurable),
      setLIntegral_congr hae, setLIntegral_congr hae]
    exact lintegral_Ioo_pseudoRearrangement_le hD hf hf0 hc

private lemma ae_eq_of_setLIntegral_Ioo_right_eq {M : ℝ} {F G : ℝ → ℝ}
    (hFm : Measurable F) (hGm : Measurable G)
    (hFnn : 0 ≤ᵐ[volume.restrict (Ioo 0 M)] F) (hGnn : 0 ≤ᵐ[volume.restrict (Ioo 0 M)] G)
    (hFi : IntegrableOn F (Ioo 0 M) volume) (hGi : IntegrableOn G (Ioo 0 M) volume)
    (htot : ∫ s in Ioo 0 M, F s = ∫ s in Ioo 0 M, G s)
    (hright : ∀ s ∈ Ioo 0 M,
      ∫⁻ t in Ioo s M, ENNReal.ofReal (F t) = ∫⁻ t in Ioo s M, ENNReal.ofReal (G t)) :
    F =ᵐ[volume.restrict (Ioo 0 M)] G := by
  set μI := volume.restrict (Ioo 0 M)
  have hFtot := (ofReal_integral_eq_lintegral_ofReal hFi hFnn).symm
  have hGtot := (ofReal_integral_eq_lintegral_ofReal hGi hGnn).symm
  have htot' : ∫⁻ t in Ioo 0 M, ENNReal.ofReal (F t) = ∫⁻ t in Ioo 0 M, ENNReal.ofReal (G t) := by
    rw [hFtot, hGtot, htot]
  have : IsFiniteMeasure (μI.withDensity fun s ↦ ENNReal.ofReal (F s)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hFtot]
    exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (μI.withDensity fun s ↦ ENNReal.ofReal (G s)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hGtot]
    exact ENNReal.ofReal_lt_top⟩
  have hdens : μI.withDensity (fun s ↦ ENNReal.ofReal (F s)) =
      μI.withDensity (fun s ↦ ENNReal.ofReal (G s)) := by
    refine Measure.ext_of_Iic _ _ fun s ↦ ?_
    rw [withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [show Iic s ∩ Ioo 0 M = ∅ from eq_empty_of_forall_notMem fun _ ⟨(h1 : _ ≤ s), h2, _⟩ ↦
        by linarith, Measure.restrict_empty, lintegral_zero_measure, lintegral_zero_measure]
    · rcases le_or_gt M s with hMs | hsM
      · rwa [inter_eq_right.2 fun _ (hy : _ ∈ Ioo 0 M) ↦ hy.2.le.trans hMs]
      · rw [show Iic s ∩ Ioo 0 M = Ioc 0 s from ext fun _ ↦
            ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt hsM⟩⟩]
        have hsplit : ∀ φ : ℝ → ℝ, (∫⁻ t in Ioc 0 s, ENNReal.ofReal (φ t)) +
            (∫⁻ t in Ioo s M, ENNReal.ofReal (φ t)) = ∫⁻ t in Ioo 0 M, ENNReal.ofReal (φ t) :=
          fun _ ↦ by
            rw [← lintegral_union measurableSet_Ioo (disjoint_left.2 fun _ (h1 : _ ∈ Ioc _ _)
              (h2 : _ ∈ Ioo _ _) ↦ h2.1.not_ge h1.2), Ioc_union_Ioo_eq_Ioo hs0.le hsM]
        have hfin : ∫⁻ t in Ioo s M, ENNReal.ofReal (G t) ≠ ∞ :=
          ne_top_of_le_ne_top (hGtot ▸ ENNReal.ofReal_ne_top)
            (lintegral_mono_set (Ioo_subset_Ioo_left hs0.le))
        have h1 := hsplit F; rw [hright s ⟨hs0, hsM⟩] at h1
        exact (ENNReal.add_left_inj hfin).1 (h1.trans (htot'.trans (hsplit G).symm))
  filter_upwards [hFnn, hGnn, (withDensity_eq_iff_of_sigmaFinite
    (ENNReal.measurable_ofReal.comp hFm).aemeasurable
    (ENNReal.measurable_ofReal.comp hGm).aemeasurable).1 hdens] with s hsF hsG hseq
  exact (ENNReal.ofReal_eq_ofReal_iff hsF hsG).1 hseq

/-- **Equality characterization in Hardy–Littlewood domination**: if `g` is continuous and strictly
increasing on `[0, μ.real Set.univ]`, `0 ≤ᵐ[μ] f`, and `∫ g * F = ∫ g * f*(M - ·)`, then
`F =ᵐ[volume.restrict (Ioo 0 M)] f*(M - ·)`. -/
theorem pseudoRearrangement_ae_eq_decreasingRearrangementReal_of_integral_eq
    {μ : Measure α} [IsFiniteMeasure μ]
    {u : α → ℝ} {D : ℝ → Set α} (hD : IsPseudoRearrangementFamily μ u D)
    {f : α → ℝ} (hf : Integrable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    {g : ℝ → ℝ} (hg_strict : StrictMonoOn g (Icc 0 (μ.real univ)))
    (hg_cont : ContinuousOn g (Icc 0 (μ.real univ)))
    (heq : ∫ s in Ioo 0 (μ.real univ), g s * pseudoRearrangement μ D f s =
      ∫ s in Ioo 0 (μ.real univ), g s * decreasingRearrangementReal μ f (μ.real univ - s)) :
    pseudoRearrangement μ D f =ᵐ[volume.restrict (Ioo 0 (μ.real univ))]
      fun s ↦ decreasingRearrangementReal μ f (μ.real univ - s) := by
  set M := μ.real univ; set μI := volume.restrict (Ioo 0 M); set F := pseudoRearrangement μ D f
  set fRev : ℝ → ℝ := fun s ↦ decreasingRearrangementReal μ f (M - s)
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := univ)) with hM0 | hMpos
  · simp [μI, M, ← hM0, Filter.EventuallyEq]
  · obtain ⟨hg0_mono, hg0_nn, hg0_le, _⟩ := clampSub_props hMpos hg_strict.monotoneOn
    set g0 := clampSub g M
    have hF_int := integrableOn_pseudoRearrangement hD hf
    have hF_nn : 0 ≤ᵐ[μI] F := pseudoRearrangement_nonneg_ae hD hf hf0
    have hfRev_meas : Measurable fRev :=
      (measurable_decreasingRearrangementReal μ f).comp (measurable_const.sub measurable_id)
    have hfRev_int := integrableOn_decreasingRearrangementReal_sub_left hf
    have hF_tot := setIntegral_pseudoRearrangement_Ioo_univ hD hf
    have hfRev_tot := integral_decreasingRearrangementReal_sub_left hf hf0
    have heq_g0 : ∫ s in Ioo 0 M, g0 s * F s = ∫ s in Ioo 0 M, g0 s * fRev s := by
      have h1 := integral_mul_clampSub_shift hMpos hg_strict.monotoneOn hF_int
      have h2 := integral_mul_clampSub_shift hMpos hg_strict.monotoneOn hfRev_int
      change ∫ s in Ioo 0 M, g s * F s = ∫ s in Ioo 0 M, g s * fRev s at heq
      rw [show ∫ s in Ioo 0 M, g s * F s = _ from h1,
        show ∫ s in Ioo 0 M, g s * fRev s = _ from h2, hF_tot, hfRev_tot] at heq; linarith
    let φ₁ : ℝ → ℝ≥0∞ := fun a ↦ ∫⁻ s in {s | a < g0 s}, ENNReal.ofReal (F s) ∂μI
    let φ₂ : ℝ → ℝ≥0∞ := fun a ↦ ∫⁻ s in {s | a < g0 s}, ENNReal.ofReal (fRev s) ∂μI
    have hL1 := lintegral_mul_monotone_eq (measurable_pseudoRearrangement μ D f)
      hF_nn hF_int hg0_mono hg0_nn hg0_le
    have hL2 := lintegral_mul_monotone_eq hfRev_meas (Eventually.of_forall fun _ ↦
      decreasingRearrangementReal_nonneg μ f _) hfRev_int hg0_mono hg0_nn hg0_le
    have hφ_ae : φ₁ =ᵐ[volume.restrict (Ioi (0 : ℝ))] φ₂ :=
      ae_eq_of_ae_le_of_lintegral_le (Eventually.of_forall fun a ↦ by
          obtain ⟨c, hc, hae⟩ := setOf_monotone_gt_ae_eq_Ioo hg0_mono hMpos a
          change ∫⁻ s in {s | a < g0 s}, ENNReal.ofReal (F s) ∂(volume.restrict (Ioo 0 M)) ≤
            ∫⁻ s in {s | a < g0 s}, ENNReal.ofReal (fRev s) ∂(volume.restrict (Ioo 0 M))
          rw [Measure.restrict_restrict (measurableSet_lt measurable_const hg0_mono.measurable),
            setLIntegral_congr hae, setLIntegral_congr hae]
          exact lintegral_Ioo_pseudoRearrangement_le hD hf hf0 hc)
        (hL1 ▸ ENNReal.ofReal_ne_top)
        (Antitone.measurable fun _ _ h ↦ lintegral_mono_set fun _ hx ↦ h.trans_lt hx).aemeasurable
        (by dsimp only [φ₁, φ₂]; rw [← hL1, ← hL2, heq_g0])
    refine ae_eq_of_setLIntegral_Ioo_right_eq (measurable_pseudoRearrangement μ D f) hfRev_meas
      hF_nn (Eventually.of_forall fun _ ↦ decreasingRearrangementReal_nonneg μ f _)
      hF_int hfRev_int (hF_tot.trans hfRev_tot.symm) fun s hs ↦ ?_
    let uSeq : ℕ → ℝ := fun n ↦ s + (M - s) / ((n : ℝ) + 2)
    have huI : ∀ n, uSeq n ∈ Ioo s M := fun n ↦
      ⟨lt_add_of_pos_right s (div_pos (sub_pos.2 hs.2) (by positivity)), by
        have : (M - s) / ((n : ℝ) + 2) < M - s :=
          div_lt_self (sub_pos.2 hs.2) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        dsimp only [uSeq]; linarith⟩
    have hmid : ∀ n, ∃ r ∈ Ioo s (uSeq n),
        ∫⁻ t in Ioo r M, ENNReal.ofReal (F t) = ∫⁻ t in Ioo r M, ENNReal.ofReal (fRev t) :=
      fun n ↦ by
      have huM : uSeq n ∈ Ioo 0 M := ⟨hs.1.trans (huI n).1, (huI n).2⟩
      have hlt_g : g0 s < g0 (uSeq n) := by
        simp only [g0, clampSub, hs.1.not_ge, hs.2.not_ge, huM.1.not_ge, huM.2.not_ge, ↓reduceIte,
          sub_lt_sub_iff_right]
        exact hg_strict ⟨hs.1.le, hs.2.le⟩ ⟨huM.1.le, huM.2.le⟩ (huI n).1
      have hg0s_pos : 0 < g0 s := by
        simp only [g0, clampSub, hs.1.not_ge, hs.2.not_ge, ↓reduceIte, sub_pos]
        exact hg_strict ⟨le_rfl, hMpos.le⟩ ⟨hs.1.le, hs.2.le⟩ hs.1
      have hne : (Ioo (g0 s) (g0 (uSeq n)) ∩ {a | φ₁ a = φ₂ a}).Nonempty := by
        by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
        have hpos : volume.restrict (Ioi (0 : ℝ)) (Ioo (g0 s) (g0 (uSeq n))) ≠ 0 := by
          rw [Measure.restrict_apply measurableSet_Ioo,
            inter_eq_left.2 fun _ (h : _ ∈ Ioo _ _) ↦ hg0s_pos.trans h.1, Real.volume_Ioo]
          exact (ENNReal.ofReal_pos.2 (sub_pos.2 hlt_g)).ne'
        exact hpos (measure_mono_null
          (show Ioo (g0 s) (g0 (uSeq n)) ⊆ {a | ¬φ₁ a = φ₂ a} from
            fun a ha hEq ↦ Set.eq_empty_iff_forall_notMem.1 hemp a ⟨ha, hEq⟩)
          (ae_iff.1 hφ_ae))
      obtain ⟨a, ⟨ha1, ha2⟩, hφeq⟩ := hne
      have hcont_seg : ContinuousOn g0 (Icc s (uSeq n)) :=
        ((hg_cont.mono fun x (hx : x ∈ Icc s (uSeq n)) ↦
          ⟨hs.1.le.trans hx.1, hx.2.trans (huI n).2.le⟩).sub
          (continuousOn_const (c := g 0))).congr fun x hx ↦ by
          simp [g0, clampSub, (hs.1.trans_le hx.1).not_ge, (hx.2.trans_lt (huI n).2).not_ge]
      obtain ⟨r, hrIcc, hgr⟩ := intermediate_value_Icc (huI n).1.le hcont_seg ⟨ha1.le, ha2.le⟩
      have hrI : r ∈ Ioo s (uSeq n) := ⟨lt_of_le_of_ne hrIcc.1 (by rintro rfl; linarith),
        lt_of_le_of_ne hrIcc.2 (by rintro rfl; linarith)⟩
      have hrM : r ∈ Ioo 0 M := ⟨hs.1.trans hrI.1, hrI.2.trans (huI n).2⟩
      refine ⟨r, hrI, ?_⟩
      have hEq' : ∫⁻ t in {t | g0 r < g0 t}, ENNReal.ofReal (F t) ∂(volume.restrict (Ioo 0 M)) =
          ∫⁻ t in {t | g0 r < g0 t}, ENNReal.ofReal (fRev t) ∂(volume.restrict (Ioo 0 M)) := by
        change φ₁ (g0 r) = φ₂ (g0 r); rw [hgr]; exact hφeq
      have hset : {t | g0 r < g0 t} ∩ Ioo 0 M = Ioo r M := ext fun t ↦ by
        simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
        refine ⟨fun ⟨h1, ht⟩ ↦ ⟨?_, ht.2⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, hrM.1.trans h1, h2⟩⟩
        · simp only [g0, clampSub, hrM.1.not_ge, hrM.2.not_ge, ht.1.not_ge, ht.2.not_ge,
            ↓reduceIte, sub_lt_sub_iff_right] at h1
          exact (hg_strict.lt_iff_lt ⟨hrM.1.le, hrM.2.le⟩ ⟨ht.1.le, ht.2.le⟩).1 h1
        · have ht0 : 0 < t := hrM.1.trans h1
          simp only [g0, clampSub, hrM.1.not_ge, hrM.2.not_ge, ht0.not_ge, h2.not_ge, ↓reduceIte,
            sub_lt_sub_iff_right]
          exact hg_strict ⟨hrM.1.le, hrM.2.le⟩ ⟨ht0.le, h2.le⟩ h1
      rwa [Measure.restrict_restrict (measurableSet_lt measurable_const hg0_mono.measurable),
        hset] at hEq'
    have hu_anti : Antitone uSeq := fun m n hmn ↦ by
      have : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
      have hsub_nn : 0 ≤ M - s := sub_nonneg.2 hs.2.le; dsimp only [uSeq]; gcongr
    have hU : ⋃ n : ℕ, Ioo (uSeq n) M = Ioo s M := ext fun x ↦ by
      simp only [mem_iUnion, mem_Ioo]
      refine ⟨fun ⟨n, hn⟩ ↦ ⟨(huI n).1.trans hn.1, hn.2⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt ((M - s) / (x - s))
      have hdiv : (M - s) / ((n : ℝ) + 2) < x - s := (div_lt_iff₀ (by positivity)).2 <| by
        have := (div_lt_iff₀ (sub_pos.2 h1)).1 hn; nlinarith
      exact ⟨n, by dsimp only [uSeq]; linarith, h2⟩
    refine le_antisymm (lintegral_Ioo_pseudoRearrangement_le hD hf hf0 ⟨hs.1.le, hs.2.le⟩) ?_
    have hlim : ∫⁻ t in Ioo s M, ENNReal.ofReal (fRev t) =
        ⨆ n : ℕ, ∫⁻ t in Ioo (uSeq n) M, ENNReal.ofReal (fRev t) := by
      simp_rw [← lintegral_indicator measurableSet_Ioo]
      have hsup : ∫⁻ x, ⨆ n : ℕ, (Ioo (uSeq n) M).indicator (fun t ↦ ENNReal.ofReal (fRev t)) x =
          ⨆ n : ℕ, ∫⁻ x, (Ioo (uSeq n) M).indicator (fun t ↦ ENNReal.ofReal (fRev t)) x :=
        lintegral_iSup
          (fun _ ↦ (ENNReal.measurable_ofReal.comp hfRev_meas).indicator measurableSet_Ioo)
          (fun _ _ hmn ↦ indicator_le_indicator_of_subset
            (Ioo_subset_Ioo_left (hu_anti hmn)) fun _ ↦ bot_le)
      rw [← hsup]; refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Ioo s M
      · obtain ⟨n, hn⟩ := mem_iUnion.1 (hU.symm ▸ hx); rw [indicator_of_mem hx]
        exact le_antisymm (le_iSup_of_le n (by rw [indicator_of_mem hn]))
          (iSup_le fun _ ↦ indicator_le_self _ _ _)
      · rw [indicator_of_notMem hx]
        exact (le_antisymm (iSup_le fun n ↦ le_of_eq (indicator_of_notMem
          (fun h ↦ hx (hU ▸ mem_iUnion.2 ⟨n, h⟩)) (fun t ↦ ENNReal.ofReal (fRev t)))) bot_le).symm
    rw [hlim]; refine iSup_le fun n ↦ ?_
    obtain ⟨r, hr, hreq⟩ := hmid n
    exact (lintegral_mono_set (Ioo_subset_Ioo_left hr.2.le)).trans <|
      hreq.symm.trans_le (lintegral_mono_set (Ioo_subset_Ioo_left hr.1.le))
end RankAndPseudoRearrangement
end MeasureTheory
