module

public import PaperLib.Probability.SetValuedMartingale.CondExp
public import PaperLib.Probability.StochasticCalculus.MultiHilbertIto

import PaperLib.Probability.SetValuedMartingale.Decomposable

/-!
# Generalized Set-Valued Stochastic Integrals

This module develops the generalized set-valued Brownian Itô stochastic integral
$\int_0^t \mathcal{G}\,dB_\tau$ and extended set-valued Brownian Itô stochastic integral
$\int_\Theta^t \mathcal{G}\,dB_\tau$ on $H \times \mathcal{L}_{\mathbb{F}}^2(H)$ in a separable
real Hilbert space $H$, together with:

1. **Existence, uniqueness, and decomposable-closure selection characterization**
   (`MeasureTheory.extSetValuedItoIntegral`, `MeasureTheory.setValuedItoIntegral`,
   `MeasureTheory.lpSelections_two_extSetValuedItoIntegral`,
   `MeasureTheory.lpSelections_two_setValuedItoIntegral`).
2. **Product decomposition and the set-valued submartingale property**
   (`MeasureTheory.extSetValuedItoIntegral_zero_singleton_prod`,
   `MeasureTheory.extSetValuedItoIntegral_singleton_prod_ae_eq`,
   `MeasureTheory.isDecomposable_condExp_image_extSetValuedItoIntegral`,
   `MeasureTheory.isSetValuedSubmartingale_extSetValuedItoIntegral`,
   `MeasureTheory.isSetValuedSubmartingale_setValuedItoIntegral`).
3. **Global multidimensional Hilbert-space $L^2$-martingale representation**
   (`ProbabilityTheory.IsFilteredIndepPreBrownian`
   `.exists_global_multiHilbertBrownianIntegrable_martingale_ae_eq`).

## Main declarations

* `MeasureTheory.lpSelections_eq_decomposableClosure_of_castaing`
* `MeasureTheory.ExtHilbertBrownianIntegrable`
* `MeasureTheory.extHilbertIto`
* `MeasureTheory.extHilbertItoLp`
* `MeasureTheory.extSetValuedItoIntegral`
* `MeasureTheory.isRandomSet_extSetValuedItoIntegral`
* `MeasureTheory.lpSelections_two_extSetValuedItoIntegral`
* `MeasureTheory.extSetValuedItoIntegral_unique_ae`
* `MeasureTheory.setValuedItoIntegral`
* `MeasureTheory.isRandomSet_setValuedItoIntegral`
* `MeasureTheory.lpSelections_two_setValuedItoIntegral`
* `MeasureTheory.extSetValuedItoIntegral_zero_singleton_prod`
* `MeasureTheory.extSetValuedItoIntegral_singleton_prod_ae_eq`
* `MeasureTheory.isClosedConvexNonempty_ae_extSetValuedItoIntegral`
* `MeasureTheory.isDecomposable_condExp_image_extSetValuedItoIntegral`
* `MeasureTheory.lpSelections_two_extSetValuedItoIntegral_subset_condExp_image`
* `MeasureTheory.isSetValuedSubmartingale_extSetValuedItoIntegral`
* `MeasureTheory.isSetValuedSubmartingale_setValuedItoIntegral`
* `ProbabilityTheory.IsFilteredIndepPreBrownian`
  `.exists_global_multiHilbertBrownianIntegrable_martingale_ae_eq`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TopologicalSpace
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Pointwise

namespace ProbabilityTheory

section GlobalHilbertMartingaleRepr

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

private lemma coordBrownianGlobal {ι : Type*} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (i : ι) :
    IsFilteredPreBrownianReal ℱ (B i) P :=
  ⟨hB.2.1 i, hB.2.2.1 i, fun _ _ hst t1 t2 ⟨U, hU, hEq⟩ ht2 ↦ (hB.2.2.2 hst).2 t1 t2
    ⟨(fun f : ι → ℝ ↦ f i) ⁻¹' U, hU.preimage (measurable_pi_apply i), hEq⟩ ht2⟩

private lemma countable_hilbertBasis_stoch {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] :
    ∃ (w : Set H) (_ : HilbertBasis w ℝ H), Countable w := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hex (x : w) : ∃ d ∈ D, dist (b x) d < 1 / 2 := by
    have hne : (Metric.ball (b x) (1 / 2) ∩ D).Nonempty :=
      hD_dense.inter_open_nonempty (Metric.ball (b x) (1 / 2)) Metric.isOpen_ball
        (Metric.nonempty_ball.mpr (by norm_num))
    obtain ⟨d, hdB, hdD⟩ := hne
    exact ⟨d, hdD, Metric.mem_ball'.mp hdB⟩
  choose d hdD hd_dist using hex
  have hinj : Function.Injective (fun x : w ↦ (⟨d x, hdD x⟩ : D)) := by
    intro x y hxy
    by_contra hne
    have hxy_eq : d x = d y := Subtype.ext_iff.mp hxy
    have hdist_lt : dist (b x) (b y) < 1 := by
      calc
        dist (b x) (b y) ≤ dist (b x) (d x) + dist (b y) (d y) := by
          rw [hxy_eq]; exact dist_triangle_right _ _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add (hd_dist x) (hd_dist y)
        _ = 1 := by norm_num
    have hnorm_sq : dist (b x) (b y) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, b.orthonormal.2 hne, b.orthonormal.1 x, b.orthonormal.1 y]
      ring
    nlinarith [dist_nonneg (x := b x) (y := b y)]
  have : Countable D := hD_count.to_subtype
  exact ⟨w, b, hinj.countable⟩

/-- **Global multidimensional separable Hilbert-space $L^2$-martingale representation**:
if $\mathcal{F}_T$ lies in the $P$-null augmentation of the natural filtration of a finite family
$B = (B_i)_{i \in \iota}$ of continuous independent $\mathbb{F}$-pre-Brownian motions for every
$T \ge 0$, then every $H$-valued $L^2$-bounded $(\mathbb{F}, P)$-martingale $M = (M_t)_{t \ge 0}$
admits a single global family $Z = (Z_i)_{i \in \iota}$ of `HilbertBrownianIntegrable` processes
such that $M_t = \mathbb{E}[M_0] + \int_0^t Z_s\,dB_s$ $P$-a.s. for all $t \ge 0$. -/
theorem IsFilteredIndepPreBrownian.exists_global_multiHilbertBrownianIntegrable_martingale_ae_eq
    {ι : Type*} [Fintype ι] {B : ι → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω))
    (hnat : ∀ T : ℝ≥0,
      ℱ T ≤ (Filtration.natural (fun u ω (i : ι) ↦ B i u ω) hmeas).nullAugment P T)
    {M : ℝ≥0 → Ω → H} (hM : Martingale M ℱ P) (hM2 : ∀ T : ℝ≥0, MemLp (M T) 2 P) :
    ∃ Z : ι → ℝ≥0 → Ω → H, (∀ i, HilbertBrownianIntegrable ℱ P (Z i)) ∧
      ∀ t : ℝ≥0, M t =ᵐ[P] fun ω ↦ (∫ ω', M 0 ω' ∂P) + hB.multiHilbertIto hc Z t ω := by
  classical
  have hex_n : ∀ n : ℕ, ∃ Z : ι → ℝ≥0 → Ω → H,
      (∀ i, HilbertBrownianIntegrable ℱ P (Z i)) ∧
      (∀ i t ω, (n : ℝ≥0) < t → Z i t ω = 0) ∧
      ∀ t ≤ (n : ℝ≥0), M t =ᵐ[P] fun ω ↦ (∫ ω', M 0 ω' ∂P) + hB.multiHilbertIto hc Z t ω :=
    fun n ↦ hB.exists_multiHilbertBrownianIntegrable_martingale_ae_eq hc hmeas
      (hnat n) hM (hM2 n)
  choose Zn hZn_bi hZn_zero hZn_ae using hex_n
  have hcompat : ∀ m n : ℕ, m ≤ n → ∀ i : ι,
      Function.uncurry (Zn m i) =ᵐ[(timeMeasure (m : ℝ≥0)).prod P] Function.uncurry (Zn n i) := by
    intro m n hmn i
    have hmn_nn : (m : ℝ≥0) ≤ (n : ℝ≥0) := Nat.cast_le.mpr hmn
    have heq_m : (fun ω ↦ (∫ ω', M 0 ω' ∂P) + hB.multiHilbertIto hc (Zn m) (m : ℝ≥0) ω) =ᵐ[P]
        fun ω ↦ (∫ ω', M 0 ω' ∂P) + hB.multiHilbertIto hc (Zn n) (m : ℝ≥0) ω :=
      (hZn_ae m (m : ℝ≥0) le_rfl).symm.trans (hZn_ae n (m : ℝ≥0) hmn_nn)
    exact (hB.eq_and_ae_eq_of_const_add_multiHilbertIto_ae_eq hc
      (hZn_bi m) (hZn_bi n) heq_m).2 i
  let Z : ι → ℝ≥0 → Ω → H := fun i s ω ↦ Zn ⌈(s : ℝ)⌉₊ i s ω
  have hZ_pred : ∀ i : ι, IsStronglyPredictable ℱ (Z i) := by
    intro i
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    let Z_sum (N : ℕ) (p : ℝ≥0 × Ω) : H :=
      ∑ n ∈ Finset.range (N + 1),
        ({s : ℝ≥0 | ⌈(s : ℝ)⌉₊ = n}).indicator (fun _ ↦ Zn n i p.1 p.2) p.1
    have hcell_meas (n : ℕ) : MeasurableSet {s : ℝ≥0 | ⌈(s : ℝ)⌉₊ = n} := by
      rcases n with _ | n
      · have heq : {s : ℝ≥0 | ⌈(s : ℝ)⌉₊ = 0} = {0} := by
          ext s
          simp only [Set.mem_ofPred_eq, Nat.ceil_eq_zero, mem_singleton_iff]
          exact ⟨fun h ↦ NNReal.eq (le_antisymm h s.2), fun h ↦ h ▸ le_rfl⟩
        rw [heq]
        exact measurableSet_singleton 0
      · have heq : {s : ℝ≥0 | ⌈(s : ℝ)⌉₊ = n + 1} = Ioc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0) := by
          ext s
          simp only [Set.mem_ofPred_eq, Nat.ceil_eq_iff (Nat.succ_ne_zero n), Set.mem_Ioc]
          exact and_congr
            ⟨fun h ↦ NNReal.coe_lt_coe.mp (by simpa using h),
              fun h ↦ by simpa using NNReal.coe_lt_coe.mpr h⟩
            ⟨fun h ↦ NNReal.coe_le_coe.mp (by simpa using h),
              fun h ↦ by simpa using NNReal.coe_le_coe.mpr h⟩
        rw [heq]
        exact measurableSet_Ioc
    have hZ_sum_sm (N : ℕ) : StronglyMeasurable (Z_sum N) := by
      have hsum_eq : Z_sum N = ∑ n ∈ Finset.range (N + 1),
          fun p : ℝ≥0 × Ω ↦
            ({s : ℝ≥0 | ⌈(s : ℝ)⌉₊ = n}).indicator (fun _ ↦ Zn n i p.1 p.2) p.1 := by
        ext p
        simp [Z_sum]
      rw [hsum_eq]
      refine Finset.stronglyMeasurable_sum (Finset.range (N + 1)) fun n _ ↦ ?_
      have hind_eq : (fun p : ℝ≥0 × Ω ↦
          ({s : ℝ≥0 | ⌈(s : ℝ)⌉₊ = n}).indicator (fun _ ↦ Zn n i p.1 p.2) p.1) =
          ({p : ℝ≥0 × Ω | ⌈(p.1 : ℝ)⌉₊ = n}).indicator (Function.uncurry (Zn n i)) := by
        ext p
        by_cases hp : ⌈(p.1 : ℝ)⌉₊ = n
        · simp only [Set.mem_ofPred_eq, hp, indicator_of_mem]
          rfl
        · simp only [Set.mem_ofPred_eq, hp, not_false_eq_true, indicator_of_notMem]
      rw [hind_eq]
      exact (hZn_bi n i).isStronglyPredictable.indicator
        (ℱ.measurable_fst_predictable (hcell_meas n))
    refine stronglyMeasurable_of_tendsto atTop hZ_sum_sm (tendsto_pi_nhds.mpr fun p ↦ ?_)
    refine tendsto_atTop_of_eventually_const (i₀ := ⌈(p.1 : ℝ)⌉₊) fun N hN ↦ ?_
    dsimp only [Function.uncurry_def, Z_sum, Z]
    rw [Finset.sum_eq_single (⌈(p.1 : ℝ)⌉₊)]
    · simp
    · intro n _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hN)) hnot
  have hae_le : ∀ {μ ν : Measure (ℝ≥0 × Ω)}, μ ≤ ν →
      ∀ {f g : ℝ≥0 × Ω → H}, f =ᵐ[ν] g → f =ᵐ[μ] g :=
    fun {_ _} hμν {_ _} hp ↦ nonpos_iff_eq_zero.mp ((hμν _).trans_eq hp)
  have hZ_ae_Zn : ∀ N : ℕ, ∀ i : ι,
      Function.uncurry (Z i) =ᵐ[(timeMeasure (N : ℝ≥0)).prod P] Function.uncurry (Zn N i) := by
    intro N i
    let μN := (timeMeasure (N : ℝ≥0)).prod P
    have hnull : μN ((Ioc 0 (N : ℝ≥0))ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
        compl_inter_self, measure_empty, zero_mul]
    have hmem_IocN : ∀ᵐ p ∂μN, p.1 ∈ Ioc (0 : ℝ≥0) (N : ℝ≥0) := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
      by_contra hnot
      exact hp ⟨hnot, trivial⟩
    have hall_m : ∀ᵐ p ∂μN, ∀ m ≤ N,
        p.1 ∈ Ioc (0 : ℝ≥0) (m : ℝ≥0) → Zn m i p.1 p.2 = Zn N i p.1 p.2 := by
      rw [ae_all_iff]
      intro m
      by_cases hmN : m ≤ N
      · have hres_eq : ((timeMeasure (m : ℝ≥0)).prod P) =
            μN.restrict (Ioc (0 : ℝ≥0) (m : ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
          rw [← Measure.prod_restrict, Measure.restrict_univ, timeMeasure_def, timeMeasure_def,
            Measure.restrict_restrict measurableSet_Ioc,
            Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hmN))]
        have hcomp_m : ∀ᵐ p ∂μN, p ∈ Ioc (0 : ℝ≥0) (m : ℝ≥0) ×ˢ (Set.univ : Set Ω) →
            Zn m i p.1 p.2 = Zn N i p.1 p.2 :=
          (ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)).mp
            (hres_eq ▸ hcompat m N hmN i)
        filter_upwards [hcomp_m] with p hp _ hpm
        exact hp ⟨hpm, trivial⟩
      · exact Eventually.of_forall fun _ h ↦ absurd h hmN
    filter_upwards [hmem_IocN, hall_m] with p ⟨hp0, hpN⟩ hall
    have hceil_le : ⌈(p.1 : ℝ)⌉₊ ≤ N := Nat.ceil_le.mpr (NNReal.coe_le_coe.mpr hpN)
    have hp_le_ceil : p.1 ≤ (⌈(p.1 : ℝ)⌉₊ : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
      exact Nat.le_ceil _
    exact hall ⌈(p.1 : ℝ)⌉₊ hceil_le ⟨hp0, hp_le_ceil⟩
  have hZ_bi : ∀ i : ι, HilbertBrownianIntegrable ℱ P (Z i) := by
    intro i
    refine ⟨hZ_pred i, fun T' ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_ge T'
    have hN_nn : T' ≤ (N : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
      exact hN
    have hsub : (timeMeasure T').prod P ≤ (timeMeasure (N : ℝ≥0)).prod P :=
      Measure.prod_mono (by
        rw [timeMeasure_def, timeMeasure_def]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right hN_nn) le_rfl) le_rfl
    have hae_T' : Function.uncurry (Z i) =ᵐ[(timeMeasure T').prod P] Function.uncurry (Zn N i) :=
      hae_le hsub (hZ_ae_Zn N i)
    exact ((hZn_bi N i).memLp T').ae_eq hae_T'.symm
  refine ⟨Z, hZ_bi, fun t ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge t
  have htN : t ≤ (N : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
    exact hN
  obtain ⟨w, b, hw_count⟩ := countable_hilbertBasis_stoch (H := H)
  have : Countable w := hw_count
  have hcongr_i : ∀ i : ι,
      hilbertIto (coordBrownianGlobal hB i) (hc i) (Z i) t =ᵐ[P]
        hilbertIto (coordBrownianGlobal hB i) (hc i) (Zn N i) t := by
    intro i
    let Z_tr : ℝ≥0 → Ω → H := fun s ω ↦ if s ≤ (N : ℝ≥0) then Z i s ω else 0
    have hZ_tr_pred : IsStronglyPredictable ℱ Z_tr := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact (hZ_pred i).ite (ℱ.measurable_fst_predictable measurableSet_Iic)
        stronglyMeasurable_const
    have h_inner_k (k : w) :
        (fun ω ↦ ⟪hilbertIto (coordBrownianGlobal hB i) (hc i) (Z i) t ω, b k⟫_ℝ) =ᵐ[P]
          fun ω ↦ ⟪hilbertIto (coordBrownianGlobal hB i) (hc i) (Zn N i) t ω, b k⟫_ℝ := by
      have h1 := inner_hilbertIto_ae_eq (coordBrownianGlobal hB i) (hc i) (hZ_bi i) (b k) t
      have h2 := inner_hilbertIto_ae_eq (coordBrownianGlobal hB i) (hc i) (hZn_bi N i) (b k) t
      have hcut := ((coordBrownianGlobal hB i).itoIntegral_indicator_Iic_indist (hc i)
        ((hZ_bi i).coord (b k)) (N : ℝ≥0)).ae_eq_eval t
      have h_tr_eq : (fun s ω ↦ if s ≤ (N : ℝ≥0) then ⟪Z i s ω, b k⟫_ℝ else 0) =
          fun s ω ↦ ⟪Z_tr s ω, b k⟫_ℝ := by
        ext s ω; dsimp only [Z_tr]; split_ifs <;> simp
      rw [h_tr_eq, min_eq_left htN] at hcut
      have htr_coord_pred : IsStronglyPredictable ℱ (fun s ω ↦ ⟪Z_tr s ω, b k⟫_ℝ) := by
        let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        have hsm := (innerSL ℝ (b k)).continuous.comp_stronglyMeasurable hZ_tr_pred
        have heq_fn : (fun p : ℝ≥0 × Ω ↦ (innerSL ℝ (b k)) (Function.uncurry Z_tr p)) =
            Function.uncurry (fun s ω ↦ ⟪Z_tr s ω, b k⟫_ℝ) := by
          ext p
          rw [Function.uncurry_def, innerSL_apply_apply, real_inner_comm]
          rfl
        rwa [heq_fn] at hsm
      have hcongr_tr := ((coordBrownianGlobal hB i).itoIntegral_congr_indist (hc i)
        ((hZn_bi N i).coord (b k)) htr_coord_pred ?_).ae_eq_eval t
      · exact h1.trans (hcut.symm.trans (hcongr_tr.symm.trans (h2.symm)))
      · intro T'
        let μT' := (timeMeasure T').prod P
        have hsub : μT'.restrict (Iic (N : ℝ≥0) ×ˢ (Set.univ : Set Ω)) ≤
            (timeMeasure (N : ℝ≥0)).prod P := by
          rw [← Measure.prod_restrict]
          refine Measure.prod_mono ?_ Measure.restrict_le_self
          rw [timeMeasure_def, timeMeasure_def, Measure.restrict_restrict measurableSet_Iic]
          exact Measure.restrict_mono
            (fun _ ht' ↦ And.intro (Set.mem_Ioc.mp (Set.mem_of_mem_inter_right ht')).1
              (Set.mem_Iic.mp (Set.mem_of_mem_inter_left ht'))) le_rfl
        have hres_ae : ∀ᵐ p ∂μT', p ∈ Iic (N : ℝ≥0) ×ˢ (Set.univ : Set Ω) →
            Function.uncurry (Z i) p = Function.uncurry (Zn N i) p :=
          (ae_restrict_iff' (measurableSet_Iic.prod MeasurableSet.univ)).mp
            (hae_le hsub (hZ_ae_Zn N i))
        filter_upwards [hres_ae] with p hp
        dsimp only [Function.uncurry_def, Z_tr]
        by_cases hpN : p.1 ≤ (N : ℝ≥0)
        · have hp_eq : Z i p.1 p.2 = Zn N i p.1 p.2 := hp ⟨hpN, trivial⟩
          simp [hpN, hp_eq]
        · have hgt : (N : ℝ≥0) < p.1 := lt_of_not_ge hpN
          simp [hpN, hZn_zero N i p.1 p.2 hgt]
    have hall_k : ∀ᵐ ω ∂P, ∀ k : w,
        ⟪b k, hilbertIto (coordBrownianGlobal hB i) (hc i) (Z i) t ω⟫_ℝ =
          ⟪b k, hilbertIto (coordBrownianGlobal hB i) (hc i) (Zn N i) t ω⟫_ℝ :=
      ae_all_iff.mpr fun k ↦ by
        filter_upwards [h_inner_k k] with ω hω
        rwa [real_inner_comm (hilbertIto (coordBrownianGlobal hB i) (hc i) (Z i) t ω) (b k),
          real_inner_comm (hilbertIto (coordBrownianGlobal hB i) (hc i) (Zn N i) t ω) (b k)]
    filter_upwards [hall_k] with ω hω
    apply b.repr.injective
    ext k
    rw [b.repr_apply_apply, b.repr_apply_apply]
    exact hω k
  have hall_i : ∀ᵐ ω ∂P, ∀ i : ι,
      hilbertIto (coordBrownianGlobal hB i) (hc i) (Z i) t ω =
        hilbertIto (coordBrownianGlobal hB i) (hc i) (Zn N i) t ω :=
    ae_all_iff.mpr hcongr_i
  have hmulti_eq : hB.multiHilbertIto hc (Zn N) t =ᵐ[P] hB.multiHilbertIto hc Z t := by
    have hk_multi (k : w) :
        (fun ω ↦ ⟪b k, hB.multiHilbertIto hc (Zn N) t ω⟫_ℝ) =ᵐ[P]
          fun ω ↦ ⟪b k, hB.multiHilbertIto hc Z t ω⟫_ℝ := by
      have h1 := hB.inner_multiHilbertIto_ae_eq hc (hZn_bi N) (b k) t
      have h2 := hB.inner_multiHilbertIto_ae_eq hc hZ_bi (b k) t
      have hk_coord : ∀ i : ι,
          (coordBrownianGlobal hB i).itoIntegral (fun s ω ↦ ⟪Zn N i s ω, b k⟫_ℝ) t =ᵐ[P]
            (coordBrownianGlobal hB i).itoIntegral (fun s ω ↦ ⟪Z i s ω, b k⟫_ℝ) t := by
        intro i
        have ha := inner_hilbertIto_ae_eq (coordBrownianGlobal hB i) (hc i) (hZn_bi N i) (b k) t
        have hb := inner_hilbertIto_ae_eq (coordBrownianGlobal hB i) (hc i) (hZ_bi i) (b k) t
        filter_upwards [ha, hb, hcongr_i i] with ω ha' hb' hci
        rw [← ha', ← hb', hci]
      filter_upwards [h1, h2, ae_all_iff.mpr hk_coord] with ω h1' h2' hkc
      rw [real_inner_comm (hB.multiHilbertIto hc (Zn N) t ω) (b k), h1', indepMultiIto_apply,
        real_inner_comm (hB.multiHilbertIto hc Z t ω) (b k), h2', indepMultiIto_apply]
      exact Finset.sum_congr rfl fun i _ ↦ hkc i
    filter_upwards [ae_all_iff.mpr hk_multi] with ω hω
    apply b.repr.injective
    ext k
    rw [b.repr_apply_apply, b.repr_apply_apply]
    exact hω k
  filter_upwards [hZn_ae N t htN, hmulti_eq] with ω hM_N hm
  rw [hM_N, hm]

end GlobalHilbertMartingaleRepr

end ProbabilityTheory

namespace MeasureTheory

section CastaingClosure

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]

private noncomputable def glueFirstHitStoch {P : Measure Ω} {p : ℝ≥0∞}
    (B : ℕ → Set Ω) (φ : ℕ → Lp E p P) (φ₀ : Lp E p P) : ℕ → Lp E p P
  | 0 => piecewiseLp P p (B 0) (φ 0) φ₀
  | n + 1 => piecewiseLp P p (⋃ j ≤ n, B j) (glueFirstHitStoch B φ φ₀ n)
      (piecewiseLp P p (B (n + 1)) (φ (n + 1)) φ₀)

omit [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E] in
private lemma glueFirstHitStoch_mem {𝒜 mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {p : ℝ≥0∞} {M : Set (Lp E p P)} (hM : IsDecomposable 𝒜 M) {B : ℕ → Set Ω}
    (hB : ∀ n, MeasurableSet[𝒜] (B n)) {φ : ℕ → Lp E p P} (hφ : ∀ n, φ n ∈ M)
    {φ₀ : Lp E p P} (hφ₀ : φ₀ ∈ M) (N : ℕ) :
    glueFirstHitStoch B φ φ₀ N ∈ M := by
  induction N with
  | zero => exact hM (hφ 0) hφ₀ (hB 0)
  | succ n ih =>
    exact hM ih (hM (hφ (n + 1)) hφ₀ (hB (n + 1)))
      (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hB j)

omit [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E] in
private lemma glueFirstHitStoch_ae_spec {𝒜 mΩ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ)
    {P : Measure Ω} {p : ℝ≥0∞} {B : ℕ → Set Ω} (hB : ∀ n, MeasurableSet[𝒜] (B n))
    (φ : ℕ → Lp E p P) (φ₀ : Lp E p P) (N : ℕ) :
    ∀ᵐ ω ∂P,
      ((∃ k ≤ N, ω ∈ B k) →
        ∃ k ≤ N, ω ∈ B k ∧ glueFirstHitStoch B φ φ₀ N ω = φ k ω) ∧
      ((¬ ∃ k ≤ N, ω ∈ B k) → glueFirstHitStoch B φ φ₀ N ω = φ₀ ω) := by
  induction N with
  | zero =>
    filter_upwards [piecewiseLp_ae_eq (h𝒜 _ (hB 0)).nullMeasurableSet (φ 0) φ₀] with ω ⟨h1, h2⟩
    refine ⟨fun ⟨k, hk, hωk⟩ ↦ ?_, fun hnot ↦ h2 fun hω0 ↦ hnot ⟨0, le_rfl, hω0⟩⟩
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    exact ⟨0, le_rfl, hωk, h1 hωk⟩
  | succ n ih =>
    have hU_meas : MeasurableSet[𝒜] (⋃ j ≤ n, B j) :=
      MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hB j
    let u_n := glueFirstHitStoch B φ φ₀ n
    let v_n := piecewiseLp P p (B (n + 1)) (φ (n + 1)) φ₀
    filter_upwards [ih, piecewiseLp_ae_eq (h𝒜 _ hU_meas).nullMeasurableSet u_n v_n,
      piecewiseLp_ae_eq (h𝒜 _ (hB (n + 1))).nullMeasurableSet (φ (n + 1)) φ₀] with
      ω ⟨hih1, _⟩ ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
    change ((∃ k ≤ n + 1, ω ∈ B k) →
        ∃ k ≤ n + 1, ω ∈ B k ∧ piecewiseLp P p (⋃ j ≤ n, B j) u_n v_n ω = φ k ω) ∧
      ((¬ ∃ k ≤ n + 1, ω ∈ B k) → piecewiseLp P p (⋃ j ≤ n, B j) u_n v_n ω = φ₀ ω)
    refine ⟨fun hex ↦ ?_, fun hnot ↦ ?_⟩
    · by_cases hωU : ω ∈ ⋃ j ≤ n, B j
      · obtain ⟨k, hk, hωk, heq⟩ := hih1 (by simpa only [mem_iUnion, exists_prop] using hωU)
        exact ⟨k, hk.trans (Nat.le_succ n), hωk, (hu1 hωU).trans heq⟩
      · have hex_n : ¬ ∃ j ≤ n, ω ∈ B j := by simpa only [mem_iUnion, exists_prop] using hωU
        rcases hex with ⟨k, hk, hωk⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk) with hkn | rfl
        · exact absurd ⟨k, Nat.le_of_lt_succ hkn, hωk⟩ hex_n
        · exact ⟨n + 1, le_rfl, hωk, (hu2 hωU).trans (hv1 hωk)⟩
    · have hωU : ω ∉ ⋃ j ≤ n, B j := by
        simp only [mem_iUnion, exists_prop]
        exact fun ⟨j, hj, hωj⟩ ↦ hnot ⟨j, hj.trans (Nat.le_succ n), hωj⟩
      exact (hu2 hωU).trans (hv2 fun h ↦ hnot ⟨n + 1, le_rfl, h⟩)

omit [NormedSpace ℝ E] [SeparableSpace E] in
/-- Any Castaing sequence $(f_n)_{n \in \mathbb{N}}$ of $\mathcal{A}$-strongly measurable $L^p$
selections with $F(\omega) = \overline{\{f_n(\omega) : n \in \mathbb{N}\}}$ $P$-a.s. generates
$S_F^p(\mathcal{A})$ via $\mathcal{A}$-decomposable closure. -/
theorem lpSelections_eq_decomposableClosure_of_castaing
    {𝒜 mΩ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {F : Ω → Set E}
    (hF_closed : ∀ᵐ ω ∂P, IsClosed (F ω))
    {f : ℕ → Ω → E} (hf_lp : ∀ n, MemLp (f n) p P)
    (hf_sm : ∀ n, StronglyMeasurable[𝒜] (f n))
    (hf_dense : ∀ᵐ ω ∂P, F ω = closure (Set.range fun n ↦ f n ω)) :
    lpSelections 𝒜 P p F =
      decomposableClosure 𝒜 (Set.range fun n ↦ (hf_lp n).toLp (f n)) := by
  let S0 : Set (Lp E p P) := Set.range fun n ↦ (hf_lp n).toLp (f n)
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p))
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  refine Subset.antisymm ?_ ?_
  · intro g ⟨hg_meas, hg_mem⟩
    rw [decomposableClosure_def, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨g₀, hg₀_sm, hg₀_ae⟩ := hg_meas
    have hε_pow_pos : 0 < (ε / 2) ^ p.toReal := Real.rpow_pos_of_pos (half_pos hε) p.toReal
    let δ : ℝ := (ε / 2) ^ p.toReal / 2
    have hδ_pos : 0 < δ := half_pos hε_pow_pos
    let η : ℝ := (δ / (P.real Set.univ + 1)) ^ (1 / p.toReal)
    have hη_pos : 0 < η := Real.rpow_pos_of_pos (div_pos hδ_pos (by positivity)) _
    have hη_pow : η ^ p.toReal * P.real Set.univ ≤ δ := by
      have hbase_nn : 0 ≤ δ / (P.real Set.univ + 1) := le_of_lt (div_pos hδ_pos (by positivity))
      have hpow : η ^ p.toReal = δ / (P.real Set.univ + 1) := by
        dsimp only [η]
        rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      rw [hpow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hP_nn : 0 ≤ P.real Set.univ := measureReal_nonneg
      nlinarith
    let B : ℕ → Set Ω := fun n ↦ {ω : Ω | ‖g₀ ω - f n ω‖ < η}
    have hB_meas : ∀ n, MeasurableSet[𝒜] (B n) := fun n ↦ by
      let _ : MeasurableSpace Ω := 𝒜
      exact measurableSet_lt (hg₀_sm.sub (hf_sm n)).norm.measurable measurable_const
    let G : ℕ → Set Ω := fun N ↦ ⋃ n ≤ N, B n
    have hG_meas : ∀ N, MeasurableSet (G N) := fun N ↦
      h𝒜 _ (MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ hB_meas n)
    have hG_full : ∀ᵐ ω ∂P, ω ∈ ⋃ N : ℕ, G N := by
      filter_upwards [hg₀_ae, hg_mem, hf_dense] with ω hgg₀ hFω hcl
      have hcl' : g₀ ω ∈ closure (Set.range fun n ↦ f n ω) := by rwa [← hcl, ← hgg₀]
      obtain ⟨_, ⟨n, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hcl' η hη_pos
      rw [dist_eq_norm] at hdist
      exact mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨n, le_rfl, hdist⟩⟩
    let φ : ℕ → Lp E p P := fun n ↦ (hf_lp n).toLp (f n)
    let tailFn : ℕ → Ω → ℝ≥0∞ :=
      fun N ω ↦ (G N)ᶜ.indicator (fun x ↦ ‖(g - φ 0) x‖ₑ ^ p.toReal) ω
    have h_bound_fin : ∫⁻ ω, ‖(g - φ 0) ω‖ₑ ^ p.toReal ∂P ≠ ∞ :=
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp_top (Lp.eLpNorm_lt_top (g - φ 0))).ne
    have h_tail_tendsto :
        Tendsto (fun N ↦ ∫⁻ ω, tailFn N ω ∂P) atTop (𝓝 (∫⁻ _ : Ω, (0 : ℝ≥0∞) ∂P)) := by
      refine tendsto_lintegral_of_dominated_convergence'
        (fun ω ↦ ‖(g - φ 0) ω‖ₑ ^ p.toReal) ?_ ?_ h_bound_fin ?_
      · exact fun N ↦ ((Lp.aestronglyMeasurable (g - φ 0)).eNorm.pow_const p.toReal).indicator
          (hG_meas N).compl
      · exact fun N ↦ Eventually.of_forall fun ω ↦ by
          dsimp only [tailFn]; by_cases hω : ω ∈ (G N)ᶜ <;> simp [hω]
      · filter_upwards [hG_full] with ω hω
        obtain ⟨N₀, hN₀⟩ := mem_iUnion.mp hω
        refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ ?_
        rcases mem_iUnion₂.mp hN₀ with ⟨n, hn, hBn⟩
        have hωG : ω ∈ G N := mem_iUnion₂.mpr ⟨n, hn.trans hN, hBn⟩
        simp [tailFn, hωG]
    simp only [lintegral_const, zero_mul] at h_tail_tendsto
    obtain ⟨N, hN_lt⟩ :=
      (h_tail_tendsto.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ_pos))).exists
    let u : Lp E p P := glueFirstHitStoch B φ (φ 0) N
    have hφ_mem : ∀ n, φ n ∈ decomposableHull 𝒜 S0 :=
      fun n ↦ subset_decomposableHull (𝒜 := 𝒜) S0 ⟨n, rfl⟩
    have hφ0_mem : φ 0 ∈ decomposableHull 𝒜 S0 :=
      subset_decomposableHull (𝒜 := 𝒜) S0 ⟨0, rfl⟩
    have hu_mem : u ∈ decomposableHull 𝒜 S0 :=
      glueFirstHitStoch_mem (isDecomposable_decomposableHull (𝒜 := 𝒜) S0)
        hB_meas hφ_mem hφ0_mem N
    refine ⟨u, hu_mem, ?_⟩
    have h_pt_bound : ∀ᵐ ω ∂P,
        ‖(g - u) ω‖ₑ ^ p.toReal ≤ ENNReal.ofReal (η ^ p.toReal) + tailFn N ω := by
      filter_upwards [Lp.coeFn_sub g u, Lp.coeFn_sub g (φ 0), hg₀_ae,
        ae_all_iff.mpr fun n ↦ (hf_lp n).coeFn_toLp,
        glueFirstHitStoch_ae_spec h𝒜 hB_meas φ (φ 0) N] with
        ω hgu hgφ0 hgg₀ hφψ ⟨hglue_in, hglue_out⟩
      by_cases hωG : ω ∈ G N
      · obtain ⟨k, _, hωBk, hu_eq⟩ :=
          hglue_in (by simpa only [G, mem_iUnion, exists_prop] using hωG)
        have hnorm_lt : ‖(g - u) ω‖ ≤ η := by
          rw [hgu, Pi.sub_apply, hgg₀, hu_eq, hφψ k]
          exact (hωBk : ‖g₀ ω - f k ω‖ < η).le
        have henorm : ‖(g - u) ω‖ₑ ^ p.toReal ≤ ENNReal.ofReal (η ^ p.toReal) := by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hnorm_lt hp_pos.le)
        exact henorm.trans (le_add_right le_rfl)
      · have hu_eq : u ω = φ 0 ω :=
          hglue_out (by simpa only [G, mem_iUnion, exists_prop] using hωG)
        have heq_norm : ‖(g - u) ω‖ₑ = ‖(g - φ 0) ω‖ₑ := by
          rw [hgu, hgφ0, Pi.sub_apply, Pi.sub_apply, hu_eq]
        rw [heq_norm, show tailFn N ω = ‖(g - φ 0) ω‖ₑ ^ p.toReal by simp [tailFn, hωG]]
        exact le_add_left le_rfl
    have h_lint_le : ∫⁻ ω, ‖(g - u) ω‖ₑ ^ p.toReal ∂P < ENNReal.ofReal ((ε / 2) ^ p.toReal) := by
      calc
        ∫⁻ ω, ‖(g - u) ω‖ₑ ^ p.toReal ∂P
          ≤ ∫⁻ ω, (ENNReal.ofReal (η ^ p.toReal) + tailFn N ω) ∂P := lintegral_mono_ae h_pt_bound
        _ = (∫⁻ _ : Ω, ENNReal.ofReal (η ^ p.toReal) ∂P) + ∫⁻ ω, tailFn N ω ∂P :=
            lintegral_add_left measurable_const _
        _ = ENNReal.ofReal (η ^ p.toReal * P.real Set.univ) + ∫⁻ ω, tailFn N ω ∂P := by
            rw [lintegral_const, ENNReal.ofReal_mul (Real.rpow_nonneg hη_pos.le _),
              measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P Set.univ)]
        _ < ENNReal.ofReal δ + ENNReal.ofReal δ :=
            ENNReal.add_lt_add_of_le_of_lt ENNReal.ofReal_ne_top
              (ENNReal.ofReal_le_ofReal hη_pow) hN_lt
        _ = ENNReal.ofReal ((ε / 2) ^ p.toReal) := by
            rw [← ENNReal.ofReal_add hδ_pos.le hδ_pos.le]; dsimp only [δ]; ring_nf
    have heLp_lt : eLpNorm (g - u) p P < ENNReal.ofReal (ε / 2) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top (Lp.aestronglyMeasurable (g - u))]
      have h1div_pos : 0 < 1 / p.toReal := one_div_pos.mpr hp_pos
      calc
        (∫⁻ ω, ‖(g - u) ω‖ₑ ^ p.toReal ∂P) ^ (1 / p.toReal)
          < (ENNReal.ofReal ((ε / 2) ^ p.toReal)) ^ (1 / p.toReal) :=
              ENNReal.rpow_lt_rpow h_lint_le h1div_pos
        _ = ENNReal.ofReal (ε / 2) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity) _) h1div_pos.le,
                ← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    rw [dist_eq_norm, Lp.norm_def, ← ENNReal.ofReal_lt_ofReal_iff hε]
    rw [ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (g - u))]
    exact heLp_lt.trans (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (half_lt_self hε))
  · refine decomposableClosure_min ?_
      (isClosed_lpSelections h𝒜 hF_closed) (isDecomposable_lpSelections h𝒜 F)
    rintro _ ⟨n, rfl⟩
    refine ⟨(hf_sm n).aestronglyMeasurable.congr (hf_lp n).coeFn_toLp.symm, ?_⟩
    filter_upwards [(hf_lp n).coeFn_toLp, hf_dense] with ω hω hcl
    rw [hω, hcl]
    exact subset_closure ⟨n, rfl⟩

end CastaingClosure

section SetValuedItoIntegral

variable {Ω H ι : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]

omit [SeparableSpace H] in
private lemma surjective_inclusionInDoubleDual_of_hilbert :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let toD : H →L[ℝ] StrongDual ℝ H :=
    (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap
  let y : H := (InnerProductSpace.toDual ℝ H).symm (Φ.comp toD)
  refine ⟨y, ?_⟩
  ext ψ
  have hy_eq : (InnerProductSpace.toDual ℝ H) y = Φ.comp toD :=
    (InnerProductSpace.toDual ℝ H).apply_symm_apply _
  obtain ⟨z, rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective ψ
  have h1 := congrArg (fun f : StrongDual ℝ H ↦ f z) hy_eq
  have hlhs : ((InnerProductSpace.toDual ℝ H) y) z = ((InnerProductSpace.toDual ℝ H) z) y := by
    rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  exact hlhs.symm.trans h1

/-- Square-integrability predicate on the extended integrand space
$\mathscr{L}_{\mathbb{F}}^2(H) = H \times (\iota \to \mathbb{R}_{\ge 0} \to \Omega \to H)$:
a pair $(x, Z)$ is integrable if each coordinate process $Z_i$ is `HilbertBrownianIntegrable`. -/
@[expose] def ExtHilbertBrownianIntegrable (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (p : H × (ι → ℝ≥0 → Ω → H)) : Prop :=
  ∀ i : ι, HilbertBrownianIntegrable ℱ P (p.2 i)

omit [Fintype ι] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] in
/-- Definitional unfolding of `MeasureTheory.ExtHilbertBrownianIntegrable`. -/
lemma extHilbertBrownianIntegrable_def (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (p : H × (ι → ℝ≥0 → Ω → H)) :
    ExtHilbertBrownianIntegrable ℱ P p = ∀ i : ι, HilbertBrownianIntegrable ℱ P (p.2 i) :=
  rfl

omit [Fintype ι] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] in
/-- Equivalence characterization of `MeasureTheory.ExtHilbertBrownianIntegrable`. -/
@[simp, grind =]
lemma extHilbertBrownianIntegrable_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {p : H × (ι → ℝ≥0 → Ω → H)} :
    ExtHilbertBrownianIntegrable ℱ P p ↔ ∀ i : ι, HilbertBrownianIntegrable ℱ P (p.2 i) :=
  Iff.rfl

/-- The extended Itô evaluation map $\mathcal{J}_B^t(x, Z) = x + \int_0^t Z_s\,dB_s$ on
$H \times (\iota \to \mathbb{R}_{\ge 0} \to \Omega \to H)$. -/
@[expose] noncomputable def extHilbertIto [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (p : H × (ι → ℝ≥0 → Ω → H)) (t : ℝ≥0) (ω : Ω) : H :=
  p.1 + hB.multiHilbertIto hc p.2 t ω

/-- Definitional unfolding of `MeasureTheory.extHilbertIto`. -/
lemma extHilbertIto_def [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (p : H × (ι → ℝ≥0 → Ω → H)) (t : ℝ≥0) (ω : Ω) :
    extHilbertIto hB hc p t ω = p.1 + hB.multiHilbertIto hc p.2 t ω :=
  rfl

/-- Pointwise evaluation formula for `MeasureTheory.extHilbertIto`. -/
@[simp, grind =]
lemma extHilbertIto_apply [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (p : H × (ι → ℝ≥0 → Ω → H)) (t : ℝ≥0) (ω : Ω) :
    extHilbertIto hB hc p t ω = p.1 + hB.multiHilbertIto hc p.2 t ω :=
  rfl

/-- The $L^2(\Omega, P; H)$ equivalence class $\mathcal{J}_B^t(x, Z) \in L^2(\Omega, P; H)$
for an integrable pair $(x, Z)$. -/
noncomputable def extHilbertItoLp [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (p : H × (ι → ℝ≥0 → Ω → H)) (hp : ExtHilbertBrownianIntegrable ℱ P p) (t : ℝ≥0) :
    Lp H 2 P :=
  ((memLp_const p.1).add (hB.memLp_multiHilbertIto hc hp t)).toLp (extHilbertIto hB hc p t)

lemma coeFn_extHilbertItoLp [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (p : H × (ι → ℝ≥0 → Ω → H)) (hp : ExtHilbertBrownianIntegrable ℱ P p) (t : ℝ≥0) :
    (extHilbertItoLp hB hc p hp t : Ω → H) =ᵐ[P] extHilbertIto hB hc p t :=
  ((memLp_const p.1).add (hB.memLp_multiHilbertIto hc hp t)).coeFn_toLp

lemma mem_lpMeas_extHilbertItoLp [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (p : H × (ι → ℝ≥0 → Ω → H)) (hp : ExtHilbertBrownianIntegrable ℱ P p) (t : ℝ≥0) :
    extHilbertItoLp hB hc p hp t ∈ lpMeas H ℝ (ℱ t) 2 P := by
  have hsm : StronglyMeasurable[ℱ t] (extHilbertIto hB hc p t) :=
    stronglyMeasurable_const.add ((hB.martingale_multiHilbertIto hc hp).stronglyAdapted t)
  exact hsm.aestronglyMeasurable.congr (coeFn_extHilbertItoLp hB hc p hp t).symm

private lemma condExp_extHilbertItoLp [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (p : H × (ι → ℝ≥0 → Ω → H)) (hp : ExtHilbertBrownianIntegrable ℱ P p)
    {s t : ℝ≥0} (hst : s ≤ t) :
    P[(extHilbertItoLp hB hc p hp t : Ω → H) | ℱ s] =ᵐ[P]
      (extHilbertItoLp hB hc p hp s : Ω → H) := by
  have hce1 : P[(extHilbertItoLp hB hc p hp t : Ω → H) | ℱ s] =ᵐ[P]
      P[extHilbertIto hB hc p t | ℱ s] :=
    condExp_congr_ae (coeFn_extHilbertItoLp hB hc p hp t)
  have hce2 : P[extHilbertIto hB hc p t | ℱ s] =ᵐ[P]
      P[fun _ : Ω ↦ p.1 | ℱ s] + P[hB.multiHilbertIto hc p.2 t | ℱ s] :=
    condExp_add (integrable_const p.1)
      ((hB.martingale_multiHilbertIto hc hp).integrable t) (ℱ s)
  have hce_c : P[fun _ : Ω ↦ p.1 | ℱ s] =ᵐ[P] fun _ : Ω ↦ p.1 :=
    Eventually.of_forall fun ω ↦ by rw [condExp_const (ℱ.le s) p.1]
  have hce_m : P[hB.multiHilbertIto hc p.2 t | ℱ s] =ᵐ[P] hB.multiHilbertIto hc p.2 s :=
    (hB.martingale_multiHilbertIto hc hp).condExp_ae_eq hst
  filter_upwards [hce1, hce2, hce_c, hce_m, coeFn_extHilbertItoLp hB hc p hp s] with
    ω h1 h2 hc' hm' hs'
  rw [h1, h2, Pi.add_apply, hc', hm', hs', extHilbertIto_apply]

private lemma exists_extSetValuedItoIntegral_spec [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {𝒢 : Set (H × (ι → ℝ≥0 → Ω → H))}
    (h𝒢_ne : 𝒢.Nonempty) (h𝒢_int : ∀ p ∈ 𝒢, ExtHilbertBrownianIntegrable ℱ P p)
    (t : ℝ≥0) :
    ∃ F_t : Ω → Set H, IsRandomSet (ℱ t) F_t ∧
      lpSelections (ℱ t) P 2 F_t =
        decomposableClosure (ℱ t)
          {u : Lp H 2 P | ∃ p ∈ 𝒢, (u : Ω → H) =ᵐ[P] extHilbertIto hB hc p t} := by
  let J : Set (Lp H 2 P) :=
    {u : Lp H 2 P | ∃ p ∈ 𝒢, (u : Ω → H) =ᵐ[P] extHilbertIto hB hc p t}
  obtain ⟨p₀, hp₀⟩ := h𝒢_ne
  have hJ_ne : J.Nonempty :=
    ⟨extHilbertItoLp hB hc p₀ (h𝒢_int p₀ hp₀) t, p₀, hp₀,
      coeFn_extHilbertItoLp hB hc p₀ (h𝒢_int p₀ hp₀) t⟩
  have hJ_meas : J ⊆ (lpMeas H ℝ (ℱ t) 2 P : Set (Lp H 2 P)) := by
    rintro u ⟨p, hp, hu⟩
    exact (mem_lpMeas_extHilbertItoLp hB hc p (h𝒢_int p hp) t).congr
      ((coeFn_extHilbertItoLp hB hc p (h𝒢_int p hp) t).trans hu.symm)
  have hM_ne : (decomposableClosure (ℱ t) J).Nonempty :=
    hJ_ne.mono (subset_decomposableClosure J)
  have hM_meas : decomposableClosure (ℱ t) J ⊆ (lpMeas H ℝ (ℱ t) 2 P : Set (Lp H 2 P)) := by
    have h_eq_univ : (lpMeas H ℝ (ℱ t) 2 P : Set (Lp H 2 P)) =
        lpSelections (ℱ t) P 2 (fun _ ↦ (Set.univ : Set H)) := by
      ext u
      exact ⟨fun hu ↦ ⟨hu, Eventually.of_forall fun _ ↦ mem_univ _⟩, fun hu ↦ hu.1⟩
    rw [h_eq_univ]
    exact decomposableClosure_min (by rwa [← h_eq_univ])
      (isClosed_lpSelections (ℱ.le t) (Eventually.of_forall fun _ ↦ isClosed_univ))
      (isDecomposable_lpSelections (ℱ.le t) (fun _ ↦ Set.univ))
  obtain ⟨F_t, hF_rand, hF_eq⟩ :=
    (exists_isRandomSet_lpSelections_eq_iff (ℱ.le t) ENNReal.ofNat_ne_top hM_ne
      (isClosed_decomposableClosure J) hM_meas).mp (isDecomposable_decomposableClosure (ℱ.le t) J)
  exact ⟨F_t, hF_rand, hF_eq.symm⟩

/-- The **extended generalized set-valued Brownian Itô stochastic integral**
$\int_\Theta^t \mathcal{G}\,dB_\tau : \Omega \to \mathcal{K}(H)$ for a nonempty subset
$\mathcal{G} \subseteq H \times \mathcal{L}_{\mathbb{F}}^2(H)$, characterized uniquely up to
$P$-null sets as the $\mathcal{F}_t$-random closed set whose $L^2(\mathcal{F}_t; H)$ selections
equal $\overline{\mathrm{dec}}_{\mathcal{F}_t}
\{\mathcal{J}_B^t(x, Z) : (x, Z) \in \mathcal{G}\}$. -/
noncomputable def extSetValuedItoIntegral [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (𝒢 : Set (H × (ι → ℝ≥0 → Ω → H))) (t : ℝ≥0) : Ω → Set H :=
  @dite _ (𝒢.Nonempty ∧ ∀ p ∈ 𝒢, ExtHilbertBrownianIntegrable ℱ P p)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_extSetValuedItoIntegral_spec hB hc h.1 h.2 t))
    (fun _ _ ↦ {0})

/-- `extSetValuedItoIntegral hB hc 𝒢 t` is an `ℱ t`-random closed set whenever `𝒢` is nonempty
and consists of `ExtHilbertBrownianIntegrable` integrands. -/
theorem isRandomSet_extSetValuedItoIntegral [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {𝒢 : Set (H × (ι → ℝ≥0 → Ω → H))}
    (h𝒢_ne : 𝒢.Nonempty) (h𝒢_int : ∀ p ∈ 𝒢, ExtHilbertBrownianIntegrable ℱ P p)
    (t : ℝ≥0) :
    IsRandomSet (ℱ t) (extSetValuedItoIntegral hB hc 𝒢 t) := by
  unfold extSetValuedItoIntegral
  rw [dite_eq_left_of_eq_true (eq_true ⟨h𝒢_ne, h𝒢_int⟩)]
  exact (Classical.choose_spec (exists_extSetValuedItoIntegral_spec hB hc h𝒢_ne h𝒢_int t)).1

/-- Defining `L²`-selection characterization
$S_{\int_\Theta^t \mathcal{G}\,dB}^2(\mathcal{F}_t) =
\overline{\mathrm{dec}}_{\mathcal{F}_t}\,\mathcal{J}_B^t(\mathcal{G})$. -/
theorem lpSelections_two_extSetValuedItoIntegral [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {𝒢 : Set (H × (ι → ℝ≥0 → Ω → H))}
    (h𝒢_ne : 𝒢.Nonempty) (h𝒢_int : ∀ p ∈ 𝒢, ExtHilbertBrownianIntegrable ℱ P p)
    (t : ℝ≥0) :
    lpSelections (ℱ t) P 2 (extSetValuedItoIntegral hB hc 𝒢 t) =
      decomposableClosure (ℱ t)
        {u : Lp H 2 P | ∃ p ∈ 𝒢, (u : Ω → H) =ᵐ[P] extHilbertIto hB hc p t} := by
  unfold extSetValuedItoIntegral
  rw [dite_eq_left_of_eq_true (eq_true ⟨h𝒢_ne, h𝒢_int⟩)]
  exact (Classical.choose_spec (exists_extSetValuedItoIntegral_spec hB hc h𝒢_ne h𝒢_int t)).2

/-- `P`-almost-sure uniqueness of an `ℱ t`-random closed set whose `L²`-selections coincide with
$\overline{\mathrm{dec}}_{\mathcal{F}_t}\,\mathcal{J}_B^t(\mathcal{G})$. -/
theorem extSetValuedItoIntegral_unique_ae [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {𝒢 : Set (H × (ι → ℝ≥0 → Ω → H))}
    (h𝒢_ne : 𝒢.Nonempty) (h𝒢_int : ∀ p ∈ 𝒢, ExtHilbertBrownianIntegrable ℱ P p)
    (t : ℝ≥0) {F_t : Ω → Set H} (hF_rand : IsRandomSet (ℱ t) F_t)
    (hF_sel : lpSelections (ℱ t) P 2 F_t =
      decomposableClosure (ℱ t)
        {u : Lp H 2 P | ∃ p ∈ 𝒢, (u : Ω → H) =ᵐ[P] extHilbertIto hB hc p t}) :
    F_t =ᵐ[P] extSetValuedItoIntegral hB hc 𝒢 t := by
  have ⟨p₀, hp₀⟩ := h𝒢_ne
  have hne_dec : (decomposableClosure (ℱ t)
      {u : Lp H 2 P | ∃ p ∈ 𝒢, (u : Ω → H) =ᵐ[P] extHilbertIto hB hc p t}).Nonempty :=
    ⟨extHilbertItoLp hB hc p₀ (h𝒢_int p₀ hp₀) t,
      subset_decomposableClosure _ ⟨p₀, hp₀, coeFn_extHilbertItoLp hB hc p₀ (h𝒢_int p₀ hp₀) t⟩⟩
  rw [← lpSelections_eq_iff_ae_eq (p := (2 : ℝ≥0∞)) (ℱ.le t) ENNReal.ofNat_ne_top hF_rand
    (isRandomSet_extSetValuedItoIntegral hB hc h𝒢_ne h𝒢_int t)
    (hF_sel ▸ hne_dec)
    ((lpSelections_two_extSetValuedItoIntegral hB hc h𝒢_ne h𝒢_int t) ▸ hne_dec)]
  exact hF_sel.trans (lpSelections_two_extSetValuedItoIntegral hB hc h𝒢_ne h𝒢_int t).symm

/-- The **generalized set-valued Brownian Itô stochastic integral**
$\int_0^t G\,dB_\tau = \int_\Theta^t (\{0\} \times G)\,dB_\tau$ for a nonempty subset
$G \subseteq \mathcal{L}_{\mathbb{F}}^2(H)$. -/
@[expose] noncomputable def setValuedItoIntegral [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (G : Set (ι → ℝ≥0 → Ω → H)) (t : ℝ≥0) : Ω → Set H :=
  extSetValuedItoIntegral hB hc ({(0 : H)} ×ˢ G) t

/-- Definitional unfolding of `MeasureTheory.setValuedItoIntegral`. -/
lemma setValuedItoIntegral_def [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (G : Set (ι → ℝ≥0 → Ω → H)) (t : ℝ≥0) :
    setValuedItoIntegral hB hc G t = extSetValuedItoIntegral hB hc ({(0 : H)} ×ˢ G) t :=
  rfl

/-- `setValuedItoIntegral hB hc G t` is an `ℱ t`-random closed set whenever `G` is nonempty and
consists of `HilbertBrownianIntegrable` integrands. -/
theorem isRandomSet_setValuedItoIntegral [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {G : Set (ι → ℝ≥0 → Ω → H)}
    (hG_ne : G.Nonempty) (hG_int : ∀ Z ∈ G, ∀ i, HilbertBrownianIntegrable ℱ P (Z i))
    (t : ℝ≥0) :
    IsRandomSet (ℱ t) (setValuedItoIntegral hB hc G t) :=
  isRandomSet_extSetValuedItoIntegral hB hc ((Set.singleton_nonempty (0 : H)).prod hG_ne)
    (by rintro ⟨x, Z⟩ ⟨_, hZ⟩; exact hG_int Z hZ) t

/-- Defining `L²`-selection characterization
$S_{\int_0^t G\,dB}^2(\mathcal{F}_t) =
\overline{\mathrm{dec}}_{\mathcal{F}_t}\bigl\{\int_0^t Z\,dB : Z \in G\bigr\}$. -/
theorem lpSelections_two_setValuedItoIntegral [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {G : Set (ι → ℝ≥0 → Ω → H)}
    (hG_ne : G.Nonempty) (hG_int : ∀ Z ∈ G, ∀ i, HilbertBrownianIntegrable ℱ P (Z i))
    (t : ℝ≥0) :
    lpSelections (ℱ t) P 2 (setValuedItoIntegral hB hc G t) =
      decomposableClosure (ℱ t)
        {u : Lp H 2 P | ∃ Z ∈ G, (u : Ω → H) =ᵐ[P] hB.multiHilbertIto hc Z t} := by
  rw [setValuedItoIntegral_def,
    lpSelections_two_extSetValuedItoIntegral hB hc ((Set.singleton_nonempty (0 : H)).prod hG_ne)
      (by rintro ⟨x, Z⟩ ⟨_, hZ⟩; exact hG_int Z hZ) t]
  congr 1
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Prod.exists,
    EventuallyEq, extHilbertIto_def]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨b, hb, by simpa [ha] using h⟩,
    fun ⟨Z, hZ, h⟩ ↦ ⟨0, Z, ⟨rfl, hZ⟩, by simpa using h⟩⟩

/-- Remark 3.2(1): for $\mathcal{G} = \{0\} \times G$, the extended integral coincides with
$\int_0^t G\,dB_\tau$. -/
theorem extSetValuedItoIntegral_zero_singleton_prod [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (G : Set (ι → ℝ≥0 → Ω → H)) (t : ℝ≥0) :
    extSetValuedItoIntegral hB hc ({(0 : H)} ×ˢ G) t = setValuedItoIntegral hB hc G t :=
  rfl

/-- Remark 3.2(1): for $\mathcal{G} = \{x\} \times G$, $\int_\Theta^t (\{x\} \times G)\,dB_\tau
= \{x\} + \int_0^t G\,dB_\tau$ $P$-a.s. -/
theorem extSetValuedItoIntegral_singleton_prod_ae_eq [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (x : H) {G : Set (ι → ℝ≥0 → Ω → H)}
    (hG_ne : G.Nonempty) (hG_int : ∀ Z ∈ G, ∀ i, HilbertBrownianIntegrable ℱ P (Z i))
    (t : ℝ≥0) :
    extSetValuedItoIntegral hB hc ({x} ×ˢ G) t =ᵐ[P]
      fun ω ↦ ({x} : Set H) + setValuedItoIntegral hB hc G t ω := by
  let F_sum : Ω → Set H := fun ω ↦ ({x} : Set H) + setValuedItoIntegral hB hc G t ω
  have hF_sum_eq : ∀ ω, F_sum ω = (fun y ↦ x + y) '' setValuedItoIntegral hB hc G t ω := by
    intro ω
    ext z
    simp [F_sum]
  have hF_rand : IsRandomSet (ℱ t) F_sum := by
    have hrand0 := isRandomSet_setValuedItoIntegral hB hc hG_ne hG_int t
    let mH : MeasurableSpace H := borel H
    have hBH : @BorelSpace H _ mH := ⟨rfl⟩
    let _ : MeasurableSpace Ω := ℱ t
    let _ : MeasurableSpace H := mH
    refine ⟨fun ω ↦ ?_, ?_⟩
    · rw [hF_sum_eq ω]
      exact ⟨(hrand0.1 ω).1.image _,
        (Homeomorph.addLeft x).isClosedMap _ (hrand0.1 ω).2⟩
    · obtain ⟨σ, hσ_meas, hσ_mem, hσ_dense⟩ :=
        (isEffrosMeasurable_iff_exists_castaing_seq (fun ω ↦ (hrand0.1 ω).1)
          (fun ω ↦ (hrand0.1 ω).2)).mp hrand0.2
      refine (isEffrosMeasurable_iff_exists_castaing_seq
        (fun ω ↦ by rw [hF_sum_eq ω]; exact (hrand0.1 ω).1.image _)
        (fun ω ↦ by
          rw [hF_sum_eq ω]; exact (Homeomorph.addLeft x).isClosedMap _ (hrand0.1 ω).2)).mpr
        ⟨fun n ω ↦ x + σ n ω, fun n ↦ measurable_const.add (hσ_meas n),
          fun n ω ↦ by rw [hF_sum_eq ω]; exact ⟨σ n ω, hσ_mem n ω, rfl⟩,
          fun ω ↦ by
            have hrange : (Set.range fun k ↦ x + σ k ω) =
                (fun y ↦ x + y) '' Set.range (fun k ↦ σ k ω) := by
              ext z
              exact ⟨fun ⟨k, hk⟩ ↦ ⟨σ k ω, ⟨k, rfl⟩, hk⟩,
                fun ⟨_, ⟨k, rfl⟩, hk⟩ ↦ ⟨k, hk⟩⟩
            rw [hF_sum_eq ω, hσ_dense ω, hrange]
            exact (Homeomorph.addLeft x).image_closure _⟩
  let cx : Lp H 2 P := (memLp_const x).toLp (fun _ ↦ x)
  have hcx_ae : (cx : Ω → H) =ᵐ[P] fun _ ↦ x := (memLp_const x).coeFn_toLp
  have hsel_sum : lpSelections (ℱ t) P 2 F_sum =
      (fun u : Lp H 2 P ↦ cx + u) '' lpSelections (ℱ t) P 2 (setValuedItoIntegral hB hc G t) := by
    ext v
    constructor
    · rintro ⟨hv_meas, hv_mem⟩
      refine ⟨v - cx, ⟨(hv_meas.sub ((stronglyMeasurable_const (b := x)).aestronglyMeasurable.congr
        hcx_ae.symm)).congr (Lp.coeFn_sub v cx).symm, ?_⟩, add_sub_cancel cx v⟩
      filter_upwards [Lp.coeFn_sub v cx, hcx_ae, hv_mem] with ω hsub hcx' hv'
      rw [hF_sum_eq ω, Set.mem_image] at hv'
      obtain ⟨y, hy, hy_eq⟩ := hv'
      rw [hsub, Pi.sub_apply, hcx', ← hy_eq, add_sub_cancel_left]
      exact hy
    · rintro ⟨u, ⟨hu_meas, hu_mem⟩, rfl⟩
      refine ⟨(((stronglyMeasurable_const (b := x)).aestronglyMeasurable.congr hcx_ae.symm).add
        hu_meas).congr (Lp.coeFn_add cx u).symm, ?_⟩
      filter_upwards [Lp.coeFn_add cx u, hcx_ae, hu_mem] with ω hadd hcx' hu'
      rw [hF_sum_eq ω]
      exact ⟨u ω, hu', by rw [hadd, Pi.add_apply, hcx']⟩
  have hsel_match : lpSelections (ℱ t) P 2 F_sum =
      decomposableClosure (ℱ t)
        {u : Lp H 2 P | ∃ p ∈ ({x} ×ˢ G), (u : Ω → H) =ᵐ[P] extHilbertIto hB hc p t} := by
    rw [hsel_sum, lpSelections_two_setValuedItoIntegral hB hc hG_ne hG_int t]
    let e : Lp H 2 P ≃ₜ Lp H 2 P := Homeomorph.addLeft cx
    let J0 : Set (Lp H 2 P) :=
      {u : Lp H 2 P | ∃ Z ∈ G, (u : Ω → H) =ᵐ[P] hB.multiHilbertIto hc Z t}
    have hpw_add : ∀ {A : Set Ω} (hA : MeasurableSet[ℱ t] A) (u₁ u₂ : Lp H 2 P),
        cx + piecewiseLp P 2 A u₁ u₂ = piecewiseLp P 2 A (cx + u₁) (cx + u₂) := by
      classical
      intro A hA u₁ u₂
      have hAnull : NullMeasurableSet A P := (ℱ.le t _ hA).nullMeasurableSet
      ext1
      filter_upwards [Lp.coeFn_add cx (piecewiseLp P 2 A u₁ u₂),
        piecewiseLp_coeFn hAnull u₁ u₂,
        piecewiseLp_coeFn hAnull (cx + u₁) (cx + u₂),
        Lp.coeFn_add cx u₁, Lp.coeFn_add cx u₂] with ω h1 h2 h3 h4 h5
      rw [h1, Pi.add_apply, h2, h3]
      dsimp only [Set.piecewise]
      split_ifs with hωA
      · rw [h4, Pi.add_apply]
      · rw [h5, Pi.add_apply]
    have he_img : (fun u : Lp H 2 P ↦ cx + u) '' decomposableClosure (ℱ t) J0 =
        decomposableClosure (ℱ t) ((fun u : Lp H 2 P ↦ cx + u) '' J0) := by
      rw [decomposableClosure_def, decomposableClosure_def]
      change ⇑e '' closure (decomposableHull (ℱ t) J0) = _
      rw [e.image_closure]
      congr 1
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨u, hu, rfl⟩
        have hsub : decomposableHull (ℱ t) J0 ⊆
            {v : Lp H 2 P | cx + v ∈ decomposableHull (ℱ t) ((fun u ↦ cx + u) '' J0)} :=
          decomposableHull_min
            (fun v hv ↦ subset_decomposableHull _ ⟨v, hv, rfl⟩)
            (fun v₁ hv₁ v₂ hv₂ A hA ↦ by
              change cx + piecewiseLp P 2 A v₁ v₂ ∈
                decomposableHull (ℱ t) ((fun u ↦ cx + u) '' J0)
              rw [hpw_add hA]
              exact isDecomposable_decomposableHull _ hv₁ hv₂ hA)
        exact hsub hu
      · refine decomposableHull_min
          (by rintro _ ⟨u, hu, rfl⟩; exact ⟨u, subset_decomposableHull _ hu, rfl⟩)
          (fun w₁ hw₁ w₂ hw₂ A hA ↦ by
            obtain ⟨u₁, hu₁, rfl⟩ := hw₁
            obtain ⟨u₂, hu₂, rfl⟩ := hw₂
            exact ⟨piecewiseLp P 2 A u₁ u₂,
              isDecomposable_decomposableHull _ hu₁ hu₂ hA, hpw_add hA u₁ u₂⟩)
    change (fun u : Lp H 2 P ↦ cx + u) '' decomposableClosure (ℱ t) J0 = _
    rw [he_img]
    congr 1
    ext w
    constructor
    · rintro ⟨u, ⟨Z, hZ, huZ⟩, rfl⟩
      refine ⟨(x, Z), ⟨rfl, hZ⟩, ?_⟩
      filter_upwards [Lp.coeFn_add cx u, hcx_ae, huZ] with ω h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, extHilbertIto_apply]
    · rintro ⟨⟨x', Z⟩, ⟨hx', hZ⟩, hw⟩
      subst hx'
      refine ⟨w - cx, ⟨Z, hZ, ?_⟩, add_sub_cancel cx w⟩
      filter_upwards [Lp.coeFn_sub w cx, hcx_ae, hw] with ω h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, extHilbertIto_apply, add_sub_cancel_left]
  exact (extSetValuedItoIntegral_unique_ae hB hc ((Set.singleton_nonempty x).prod hG_ne)
    (by rintro ⟨y, Z⟩ ⟨_, hZ⟩; exact hG_int Z hZ) t hF_rand hsel_match).symm

private lemma multiHilbertIto_const_smul_ae_eq [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {Z : ι → ℝ≥0 → Ω → H} (hZ : ∀ i, HilbertBrownianIntegrable ℱ P (Z i))
    (c : ℝ) (t : ℝ≥0) :
    hB.multiHilbertIto hc (c • Z) t =ᵐ[P] fun ω ↦ c • hB.multiHilbertIto hc Z t ω := by
  obtain ⟨w, b, hw_count⟩ := countable_hilbertBasis_stoch (H := H)
  have : Countable w := hw_count
  have hk (k : w) :
      (fun ω ↦ ⟪b k, hB.multiHilbertIto hc (c • Z) t ω⟫_ℝ) =ᵐ[P]
        fun ω ↦ ⟪b k, c • hB.multiHilbertIto hc Z t ω⟫_ℝ := by
    have h1 := hB.inner_multiHilbertIto_ae_eq hc (fun i ↦ (hZ i).const_smul c) (b k) t
    have h2 := hB.inner_multiHilbertIto_ae_eq hc hZ (b k) t
    have hsc := (hB.indepMultiIto_const_mul_indist hc (fun i ↦ (hZ i).coord (b k)) c).ae_eq_eval t
    have hcoord_eq : (fun i s ω ↦ c * ⟪Z i s ω, b k⟫_ℝ) =
        fun i s ω ↦ ⟪(c • Z) i s ω, b k⟫_ℝ := by
      ext i s ω; simp [inner_smul_left]
    rw [hcoord_eq] at hsc
    filter_upwards [h1, h2, hsc] with ω ha hb hc'
    simp only [Pi.smul_apply] at hc'
    change ⟪b k, hB.multiHilbertIto hc (fun i t ω ↦ c • Z i t ω) t ω⟫_ℝ = _
    rw [real_inner_comm (hB.multiHilbertIto hc (fun i t ω ↦ c • Z i t ω) t ω) (b k), ha, hc',
      inner_smul_right, real_inner_comm (hB.multiHilbertIto hc Z t ω) (b k), hb]
  filter_upwards [ae_all_iff.mpr hk] with ω hω
  apply b.repr.injective
  ext k
  rw [b.repr_apply_apply, b.repr_apply_apply]
  exact hω k

/-- When $\mathcal{G}$ is convex, $\int_\Theta^t \mathcal{G}\,dB_\tau$ has closed convex nonempty
fibers $P$-a.s. -/
theorem isClosedConvexNonempty_ae_extSetValuedItoIntegral [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {𝒢 : Set (H × (ι → ℝ≥0 → Ω → H))}
    (h𝒢_ne : 𝒢.Nonempty) (h𝒢_conv : Convex ℝ 𝒢)
    (h𝒢_int : ∀ p ∈ 𝒢, ExtHilbertBrownianIntegrable ℱ P p)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P, SetValuedMap.IsClosedConvexNonempty (extSetValuedItoIntegral hB hc 𝒢 t ω) := by
  let J : Set (Lp H 2 P) :=
    {u : Lp H 2 P | ∃ p ∈ 𝒢, (u : Ω → H) =ᵐ[P] extHilbertIto hB hc p t}
  have hJ_conv : Convex ℝ J := by
    rintro u₁ ⟨p₁, hp₁, hu₁⟩ u₂ ⟨p₂, hp₂, hu₂⟩ a b ha hb hab
    refine ⟨a • p₁ + b • p₂, h𝒢_conv hp₁ hp₂ ha hb hab, ?_⟩
    have hsm1 : ∀ i, HilbertBrownianIntegrable ℱ P ((a • p₁.2) i) :=
      fun i ↦ (h𝒢_int p₁ hp₁ i).const_smul a
    have hsm2 : ∀ i, HilbertBrownianIntegrable ℱ P ((b • p₂.2) i) :=
      fun i ↦ (h𝒢_int p₂ hp₂ i).const_smul b
    have hsum_lin :
        hB.multiHilbertIto hc (a • p₁.2 + b • p₂.2) t =ᵐ[P]
          fun ω ↦ a • hB.multiHilbertIto hc p₁.2 t ω + b • hB.multiHilbertIto hc p₂.2 t ω := by
      have hadd := (hB.multiHilbertIto_add_indist hc hsm1 hsm2).ae_eq_eval t
      have hc1 := multiHilbertIto_const_smul_ae_eq hB hc (h𝒢_int p₁ hp₁) a t
      have hc2 := multiHilbertIto_const_smul_ae_eq hB hc (h𝒢_int p₂ hp₂) b t
      filter_upwards [hadd, hc1, hc2] with ω h1 h2 h3
      rw [h1, Pi.add_apply, Pi.add_apply, h2, h3]
    filter_upwards [Lp.coeFn_add (a • u₁) (b • u₂), Lp.coeFn_smul a u₁, Lp.coeFn_smul b u₂,
      hu₁, hu₂, hsum_lin] with ω hadd hsm1' hsm2' hu1' hu2' hlin
    rw [hadd, Pi.add_apply, hsm1', hsm2', Pi.smul_apply, Pi.smul_apply, hu1', hu2',
      extHilbertIto_apply, extHilbertIto_apply, extHilbertIto_apply]
    have hfst : (a • p₁ + b • p₂).1 = a • p₁.1 + b • p₂.1 := rfl
    have hsnd : (a • p₁ + b • p₂).2 = a • p₁.2 + b • p₂.2 := rfl
    rw [hfst, hsnd, hlin]
    module
  have hdec_conv : Convex ℝ (decomposableClosure (ℱ t) J) := by
    rw [decomposableClosure_def]
    refine Convex.closure ?_
    classical
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    have hpw_r : ∀ {A : Set Ω} (hA : MeasurableSet[ℱ t] A) (v₁ v₂ : Lp H 2 P),
        a • u₁ + b • piecewiseLp P 2 A v₁ v₂ =
          piecewiseLp P 2 A (a • u₁ + b • v₁) (a • u₁ + b • v₂) := by
      intro A hA v₁ v₂
      have hAnull : NullMeasurableSet A P := (ℱ.le t _ hA).nullMeasurableSet
      ext1
      filter_upwards [Lp.coeFn_add (a • u₁) (b • piecewiseLp P 2 A v₁ v₂),
        Lp.coeFn_smul a u₁, Lp.coeFn_smul b (piecewiseLp P 2 A v₁ v₂),
        piecewiseLp_coeFn hAnull v₁ v₂,
        piecewiseLp_coeFn hAnull (a • u₁ + b • v₁) (a • u₁ + b • v₂),
        Lp.coeFn_add (a • u₁) (b • v₁), Lp.coeFn_smul b v₁,
        Lp.coeFn_add (a • u₁) (b • v₂), Lp.coeFn_smul b v₂] with
        ω h1 h2 h3 h4 h5 h6 h7 h8 h9
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5]
      dsimp only [Set.piecewise]
      split_ifs with hωA
      · rw [h6, Pi.add_apply, h2, Pi.smul_apply, h7, Pi.smul_apply]
      · rw [h8, Pi.add_apply, h2, Pi.smul_apply, h9, Pi.smul_apply]
    have hpw_l : ∀ {A : Set Ω} (hA : MeasurableSet[ℱ t] A) (w v₁ v₂ : Lp H 2 P),
        a • piecewiseLp P 2 A v₁ v₂ + b • w =
          piecewiseLp P 2 A (a • v₁ + b • w) (a • v₂ + b • w) := by
      intro A hA w v₁ v₂
      have hAnull : NullMeasurableSet A P := (ℱ.le t _ hA).nullMeasurableSet
      ext1
      filter_upwards [Lp.coeFn_add (a • piecewiseLp P 2 A v₁ v₂) (b • w),
        Lp.coeFn_smul a (piecewiseLp P 2 A v₁ v₂), Lp.coeFn_smul b w,
        piecewiseLp_coeFn hAnull v₁ v₂,
        piecewiseLp_coeFn hAnull (a • v₁ + b • w) (a • v₂ + b • w),
        Lp.coeFn_add (a • v₁) (b • w), Lp.coeFn_smul a v₁,
        Lp.coeFn_add (a • v₂) (b • w), Lp.coeFn_smul a v₂] with
        ω h1 h2 h3 h4 h5 h6 h7 h8 h9
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5]
      dsimp only [Set.piecewise]
      split_ifs with hωA
      · rw [h6, Pi.add_apply, h7, Pi.smul_apply, h3, Pi.smul_apply]
      · rw [h8, Pi.add_apply, h9, Pi.smul_apply, h3, Pi.smul_apply]
    have hstep1 : ∀ w₁ ∈ decomposableHull (ℱ t) J,
        ∀ w₂ ∈ J, a • w₁ + b • w₂ ∈ decomposableHull (ℱ t) J := by
      intro w₁ hw₁ w₂ hw₂
      have hsub : decomposableHull (ℱ t) J ⊆
          {v : Lp H 2 P | a • v + b • w₂ ∈ decomposableHull (ℱ t) J} :=
        decomposableHull_min
          (fun x hx ↦ subset_decomposableHull _ (hJ_conv hx hw₂ ha hb hab))
          (fun v₁ hv₁ v₂ hv₂ A hA ↦ by
            change a • piecewiseLp P 2 A v₁ v₂ + b • w₂ ∈ decomposableHull (ℱ t) J
            rw [hpw_l hA]
            exact isDecomposable_decomposableHull _ hv₁ hv₂ hA)
      exact hsub hw₁
    have hsub2 : decomposableHull (ℱ t) J ⊆
        {v : Lp H 2 P | a • u₁ + b • v ∈ decomposableHull (ℱ t) J} :=
      decomposableHull_min
        (fun w₂ hw₂ ↦ hstep1 u₁ hu₁ w₂ hw₂)
        (fun v₁ hv₁ v₂ hv₂ A hA ↦ by
          change a • u₁ + b • piecewiseLp P 2 A v₁ v₂ ∈ decomposableHull (ℱ t) J
          rw [hpw_r hA]
          exact isDecomposable_decomposableHull _ hv₁ hv₂ hA)
    exact hsub2 hu₂
  have ⟨p₀, hp₀⟩ := h𝒢_ne
  have hM_ne : (decomposableClosure (ℱ t) J).Nonempty :=
    ⟨extHilbertItoLp hB hc p₀ (h𝒢_int p₀ hp₀) t,
      subset_decomposableClosure J ⟨p₀, hp₀, coeFn_extHilbertItoLp hB hc p₀ (h𝒢_int p₀ hp₀) t⟩⟩
  have hM_meas : decomposableClosure (ℱ t) J ⊆ (lpMeas H ℝ (ℱ t) 2 P : Set (Lp H 2 P)) := by
    rw [← lpSelections_two_extSetValuedItoIntegral hB hc h𝒢_ne h𝒢_int t]
    exact fun u hu ↦ hu.1
  obtain ⟨F_conv, hF_conv_rand, hF_conv_val, hF_conv_sel⟩ :=
    exists_isRandomSet_convex_lpSelections_eq (ℱ.le t) ENNReal.ofNat_ne_top
      hM_ne (isClosed_decomposableClosure J) hdec_conv hM_meas
      (isDecomposable_decomposableClosure (ℱ.le t) J)
  have hae := extSetValuedItoIntegral_unique_ae hB hc h𝒢_ne h𝒢_int t hF_conv_rand hF_conv_sel.symm
  filter_upwards [hae] with ω hω
  rw [← hω]
  exact hF_conv_val ω

omit [SeparableSpace H] in
private lemma condExp_ae_eq_condExpL1CLM_stoch {𝒜 mΩ : MeasurableSpace Ω}
    (h𝒜 : 𝒜 ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] (f : Lp H 1 P) :
    P[(f : Ω → H) | 𝒜] =ᵐ[P] (condExpL1CLM H h𝒜 P f : Ω → H) := by
  have hf_int : Integrable (f : Ω → H) P := L1.integrable_coeFn f
  have hto : hf_int.toL1 (f : Ω → H) = f := by
    ext1
    exact hf_int.coeFn_toL1
  simpa only [hto] using condExp_ae_eq_condExpL1CLM h𝒜 hf_int

/-- Remark 3.2(2), equation `(3.4)`: for $s \le t$, the conditional expectation image
$\{\mathbb{E}[\psi \mid \mathcal{F}_s] :
  \psi \in S_{\int_\Theta^t \mathcal{G}\,dB}^2(\mathcal{F}_t)\}$
is $\mathcal{F}_s$-decomposable in $L^1(\Omega, P; H)$. -/
theorem isDecomposable_condExp_image_extSetValuedItoIntegral [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {𝒢 : Set (H × (ι → ℝ≥0 → Ω → H))}
    (_h𝒢_ne : 𝒢.Nonempty) (_h𝒢_int : ∀ p ∈ 𝒢, ExtHilbertBrownianIntegrable ℱ P p)
    {s t : ℝ≥0} (hst : s ≤ t) :
    IsDecomposable (ℱ s)
      ((fun ψ : Lp H 2 P ↦
        condExpL1CLM H (ℱ.le s) P (((Lp.memLp ψ).mono_exponent (by norm_num)).toLp ψ)) ''
        lpSelections (ℱ t) P 2 (extSetValuedItoIntegral hB hc 𝒢 t)) := by
  intro _ hA₁ _ hA₂ A hA
  obtain ⟨ψ₁, hψ₁, rfl⟩ := hA₁
  obtain ⟨ψ₂, hψ₂, rfl⟩ := hA₂
  have hψ₁₂ : piecewiseLp P 2 A ψ₁ ψ₂ ∈
      lpSelections (ℱ t) P 2 (extSetValuedItoIntegral hB hc 𝒢 t) :=
    isDecomposable_lpSelections (ℱ.le t) (extSetValuedItoIntegral hB hc 𝒢 t)
      hψ₁ hψ₂ (ℱ.mono hst _ hA)
  refine ⟨piecewiseLp P 2 A ψ₁ ψ₂, hψ₁₂, ?_⟩
  ext1
  have hp1_1 : MemLp (ψ₁ : Ω → H) 1 P := (Lp.memLp ψ₁).mono_exponent (by norm_num)
  have hp1_2 : MemLp (ψ₂ : Ω → H) 1 P := (Lp.memLp ψ₂).mono_exponent (by norm_num)
  have hp1_12 : MemLp (piecewiseLp P 2 A ψ₁ ψ₂ : Ω → H) 1 P :=
    (Lp.memLp (piecewiseLp P 2 A ψ₁ ψ₂)).mono_exponent (by norm_num)
  have hce1 := condExp_ae_eq_condExpL1CLM_stoch (ℱ.le s) (hp1_1.toLp ψ₁)
  have hce2 := condExp_ae_eq_condExpL1CLM_stoch (ℱ.le s) (hp1_2.toLp ψ₂)
  have hce12 := condExp_ae_eq_condExpL1CLM_stoch (ℱ.le s) (hp1_12.toLp (piecewiseLp P 2 A ψ₁ ψ₂))
  have hAnull_s : NullMeasurableSet A P := (ℱ.le s _ hA).nullMeasurableSet
  have hpw1 := piecewiseLp_coeFn_indicator hAnull_s
    (condExpL1CLM H (ℱ.le s) P (hp1_1.toLp ψ₁))
    (condExpL1CLM H (ℱ.le s) P (hp1_2.toLp ψ₂))
  have hpw2 := piecewiseLp_coeFn_indicator hAnull_s ψ₁ ψ₂
  have hψ₁_int : Integrable (ψ₁ : Ω → H) P := (Lp.memLp ψ₁).integrable one_le_two
  have hψ₂_int : Integrable (ψ₂ : Ω → H) P := (Lp.memLp ψ₂).integrable one_le_two
  have hce_ind : P[(piecewiseLp P 2 A ψ₁ ψ₂ : Ω → H) | ℱ s] =ᵐ[P]
      P[A.indicator (ψ₁ : Ω → H) + Aᶜ.indicator (ψ₂ : Ω → H) | ℱ s] :=
    condExp_congr_ae hpw2
  have hce_add : P[A.indicator (ψ₁ : Ω → H) + Aᶜ.indicator (ψ₂ : Ω → H) | ℱ s] =ᵐ[P]
      P[A.indicator (ψ₁ : Ω → H) | ℱ s] + P[Aᶜ.indicator (ψ₂ : Ω → H) | ℱ s] :=
    condExp_add (hψ₁_int.indicator (ℱ.le s _ hA))
      (hψ₂_int.indicator (ℱ.le s _ hA).compl) (ℱ s)
  have hce_i1 : P[A.indicator (ψ₁ : Ω → H) | ℱ s] =ᵐ[P]
      A.indicator (P[(ψ₁ : Ω → H) | ℱ s]) :=
    condExp_indicator hψ₁_int hA
  have hce_i2 : P[Aᶜ.indicator (ψ₂ : Ω → H) | ℱ s] =ᵐ[P]
      Aᶜ.indicator (P[(ψ₂ : Ω → H) | ℱ s]) :=
    condExp_indicator hψ₂_int hA.compl
  have hce_c1 : P[(ψ₁ : Ω → H) | ℱ s] =ᵐ[P] P[(hp1_1.toLp ψ₁ : Ω → H) | ℱ s] :=
    condExp_congr_ae hp1_1.coeFn_toLp.symm
  have hce_c2 : P[(ψ₂ : Ω → H) | ℱ s] =ᵐ[P] P[(hp1_2.toLp ψ₂ : Ω → H) | ℱ s] :=
    condExp_congr_ae hp1_2.coeFn_toLp.symm
  have hce_c12 : P[(hp1_12.toLp (piecewiseLp P 2 A ψ₁ ψ₂) : Ω → H) | ℱ s] =ᵐ[P]
      P[(piecewiseLp P 2 A ψ₁ ψ₂ : Ω → H) | ℱ s] :=
    condExp_congr_ae hp1_12.coeFn_toLp
  filter_upwards [hce12, hce_c12, hce_ind, hce_add, hce_i1, hce_i2, hce_c1, hce_c2,
    hce1, hce2, hpw1] with ω h12 hc12 hind hadd hi1 hi2 hc1 hc2 h1 h2 hpw
  rw [← h12, hc12, hind, hadd, Pi.add_apply, hi1, hi2, hpw, Pi.add_apply]
  by_cases hωA : ω ∈ A
  · simp [hωA, hc1, h1]
  · simp [hωA, hc2, h2]

/-- Remark 3.2(2), equation `(3.5)`: for $s \le t$, every $L^2(\mathcal{F}_s; H)$ selection of
$\int_\Theta^s \mathcal{G}\,dB_\tau$ lies in the $L^2$-closure of conditional expectations of
$L^2(\mathcal{F}_t; H)$ selections of $\int_\Theta^t \mathcal{G}\,dB_\tau$. -/
theorem lpSelections_two_extSetValuedItoIntegral_subset_condExp_image [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {𝒢 : Set (H × (ι → ℝ≥0 → Ω → H))}
    (h𝒢_ne : 𝒢.Nonempty) (h𝒢_int : ∀ p ∈ 𝒢, ExtHilbertBrownianIntegrable ℱ P p)
    {s t : ℝ≥0} (hst : s ≤ t) :
    lpSelections (ℱ s) P 2 (extSetValuedItoIntegral hB hc 𝒢 s) ⊆
      closure {φ : Lp H 2 P |
        ∃ ψ ∈ lpSelections (ℱ t) P 2 (extSetValuedItoIntegral hB hc 𝒢 t),
          P[(ψ : Ω → H) | ℱ s] =ᵐ[P] (φ : Ω → H)} := by
  let C : Set (Lp H 2 P) := {φ : Lp H 2 P |
    ∃ ψ ∈ lpSelections (ℱ t) P 2 (extSetValuedItoIntegral hB hc 𝒢 t),
      P[(ψ : Ω → H) | ℱ s] =ᵐ[P] (φ : Ω → H)}
  have hC_dec : IsDecomposable (ℱ s) C := by
    intro φ₁ hφ₁ φ₂ hφ₂ A hA
    obtain ⟨ψ₁, hψ₁, hce₁⟩ := hφ₁
    obtain ⟨ψ₂, hψ₂, hce₂⟩ := hφ₂
    have hψ₁₂ : piecewiseLp P 2 A ψ₁ ψ₂ ∈
        lpSelections (ℱ t) P 2 (extSetValuedItoIntegral hB hc 𝒢 t) :=
      isDecomposable_lpSelections (ℱ.le t) (extSetValuedItoIntegral hB hc 𝒢 t)
        hψ₁ hψ₂ (ℱ.mono hst _ hA)
    refine ⟨piecewiseLp P 2 A ψ₁ ψ₂, hψ₁₂, ?_⟩
    have hAnull_s : NullMeasurableSet A P := (ℱ.le s _ hA).nullMeasurableSet
    have hpw_t := piecewiseLp_coeFn_indicator hAnull_s ψ₁ ψ₂
    have hpw_s := piecewiseLp_coeFn_indicator hAnull_s φ₁ φ₂
    have hψ₁_int : Integrable (ψ₁ : Ω → H) P := (Lp.memLp ψ₁).integrable one_le_two
    have hψ₂_int : Integrable (ψ₂ : Ω → H) P := (Lp.memLp ψ₂).integrable one_le_two
    have hce_ind : P[(piecewiseLp P 2 A ψ₁ ψ₂ : Ω → H) | ℱ s] =ᵐ[P]
        P[A.indicator (ψ₁ : Ω → H) + Aᶜ.indicator (ψ₂ : Ω → H) | ℱ s] :=
      condExp_congr_ae hpw_t
    have hce_add : P[A.indicator (ψ₁ : Ω → H) + Aᶜ.indicator (ψ₂ : Ω → H) | ℱ s] =ᵐ[P]
        P[A.indicator (ψ₁ : Ω → H) | ℱ s] + P[Aᶜ.indicator (ψ₂ : Ω → H) | ℱ s] :=
      condExp_add (hψ₁_int.indicator (ℱ.le s _ hA))
        (hψ₂_int.indicator (ℱ.le s _ hA).compl) (ℱ s)
    have hce_i1 : P[A.indicator (ψ₁ : Ω → H) | ℱ s] =ᵐ[P]
        A.indicator (P[(ψ₁ : Ω → H) | ℱ s]) :=
      condExp_indicator hψ₁_int hA
    have hce_i2 : P[Aᶜ.indicator (ψ₂ : Ω → H) | ℱ s] =ᵐ[P]
        Aᶜ.indicator (P[(ψ₂ : Ω → H) | ℱ s]) :=
      condExp_indicator hψ₂_int hA.compl
    filter_upwards [hce_ind, hce_add, hce_i1, hce_i2, hce₁, hce₂, hpw_s] with
      ω hind hadd hi1 hi2 h1 h2 hpws
    rw [hind, hadd, Pi.add_apply, hi1, hi2, hpws, Pi.add_apply]
    by_cases hωA : ω ∈ A
    · simp [hωA, h1]
    · simp [hωA, h2]
  rw [lpSelections_two_extSetValuedItoIntegral hB hc h𝒢_ne h𝒢_int s]
  refine decomposableClosure_min ?_ isClosed_closure (isDecomposable_closure (ℱ.le s) hC_dec)
  rintro u ⟨p, hp, hu⟩
  refine subset_closure ⟨extHilbertItoLp hB hc p (h𝒢_int p hp) t, ?_, ?_⟩
  · rw [lpSelections_two_extSetValuedItoIntegral hB hc h𝒢_ne h𝒢_int t]
    exact subset_decomposableClosure _
      ⟨p, hp, coeFn_extHilbertItoLp hB hc p (h𝒢_int p hp) t⟩
  · exact (condExp_extHilbertItoLp hB hc p (h𝒢_int p hp) hst).trans
      ((coeFn_extHilbertItoLp hB hc p (h𝒢_int p hp) s).trans hu.symm)

/-- Remark 3.2(2): any $\mathbb{F}$-adapted closed-convex-valued $L^2$-integrably bounded
version $F = (F_t)_{t \ge 0}$ of the extended set-valued stochastic integral
$F_t = \int_\Theta^t \mathcal{G}\,dB_\tau$ $P$-a.s. is a set-valued $\mathbb{F}$-submartingale. -/
theorem isSetValuedSubmartingale_extSetValuedItoIntegral [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {𝒢 : Set (H × (ι → ℝ≥0 → Ω → H))}
    (h𝒢_ne : 𝒢.Nonempty) (h𝒢_int : ∀ p ∈ 𝒢, ExtHilbertBrownianIntegrable ℱ P p)
    {F : ℝ≥0 → Ω → Set H}
    (hF_rand : ∀ t, IsRandomSet (ℱ t) (F t))
    (hF_ccn : ∀ t ω, SetValuedMap.IsClosedConvexNonempty (F t ω))
    (hF_ib : ∀ t, IsIntegrablyBounded (ℱ t) P 2 (F t))
    (hF_ae : ∀ t, F t =ᵐ[P] extSetValuedItoIntegral hB hc 𝒢 t) :
    IsSetValuedSubmartingale F ℱ P := by
  have hF_ib1 : ∀ t, IsIntegrablyBounded (ℱ t) P 1 (F t) := fun t ↦ by
    obtain ⟨hr, ρ, hρm, hρlp, hρbd⟩ := hF_ib t
    exact ⟨hr, ρ, hρm, hρlp.mono_exponent (by norm_num), hρbd⟩
  have hF_ib1_mΩ : ∀ t, IsIntegrablyBounded mΩ P 1 (F t) := fun t ↦ by
    obtain ⟨hr, ρ, hρm, hρlp, hρbd⟩ := hF_ib1 t
    exact ⟨⟨hr.1, fun U hU ↦ ℱ.le t _ (hr.2 U hU)⟩, ρ, hρm.mono (ℱ.le t), hρlp, hρbd⟩
  refine ⟨hF_rand, hF_ccn, fun t ↦ (hF_ib1 t).lpSelections_nonempty (ℱ.le t), fun s t hst ↦ ?_⟩
  have hsub2 : lpSelections (ℱ s) P 2 (F s) ⊆
      lpSelections (ℱ s) P 2 (setCondExp (ℱ s) P (F t)) := by
    have hcl_ce2 : IsClosed (lpSelections (ℱ s) P 2 (setCondExp (ℱ s) P (F t))) :=
      isClosed_lpSelections (ℱ.le s)
        (Eventually.of_forall fun ω ↦ (isClosedConvexNonempty_setCondExp (ℱ.le s)
          ((hF_ib1_mΩ t).lpSelections_nonempty le_rfl)
          (Eventually.of_forall fun ω' ↦ (hF_ccn t ω').2.2) ω).2.1)
    have h_ce2_eq : {φ : Lp H 2 P |
        ∃ ψ ∈ lpSelections (ℱ t) P 2 (extSetValuedItoIntegral hB hc 𝒢 t),
          P[(ψ : Ω → H) | ℱ s] =ᵐ[P] (φ : Ω → H)} =
        lpSelections (ℱ s) P 2 (setCondExp (ℱ s) P (F t)) := by
      ext φ
      rw [lpSelections_setCondExp_eq_condExp_image surjective_inclusionInDoubleDual_of_hilbert
        (ℱ.mono hst) (ℱ.le t) (hF_ib t) (Eventually.of_forall fun ω ↦ (hF_ccn t ω).2.2) φ,
        lpSelections_congr_ae (hF_ae t)]
      rfl
    rw [lpSelections_congr_ae (hF_ae s)]
    refine (lpSelections_two_extSetValuedItoIntegral_subset_condExp_image
      hB hc h𝒢_ne h𝒢_int hst).trans ?_
    rw [h_ce2_eq, hcl_ce2.closure_eq]
  obtain ⟨f, hf_lp, hf_sm, hf_mem, hf_dense, _⟩ :=
    exists_lp_castaing_seq (ℱ.le s) ENNReal.ofNat_ne_top (hF_rand s)
      ((hF_ib s).lpSelections_nonempty (ℱ.le s))
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, f k ω ∈ setCondExp (ℱ s) P (F t) ω := by
    rw [ae_all_iff]
    intro k
    have h_in_s : (hf_lp k).toLp (f k) ∈ lpSelections (ℱ s) P 2 (F s) := by
      refine ⟨(hf_sm k).aestronglyMeasurable.congr (hf_lp k).coeFn_toLp.symm, ?_⟩
      filter_upwards [(hf_lp k).coeFn_toLp] with ω hω
      rw [hω]
      exact hf_mem k ω
    have h_in_ce := hsub2 h_in_s
    filter_upwards [(hf_lp k).coeFn_toLp, h_in_ce.2] with ω hω hm
    rwa [← hω]
  filter_upwards [hall] with ω hω
  rw [hf_dense ω]
  exact (isClosedConvexNonempty_setCondExp (ℱ.le s)
    ((hF_ib1_mΩ t).lpSelections_nonempty le_rfl)
    (Eventually.of_forall fun ω' ↦ (hF_ccn t ω').2.2) ω).2.1.closure_subset_iff.mpr
    (Set.range_subset_iff.mpr hω)

/-- Remark 3.2(2): any $\mathbb{F}$-adapted closed-convex-valued $L^2$-integrably bounded
version $F = (F_t)_{t \ge 0}$ of the generalized set-valued stochastic integral
$F_t = \int_0^t G\,dB_\tau$ $P$-a.s. is a set-valued $\mathbb{F}$-submartingale. -/
theorem isSetValuedSubmartingale_setValuedItoIntegral [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {G : Set (ι → ℝ≥0 → Ω → H)}
    (hG_ne : G.Nonempty) (hG_int : ∀ Z ∈ G, ∀ i, HilbertBrownianIntegrable ℱ P (Z i))
    {F : ℝ≥0 → Ω → Set H}
    (hF_rand : ∀ t, IsRandomSet (ℱ t) (F t))
    (hF_ccn : ∀ t ω, SetValuedMap.IsClosedConvexNonempty (F t ω))
    (hF_ib : ∀ t, IsIntegrablyBounded (ℱ t) P 2 (F t))
    (hF_ae : ∀ t, F t =ᵐ[P] setValuedItoIntegral hB hc G t) :
    IsSetValuedSubmartingale F ℱ P :=
  isSetValuedSubmartingale_extSetValuedItoIntegral hB hc
    ((Set.singleton_nonempty (0 : H)).prod hG_ne)
    (by rintro ⟨x, Z⟩ ⟨_, hZ⟩; exact hG_int Z hZ) hF_rand hF_ccn hF_ib hF_ae

end SetValuedItoIntegral

end MeasureTheory
