module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.SkewSpectralGap

import PaperLib.Algebra.ContinuedFractions.BorelBernstein
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Kesten–Szüsz Exponential Mixing of Convergent Denominator Residue Classes

This module proves the Kesten–Szüsz exponential congruence mixing theorems for regular
continued-fraction convergent denominators modulo `v ≥ 2` with respect to Lebesgue probability
measure `volume.restrict (Set.Ico (0 : ℝ) 1)` on `[0, 1)`, building on:

- `PaperLib.Algebra.GeneralisedGaussKuzmin.ModuloState`: admissible residue pairs `G_v`
  (`admissibleModPairs v`), total cardinality `k(v)` (`admissibleModPairCard v`), marginal fiber
  multiplicities `m(u, v)` (`admissibleModFiberCard v u`), continuant permutations
  `continuantModStep v a`, and skew-product Gauss orbit cocycle `skewModStep`.
- `PaperLib.Algebra.GeneralisedGaussKuzmin.SkewProductBV`: the skew-product BV Markov operator
  `kestenMarkovCLM v`, joint expectation `kestenJointIntegral v`, and skew-product Koopman duality
  `kestenMarkovCLM_koopman_iterate`.
- `PaperLib.Algebra.GeneralisedGaussKuzmin.SkewSpectralGap`: the exponential BV spectral gap
  `kestenMarkovCLM_spectral_gap`.

## Main declarations

- `GenContFract.exists_kesten_szusz_congruence_mixing`: combined Kesten–Szüsz exponential joint
  and marginal congruence mixing and non-uniformity of marginal weights for every `v ≥ 2`.
- `GenContFract.exists_abs_measureReal_convDen_pair_mod_sub_le`: joint admissible-pair mixing
  `|ℙ(F ∩ {q_{m + p - 1} ≡ u₁, q_{m + p} ≡ u₂ (mod v)} ∩ E) - (1 / k(v)) ℙ(F) ℙ(E)| ≤
  C_v λ_v^p ℙ(F) ℙ(E)` for `F ∈ digitSigmaAlgebra m`, `E ∈ tailSigmaAlgebra (m + p + 1)`, and
  `m + p ≥ 1`.
- `GenContFract.exists_abs_measureReal_convDen_mod_sub_le`: marginal denominator-congruence mixing
  `|ℙ(F ∩ {q_{m + p} ≡ u (mod v)} ∩ E) - (m(u, v) / k(v)) ℙ(F) ℙ(E)| ≤ v C_v λ_v^p ℙ(F)`.
- `GenContFract.exists_abs_measureReal_convDen_mod_sub_le_rpow_sqrt`: stretched-exponential
  `λ_v ^ √p` marginal mixing corollary.
- `GenContFract.tendsto_measureReal_convDen_mod`,
  `GenContFract.exists_tendsto_measureReal_convDen_mod_ne_inv`: asymptotic marginal weights
  `lim_{p → ∞} ℙ(q_p ≡ u (mod v)) = m(u, v) / k(v)` and non-uniformity at `u = 1`.
-/

public section

open Filter Function MeasureTheory Set Topology
open PaperLib.Dynamics PaperLib.Analysis.BoundedVariation
open scoped ENNReal NNReal

namespace GenContFract

section KestenCongruenceMixing

private abbrev Ico01 := Set.Ico (0 : ℝ) 1

private abbrev BV01 := BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ

private lemma gaussMeasure_compl_Ico : gaussMeasure (Set.Ico (0 : ℝ) 1)ᶜ = 0 := by
  have hsub : (Set.Ico (0 : ℝ) 1)ᶜ ⊆ (Set.Icc (0 : ℝ) 1)ᶜ ∪ {1} := by
    intro x hx; by_cases hx1 : x = 1
    · exact Or.inr hx1
    · exact Or.inl fun hcc ↦ hx ⟨hcc.1, lt_of_le_of_ne hcc.2 hx1⟩
  exact measure_mono_null hsub
    (measure_union_null gaussMeasure_compl_Icc (gaussMeasure_singleton 1))

private lemma volume_ratCast_Ico_eq_zero :
    (volume.restrict (Set.Ico (0 : ℝ) 1)) (Set.range (Rat.cast : ℚ → ℝ)) = 0 := by
  rw [Measure.restrict_apply' measurableSet_Ico]
  exact measure_mono_null inter_subset_left ((countable_range _).measure_zero volume)

private lemma hasSum_measureReal_iUnion' {ι : Type*} [Countable ι] {μ : Measure ℝ}
    [IsFiniteMeasure μ] {s : ι → Set ℝ} (hdisj : Pairwise (Disjoint on s))
    (hmeas : ∀ i, MeasurableSet (s i)) :
    HasSum (fun i ↦ μ.real (s i)) (μ.real (⋃ i, s i)) := by
  have hU : μ (⋃ i, s i) = ∑' i, μ (s i) := measure_iUnion hdisj hmeas
  have hfin : (∑' i, μ (s i)) ≠ ⊤ := hU ▸ measure_ne_top μ _
  have hsum : Summable (fun i ↦ (μ (s i)).toNNReal) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp <| by
      simpa only [ENNReal.coe_toNNReal (measure_ne_top μ (s _))] using hfin
  have hreal_sum : Summable (fun i ↦ μ.real (s i)) := by
    simpa only [measureReal_def, ENNReal.toReal] using NNReal.summable_coe.mpr hsum
  rw [measureReal_def, hU, ENNReal.tsum_toReal_eq fun i ↦ measure_ne_top μ (s i)]
  exact hreal_sum.hasSum

private lemma digitSigmaAlgebra_eq_comap' (n : ℕ) :
    digitSigmaAlgebra n =
      MeasurableSpace.comap (fun x (i : Fin n) ↦ cfDigit x (i.1 + 1)) ⊤ := by
  have hpi : (⊤ : MeasurableSpace (Fin n → ℕ)) =
      ⨆ i : Fin n, MeasurableSpace.comap (Function.eval i) inferInstance := by
    refine le_antisymm ?_ le_top
    intro s _
    change MeasurableSet[MeasurableSpace.pi] s
    exact MeasurableSet.of_discrete
  rw [hpi, MeasurableSpace.comap_iSup, digitSigmaAlgebra_def]
  congr 1; ext i
  rw [MeasurableSpace.comap_comp]

private lemma measurableSet_digitSigmaAlgebra_iff' (n : ℕ) (A : Set ℝ) :
    MeasurableSet[digitSigmaAlgebra n] A ↔
      ∃ T : Set (Fin n → ℕ), A = ⋃ w ∈ T, digitAtom n w := by
  rw [digitSigmaAlgebra_eq_comap', MeasurableSpace.measurableSet_comap]
  constructor
  · rintro ⟨T, _, rfl⟩
    refine ⟨T, ?_⟩
    ext x
    simp only [mem_preimage, mem_iUnion, mem_digitAtom_iff, exists_prop]
    exact ⟨fun hx ↦ ⟨_, hx, fun _ ↦ rfl⟩, fun ⟨w, hwT, hw⟩ ↦ (funext hw) ▸ hwT⟩
  · rintro ⟨T, rfl⟩
    refine ⟨T, trivial, ?_⟩
    ext x
    simp only [mem_preimage, mem_iUnion, mem_digitAtom_iff, exists_prop]
    exact ⟨fun hx ↦ ⟨_, hx, fun _ ↦ rfl⟩, fun ⟨w, hwT, hw⟩ ↦ (funext hw) ▸ hwT⟩

private lemma isProbabilityMeasure_volume_Ico :
    IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  constructor
  rw [Measure.restrict_apply_univ, Real.volume_Ico, sub_zero, ENNReal.ofReal_one]

private noncomputable def lebesgueCylinderJacobian (a : ℕ → ℕ) (n : ℕ) (t : ℝ) : ℝ :=
  (1 + t) * (((cfDenSeq a n : ℝ) * ((cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) /
    ((cfDenSeq a n : ℝ) + t * (cfDenPrev a n : ℝ)) ^ 2)

private lemma lebesgueCylinderJacobian_bv_bound (a : ℕ → ℕ) (n : ℕ)
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) :
    ∃ W : BV01, (∀ x : Ico01, W x = lebesgueCylinderJacobian a n x.1) ∧ ‖W‖ ≤ 14 := by
  let q : ℝ := cfDenSeq a n
  let q' : ℝ := cfDenPrev a n
  have hq : 0 < q := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hq' : 0 ≤ q' := Nat.cast_nonneg _
  have hq_le : q' ≤ q := Nat.cast_le.mpr (cfDenPrev_le_cfDenSeq ha)
  have hfac_eq : ∀ t : ℝ, lebesgueCylinderJacobian a n t =
      ((1 + t) * (q + q') / (q + t * q')) * (q / (q + t * q')) := fun t ↦ by
    dsimp only [lebesgueCylinderJacobian, q, q']
    rw [sq, div_mul_div_comm]; ring
  let f₁ : ℝ → ℝ := fun t ↦ (1 + t) * (q + q') / (q + t * q')
  let f₂ : ℝ → ℝ := fun t ↦ q / (q + t * q')
  have hf₁_lip : LipschitzOnWith 2 f₁ (Icc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hdx : 0 < q + x * q' := add_pos_of_pos_of_nonneg hq (mul_nonneg hx.1 hq')
    have hdy : 0 < q + y * q' := add_pos_of_pos_of_nonneg hq (mul_nonneg hy.1 hq')
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
    have hsub : f₁ x - f₁ y =
        ((q + q') * (q - q') * (x - y)) / ((q + x * q') * (q + y * q')) := by
      dsimp only [f₁]; rw [div_sub_div _ _ hdx.ne' hdy.ne']; congr 1; ring
    rw [hsub, abs_div, abs_mul, abs_mul, abs_of_nonneg (add_nonneg hq.le hq'),
      abs_of_nonneg (sub_nonneg.mpr hq_le), abs_of_pos (mul_pos hdx hdy)]
    have hden_ge : q * q ≤ (q + x * q') * (q + y * q') := by
      nlinarith [mul_nonneg hx.1 hq', mul_nonneg hy.1 hq']
    have hnum_le : (q + q') * (q - q') ≤ 2 * (q * q) := by nlinarith
    calc ((q + q') * (q - q') * |x - y|) / ((q + x * q') * (q + y * q'))
        ≤ ((q + q') * (q - q') * |x - y|) / (q * q) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg (add_nonneg hq.le hq') (sub_nonneg.mpr hq_le)) (abs_nonneg _))
            (mul_pos hq hq) hden_ge
      _ ≤ (2 * (q * q) * |x - y|) / (q * q) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum_le (abs_nonneg _))
            (mul_pos hq hq).le
      _ = 2 * |x - y| := by field_simp [hq.ne']
  have hf₁_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |f₁ x| ≤ 4 := fun x hx ↦ by
    have hdx : 0 < q + x * q' := add_pos_of_pos_of_nonneg hq (mul_nonneg hx.1 hq')
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (by linarith [hx.1]) (add_nonneg hq.le hq')) hdx.le),
      div_le_iff₀ hdx]
    have h1x : 1 + x ≤ 2 := by linarith [hx.2]
    have hqq' : q + q' ≤ 2 * q := by linarith
    have hnum : (1 + x) * (q + q') ≤ 4 * q := by nlinarith
    have hden : q ≤ q + x * q' := le_add_of_nonneg_right (mul_nonneg hx.1 hq')
    linarith
  have hf₂_lip : LipschitzOnWith 1 f₂ (Icc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hdx : 0 < q + x * q' := add_pos_of_pos_of_nonneg hq (mul_nonneg hx.1 hq')
    have hdy : 0 < q + y * q' := add_pos_of_pos_of_nonneg hq (mul_nonneg hy.1 hq')
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    have hsub : f₂ x - f₂ y = (q * q' * (y - x)) / ((q + x * q') * (q + y * q')) := by
      dsimp only [f₂]; rw [div_sub_div _ _ hdx.ne' hdy.ne']; congr 1; ring
    rw [hsub, abs_div, abs_mul, abs_mul, abs_of_pos hq, abs_of_nonneg hq',
      abs_of_pos (mul_pos hdx hdy), abs_sub_comm]
    have hden_ge : q * q ≤ (q + x * q') * (q + y * q') := by
      nlinarith [mul_nonneg hx.1 hq', mul_nonneg hy.1 hq']
    calc (q * q' * |x - y|) / ((q + x * q') * (q + y * q'))
        ≤ (q * q' * |x - y|) / (q * q) :=
          div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hq.le hq') (abs_nonneg _))
            (mul_pos hq hq) hden_ge
      _ = (q' / q) * |x - y| := by field_simp [hq.ne']
      _ ≤ 1 * |x - y| := mul_le_mul_of_nonneg_right ((div_le_one hq).mpr hq_le) (abs_nonneg _)
      _ = |x - y| := one_mul _
  have hf₂_bdd : ∀ x ∈ Icc (0 : ℝ) 1, |f₂ x| ≤ 1 := fun x hx ↦ by
    have hdx : 0 < q + x * q' := add_pos_of_pos_of_nonneg hq (mul_nonneg hx.1 hq')
    rw [abs_of_pos (div_pos hq hdx), div_le_one hdx]; linarith [mul_nonneg hx.1 hq']
  have hlip : LipschitzOnWith 6 (lebesgueCylinderJacobian a n) (Icc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [hfac_eq x, hfac_eq y, Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
    have hf₁_d := hf₁_lip.dist_le_mul x hx y hy
    have hf₂_d := hf₂_lip.dist_le_mul x hx y hy
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat] at hf₁_d
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hf₂_d
    have hsplit : f₁ x * f₂ x - f₁ y * f₂ y = f₁ x * (f₂ x - f₂ y) + (f₁ x - f₁ y) * f₂ y := by
      ring
    calc |f₁ x * f₂ x - f₁ y * f₂ y|
        ≤ |f₁ x * (f₂ x - f₂ y)| + |(f₁ x - f₁ y) * f₂ y| := by rw [hsplit]; exact abs_add_le _ _
      _ = |f₁ x| * |f₂ x - f₂ y| + |f₁ x - f₁ y| * |f₂ y| := by rw [abs_mul, abs_mul]
      _ ≤ 4 * |x - y| + (2 * |x - y|) * 1 :=
          add_le_add (mul_le_mul (hf₁_bdd x hx) hf₂_d (abs_nonneg _) (by positivity))
            (mul_le_mul hf₁_d (hf₂_bdd y hy) (abs_nonneg _) (by positivity))
      _ = 6 * |x - y| := by ring
  have hbdd : ∀ x ∈ Icc (0 : ℝ) 1, |lebesgueCylinderJacobian a n x| ≤ 4 := fun x hx ↦ by
    rw [hfac_eq x, abs_mul]
    exact (mul_le_mul (hf₁_bdd x hx) (hf₂_bdd x hx) (abs_nonneg _) (by norm_num)).trans_eq
      (mul_one 4)
  have hIco : eVariationOn (fun x : Ico01 ↦ lebesgueCylinderJacobian a n x.1) univ ≤
      ENNReal.ofReal 6 := by
    rw [eVariationOn_subtype_eq]
    have h1 : eVariationOn (lebesgueCylinderJacobian a n) (Ico (0 : ℝ) 1) ≤
        eVariationOn (lebesgueCylinderJacobian a n) (Icc (0 : ℝ) 1) :=
      eVariationOn.mono (lebesgueCylinderJacobian a n) Ico_subset_Icc_self
    have h2 : eVariationOn (lebesgueCylinderJacobian a n) (Icc (0 : ℝ) 1) ≤ ENNReal.ofReal 6 := by
      have hcomp := hlip.comp_eVariationOn_le (mapsTo_id (Icc (0 : ℝ) 1))
      have hid : eVariationOn id (Icc (0 : ℝ) 1) = 1 := by
        have h0 := (monotoneOn_id (s := Icc (0 : ℝ) 1)).eVariationOn_eq
          ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        simpa only [inter_self, id_eq, sub_zero, ENNReal.ofReal_one] using h0
      rw [Function.comp_id, hid, mul_one] at hcomp
      exact hcomp.trans_eq (by norm_num)
    exact h1.trans h2
  have hbv_Ico : BoundedVariationOn (fun x : Ico01 ↦ lebesgueCylinderJacobian a n x.1) univ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hIco
  let W : BV01 := ⟨fun x ↦ lebesgueCylinderJacobian a n x.1, hbv_Ico⟩
  refine ⟨W, fun _ ↦ rfl, ?_⟩
  have hsup : W.supNorm ≤ 4 :=
    (BoundedVariationFun.supNorm_le_iff (by norm_num)).mpr fun x ↦ by
      simpa only [Real.norm_eq_abs, W, BoundedVariationFun.mk_apply] using
        hbdd x.1 (Ico_subset_Icc_self x.2)
  have hvar : W.variation ≤ 6 := by
    rw [BoundedVariationFun.variation_def]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hIco
  rw [W.norm_def]
  linarith

private lemma kesten_cylinder_pair_mixing {v : ℕ} (hv : 2 ≤ v)
    {C_sg θ : ℝ} (hC_sg : 0 < C_sg) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hspec : ∀ (W : {p : Fin v × Fin v // p ∈ admissibleModPairs v} → BV01) (p : ℕ),
      ‖(kestenMarkovCLM v ^ p) W - kestenJointIntegral v W • kestenUnitFamily v‖ ≤
        C_sg * θ ^ p * ‖W‖) :
    let P := volume.restrict (Set.Ico (0 : ℝ) 1)
    ∃ C_cyl > 0, ∀ (m p : ℕ) (a : ℕ → ℕ), (∀ j, 1 ≤ j → j ≤ m → 1 ≤ a j) →
      ∀ (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}) {B : Set ℝ}, MeasurableSet B →
      |P.real (cylinder a m ∩ {x | convDenModPair hv x (m + p) = g} ∩ gaussMap^[m + p] ⁻¹' B) -
          (1 / (admissibleModPairCard v : ℝ)) * P.real (cylinder a m) * gaussMeasure.real B| ≤
        C_cyl * θ ^ p * P.real (cylinder a m) * gaussMeasure.real B := by
  intro P
  let ν := Dynamics.restrictIcoMeasure gaussMeasure
  have : IsProbabilityMeasure ν :=
    Dynamics.isProbabilityMeasure_restrictIcoMeasure gaussMeasure_compl_Ico
  let G := {p : Fin v × Fin v // p ∈ admissibleModPairs v}
  have hk_pos : (0 : ℝ) < admissibleModPairCard v := Nat.cast_pos.mpr (admissibleModPairCard_pos hv)
  refine ⟨28 * (admissibleModPairCard v : ℝ) * C_sg, by positivity, fun m p a ha g B hB ↦ ?_⟩
  have hvol_eq : P.real (cylinder a m) = volume.real (cylinder a m) := by
    have hIco_sub : openCylinder a m ⊆ Ico (0 : ℝ) 1 := fun x hx ↦
      Ioo_subset_Ico_self (openCylinder_subset_Ioo_zero_one ha hx)
    have hae_cyl : (cylinder a m : Set ℝ) =ᵐ[volume] openCylinder a m := by
      rw [cylinder_def, openCylinder_def]
      split_ifs <;> [exact Ioo_ae_eq_Ico.symm; exact Ioo_ae_eq_Ioc.symm]
    rw [measureReal_def, measureReal_def, Measure.restrict_apply' measurableSet_Ico]
    exact congrArg ENNReal.toReal <| (measure_congr (hae_cyl.inter EventuallyEqSet.rfl)).trans <|
      (congrArg volume (inter_eq_left.mpr hIco_sub)).trans (measure_congr hae_cyl.symm)
  have hvol_pos : 0 < P.real (cylinder a m) := by
    rw [hvol_eq, measureReal_def, volume_cylinder ha, ENNReal.toReal_ofReal (by positivity)]
    have hq : (0 : ℝ) < cfDenSeq a m := Nat.cast_pos.mpr (cfDenSeq_pos ha)
    have hqp : (0 : ℝ) ≤ cfDenPrev a m := Nat.cast_nonneg _
    positivity
  obtain ⟨w_jac, hw_eq, hw_norm⟩ := lebesgueCylinderJacobian_bv_bound a m ha
  let g₀ : G := (List.range m).foldl
    (fun s i ↦ continuantModStep v (a (i + 1) : ℤ) s)
    (convDenModPair hv 0 0)
  have hfold_g₀ : ∀ t : ℝ, t ∈ Ioo (0 : ℝ) 1 →
      convDenModPair hv (cylinderParamEval a m t) m = g₀ := by
    intro t ht
    have hdig : ∀ k, 1 ≤ k → k ≤ m → cfDigit (cylinderParamEval a m t) k = a k :=
      (cfDigit_eq_of_cylinderParamEval ha ht.1.le ht.2 (Or.inr (Or.inl ht.1))).2
    have hmem : cylinderParamEval a m t ∈ Ico (0 : ℝ) 1 :=
      Ioo_subset_Ico_self (openCylinder_subset_Ioo_zero_one ha
        ((openCylinder_eq_image ha).symm ▸ mem_image_of_mem _ ht))
    have hpref : ∀ r ≤ m, convDenModPair hv (cylinderParamEval a m t) r =
        (List.range r).foldl (fun s i ↦ continuantModStep v (a (i + 1) : ℤ) s)
          (convDenModPair hv 0 0) := by
      intro r hr; induction r with
      | zero => apply Subtype.ext; simp [convDenModPair_zero]
      | succ r ih =>
        rw [convDenModPair_succ hv hmem r, ih (Nat.le_of_succ_le hr),
          hdig (r + 1) (by omega) hr, List.range_succ, List.foldl_append, List.foldl_cons,
          List.foldl_nil]
    exact hpref m le_rfl
  let W_cyl : G → BV01 := fun h ↦ if h = g₀ then w_jac else 0
  have hW_cyl_norm : ‖W_cyl‖ ≤ 14 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro h; dsimp only [W_cyl]; split_ifs
    · exact hw_norm
    · rw [norm_zero]; norm_num
  have hmain_Ioo : ∀ (q : ℕ) (g' : G) {B' : Set ℝ} (hB' : MeasurableSet B'),
      P.real (cylinder a m ∩ {x | convDenModPair hv x (m + q) = g'} ∩ gaussMap^[m + q] ⁻¹' B') =
        P.real (cylinder a m) * (genGaussNormConst 1)⁻¹ *
          ∫ y in B', extIccGauss ((kestenMarkovCLM v ^ q) W_cyl g') y ∂gaussMeasure := by
    intro q g' B' hB'
    let E_set : Set ℝ := {x | convDenModPair hv x (m + q) = g'} ∩ gaussMap^[m + q] ⁻¹' B'
    have hmeas_E : MeasurableSet E_set :=
      ((measurableSet_singleton g').preimage (measurable_convDenModPair hv (m + q))).inter
        (hB'.preimage (measurable_gaussMap.iterate (m + q)))
    have hae_cyl : (cylinder a m : Set ℝ) =ᵐ[volume] openCylinder a m := by
      rw [cylinder_def, openCylinder_def]
      split_ifs <;> [exact Ioo_ae_eq_Ico.symm; exact Ioo_ae_eq_Ioc.symm]
    have hP_eq :
        P.real (cylinder a m ∩ {x | convDenModPair hv x (m + q) = g'} ∩ gaussMap^[m + q] ⁻¹' B') =
          ∫ y in openCylinder a m, E_set.indicator (fun _ ↦ (1 : ℝ)) y := by
      have hsub_open : openCylinder a m ∩ E_set ⊆ Ico (0 : ℝ) 1 :=
        inter_subset_left.trans fun x hx ↦
          Ioo_subset_Ico_self (openCylinder_subset_Ioo_zero_one ha hx)
      have hae_inter : (cylinder a m ∩ E_set : Set ℝ) =ᵐ[volume] openCylinder a m ∩ E_set :=
        hae_cyl.inter EventuallyEqSet.rfl
      have hvol_eq1 : P.real (cylinder a m ∩ E_set) = volume.real (openCylinder a m ∩ E_set) := by
        rw [measureReal_def, measureReal_def, Measure.restrict_apply' measurableSet_Ico]
        exact congrArg ENNReal.toReal <|
          (measure_congr (hae_inter.inter EventuallyEqSet.rfl)).trans <|
          congrArg volume (inter_eq_left.mpr hsub_open)
      rw [inter_assoc, hvol_eq1, setIntegral_indicator hmeas_E, setIntegral_const, smul_eq_mul,
        mul_one]
    have himg : openCylinder a m = cylinderParamEval a m '' Ioo 0 1 := openCylinder_eq_image ha
    have hinj : InjOn (cylinderParamEval a m) (Ioo (0 : ℝ) 1) :=
      (injOn_cylinderParamEval ha).mono fun _ hx ↦ hx.1.le
    have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (cylinderParamEval a m)
        ((-1 : ℝ) ^ m / ((cfDenSeq a m : ℝ) + t * (cfDenPrev a m : ℝ)) ^ 2) (Ioo 0 1) t := by
      intro t ht
      have hq : (0 : ℝ) < cfDenSeq a m := Nat.cast_pos.mpr (cfDenSeq_pos ha)
      have hq' : (0 : ℝ) ≤ cfDenPrev a m := Nat.cast_nonneg _
      have hden : (cfDenSeq a m : ℝ) + t * cfDenPrev a m ≠ 0 :=
        (add_pos_of_pos_of_nonneg hq (mul_nonneg ht.1.le hq')).ne'
      have hnum_d : HasDerivAt (fun s : ℝ ↦ (cfNumSeqInt 0 a m : ℝ) + s * cfNumZeroPrev a m)
          (cfNumZeroPrev a m : ℝ) t := by
        simpa only [one_mul] using
          ((hasDerivAt_id' t).mul_const (cfNumZeroPrev a m : ℝ)).const_add (cfNumSeqInt 0 a m : ℝ)
      have hden_d : HasDerivAt (fun s : ℝ ↦ (cfDenSeq a m : ℝ) + s * cfDenPrev a m)
          (cfDenPrev a m : ℝ) t := by
        simpa only [one_mul] using
          ((hasDerivAt_id' t).mul_const (cfDenPrev a m : ℝ)).const_add (cfDenSeq a m : ℝ)
      have hdiv := hnum_d.div hden_d hden
      have hcas : (cfNumZeroPrev a m : ℝ) * ((cfDenSeq a m : ℝ) + t * cfDenPrev a m) -
          ((cfNumSeqInt 0 a m : ℝ) + t * cfNumZeroPrev a m) * cfDenPrev a m = (-1 : ℝ) ^ m := by
        have hc : (cfNumZeroPrev a m : ℝ) * cfDenSeq a m -
            (cfNumSeqInt 0 a m : ℝ) * cfDenPrev a m = (-1 : ℝ) ^ m := by
          exact_mod_cast cfNumZeroPrev_mul_cfDenSeq_sub a m
        linear_combination hc
      have hfun : cylinderParamEval a m = fun s : ℝ ↦
          ((cfNumSeqInt 0 a m : ℝ) + s * cfNumZeroPrev a m) /
            ((cfDenSeq a m : ℝ) + s * cfDenPrev a m) :=
        funext (cylinderParamEval_def a m)
      rw [hfun]; convert hdiv.hasDerivWithinAt using 1; rw [hcas]
    have h_eq_koop :
        (∫ t in Ioo (0 : ℝ) 1,
            |(-1 : ℝ) ^ m / ((cfDenSeq a m : ℝ) + t * (cfDenPrev a m : ℝ)) ^ 2| •
              E_set.indicator (fun _ ↦ (1 : ℝ)) (cylinderParamEval a m t)) =
          P.real (cylinder a m) * (genGaussNormConst 1)⁻¹ *
            ∑ h : G, ∫ t, extIccGauss (W_cyl h) t *
              (if skewModStep hv q h t = g' then B'.indicator (fun _ ↦ (1 : ℝ)) (gaussMap^[q] t)
               else 0)
              ∂gaussMeasure := by
      have hvol_cyl : P.real (cylinder a m) =
          1 / ((cfDenSeq a m : ℝ) * ((cfDenSeq a m : ℝ) + (cfDenPrev a m : ℝ))) := by
        rw [hvol_eq, measureReal_def, volume_cylinder ha, ENNReal.toReal_ofReal (by positivity)]
      have hsum_single :
          ∑ h : G, ∫ t, extIccGauss (W_cyl h) t *
              (if skewModStep hv q h t = g' then B'.indicator (fun _ ↦ (1 : ℝ)) (gaussMap^[q] t)
               else 0)
              ∂gaussMeasure =
            ∫ t, extIccGauss w_jac t *
              (if skewModStep hv q g₀ t = g' then B'.indicator (fun _ ↦ (1 : ℝ)) (gaussMap^[q] t)
               else 0)
              ∂gaussMeasure := by
        rw [Finset.sum_eq_single g₀]
        · dsimp only [W_cyl]; rw [ite_eq_left rfl]
        · intro h _ hne; dsimp only [W_cyl]; rw [ite_eq_right hne]
          simp only [show extIccGauss (0 : BV01) = fun _ ↦ 0 from by
            ext z; by_cases hz : z ∈ Icc (0 : ℝ) 1
            · rw [show (0 : BV01) = BoundedVariationFun.const 0 from rfl, extIccGauss_const 0 hz]
            · rw [extIccGauss_of_notMem_Icc _ hz], zero_mul, integral_zero]
        · intro hg₀; exact absurd (Finset.mem_univ g₀) hg₀
      rw [hsum_single, integral_gaussMeasure_real, ← setIntegral_congr_set Ioo_ae_eq_Icc,
        mul_assoc, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hmem : cylinderParamEval a m t ∈ Ico (0 : ℝ) 1 :=
        Ioo_subset_Ico_self (openCylinder_subset_Ioo_zero_one ha
          ((openCylinder_eq_image ha).symm ▸ mem_image_of_mem _ ht))
      have hmap_m : gaussMap^[m] (cylinderParamEval a m t) = t :=
        (cfDigit_eq_of_cylinderParamEval ha ht.1.le ht.2 (Or.inr (Or.inl ht.1))).1
      have hmap_mq : gaussMap^[m + q] (cylinderParamEval a m t) = gaussMap^[q] t := by
        rw [Nat.add_comm m q, Function.iterate_add_apply, hmap_m]
      have hstate_mq : convDenModPair hv (cylinderParamEval a m t) (m + q) =
          skewModStep hv q g₀ t := by
        have h1 := skewModStep_convDenModPair hv hmem m q
        rw [hfold_g₀ t ht, hmap_m] at h1
        exact h1.symm
      have hq : (0 : ℝ) < cfDenSeq a m := Nat.cast_pos.mpr (cfDenSeq_pos ha)
      have hqp : (0 : ℝ) ≤ cfDenPrev a m := Nat.cast_nonneg _
      have hden_pos : 0 < (cfDenSeq a m : ℝ) + t * (cfDenPrev a m : ℝ) :=
        add_pos_of_pos_of_nonneg hq (mul_nonneg ht.1.le hqp)
      have habs : |(-1 : ℝ) ^ m / ((cfDenSeq a m : ℝ) + t * (cfDenPrev a m : ℝ)) ^ 2| =
          1 / ((cfDenSeq a m : ℝ) + t * (cfDenPrev a m : ℝ)) ^ 2 := by
        rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (sq_pos_of_pos hden_pos)]
      have hpt_eq : extIccGauss w_jac t = lebesgueCylinderJacobian a m t := by
        rw [extIccGauss_of_mem_Ico _ (Ioo_subset_Ico_self ht), hw_eq ⟨t, Ioo_subset_Ico_self ht⟩]
      have hdens_t : gaussDensity t = genGaussNormConst 1 * (1 + t)⁻¹ := by
        rw [gaussDensity_def, genGaussDensity_def, div_eq_mul_inv]
      have hind_eq : E_set.indicator (fun _ ↦ (1 : ℝ)) (cylinderParamEval a m t) =
          if skewModStep hv q g₀ t = g' then B'.indicator (fun _ ↦ (1 : ℝ)) (gaussMap^[q] t)
          else 0 := by
        by_cases hs : skewModStep hv q g₀ t = g'
        · rw [ite_eq_left hs]
          by_cases hb : gaussMap^[q] t ∈ B'
          · have hmemE : cylinderParamEval a m t ∈ E_set := by
              change convDenModPair hv (cylinderParamEval a m t) (m + q) = g' ∧
                gaussMap^[m + q] (cylinderParamEval a m t) ∈ B'
              rw [hstate_mq, hmap_mq]; exact ⟨hs, hb⟩
            rw [Set.indicator_of_mem hmemE, Set.indicator_of_mem hb]
          · have hnmemE : cylinderParamEval a m t ∉ E_set := fun h ↦ by
              have h2 : gaussMap^[m + q] (cylinderParamEval a m t) ∈ B' := h.2
              rw [hmap_mq] at h2; exact hb h2
            rw [Set.indicator_of_notMem hnmemE, Set.indicator_of_notMem hb]
        · rw [ite_eq_right hs]
          have hnmemE : cylinderParamEval a m t ∉ E_set := fun h ↦ by
            have h1 : convDenModPair hv (cylinderParamEval a m t) (m + q) = g' := h.1
            rw [hstate_mq] at h1; exact hs h1
          rw [Set.indicator_of_notMem hnmemE]
      rw [smul_eq_mul, habs, hind_eq, hpt_eq, hdens_t, hvol_cyl, lebesgueCylinderJacobian]
      have h1t : 0 < 1 + t := by linarith [ht.1]
      have hqqp : (cfDenSeq a m : ℝ) + (cfDenPrev a m : ℝ) ≠ 0 :=
        (add_pos_of_pos_of_nonneg hq hqp).ne'
      have hnc : genGaussNormConst 1 ≠ 0 := (genGaussNormConst_pos zero_lt_one).ne'
      by_cases hcond : (if skewModStep hv q g₀ t = g' then
          B'.indicator (fun _ ↦ (1 : ℝ)) (gaussMap^[q] t) else 0) = 0
      · rw [hcond]; ring
      · field_simp [hden_pos.ne', h1t.ne', hq.ne', hqqp, hnc]
    have hkoop := kestenMarkovCLM_koopman_iterate hv q W_cyl (φ := fun h y ↦
        if h = g' then B'.indicator (fun _ ↦ (1 : ℝ)) y else 0)
      (fun h ↦ by
        by_cases hh : h = g'
        · simp only [hh, ↓reduceIte]; exact measurable_const.indicator hB'
        · simp only [hh, ↓reduceIte]; exact measurable_const)
      ⟨1, fun h y _ ↦ by
        split_ifs
        · simp only [Set.indicator]; split_ifs <;> norm_num
        · norm_num⟩
    have hR_collapse :
        (∑ h : G, ∫ x, extIccGauss ((kestenMarkovCLM v ^ q) W_cyl h) x *
            (if h = g' then B'.indicator (fun _ ↦ (1 : ℝ)) x else 0) ∂gaussMeasure) =
          ∫ y in B', extIccGauss ((kestenMarkovCLM v ^ q) W_cyl g') y ∂gaussMeasure := by
      rw [Finset.sum_eq_single g']
      · simp only [↓reduceIte]
        rw [← integral_indicator hB']
        congr 1; ext x; by_cases hx : x ∈ B' <;> simp [Set.indicator, hx]
      · intro h _ hne; simp only [ite_eq_right hne, mul_zero, integral_zero]
      · intro hg'; exact absurd (Finset.mem_univ g') hg'
    rw [hP_eq, himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
      h_eq_koop, hkoop, hR_collapse]
  have hI_cyl : kestenJointIntegral v W_cyl =
      genGaussNormConst 1 * (admissibleModPairCard v : ℝ)⁻¹ := by
    have h0_sum : ∑ g' : G,
        P.real (cylinder a m ∩ {x | convDenModPair hv x (m + 0) = g'} ∩ gaussMap^[m + 0] ⁻¹' univ) =
        P.real (cylinder a m) := by
      have hpart : (⋃ g' : G, cylinder a m ∩ {x | convDenModPair hv x (m + 0) = g'} ∩
            gaussMap^[m + 0] ⁻¹' univ) = cylinder a m := by
        ext x; simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, preimage_univ, inter_univ]
        exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨convDenModPair hv x (m + 0), hx, rfl⟩⟩
      have hdisj : Pairwise (Disjoint on fun g' : G ↦
          cylinder a m ∩ {x | convDenModPair hv x (m + 0) = g'} ∩ gaussMap^[m + 0] ⁻¹' univ) := by
        intro g₁ g₂ hne; rw [Function.onFun, Set.disjoint_left]
        intro x ⟨⟨_, h1⟩, _⟩ ⟨⟨_, h2⟩, _⟩; exact hne (h1.symm.trans h2)
      have hmeas : ∀ g' : G, MeasurableSet
          (cylinder a m ∩ {x | convDenModPair hv x (m + 0) = g'} ∩ gaussMap^[m + 0] ⁻¹' univ) :=
        fun g' ↦ ((measurableSet_cylinder a m).inter
          ((measurableSet_singleton g').preimage
            (measurable_convDenModPair hv (m + 0)))).inter MeasurableSet.univ
      exact (measureReal_iUnion_fintype hdisj hmeas).symm.trans (congrArg P.real hpart)
    have hsum_eq := Finset.sum_congr rfl fun g' (_ : g' ∈ Finset.univ) ↦
      hmain_Ioo 0 g' MeasurableSet.univ
    rw [h0_sum, ← Finset.mul_sum] at hsum_eq
    have hI_eq : (∑ g' : G, ∫ y in (univ : Set ℝ),
          extIccGauss ((kestenMarkovCLM v ^ 0) W_cyl g') y ∂gaussMeasure) =
        (admissibleModPairCard v : ℝ) * kestenJointIntegral v W_cyl := by
      have hlift : Measure.map Subtype.val ν = gaussMeasure :=
        Dynamics.liftIcoMeasure_restrictIcoMeasure gaussMeasure_compl_Ico
      have hmap : ∀ g' : G, ∫ y in (univ : Set ℝ),
            extIccGauss ((kestenMarkovCLM v ^ 0) W_cyl g') y ∂gaussMeasure = ∫ x, W_cyl g' x ∂ν :=
        fun g' ↦ by
          rw [setIntegral_univ, pow_zero, one_apply_eq_self]
          conv_lhs => rw [← hlift]
          rw [integral_map measurable_subtype_coe.aemeasurable
            (by rw [hlift]; exact (measurable_extIccGauss _).aestronglyMeasurable)]
          exact integral_congr_ae (ae_of_all _ fun x ↦ extIccGauss_of_mem_Ico _ x.2)
      rw [Finset.sum_congr rfl fun g' _ ↦ hmap g', kestenJointIntegral_def,
        ← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul]
    rw [hI_eq, mul_assoc] at hsum_eq
    have h1 : P.real (cylinder a m) * 1 =
        P.real (cylinder a m) * ((genGaussNormConst 1)⁻¹ *
          ((admissibleModPairCard v : ℝ) * kestenJointIntegral v W_cyl)) := by
      rw [mul_one]; exact hsum_eq
    have h2 : 1 = (genGaussNormConst 1)⁻¹ *
        ((admissibleModPairCard v : ℝ) * kestenJointIntegral v W_cyl) :=
      mul_left_cancel₀ hvol_pos.ne' h1
    have hnc : genGaussNormConst 1 ≠ 0 := (genGaussNormConst_pos zero_lt_one).ne'
    have h3 : (admissibleModPairCard v : ℝ) * kestenJointIntegral v W_cyl =
        genGaussNormConst 1 := by
      have := congrArg (genGaussNormConst 1 * ·) h2
      rw [mul_one, ← mul_assoc, mul_inv_cancel₀ hnc, one_mul] at this
      exact this.symm
    have h4 := congrArg ((admissibleModPairCard v : ℝ)⁻¹ * ·) h3
    rw [← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul, mul_comm] at h4
    exact h4
  have hmain_p := hmain_Ioo p g hB
  have heq_const_int :
      (1 / (admissibleModPairCard v : ℝ)) * P.real (cylinder a m) * gaussMeasure.real B =
        P.real (cylinder a m) * (genGaussNormConst 1)⁻¹ *
          ∫ y in B, extIccGauss ((kestenJointIntegral v W_cyl • kestenUnitFamily v) g) y
            ∂gaussMeasure := by
    rw [hI_cyl]
    have hg_const : ∀ y ∈ Icc (0 : ℝ) 1,
        extIccGauss (((genGaussNormConst 1 * (admissibleModPairCard v : ℝ)⁻¹) •
          kestenUnitFamily v) g) y =
          genGaussNormConst 1 * (admissibleModPairCard v : ℝ)⁻¹ := fun y hy ↦ by
      rw [Pi.smul_apply, kestenUnitFamily_def, extIccGauss_smul, extIccGauss_const 1 hy, mul_one]
    have hcongr : ∫ y in B,
          extIccGauss (((genGaussNormConst 1 * (admissibleModPairCard v : ℝ)⁻¹) •
            kestenUnitFamily v) g) y ∂gaussMeasure =
        (genGaussNormConst 1 * (admissibleModPairCard v : ℝ)⁻¹) * gaussMeasure.real B := by
      have hae : ∀ᵐ y ∂(gaussMeasure.restrict B), y ∈ Icc (0 : ℝ) 1 := by
        rw [ae_restrict_iff' hB]
        filter_upwards [ae_iff.mpr gaussMeasure_compl_Icc] with y hy _
        exact hy
      calc ∫ y in B, extIccGauss (((genGaussNormConst 1 * (admissibleModPairCard v : ℝ)⁻¹) •
              kestenUnitFamily v) g) y ∂gaussMeasure
          = ∫ _ in B, (genGaussNormConst 1 * (admissibleModPairCard v : ℝ)⁻¹) ∂gaussMeasure :=
            integral_congr_ae (hae.mono fun y hy ↦ hg_const y hy)
        _ = (genGaussNormConst 1 * (admissibleModPairCard v : ℝ)⁻¹) * gaussMeasure.real B := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hcongr]
    have hnc : genGaussNormConst 1 ≠ 0 := (genGaussNormConst_pos zero_lt_one).ne'
    field_simp [hnc, hk_pos.ne']
  set R_bv : BV01 :=
    ((kestenMarkovCLM v ^ p) W_cyl - kestenJointIntegral v W_cyl • kestenUnitFamily v) g
  have hR_norm : ‖R_bv‖ ≤ C_sg * θ ^ p * 14 := by
    have h1 := (norm_le_pi_norm ((kestenMarkovCLM v ^ p) W_cyl -
      kestenJointIntegral v W_cyl • kestenUnitFamily v) g).trans (hspec W_cyl p)
    exact h1.trans (mul_le_mul_of_nonneg_left hW_cyl_norm (by positivity [hC_sg.le, hθ.1.le]))
  have hdiff :
      P.real (cylinder a m ∩ {x | convDenModPair hv x (m + p) = g} ∩ gaussMap^[m + p] ⁻¹' B) -
          (1 / (admissibleModPairCard v : ℝ)) * P.real (cylinder a m) * gaussMeasure.real B =
        P.real (cylinder a m) * (genGaussNormConst 1)⁻¹ *
          ∫ y in B, extIccGauss R_bv y ∂gaussMeasure := by
    rw [hmain_p, heq_const_int, ← mul_sub, ← integral_sub]
    · congr 1
      refine setIntegral_congr_fun hB fun y _ ↦ ?_
      have hadd : (kestenMarkovCLM v ^ p) W_cyl g =
          R_bv + (kestenJointIntegral v W_cyl • kestenUnitFamily v) g := by
        dsimp only [R_bv]; rw [Pi.sub_apply, sub_add_cancel]
      rw [hadd, extIccGauss_add, add_sub_cancel_right]
    · exact (Integrable.of_bound ((measurable_extIccGauss _).aestronglyMeasurable)
        ‖(kestenMarkovCLM v ^ p) W_cyl g‖ (ae_of_all _ fun y ↦ by
          simpa only [Real.norm_eq_abs] using
            (abs_extIccGauss_le_supNorm _ y).trans
              (BoundedVariationFun.supNorm_le_norm _))).integrableOn
    · exact (Integrable.of_bound ((measurable_extIccGauss _).aestronglyMeasurable)
        ‖(kestenJointIntegral v W_cyl • kestenUnitFamily v) g‖ (ae_of_all _ fun y ↦ by
          simpa only [Real.norm_eq_abs] using
            (abs_extIccGauss_le_supNorm _ y).trans
              (BoundedVariationFun.supNorm_le_norm _))).integrableOn
  have hB_int : |∫ y in B, extIccGauss R_bv y ∂gaussMeasure| ≤ ‖R_bv‖ * gaussMeasure.real B := by
    have h1 : |∫ y in B, extIccGauss R_bv y ∂gaussMeasure| ≤
        ∫ _ in B, ‖R_bv‖ ∂gaussMeasure := by
      refine abs_integral_le_integral_abs.trans (setIntegral_mono_on ?_ ?_ hB fun y _ ↦ ?_)
      · exact (Integrable.of_bound ((measurable_extIccGauss R_bv).aestronglyMeasurable)
          ‖R_bv‖ (ae_of_all _ fun y ↦ by
            simpa only [Real.norm_eq_abs] using
              (abs_extIccGauss_le_supNorm _ y).trans R_bv.supNorm_le_norm)).abs.integrableOn
      · exact (integrable_const ‖R_bv‖).integrableOn
      · exact (abs_extIccGauss_le_supNorm R_bv y).trans R_bv.supNorm_le_norm
    simpa only [setIntegral_const, smul_eq_mul, mul_comm] using h1
  rw [hdiff, abs_mul, abs_mul, abs_of_nonneg hvol_pos.le,
    abs_of_nonneg (inv_nonneg.mpr (genGaussNormConst_pos zero_lt_one).le)]
  have hnc_pos : 0 < genGaussNormConst 1 := genGaussNormConst_pos zero_lt_one
  have hnc_le : (genGaussNormConst 1)⁻¹ ≤ 2 := by
    rw [genGaussNormConst_one, inv_inv]
    linarith [Real.log_two_lt_d9]
  have hk_ge : (1 : ℝ) ≤ admissibleModPairCard v := by
    exact_mod_cast admissibleModPairCard_pos hv
  have hθp_nn : 0 ≤ θ ^ p := pow_nonneg hθ.1.le p
  calc P.real (cylinder a m) * (genGaussNormConst 1)⁻¹ *
          |∫ y in B, extIccGauss R_bv y ∂gaussMeasure|
      ≤ P.real (cylinder a m) * (genGaussNormConst 1)⁻¹ * (‖R_bv‖ * gaussMeasure.real B) := by
        gcongr
    _ ≤ P.real (cylinder a m) * 2 *
          ((C_sg * θ ^ p * 14) * gaussMeasure.real B) := by gcongr
    _ = 28 * 1 * C_sg * θ ^ p * P.real (cylinder a m) * gaussMeasure.real B := by ring
    _ ≤ (28 * (admissibleModPairCard v : ℝ) * C_sg) *
          θ ^ p * P.real (cylinder a m) * gaussMeasure.real B := by gcongr

/-- **Kesten–Szüsz Joint Admissible-Pair Exponential Mixing**: for every `v ≥ 2`, there exist
`C > 0` and `λ ∈ (0, 1)` depending only on `v` such that for all `m, p : ℕ` with `m + p ≥ 1`, all
`F` measurable with respect to `digitSigmaAlgebra m`, all `E` measurable with respect to
`tailSigmaAlgebra (m + p + 1)`, and every admissible pair `(u₁, u₂) ∈ admissibleModPairs v`,
`|(volume.restrict (Ico 0 1)).real (F ∩ {q_{m+p-1} ≡ u₁, q_{m+p} ≡ u₂ (mod v)} ∩ E) -
  (1 / k(v)) * P.real F * P.real E| ≤ C * λ ^ p * P.real F * P.real E`. -/
theorem exists_abs_measureReal_convDen_pair_mod_sub_le {v : ℕ} (hv : 2 ≤ v) :
    ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (m p : ℕ), 1 ≤ m + p →
      ∀ ⦃F E : Set ℝ⦄, MeasurableSet[digitSigmaAlgebra m] F →
        MeasurableSet[tailSigmaAlgebra (m + p + 1)] E →
        ∀ (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}),
          let P := volume.restrict (Set.Ico (0 : ℝ) 1)
          |P.real (F ∩ {x : ℝ | Dynamics.convDen x (m + p - 1) % v = g.1.1.val ∧
              Dynamics.convDen x (m + p) % v = g.1.2.val} ∩ E) -
            (1 / (admissibleModPairCard v : ℝ)) * P.real F * P.real E| ≤
            C * θ ^ p * P.real F * P.real E := by
  let P := volume.restrict (Set.Ico (0 : ℝ) 1)
  have : IsProbabilityMeasure P := isProbabilityMeasure_volume_Ico
  obtain ⟨C_sg, hC_sg, θ_sg, hθ_sg, hspec⟩ := kestenMarkovCLM_spectral_gap hv
  obtain ⟨C_cyl, hC_cyl, hcyl⟩ := kesten_cylinder_pair_mixing hv hC_sg hθ_sg hspec
  let θ : ℝ := max θ_sg (23 / 24)
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hθ_lt1 : θ < 1 := max_lt hθ_sg.2 (by norm_num)
  have hk_pos : (0 : ℝ) < admissibleModPairCard v := Nat.cast_pos.mpr (admissibleModPairCard_pos hv)
  let C : ℝ := 2 * C_cyl + 4
  refine ⟨C, by positivity, θ, ⟨hθ_pos, hθ_lt1⟩, fun m p hmp F E hF hE g ↦ ?_⟩
  have hE_comap : MeasurableSet[MeasurableSpace.comap (gaussMap^[m + p]) inferInstance] E := by
    have h0 := (tailSigmaAlgebra_le_comap_iterate_gaussMap (m + p + 1)) _ hE
    simpa only [Nat.add_sub_cancel] using h0
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE_comap
  have hE_psi : |P.real (gaussMap^[m + p] ⁻¹' B) - gaussMeasure.real B| ≤
      2 * (23 / 24 : ℝ) ^ (m + p) * gaussMeasure.real B := by
    have hu_lip : LipschitzOnWith 1 (fun x : ℝ ↦ 1 + x) (Icc 0 1) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro x _ y _
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, show 1 + x - (1 + y) = x - y by ring]
    have hcor := abs_setIntegral_preimage_iterate_genGaussMap_measure_sub_le (N := 1) le_rfl
      (m + p) hB hu_lip
    have hm : (genGaussMap (1 : ℕ) : ℝ → ℝ) = gaussMap := by
      ext x; rw [Nat.cast_one, gaussMap_def]
    have hμ : genGaussMeasure (1 : ℕ) = gaussMeasure := by
      rw [Nat.cast_one, gaussMeasure_def]
    rw [hm, hμ, genKuzminRate_one] at hcor
    have hL_int : ∫ y in gaussMap^[m + p] ⁻¹' B, (1 + y) ∂gaussMeasure =
        genGaussNormConst 1 * P.real (gaussMap^[m + p] ⁻¹' B) := by
      rw [gaussMeasure_def, setIntegral_genGaussMeasure_real zero_lt_one
        (hB.preimage (measurable_gaussMap.iterate (m + p)))]
      have h1 : ∀ y ∈ (gaussMap^[m + p] ⁻¹' B) ∩ Icc (0 : ℝ) 1,
          (1 + y) * genGaussDensity 1 y = genGaussNormConst 1 := fun y hy ↦ by
        rw [genGaussDensity_def]
        have hpos : 1 + y ≠ 0 := by linarith [hy.2.1]
        field_simp [hpos]
      rw [setIntegral_congr_fun ((hB.preimage (measurable_gaussMap.iterate (m + p))).inter
          measurableSet_Icc) h1,
        setIntegral_const, smul_eq_mul, mul_comm]
      have hvol_eq : volume.real ((gaussMap^[m + p] ⁻¹' B) ∩ Icc 0 1) =
          P.real (gaussMap^[m + p] ⁻¹' B) := by
        rw [measureReal_def, measureReal_def, Measure.restrict_apply' measurableSet_Ico]
        exact congrArg ENNReal.toReal
          (measure_congr (EventuallyEqSet.inter EventuallyEqSet.rfl Ico_ae_eq_Icc.symm))
      rw [hvol_eq]
    have hR_int : ∫ y, (1 + y) ∂gaussMeasure = genGaussNormConst 1 := by
      rw [gaussMeasure_def, integral_genGaussMeasure_real zero_lt_one]
      have h1 : ∀ y ∈ Icc (0 : ℝ) 1, (1 + y) * genGaussDensity 1 y = genGaussNormConst 1 :=
        fun y hy ↦ by rw [genGaussDensity_def]; field_simp [(by linarith [hy.1] : 1 + y ≠ 0)]
      rw [setIntegral_congr_fun measurableSet_Icc h1, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_mul]
    rw [hL_int, hR_int, mul_comm (gaussMeasure.real B) (genGaussNormConst 1), ← mul_sub, abs_mul,
      abs_of_pos (genGaussNormConst_pos zero_lt_one)] at hcor
    have hdiv := div_le_div_of_nonneg_right hcor (genGaussNormConst_pos zero_lt_one).le
    rw [mul_div_cancel_left₀ _ (genGaussNormConst_pos zero_lt_one).ne'] at hdiv
    have hnc_le : (genGaussNormConst 1)⁻¹ ≤ 2 := by
      rw [genGaussNormConst_one, inv_inv]; linarith [Real.log_two_lt_d9]
    calc |P.real (gaussMap^[m + p] ⁻¹' B) - gaussMeasure.real B|
        ≤ ((23 / 24 : ℝ) ^ (m + p) * (1 : ℝ≥0) * gaussMeasure.real B) / genGaussNormConst 1 := hdiv
      _ = (genGaussNormConst 1)⁻¹ * (23 / 24 : ℝ) ^ (m + p) * gaussMeasure.real B := by
          push_cast; ring
      _ ≤ 2 * (23 / 24 : ℝ) ^ (m + p) * gaussMeasure.real B := by gcongr
  have hB_le_2P : gaussMeasure.real B ≤ 2 * P.real (gaussMap^[m + p] ⁻¹' B) := by
    have h1 : gaussMeasure.real (gaussMap^[m + p] ⁻¹' B) = gaussMeasure.real B := by
      rw [measureReal_def, measureReal_def,
        (measurePreserving_gaussMap.iterate (m + p)).measure_preimage hB.nullMeasurableSet]
    rw [← h1]
    have hdens_le : ∀ x ∈ Icc (0 : ℝ) 1, genGaussDensity 1 x ≤ 2 := fun x hx ↦ by
      rw [genGaussDensity_def, genGaussNormConst_one]
      have hinv : (Real.log 2)⁻¹ ≤ 2 := by
        have hlt : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
        exact (inv_le_iff_one_le_mul₀ (Real.log_pos one_lt_two)).mpr (by linarith)
      calc (Real.log 2)⁻¹ / (1 + x) ≤ (Real.log 2)⁻¹ / 1 :=
            div_le_div_of_nonneg_left (inv_nonneg.mpr (Real.log_pos one_lt_two).le) zero_lt_one
              (by linarith [hx.1])
        _ ≤ 2 := by simpa using hinv
    have hpre_meas := hB.preimage (measurable_gaussMap.iterate (m + p))
    rw [gaussMeasure_def, genGaussMeasure_real_apply zero_lt_one hpre_meas]
    have hmono : ∫ x in (gaussMap^[m + p] ⁻¹' B) ∩ Icc 0 1, genGaussDensity 1 x ≤
        ∫ _ in (gaussMap^[m + p] ⁻¹' B) ∩ Icc 0 1, (2 : ℝ) :=
      setIntegral_mono_on
        ((integrableOn_genGaussDensity_unit zero_lt_one).mono_set inter_subset_right)
        (integrableOn_const (measure_mono inter_subset_right |>.trans_lt measure_Icc_lt_top).ne)
        (hpre_meas.inter measurableSet_Icc) fun x hx ↦ hdens_le x hx.2
    refine hmono.trans ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hvol_eq : volume.real ((gaussMap^[m + p] ⁻¹' B) ∩ Icc 0 1) =
        P.real (gaussMap^[m + p] ⁻¹' B) := by
      rw [measureReal_def, measureReal_def, Measure.restrict_apply' measurableSet_Ico]
      exact congrArg ENNReal.toReal
        (measure_congr (EventuallyEqSet.inter EventuallyEqSet.rfl Ico_ae_eq_Icc.symm))
    rw [hvol_eq]
  have hcyl_E : ∀ (a : ℕ → ℕ) (ha : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ a j),
      |P.real (cylinder a m ∩ {x | convDenModPair hv x (m + p) = g} ∩ gaussMap^[m + p] ⁻¹' B) -
          (1 / (admissibleModPairCard v : ℝ)) * P.real (cylinder a m) *
            P.real (gaussMap^[m + p] ⁻¹' B)| ≤
        (2 * C_cyl + 4) * θ ^ p * P.real (cylinder a m) * P.real (gaussMap^[m + p] ⁻¹' B) := by
    intro a ha
    have h1 := hcyl m p a ha g hB
    have h2 : |P.real (gaussMap^[m + p] ⁻¹' B) - gaussMeasure.real B| ≤
        2 * θ ^ p * gaussMeasure.real B := by
      refine hE_psi.trans ?_
      have h23 : (23 / 24 : ℝ) ^ (m + p) ≤ θ ^ p :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left p m)).trans
          (pow_le_pow_left₀ (by norm_num) (le_max_right _ _) p)
      gcongr
    have hsplit :
        P.real (cylinder a m ∩ {x | convDenModPair hv x (m + p) = g} ∩ gaussMap^[m + p] ⁻¹' B) -
            (1 / (admissibleModPairCard v : ℝ)) * P.real (cylinder a m) *
              P.real (gaussMap^[m + p] ⁻¹' B) =
          (P.real (cylinder a m ∩ {x | convDenModPair hv x (m + p) = g} ∩ gaussMap^[m + p] ⁻¹' B) -
            (1 / (admissibleModPairCard v : ℝ)) * P.real (cylinder a m) * gaussMeasure.real B) +
          (1 / (admissibleModPairCard v : ℝ)) * P.real (cylinder a m) *
            (gaussMeasure.real B - P.real (gaussMap^[m + p] ⁻¹' B)) := by ring
    have h_tri :
        |P.real (cylinder a m ∩ {x | convDenModPair hv x (m + p) = g} ∩ gaussMap^[m + p] ⁻¹' B) -
            (1 / (admissibleModPairCard v : ℝ)) * P.real (cylinder a m) *
              P.real (gaussMap^[m + p] ⁻¹' B)| ≤
          C_cyl * θ ^ p * P.real (cylinder a m) * gaussMeasure.real B +
            (1 / (admissibleModPairCard v : ℝ)) * P.real (cylinder a m) *
              (2 * θ ^ p * gaussMeasure.real B) := by
      rw [hsplit]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hθ_sg.1.le (le_max_left _ _) p) hC_cyl.le) measureReal_nonneg)
          measureReal_nonneg)
      · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg measureReal_nonneg,
          abs_sub_comm]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hk_ge1 : (1 : ℝ) / (admissibleModPairCard v : ℝ) ≤ 1 := by
      exact div_le_one_of_le₀ (by exact_mod_cast admissibleModPairCard_pos hv) hk_pos.le
    calc _ ≤ (C_cyl + 2) * θ ^ p * P.real (cylinder a m) * gaussMeasure.real B := by
          nlinarith [mul_nonneg (pow_nonneg hθ_pos.le p)
            (mul_nonneg (measureReal_nonneg (μ := P) (s := cylinder a m))
              (measureReal_nonneg (μ := gaussMeasure) (s := B)))]
      _ ≤ (C_cyl + 2) * θ ^ p * P.real (cylinder a m) *
            (2 * P.real (gaussMap^[m + p] ⁻¹' B)) := by
          gcongr
      _ = (2 * C_cyl + 4) * θ ^ p * P.real (cylinder a m) * P.real (gaussMap^[m + p] ⁻¹' B) := by
          ring
  obtain ⟨T, rfl⟩ := (measurableSet_digitSigmaAlgebra_iff' m F).mp hF
  let Target : Set ℝ := {x : ℝ | Dynamics.convDen x (m + p - 1) % v = g.1.1.val ∧
      Dynamics.convDen x (m + p) % v = g.1.2.val} ∩ (gaussMap^[m + p] ⁻¹' B)
  have hmod_meas : ∀ k c : ℕ, MeasurableSet {x : ℝ | Dynamics.convDen x k % v = c} :=
    fun k c ↦ (measurableSet_singleton c).preimage
      ((Measurable.of_discrete (f := fun q : ℕ ↦ q % v)).comp (measurable_convDen k))
  have hTarget_meas : MeasurableSet Target :=
    ((hmod_meas (m + p - 1) g.1.1.val).inter (hmod_meas (m + p) g.1.2.val)).inter
      (hB.preimage (measurable_gaussMap.iterate (m + p)))
  have h_union_eq : (⋃ w ∈ T, digitAtom m w) = ⋃ w : T, digitAtom m w.1 := by ext x; simp
  have h_inter_eq : (⋃ w ∈ T, digitAtom m w) ∩ Target = ⋃ w : T, (digitAtom m w.1 ∩ Target) := by
    ext x; simp [and_comm]
  have hsum_F :
      HasSum (fun w : T ↦ P.real (digitAtom m w.1)) (P.real (⋃ w ∈ T, digitAtom m w)) := by
    rw [h_union_eq]
    exact hasSum_measureReal_iUnion'
      (fun _ _ hne ↦ pairwise_disjoint_digitAtom m (Subtype.coe_ne_coe.mpr hne))
      (fun w ↦ measurableSet_digitAtom m w.1)
  have hsum_FT : HasSum (fun w : T ↦ P.real (digitAtom m w.1 ∩ Target))
      (P.real ((⋃ w ∈ T, digitAtom m w) ∩ Target)) := by
    rw [h_inter_eq]
    exact hasSum_measureReal_iUnion'
      (fun _ _ hne ↦ (pairwise_disjoint_digitAtom m (Subtype.coe_ne_coe.mpr hne)).mono
        inter_subset_left inter_subset_left)
      (fun w ↦ (measurableSet_digitAtom m w.1).inter hTarget_meas)
  let term : T → ℝ := fun w ↦
    P.real (digitAtom m w.1 ∩ Target) -
      (1 / (admissibleModPairCard v : ℝ)) * P.real (digitAtom m w.1) *
        P.real (gaussMap^[m + p] ⁻¹' B)
  have hsum_diff : HasSum term
      (P.real ((⋃ w ∈ T, digitAtom m w) ∩ Target) -
        (1 / (admissibleModPairCard v : ℝ)) * P.real (⋃ w ∈ T, digitAtom m w) *
          P.real (gaussMap^[m + p] ⁻¹' B)) := by
    have hmul : HasSum
        (fun w : T ↦ (1 / (admissibleModPairCard v : ℝ)) * P.real (digitAtom m w.1) *
          P.real (gaussMap^[m + p] ⁻¹' B))
        ((1 / (admissibleModPairCard v : ℝ)) * P.real (⋃ w ∈ T, digitAtom m w) *
          P.real (gaussMap^[m + p] ⁻¹' B)) := by
      simpa only [mul_assoc] using (hsum_F.mul_right (P.real (gaussMap^[m + p] ⁻¹' B))).mul_left
        (1 / (admissibleModPairCard v : ℝ))
    exact hsum_FT.sub hmul
  have hterm_le : ∀ w : T, |term w| ≤
      ((2 * C_cyl + 4) * θ ^ p * P.real (gaussMap^[m + p] ⁻¹' B)) * P.real (digitAtom m w.1) := by
    intro w
    by_cases hw : ∀ i : Fin m, 1 ≤ w.1 i
    · let a_w : ℕ → ℕ := fun j ↦ if h : 1 ≤ j ∧ j ≤ m then w.1 ⟨j - 1, by omega⟩ else 1
      have ha_w : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ a_w j := fun j hj1 hjm ↦ by
        dsimp only [a_w]; rw [dite_eq_left ⟨hj1, hjm⟩]; exact hw ⟨j - 1, by omega⟩
      have hae_atom : (digitAtom m w.1 : Set ℝ) =ᵐ[P] cylinder a_w m := by
        have hdiff : symmDiff (digitAtom m w.1) (cylinder a_w m) ⊆
            (Ico (0 : ℝ) 1)ᶜ ∪ Set.range (Rat.cast : ℚ → ℝ) := by
          intro x hx
          by_cases hx01 : x ∈ Ico (0 : ℝ) 1
          · by_cases hirr : Irrational x
            · exfalso
              have heq : x ∈ digitAtom m w.1 ↔ x ∈ cylinder a_w m := by
                rw [mem_cylinder_iff_of_irrational hx01 hirr ha_w, mem_digitAtom_iff]
                constructor
                · intro hd k hk1 hkm
                  dsimp only [a_w]; rw [dite_eq_left ⟨hk1, hkm⟩]
                  simpa [Nat.sub_add_cancel hk1] using hd ⟨k - 1, by omega⟩
                · intro hc i
                  have hc' := hc (i.1 + 1) (by omega) i.2
                  dsimp only [a_w] at hc'; rw [dite_eq_left ⟨by omega, i.2⟩] at hc'
                  simpa using hc'
              rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact h2 (heq.mp h1); exact h2 (heq.mpr h1)]
            · right; obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hirr; exact ⟨q, hq.symm⟩
          · left; exact hx01
        have hnull : P (symmDiff (digitAtom m w.1) (cylinder a_w m)) = 0 := by
          refine measure_mono_null hdiff (measure_union_null ?_ volume_ratCast_Ico_eq_zero)
          rw [Measure.restrict_apply' measurableSet_Ico, compl_inter_self, measure_empty]
        rw [ae_eq_set]
        exact ⟨measure_mono_null (fun _ hx ↦ Or.inl hx) hnull,
          measure_mono_null (fun _ hx ↦ Or.inr hx) hnull⟩
      have hP_atom : P.real (digitAtom m w.1) = P.real (cylinder a_w m) :=
        measureReal_congr hae_atom
      have hP_inter : P.real (digitAtom m w.1 ∩ Target) =
          P.real (cylinder a_w m ∩ {x | convDenModPair hv x (m + p) = g} ∩
            gaussMap^[m + p] ⁻¹' B) := by
        have hTarget_eq : Target =
            {x | convDenModPair hv x (m + p) = g} ∩ gaussMap^[m + p] ⁻¹' B := by
          ext x; simp only [Target, mem_inter_iff, mem_ofPred_eq, Subtype.ext_iff,
            convDenModPair_of_pos hv x hmp, Prod.ext_iff, Fin.ext_iff]
        rw [hTarget_eq, ← inter_assoc]
        exact measureReal_congr
          (EventuallyEqSet.inter
            (EventuallyEqSet.inter hae_atom EventuallyEqSet.rfl)
            EventuallyEqSet.rfl)
      rw [show term w = P.real (cylinder a_w m ∩ {x | convDenModPair hv x (m + p) = g} ∩
              gaussMap^[m + p] ⁻¹' B) -
            (1 / (admissibleModPairCard v : ℝ)) * P.real (cylinder a_w m) *
              P.real (gaussMap^[m + p] ⁻¹' B) by dsimp only [term]; rw [hP_atom, hP_inter],
        hP_atom]
      exact (hcyl_E a_w ha_w).trans_eq (by ring)
    · push Not at hw
      obtain ⟨i, hi⟩ := hw
      have hi0 : w.1 i = 0 := by omega
      have hzero : P (digitAtom m w.1) = 0 := by
        have hsub : digitAtom m w.1 ⊆ (Ico (0 : ℝ) 1)ᶜ ∪ Set.range (Rat.cast : ℚ → ℝ) := by
          intro x hx
          by_cases hx01 : x ∈ Ico (0 : ℝ) 1
          · right
            have hnot : ¬ Irrational x := fun hirr ↦ by
              have h1 := (irrational_iff_forall_one_le_cfDigit hx01).mp hirr (i.1 + 1) (by omega)
              rw [hx i, hi0] at h1; omega
            obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hnot; exact ⟨q, hq.symm⟩
          · left; exact hx01
        refine measure_mono_null hsub (measure_union_null ?_ volume_ratCast_Ico_eq_zero)
        rw [Measure.restrict_apply' measurableSet_Ico, compl_inter_self, measure_empty]
      have hzero_inter : P (digitAtom m w.1 ∩ Target) = 0 :=
        measure_mono_null inter_subset_left hzero
      simp [term, measureReal_def, hzero, hzero_inter]
  have hsum_maj : HasSum
      (fun w : T ↦ ((2 * C_cyl + 4) * θ ^ p * P.real (gaussMap^[m + p] ⁻¹' B)) *
        P.real (digitAtom m w.1))
      (((2 * C_cyl + 4) * θ ^ p * P.real (gaussMap^[m + p] ⁻¹' B)) *
        P.real (⋃ w ∈ T, digitAtom m w)) :=
    hsum_F.mul_left _
  have hsum_abs : Summable (fun w : T ↦ |term w|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le hsum_maj.summable
  have hmain_bound :
      |P.real ((⋃ w ∈ T, digitAtom m w) ∩ Target) -
          (1 / (admissibleModPairCard v : ℝ)) * P.real (⋃ w ∈ T, digitAtom m w) *
            P.real (gaussMap^[m + p] ⁻¹' B)| ≤
        (2 * C_cyl + 4) * θ ^ p * P.real (⋃ w ∈ T, digitAtom m w) *
          P.real (gaussMap^[m + p] ⁻¹' B) := by
    calc |P.real ((⋃ w ∈ T, digitAtom m w) ∩ Target) -
            (1 / (admissibleModPairCard v : ℝ)) * P.real (⋃ w ∈ T, digitAtom m w) *
              P.real (gaussMap^[m + p] ⁻¹' B)|
        = ‖∑' w : T, term w‖ := by rw [hsum_diff.tsum_eq, Real.norm_eq_abs]
      _ ≤ ∑' w : T, ‖term w‖ :=
          norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hsum_abs)
      _ ≤ ∑' w : T, ((2 * C_cyl + 4) * θ ^ p * P.real (gaussMap^[m + p] ⁻¹' B)) *
            P.real (digitAtom m w.1) := by
          simpa only [Real.norm_eq_abs] using hsum_abs.tsum_le_tsum hterm_le hsum_maj.summable
      _ = (2 * C_cyl + 4) * θ ^ p * P.real (⋃ w ∈ T, digitAtom m w) *
            P.real (gaussMap^[m + p] ⁻¹' B) := by rw [hsum_maj.tsum_eq]; ring
  rw [inter_assoc]
  exact hmain_bound

/-- **Kesten–Szüsz Marginal Denominator-Congruence Exponential Mixing**: for every `v ≥ 2`, there
exist `C > 0` and `λ ∈ (0, 1)` depending only on `v` such that for all `m, p : ℕ`, all `F`
measurable with respect to `digitSigmaAlgebra m`, all `E` measurable with respect to
`tailSigmaAlgebra (m + p + 1)`, and every residue `u : ℕ`,
`|(volume.restrict (Ico 0 1)).real (F ∩ {q_{m+p} ≡ u (mod v)} ∩ E) -
  (m(u, v) / k(v)) * P.real F * P.real E| ≤ v * C * λ ^ p * P.real F`. -/
theorem exists_abs_measureReal_convDen_mod_sub_le {v : ℕ} (hv : 2 ≤ v) :
    ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (m p : ℕ) ⦃F E : Set ℝ⦄, MeasurableSet[digitSigmaAlgebra m] F →
        MeasurableSet[tailSigmaAlgebra (m + p + 1)] E →
        ∀ (u : ℕ),
          let P := volume.restrict (Set.Ico (0 : ℝ) 1)
          |P.real (F ∩ {x : ℝ | Dynamics.convDen x (m + p) % v = u % v} ∩ E) -
            ((admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ)) *
              P.real F * P.real E| ≤
            (v : ℝ) * C * θ ^ p * P.real F := by
  obtain ⟨C₁, hC₁, θ, hθ, hpair⟩ := exists_abs_measureReal_convDen_pair_mod_sub_le hv
  refine ⟨max C₁ 1, by positivity, θ, hθ, fun m p F E hF hE u ↦ ?_⟩
  let P := volume.restrict (Set.Ico (0 : ℝ) 1)
  have : IsProbabilityMeasure P := isProbabilityMeasure_volume_Ico
  change |P.real (F ∩ {x : ℝ | Dynamics.convDen x (m + p) % v = u % v} ∩ E) -
      ((admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ)) * P.real F * P.real E| ≤
    (v : ℝ) * max C₁ 1 * θ ^ p * P.real F
  rcases Nat.eq_zero_or_pos (m + p) with hmp0 | hmp_pos
  · have hm0 : m = 0 := by omega
    have hp0 : p = 0 := by omega
    subst hm0; subst hp0
    rw [pow_zero, mul_one]
    have h1 : P.real (F ∩ {x : ℝ | Dynamics.convDen x (0 + 0) % v = u % v} ∩ E) ≤ P.real F :=
      measureReal_mono (inter_subset_left.trans inter_subset_left)
    have hE_le : P.real E ≤ 1 := (measureReal_mono (subset_univ E)).trans_eq probReal_univ
    have hm_le : (admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ) ≤ 1 := by
      have hm1 : admissibleModFiberCard v u ≤ v := admissibleModFiberCard_le v u
      have hk1 : v ≤ admissibleModPairCard v := (lt_admissibleModPairCard hv).le
      have hk_pos : (0 : ℝ) < admissibleModPairCard v :=
        Nat.cast_pos.mpr (admissibleModPairCard_pos hv)
      exact (div_le_one hk_pos).mpr (by exact_mod_cast hm1.trans hk1)
    have h2 :
        ((admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ)) * P.real F * P.real E ≤
          P.real F := by
      calc ((admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ)) * P.real F * P.real E
          ≤ 1 * P.real F * 1 := by gcongr
        _ = P.real F := by ring
    have hsub : |P.real (F ∩ {x : ℝ | Dynamics.convDen x (0 + 0) % v = u % v} ∩ E) -
        ((admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ)) * P.real F * P.real E| ≤
        P.real F := by
      have hterm2_nn : 0 ≤
          ((admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ)) *
            P.real F * P.real E :=
        mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          measureReal_nonneg) measureReal_nonneg
      have hterm1_nn : 0 ≤ P.real (F ∩ {x : ℝ | Dynamics.convDen x (0 + 0) % v = u % v} ∩ E) :=
        measureReal_nonneg
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (by omega : 1 ≤ v)
    have hC1 : 1 ≤ max C₁ 1 := le_max_right _ _
    have hPF : 0 ≤ P.real F := measureReal_nonneg
    calc |P.real (F ∩ {x : ℝ | Dynamics.convDen x (0 + 0) % v = u % v} ∩ E) -
            ((admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ)) *
              P.real F * P.real E|
        ≤ 1 * 1 * P.real F := by simpa only [one_mul] using hsub
      _ ≤ (v : ℝ) * max C₁ 1 * P.real F := by gcongr
  · let u' : Fin v := ⟨u % v, Nat.mod_lt u (by omega)⟩
    let S : Finset {p : Fin v × Fin v // p ∈ admissibleModPairs v} :=
      Finset.univ.filter fun g ↦ g.1.2 = u'
    have hS_card : (S.card : ℝ) = admissibleModFiberCard v u := by
      have h1 : S.card = ((admissibleModPairs v).filter fun p ↦ p.2 = u').card := by
        dsimp only [S]
        rw [Finset.card_filter, Finset.card_filter]
        exact Finset.sum_attach (admissibleModPairs v) (fun p ↦ if p.2 = u' then 1 else 0)
      rw [h1, card_filter_snd_admissibleModPairs u']
      dsimp only [u']; rw [admissibleModFiberCard_mod]
    have hS_le : S.card ≤ v := by
      have := admissibleModFiberCard_le v u
      exact_mod_cast (hS_card ▸ Nat.cast_le (α := ℝ).mpr this)
    have hpart_ae :
        P.real (F ∩ {x : ℝ | Dynamics.convDen x (m + p) % v = u % v} ∩ E) =
          ∑ g ∈ S, P.real (F ∩ {x : ℝ | Dynamics.convDen x (m + p - 1) % v = g.1.1.val ∧
            Dynamics.convDen x (m + p) % v = g.1.2.val} ∩ E) := by
      have hset_eq : (F ∩ {x : ℝ | Dynamics.convDen x (m + p) % v = u % v} ∩ E) =
          ⋃ g ∈ S, (F ∩ {x : ℝ | Dynamics.convDen x (m + p - 1) % v = g.1.1.val ∧
            Dynamics.convDen x (m + p) % v = g.1.2.val} ∩ E) := by
        ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_prop, S,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hxF, hxu⟩, hxE⟩
          have hmem : (⟨Dynamics.convDen x (m + p - 1) % v, Nat.mod_lt _ (by omega)⟩,
              ⟨Dynamics.convDen x (m + p) % v, Nat.mod_lt _ (by omega)⟩) ∈ admissibleModPairs v :=
            convDenModPair_mem_admissibleModPairs hv x hmp_pos
          refine ⟨⟨_, hmem⟩, Fin.ext hxu, ⟨⟨hxF, rfl, rfl⟩, hxE⟩⟩
        · rintro ⟨g, hg2, ⟨⟨hxF, _, hx2⟩, hxE⟩⟩
          refine ⟨⟨hxF, ?_⟩, hxE⟩
          rw [hx2, hg2]
      have hU_eq : (⋃ g ∈ S, (F ∩ {x : ℝ | Dynamics.convDen x (m + p - 1) % v = g.1.1.val ∧
            Dynamics.convDen x (m + p) % v = g.1.2.val} ∩ E)) =
          ⋃ g : S, (F ∩ {x : ℝ | Dynamics.convDen x (m + p - 1) % v = g.1.1.1.val ∧
            Dynamics.convDen x (m + p) % v = g.1.1.2.val} ∩ E) := by
        ext x; simp only [mem_iUnion, Subtype.exists, exists_prop]
      rw [hset_eq, hU_eq, measureReal_iUnion_fintype]
      · exact Finset.sum_attach S fun g ↦
          P.real (F ∩ {x : ℝ | Dynamics.convDen x (m + p - 1) % v = g.1.1.val ∧
            Dynamics.convDen x (m + p) % v = g.1.2.val} ∩ E)
      · intro g₁ g₂ hne; rw [Function.onFun, Set.disjoint_left]
        intro x ⟨⟨_, h1a, h1b⟩, _⟩ ⟨⟨_, h2a, h2b⟩, _⟩
        apply hne; apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · exact Fin.ext (h1a.symm.trans h2a)
        · exact Fin.ext (h1b.symm.trans h2b)
      · intro g
        have hF_b := (digitSigmaAlgebra_le m) _ hF
        have hE_b := (tailSigmaAlgebra_le (m + p + 1)) _ hE
        have hmod_meas : ∀ k c : ℕ, MeasurableSet {x : ℝ | Dynamics.convDen x k % v = c} :=
          fun k c ↦ (measurableSet_singleton c).preimage
            ((Measurable.of_discrete (f := fun q : ℕ ↦ q % v)).comp (measurable_convDen k))
        exact (hF_b.inter ((hmod_meas (m + p - 1) g.1.1.1.val).inter
          (hmod_meas (m + p) g.1.1.2.val))).inter hE_b
    rw [hpart_ae]
    have hsum_target :
        ((admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ)) * P.real F * P.real E =
          ∑ _g ∈ S, (1 / (admissibleModPairCard v : ℝ)) * P.real F * P.real E := by
      rw [Finset.sum_const, nsmul_eq_mul, hS_card]; ring
    rw [hsum_target, ← Finset.sum_sub_distrib]
    calc |∑ g ∈ S, (P.real (F ∩ {x : ℝ | Dynamics.convDen x (m + p - 1) % v = g.1.1.val ∧
              Dynamics.convDen x (m + p) % v = g.1.2.val} ∩ E) -
            (1 / (admissibleModPairCard v : ℝ)) * P.real F * P.real E)|
        ≤ ∑ g ∈ S, |P.real (F ∩ {x : ℝ | Dynamics.convDen x (m + p - 1) % v = g.1.1.val ∧
              Dynamics.convDen x (m + p) % v = g.1.2.val} ∩ E) -
            (1 / (admissibleModPairCard v : ℝ)) * P.real F * P.real E| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _g ∈ S, C₁ * θ ^ p * P.real F * P.real E :=
          Finset.sum_le_sum fun g _ ↦ hpair m p hmp_pos hF hE g
      _ = (S.card : ℝ) * (C₁ * θ ^ p * P.real F * P.real E) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (v : ℝ) * (max C₁ 1 * θ ^ p * P.real F * 1) := by
          have hS_r : (S.card : ℝ) ≤ v := by exact_mod_cast hS_le
          have hE_le : P.real E ≤ 1 := (measureReal_mono (subset_univ E)).trans_eq probReal_univ
          have hC_le : C₁ ≤ max C₁ 1 := le_max_left _ _
          have hPF : 0 ≤ P.real F := measureReal_nonneg
          have hPE : 0 ≤ P.real E := measureReal_nonneg
          have hθp : 0 ≤ θ ^ p := pow_nonneg hθ.1.le p
          exact mul_le_mul hS_r
            (mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC_le hθp) hPF) hE_le hPE (by positivity))
            (by positivity) (by positivity)
      _ = (v : ℝ) * (max C₁ 1) * θ ^ p * P.real F := by ring

/-- **Stretched-exponential `λ ^ √p` marginal congruence mixing corollary**. -/
theorem exists_abs_measureReal_convDen_mod_sub_le_rpow_sqrt {v : ℕ} (hv : 2 ≤ v) :
    ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (m p : ℕ) ⦃F E : Set ℝ⦄, MeasurableSet[digitSigmaAlgebra m] F →
        MeasurableSet[tailSigmaAlgebra (m + p + 1)] E →
        ∀ (u : ℕ),
          let P := volume.restrict (Set.Ico (0 : ℝ) 1)
          |P.real (F ∩ {x : ℝ | Dynamics.convDen x (m + p) % v = u % v} ∩ E) -
            ((admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ)) *
              P.real F * P.real E| ≤
            (v : ℝ) * C * θ ^ Real.sqrt (p : ℝ) * P.real F := by
  obtain ⟨C, hC, θ, hθ, hmix⟩ := exists_abs_measureReal_convDen_mod_sub_le hv
  refine ⟨C, hC, θ, hθ, fun m p F E hF hE u ↦ ?_⟩
  have h1 := hmix m p hF hE u
  have hsqrt_le : Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hpow : θ ^ (p : ℝ) ≤ θ ^ Real.sqrt (p : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hθ.1 hθ.2.le hsqrt_le
  rw [Real.rpow_natCast] at hpow
  have hP_nn : 0 ≤ (volume.restrict (Set.Ico (0 : ℝ) 1)).real F := measureReal_nonneg
  calc _ ≤ (v : ℝ) * C * θ ^ p * (volume.restrict (Set.Ico (0 : ℝ) 1)).real F := h1
    _ ≤ (v : ℝ) * C * θ ^ Real.sqrt (p : ℝ) * (volume.restrict (Set.Ico (0 : ℝ) 1)).real F := by
        gcongr

/-- Asymptotic marginal congruence frequency `lim_{p → ∞} ℙ(q_p ≡ u (mod v)) = m(u, v) / k(v)`. -/
theorem tendsto_measureReal_convDen_mod {v : ℕ} (hv : 2 ≤ v) (u : ℕ) :
    Tendsto (fun p : ℕ ↦ (volume.restrict (Set.Ico (0 : ℝ) 1)).real
        {x : ℝ | Dynamics.convDen x p % v = u % v})
      atTop (𝓝 ((admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ))) := by
  obtain ⟨C, hC, θ, hθ, hmix⟩ := exists_abs_measureReal_convDen_mod_sub_le hv
  have hbound : ∀ p : ℕ,
      |(volume.restrict (Set.Ico (0 : ℝ) 1)).real {x : ℝ | Dynamics.convDen x p % v = u % v} -
          (admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ)| ≤
        (v : ℝ) * C * θ ^ p := fun p ↦ by
    have hF : MeasurableSet[digitSigmaAlgebra 0] (univ : Set ℝ) := MeasurableSet.univ
    have hE : MeasurableSet[tailSigmaAlgebra (0 + p + 1)] (univ : Set ℝ) := MeasurableSet.univ
    have h1 := hmix 0 p hF hE u
    have : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
      isProbabilityMeasure_volume_Ico
    simpa only [zero_add, univ_inter, inter_univ, probReal_univ, mul_one] using h1
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have ht0 : Tendsto (fun p : ℕ ↦ (v : ℝ) * C * θ ^ p) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2).const_mul _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht0 ε hε
  refine ⟨N, fun p hp ↦ ?_⟩
  rw [Real.dist_eq]
  have hlt := hN p hp
  have hv_nn : (0 : ℝ) ≤ (v : ℝ) * C * θ ^ p :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg v) hC.le) (pow_nonneg hθ.1.le p)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hv_nn] at hlt
  exact (hbound p).trans_lt hlt

/-- **Non-uniformity of marginal weights**: for every `v ≥ 2`, at `u = 1` the limiting probability
`m(1, v) / k(v) = v / k(v)` strictly exceeds the uniform marginal weight `1 / v` (since
`k(v) < v ^ 2`). -/
theorem exists_tendsto_measureReal_convDen_mod_ne_inv {v : ℕ} (hv : 2 ≤ v) :
    ∃ u ∈ Finset.range v,
      (admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ) ≠ 1 / (v : ℝ) ∧
      Tendsto (fun p : ℕ ↦ (volume.restrict (Set.Ico (0 : ℝ) 1)).real
          {x : ℝ | Dynamics.convDen x p % v = u % v})
        atTop (𝓝 ((admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ))) := by
  refine ⟨1, Finset.mem_range.mpr (by omega), ?_, tendsto_measureReal_convDen_mod hv 1⟩
  rw [admissibleModFiberCard_one hv]
  have hk_lt : admissibleModPairCard v < v * v := by
    have hss : admissibleModPairs v ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
      refine ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _, ?_⟩
      rw [mem_admissibleModPairs_iff]
      simp [show v ≠ 1 by omega]
    have hcard := Finset.card_lt_card hss
    simpa only [card_admissibleModPairs, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] using hcard
  have hk_pos : (0 : ℝ) < admissibleModPairCard v := Nat.cast_pos.mpr (admissibleModPairCard_pos hv)
  have hv_pos : (0 : ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hk_lt_r : (admissibleModPairCard v : ℝ) < (v : ℝ) * (v : ℝ) := by exact_mod_cast hk_lt
  refine ne_of_gt ?_
  rw [div_lt_div_iff₀ hv_pos hk_pos, one_mul]
  exact hk_lt_r

/-- **Kesten–Szüsz Exponential Mixing of Denominator Residue Classes**: combined joint
admissible-pair mixing, marginal denominator-congruence mixing, and non-uniformity of marginal
weights for every modulus `v ≥ 2`. -/
theorem exists_kesten_szusz_congruence_mixing {v : ℕ} (hv : 2 ≤ v) :
    ∃ C > 0, ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ (m p : ℕ), 1 ≤ m + p →
        ∀ ⦃F E : Set ℝ⦄, MeasurableSet[digitSigmaAlgebra m] F →
          MeasurableSet[tailSigmaAlgebra (m + p + 1)] E →
          ∀ (g : {p : Fin v × Fin v // p ∈ admissibleModPairs v}),
            let P := volume.restrict (Set.Ico (0 : ℝ) 1)
            |P.real (F ∩ {x : ℝ | Dynamics.convDen x (m + p - 1) % v = g.1.1.val ∧
                Dynamics.convDen x (m + p) % v = g.1.2.val} ∩ E) -
              (1 / (admissibleModPairCard v : ℝ)) * P.real F * P.real E| ≤
              C * θ ^ p * P.real F * P.real E) ∧
      (∀ (m p : ℕ) ⦃F E : Set ℝ⦄, MeasurableSet[digitSigmaAlgebra m] F →
        MeasurableSet[tailSigmaAlgebra (m + p + 1)] E →
        ∀ (u : ℕ),
          let P := volume.restrict (Set.Ico (0 : ℝ) 1)
          |P.real (F ∩ {x : ℝ | Dynamics.convDen x (m + p) % v = u % v} ∩ E) -
            ((admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ)) *
              P.real F * P.real E| ≤
            (v : ℝ) * C * θ ^ p * P.real F) ∧
      (∃ u ∈ Finset.range v,
        (admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ) ≠ 1 / (v : ℝ) ∧
        Tendsto (fun p : ℕ ↦ (volume.restrict (Set.Ico (0 : ℝ) 1)).real
            {x : ℝ | Dynamics.convDen x p % v = u % v})
          atTop (𝓝 ((admissibleModFiberCard v u : ℝ) / (admissibleModPairCard v : ℝ)))) := by
  obtain ⟨C₁, hC₁, θ₁, hθ₁, h1⟩ := exists_abs_measureReal_convDen_pair_mod_sub_le hv
  obtain ⟨C₂, hC₂, θ₂, hθ₂, h2⟩ := exists_abs_measureReal_convDen_mod_sub_le hv
  set C₀ : ℝ := max C₁ C₂
  set θ₀ : ℝ := max θ₁ θ₂
  refine ⟨C₀, lt_of_lt_of_le hC₁ (le_max_left _ _), θ₀,
    ⟨lt_of_lt_of_le hθ₁.1 (le_max_left _ _), max_lt hθ₁.2 hθ₂.2⟩,
    fun m p hmp F E hF hE g ↦ ?_, fun m p F E hF hE u ↦ ?_,
    exists_tendsto_measureReal_convDen_mod_ne_inv hv⟩
  · refine (h1 m p hmp hF hE g).trans ?_
    have hP1 : 0 ≤ (volume.restrict (Set.Ico (0 : ℝ) 1)).real F := measureReal_nonneg
    have hP2 : 0 ≤ (volume.restrict (Set.Ico (0 : ℝ) 1)).real E := measureReal_nonneg
    have hθp : θ₁ ^ p ≤ θ₀ ^ p := pow_le_pow_left₀ hθ₁.1.le (le_max_left _ _) p
    have hC1 : C₁ ≤ C₀ := le_max_left _ _
    have hθ1_nn : 0 ≤ θ₁ ^ p := pow_nonneg hθ₁.1.le p
    gcongr
  · refine (h2 m p hF hE u).trans ?_
    have hP1 : 0 ≤ (volume.restrict (Set.Ico (0 : ℝ) 1)).real F := measureReal_nonneg
    have hθp : θ₂ ^ p ≤ θ₀ ^ p := pow_le_pow_left₀ hθ₂.1.le (le_max_right _ _) p
    have hC2 : C₂ ≤ C₀ := le_max_right _ _
    have hθ2_nn : 0 ≤ θ₂ ^ p := pow_nonneg hθ₂.1.le p
    gcongr

end KestenCongruenceMixing

end GenContFract
