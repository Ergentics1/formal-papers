/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.HaagerupSpaceDisint

/-!
# Modular and Haagerup Disintegration on `HaagerupSpace (fiberSubspace sk x)`

This module constructs `haagerupDisint`, establishes its $*$-homomorphism and SOT-continuity
properties almost everywhere, and proves that it intertwines `lpDiagConst`, `lpShift`, and
`crossedRep`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Topology
open Filter MeasureTheory TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section HaagerupOpDisintCont

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [SeparableSpace K] {N : VonNeumannAlgebra K}

lemma haagerupDisint_summable_memℓp {sk : CountableSkeleton K N}
    {A : HaagerupSpace K →L[ℂ] HaagerupSpace K} {x : CantorSpace}
    (hx : HasHaagerupDisint sk A x) (u : HaagerupSpace (fiberSubspace sk x)) :
    (∀ h : DyadicG,
        Summable (fun g : DyadicG ↦ disintOp sk (haagerupBlock A g h) x (u g))) ∧
      Memℓp (fun h : DyadicG ↦
        ∑' g : DyadicG, disintOp sk (haagerupBlock A g h) x (u g)) 2 := by
  classical
  have hfin := hasHaagerupDisint_finset_general hx
  have hsum_u : Summable (fun g : DyadicG ↦ ‖u g‖ ^ 2) :=
    (norm_sq_haagerupSpace u).summable
  have hsumm : ∀ h : DyadicG,
      Summable (fun g : DyadicG ↦ disintOp sk (haagerupBlock A g h) x (u g)) := fun h ↦ by
    refine summable_iff_cauchySeq_finset.mpr ?_
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htail := hsum_u.hasSum
    rw [HasSum, Metric.tendsto_nhds] at htail
    obtain ⟨F₀, hF₀⟩ :=
      eventually_atTop.mp (htail ((ε / (2 * (‖A‖ + 1))) ^ 2) (by positivity))
    have hdiff_lt : ∀ F : Finset DyadicG, F₀ ⊆ F →
        ‖∑ g ∈ F, disintOp sk (haagerupBlock A g h) x (u g) -
          ∑ g ∈ F₀, disintOp sk (haagerupBlock A g h) x (u g)‖ < ε / 2 := fun F hF ↦ by
      have hsub : ∑ g ∈ F, disintOp sk (haagerupBlock A g h) x (u g) -
          ∑ g ∈ F₀, disintOp sk (haagerupBlock A g h) x (u g) =
          ∑ g ∈ F \ F₀, disintOp sk (haagerupBlock A g h) x (u g) := by
        rw [← Finset.sum_sdiff hF, add_sub_cancel_right]
      rw [hsub]
      have hsq : ‖∑ g ∈ F \ F₀, disintOp sk (haagerupBlock A g h) x (u g)‖ ^ 2 ≤
          ‖A‖ ^ 2 * ∑ g ∈ F \ F₀, ‖u g‖ ^ 2 := by
        simpa using hfin (F \ F₀) {h} (fun g ↦ u g)
      have hsum_lt : ∑ g ∈ F \ F₀, ‖u g‖ ^ 2 < (ε / (2 * (‖A‖ + 1))) ^ 2 := by
        have h1 := hF₀ F₀ Finset.Subset.rfl
        rw [Real.dist_eq, abs_sub_lt_iff] at h1
        have hle_F : ∑ g ∈ F, ‖u g‖ ^ 2 ≤ ∑' g : DyadicG, ‖u g‖ ^ 2 :=
          hsum_u.sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
        have hsplit : ∑ g ∈ F \ F₀, ‖u g‖ ^ 2 + ∑ g ∈ F₀, ‖u g‖ ^ 2 =
            ∑ g ∈ F, ‖u g‖ ^ 2 := Finset.sum_sdiff hF
        linarith [h1.2]
      have hsq_lt : ‖∑ g ∈ F \ F₀, disintOp sk (haagerupBlock A g h) x (u g)‖ ^ 2 <
          (ε / 2) ^ 2 := by
        refine hsq.trans_lt (lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left hsum_lt.le (sq_nonneg _)) ?_)
        have hA0 : 0 ≤ ‖A‖ := norm_nonneg A
        have h1 : ‖A‖ ^ 2 < (‖A‖ + 1) ^ 2 := by nlinarith
        have hpos : 0 < (ε / (2 * (‖A‖ + 1))) ^ 2 := by positivity
        calc ‖A‖ ^ 2 * (ε / (2 * (‖A‖ + 1))) ^ 2
            < (‖A‖ + 1) ^ 2 * (ε / (2 * (‖A‖ + 1))) ^ 2 := mul_lt_mul_of_pos_right h1 hpos
          _ = (ε / 2) ^ 2 := by field_simp
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by positivity : 0 ≤ ε / 2)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    refine ⟨F₀, fun F₁ hF₁ F₂ hF₂ ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖∑ g ∈ F₁, disintOp sk (haagerupBlock A g h) x (u g) -
            ∑ g ∈ F₂, disintOp sk (haagerupBlock A g h) x (u g)‖
        = ‖(∑ g ∈ F₁, disintOp sk (haagerupBlock A g h) x (u g) -
              ∑ g ∈ F₀, disintOp sk (haagerupBlock A g h) x (u g)) -
            (∑ g ∈ F₂, disintOp sk (haagerupBlock A g h) x (u g) -
              ∑ g ∈ F₀, disintOp sk (haagerupBlock A g h) x (u g))‖ := by
          congr 1; abel
      _ ≤ ‖∑ g ∈ F₁, disintOp sk (haagerupBlock A g h) x (u g) -
              ∑ g ∈ F₀, disintOp sk (haagerupBlock A g h) x (u g)‖ +
            ‖∑ g ∈ F₂, disintOp sk (haagerupBlock A g h) x (u g) -
              ∑ g ∈ F₀, disintOp sk (haagerupBlock A g h) x (u g)‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hdiff_lt F₁ hF₁) (hdiff_lt F₂ hF₂)
      _ = ε := add_halves ε
  refine ⟨hsumm, ?_⟩
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine summable_of_sum_le (fun _ ↦ sq_nonneg _) (c := ‖A‖ ^ 2 * ‖u‖ ^ 2) fun F' ↦ ?_
  have ht : Tendsto (fun F : Finset DyadicG ↦
      ∑ h ∈ F', ‖∑ g ∈ F, disintOp sk (haagerupBlock A g h) x (u g)‖ ^ 2)
      atTop (𝓝 (∑ h ∈ F', ‖∑' g : DyadicG,
        disintOp sk (haagerupBlock A g h) x (u g)‖ ^ 2)) := by
    induction F' using Finset.induction_on with
    | empty => simp
    | @insert h s hhs ih =>
        simp_rw [Finset.sum_insert hhs]
        exact ((hsumm h).hasSum.norm.pow 2).add ih
  refine le_of_tendsto ht (Eventually.of_forall fun F ↦ ?_)
  calc ∑ h ∈ F', ‖∑ g ∈ F, disintOp sk (haagerupBlock A g h) x (u g)‖ ^ 2
      ≤ ‖A‖ ^ 2 * ∑ g ∈ F, ‖u g‖ ^ 2 := hfin F F' (fun g ↦ u g)
    _ ≤ ‖A‖ ^ 2 * ‖u‖ ^ 2 := by
        gcongr
        rw [← (norm_sq_haagerupSpace u).tsum_eq]
        exact (norm_sq_haagerupSpace u).summable.sum_le_tsum F (fun _ _ ↦ sq_nonneg _)

lemma haagerupDisint_norm_tsum_le {sk : CountableSkeleton K N}
    {A : HaagerupSpace K →L[ℂ] HaagerupSpace K} {x : CantorSpace}
    (hx : HasHaagerupDisint sk A x) (u : HaagerupSpace (fiberSubspace sk x)) :
    ‖(⟨fun h : DyadicG ↦ ∑' g : DyadicG, disintOp sk (haagerupBlock A g h) x (u g),
      (haagerupDisint_summable_memℓp hx u).2⟩ : HaagerupSpace (fiberSubspace sk x))‖ ≤
      ‖A‖ * ‖u‖ := by
  classical
  let w : HaagerupSpace (fiberSubspace sk x) :=
    ⟨fun h : DyadicG ↦ ∑' g : DyadicG, disintOp sk (haagerupBlock A g h) x (u g),
      (haagerupDisint_summable_memℓp hx u).2⟩
  have hfin := hasHaagerupDisint_finset_general hx
  have hsumm := (haagerupDisint_summable_memℓp hx u).1
  have hsq : ‖w‖ ^ 2 ≤ (‖A‖ * ‖u‖) ^ 2 := by
    have hF' : ∀ F' : Finset DyadicG,
        ∑ h ∈ F', ‖w h‖ ^ 2 ≤ (‖A‖ * ‖u‖) ^ 2 := fun F' ↦ by
      have ht : Tendsto (fun F : Finset DyadicG ↦
          ∑ h ∈ F', ‖∑ g ∈ F, disintOp sk (haagerupBlock A g h) x (u g)‖ ^ 2)
          atTop (𝓝 (∑ h ∈ F', ‖w h‖ ^ 2)) := by
        induction F' using Finset.induction_on with
        | empty => simp
        | @insert h s hhs ih =>
            simp_rw [Finset.sum_insert hhs]
            exact ((hsumm h).hasSum.norm.pow 2).add ih
      refine le_of_tendsto ht (Eventually.of_forall fun F ↦ ?_)
      calc ∑ h ∈ F', ‖∑ g ∈ F, disintOp sk (haagerupBlock A g h) x (u g)‖ ^ 2
          ≤ ‖A‖ ^ 2 * ∑ g ∈ F, ‖u g‖ ^ 2 := hfin F F' (fun g ↦ u g)
        _ ≤ ‖A‖ ^ 2 * ‖u‖ ^ 2 := by
            gcongr
            rw [← (norm_sq_haagerupSpace u).tsum_eq]
            exact (norm_sq_haagerupSpace u).summable.sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
        _ = (‖A‖ * ‖u‖) ^ 2 := (mul_pow _ _ 2).symm
    exact le_of_tendsto (norm_sq_haagerupSpace w) (Eventually.of_forall hF')
  change ‖w‖ ≤ ‖A‖ * ‖u‖
  rw [← Real.sqrt_sq (norm_nonneg w),
    ← Real.sqrt_sq (mul_nonneg (norm_nonneg A) (norm_nonneg u))]
  exact Real.sqrt_le_sqrt hsq

/-- Fiber disintegration of an operator `A : HaagerupSpace K →L[ℂ] HaagerupSpace K` commuting
with `lpDiagConst (sk.z n)`. -/
noncomputable def haagerupDisint (sk : CountableSkeleton K N)
    (A : HaagerupSpace K →L[ℂ] HaagerupSpace K) (x : CantorSpace) :
    HaagerupSpace (fiberSubspace sk x) →L[ℂ] HaagerupSpace (fiberSubspace sk x) := by
  classical
  exact if hx : HasHaagerupDisint sk A x then
    LinearMap.mkContinuous
      { toFun := fun u ↦ ⟨fun h : DyadicG ↦
            ∑' g : DyadicG, disintOp sk (haagerupBlock A g h) x (u g),
          (haagerupDisint_summable_memℓp hx u).2⟩
        map_add' := fun u v ↦ by
          apply lp.ext; funext h
          have hu := (haagerupDisint_summable_memℓp hx u).1 h
          have hv := (haagerupDisint_summable_memℓp hx v).1 h
          change ∑' g, disintOp sk (haagerupBlock A g h) x (u g + v g) =
            (∑' g, disintOp sk (haagerupBlock A g h) x (u g)) +
              (∑' g, disintOp sk (haagerupBlock A g h) x (v g))
          simp_rw [map_add]
          exact hu.tsum_add hv
        map_smul' := fun c u ↦ by
          apply lp.ext; funext h
          have hu := (haagerupDisint_summable_memℓp hx u).1 h
          change ∑' g, disintOp sk (haagerupBlock A g h) x (c • u g) =
            c • ∑' g, disintOp sk (haagerupBlock A g h) x (u g)
          simp_rw [map_smul]
          exact hu.tsum_const_smul c }
      ‖A‖ (haagerupDisint_norm_tsum_le hx)
  else 0

lemma norm_haagerupDisint_le (sk : CountableSkeleton K N)
    (A : HaagerupSpace K →L[ℂ] HaagerupSpace K) (x : CantorSpace) :
    ‖haagerupDisint sk A x‖ ≤ ‖A‖ := by
  classical
  dsimp only [haagerupDisint]
  split_ifs with hx
  · exact LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _
  · simp

lemma haagerupDisint_apply_coord {sk : CountableSkeleton K N}
    {A : HaagerupSpace K →L[ℂ] HaagerupSpace K} {x : CantorSpace}
    (hx : HasHaagerupDisint sk A x) (u : HaagerupSpace (fiberSubspace sk x)) (h : DyadicG) :
    haagerupDisint sk A x u h =
      ∑' g : DyadicG, disintOp sk (haagerupBlock A g h) x (u g) := by
  classical
  rw [haagerupDisint, dite_eq_left_of_eq_true (eq_true hx)]
  rfl

lemma haagerupDisint_single {sk : CountableSkeleton K N}
    {A : HaagerupSpace K →L[ℂ] HaagerupSpace K} {x : CantorSpace}
    (hx : HasHaagerupDisint sk A x) (g : DyadicG) (v : fiberSubspace sk x) (h : DyadicG) :
    haagerupDisint sk A x (lp.single (E := fun _ : DyadicG ↦ fiberSubspace sk x) 2 g v) h =
      disintOp sk (haagerupBlock A g h) x v := by
  classical
  rw [haagerupDisint_apply_coord hx]
  have hsingle : (fun g' : DyadicG ↦
      disintOp sk (haagerupBlock A g' h) x
        (lp.single (E := fun _ : DyadicG ↦ fiberSubspace sk x) 2 g v g')) =
      fun g' : DyadicG ↦ if g' = g then disintOp sk (haagerupBlock A g h) x v else 0 := by
    ext g'
    rw [lp.single_apply, Pi.single_apply]
    split_ifs with hg'
    · subst hg'; rfl
    · simp
  rw [hsingle, tsum_ite_eq]

end HaagerupOpDisintCont

section HaagerupOpDisintAlg

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [SeparableSpace K] {N : VonNeumannAlgebra K}

lemma haagerupDisint_disintHaagerupVec (sk : CountableSkeleton K N)
    (A : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hA : ∀ n, A * lpDiagConst (sk.z n) = lpDiagConst (sk.z n) * A)
    (ξ : HaagerupSpace K) :
    ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk A x (disintHaagerupVec sk ξ x) = disintHaagerupVec sk (A ξ) x := by
  classical
  let μ := skMeasure sk
  have hsingle : ∀ (g : DyadicG) (v : K), ∀ᵐ x ∂μ,
      haagerupDisint sk A x (disintHaagerupVec sk
          (lp.single (E := fun _ : DyadicG ↦ K) 2 g v) x) =
        disintHaagerupVec sk
          (A (lp.single (E := fun _ : DyadicG ↦ K) 2 g v)) x := fun g v ↦ by
    have hdis := ae_all_iff.mpr fun h : DyadicG ↦
      disintOp_disintVec sk (haagerupBlock A g h) (haagerupBlock_comm_z sk A hA g h) v
    filter_upwards [ae_hasHaagerupDisint sk A hA,
      disintHaagerupVec_single sk g v,
      disintHaagerupVec_apply sk (A (lp.single (E := fun _ : DyadicG ↦ K) 2 g v)),
      hdis] with x hx hvec hAvec hdis_x
    rw [hvec]
    apply lp.ext; ext h
    rw [haagerupDisint_single hx, hAvec h, hdis_x h, haagerupBlock_apply]
  have hfin : ∀ (F : Finset DyadicG) (v : DyadicG → K), ∀ᵐ x ∂μ,
      haagerupDisint sk A x (disintHaagerupVec sk
          (∑ g ∈ F, lp.single (E := fun _ : DyadicG ↦ K) 2 g (v g)) x) =
        disintHaagerupVec sk
          (A (∑ g ∈ F, lp.single (E := fun _ : DyadicG ↦ K) 2 g (v g))) x := fun F v ↦ by
    induction F using Finset.induction_on with
    | empty =>
        have hzero : ∀ᵐ x ∂μ, disintHaagerupVec sk (0 : HaagerupSpace K) x = 0 := by
          filter_upwards [disintHaagerupVec_add sk 0 0] with x hx
          have h0 : disintHaagerupVec sk (0 : HaagerupSpace K) x =
              disintHaagerupVec sk (0 : HaagerupSpace K) x +
                disintHaagerupVec sk (0 : HaagerupSpace K) x := by simpa using hx
          calc disintHaagerupVec sk (0 : HaagerupSpace K) x
              = (disintHaagerupVec sk 0 x + disintHaagerupVec sk 0 x) -
                  disintHaagerupVec sk 0 x := (add_sub_cancel_right _ _).symm
            _ = disintHaagerupVec sk 0 x - disintHaagerupVec sk 0 x := by rw [← h0]
            _ = 0 := sub_self _
        filter_upwards [hzero] with x hx
        simp [hx]
    | @insert g s hgs ih =>
        simp_rw [Finset.sum_insert hgs, map_add]
        let u₁ := lp.single (E := fun _ : DyadicG ↦ K) 2 g (v g)
        let u₂ := ∑ g' ∈ s, lp.single (E := fun _ : DyadicG ↦ K) 2 g' (v g')
        filter_upwards [ih, hsingle g (v g), disintHaagerupVec_add sk u₁ u₂,
          disintHaagerupVec_add sk (A u₁) (A u₂)] with x hx_ih hx_s ha1 ha2
        rw [ha1, ha2, map_add, hx_s, hx_ih]
  have hgeom : ∃ F : ℕ → Finset DyadicG, ∀ j : ℕ,
      ‖(∑ g ∈ F j, lp.single (E := fun _ : DyadicG ↦ K) 2 g (ξ g)) - ξ‖ ^ 2 ≤
        (1 / 16 : ℝ) ^ j := by
    have hex : ∀ j : ℕ, ∃ Fj : Finset DyadicG,
        ‖(∑ g ∈ Fj, lp.single (E := fun _ : DyadicG ↦ K) 2 g (ξ g)) - ξ‖ ^ 2 ≤
          (1 / 16 : ℝ) ^ j := fun j ↦ by
      have hpos : (0 : ℝ) < Real.sqrt ((1 / 16 : ℝ) ^ j) := by positivity
      have hhas := lp.hasSum_single (E := fun _ : DyadicG ↦ K) (p := 2) (by norm_num) ξ
      rw [HasSum, Metric.tendsto_nhds] at hhas
      obtain ⟨Fj, hFj⟩ := eventually_atTop.mp (hhas (Real.sqrt ((1 / 16 : ℝ) ^ j)) hpos)
      refine ⟨Fj, ?_⟩
      have hd : ‖(∑ g ∈ Fj, lp.single (E := fun _ : DyadicG ↦ K) 2 g (ξ g)) - ξ‖ <
          Real.sqrt ((1 / 16 : ℝ) ^ j) := by
        simpa [dist_eq_norm] using hFj Fj Finset.Subset.rfl
      calc ‖(∑ g ∈ Fj, lp.single (E := fun _ : DyadicG ↦ K) 2 g (ξ g)) - ξ‖ ^ 2
          ≤ (Real.sqrt ((1 / 16 : ℝ) ^ j)) ^ 2 := by
            gcongr
        _ = (1 / 16 : ℝ) ^ j := Real.sq_sqrt (by positivity)
    exact ⟨fun j ↦ Classical.choose (hex j), fun j ↦ Classical.choose_spec (hex j)⟩
  obtain ⟨F, hF⟩ := hgeom
  let η : ℕ → HaagerupSpace K := fun j ↦
    ∑ g ∈ F j, lp.single (E := fun _ : DyadicG ↦ K) 2 g (ξ g)
  have hAη : ∀ j : ℕ,
      ‖A (η j) - A ξ‖ ^ 2 ≤ ‖A‖ ^ 2 * (1 / 16 : ℝ) ^ j := fun j ↦ by
    have hle : ‖A (η j) - A ξ‖ ≤ ‖A‖ * ‖η j - ξ‖ := by
      rw [← map_sub]; exact A.le_opNorm _
    calc ‖A (η j) - A ξ‖ ^ 2
        ≤ (‖A‖ * ‖η j - ξ‖) ^ 2 := by gcongr
      _ = ‖A‖ ^ 2 * ‖η j - ξ‖ ^ 2 := mul_pow _ _ 2
      _ ≤ ‖A‖ ^ 2 * (1 / 16 : ℝ) ^ j := by gcongr; exact hF j
  have ht1 := ae_tendsto_disintHaagerupVec_of_geom sk η ξ 1 zero_le_one
    (fun j ↦ by simpa using hF j)
  have ht2 := ae_tendsto_disintHaagerupVec_of_geom sk (fun j ↦ A (η j)) (A ξ)
    (‖A‖ ^ 2) (sq_nonneg _) hAη
  have hfin_j := ae_all_iff.mpr fun j ↦ hfin (F j) (fun g ↦ ξ g)
  filter_upwards [ht1, ht2, hfin_j] with x hx1 hx2 hxj
  have hlhs : Tendsto (fun j ↦ haagerupDisint sk A x (disintHaagerupVec sk (η j) x))
      atTop (𝓝 (haagerupDisint sk A x (disintHaagerupVec sk ξ x))) :=
    (haagerupDisint sk A x).continuous.tendsto _ |>.comp hx1
  exact tendsto_nhds_unique (hlhs.congr fun j ↦ hxj j) hx2

omit [CompleteSpace K] [SeparableSpace K] in
private lemma haagerupBlock_one (g h : DyadicG) :
    haagerupBlock (1 : HaagerupSpace K →L[ℂ] HaagerupSpace K) g h =
      if g = h then 1 else 0 := by
  ext v
  rw [haagerupBlock_apply, one_apply_eq_self, lp.single_apply, Pi.single_apply]
  by_cases hhg : g = h
  · subst hhg; simp
  · simp [hhg, Ne.symm hhg]

lemma haagerupDisint_one (sk : CountableSkeleton K N) :
    ∀ᵐ x ∂skMeasure sk, haagerupDisint sk 1 x = 1 := by
  have h1 := disintOp_one sk
  have h0 : ∀ᵐ x ∂skMeasure sk, disintOp sk (0 : K →L[ℂ] K) x = 0 := by
    filter_upwards [disintOp_smul sk (0 : ℂ) (1 : K →L[ℂ] K) (fun _ ↦ by simp)] with x hx
    simpa using hx
  have hall_one : ∀ᵐ x ∂skMeasure sk, ∀ g h : DyadicG,
      disintOp sk (haagerupBlock (1 : HaagerupSpace K →L[ℂ] HaagerupSpace K) g h) x =
        if g = h then 1 else 0 := by
    filter_upwards [h1, h0] with x hx1 hx0 g h
    rw [haagerupBlock_one]
    split_ifs <;> [exact hx1; exact hx0]
  filter_upwards [ae_hasHaagerupDisint sk 1 (fun _ ↦ by simp), hall_one] with x hx hblk
  ext1 u
  apply lp.ext; funext h
  rw [haagerupDisint_apply_coord hx, one_apply_eq_self]
  have hfun : (fun g : DyadicG ↦
      disintOp sk (haagerupBlock (1 : HaagerupSpace K →L[ℂ] HaagerupSpace K) g h) x (u g)) =
      fun g : DyadicG ↦ if g = h then u h else 0 := by
    ext g; rw [hblk g h]; split_ifs with hgh
    · subst hgh; simp
    · simp
  rw [hfun, tsum_ite_eq]

lemma haagerupDisint_add (sk : CountableSkeleton K N)
    (A B : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hA : ∀ n, A * lpDiagConst (sk.z n) = lpDiagConst (sk.z n) * A)
    (hB : ∀ n, B * lpDiagConst (sk.z n) = lpDiagConst (sk.z n) * B) :
    ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk (A + B) x = haagerupDisint sk A x + haagerupDisint sk B x := by
  have hAB : ∀ n, (A + B) * lpDiagConst (sk.z n) = lpDiagConst (sk.z n) * (A + B) :=
    fun n ↦ by rw [add_mul, mul_add, hA n, hB n]
  have hadd_blk : ∀ g h : DyadicG,
      haagerupBlock (A + B) g h = haagerupBlock A g h + haagerupBlock B g h :=
    fun g h ↦ by ext v; simp [haagerupBlock_apply]
  have hdis := ae_all_iff.mpr fun p : DyadicG × DyadicG ↦
    disintOp_add sk (haagerupBlock A p.1 p.2) (haagerupBlock B p.1 p.2)
      (haagerupBlock_comm_z sk A hA p.1 p.2) (haagerupBlock_comm_z sk B hB p.1 p.2)
  filter_upwards [ae_hasHaagerupDisint sk (A + B) hAB, ae_hasHaagerupDisint sk A hA,
    ae_hasHaagerupDisint sk B hB, hdis] with x hxAB hxA hxB hxadd
  ext1 u
  apply lp.ext; funext h
  rw [add_apply, lp.coeFn_add, Pi.add_apply,
    haagerupDisint_apply_coord hxAB, haagerupDisint_apply_coord hxA,
    haagerupDisint_apply_coord hxB]
  have hsumA := (haagerupDisint_summable_memℓp hxA u).1 h
  have hsumB := (haagerupDisint_summable_memℓp hxB u).1 h
  have hcon : (fun g : DyadicG ↦
      disintOp sk (haagerupBlock (A + B) g h) x (u g)) =
      fun g : DyadicG ↦ disintOp sk (haagerupBlock A g h) x (u g) +
        disintOp sk (haagerupBlock B g h) x (u g) := by
    ext g; rw [hadd_blk, hxadd (g, h)]; rfl
  rw [hcon, hsumA.tsum_add hsumB]

lemma haagerupDisint_smul (sk : CountableSkeleton K N) (c : ℂ)
    (A : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hA : ∀ n, A * lpDiagConst (sk.z n) = lpDiagConst (sk.z n) * A) :
    ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk (c • A) x = c • haagerupDisint sk A x := by
  have hcA : ∀ n, (c • A) * lpDiagConst (sk.z n) = lpDiagConst (sk.z n) * (c • A) :=
    fun n ↦ by rw [smul_mul_assoc, mul_smul_comm, hA n]
  have hsm_blk : ∀ g h : DyadicG,
      haagerupBlock (c • A) g h = c • haagerupBlock A g h :=
    fun g h ↦ by ext v; simp [haagerupBlock_apply]
  have hdis := ae_all_iff.mpr fun p : DyadicG × DyadicG ↦
    disintOp_smul sk c (haagerupBlock A p.1 p.2) (haagerupBlock_comm_z sk A hA p.1 p.2)
  filter_upwards [ae_hasHaagerupDisint sk (c • A) hcA, ae_hasHaagerupDisint sk A hA,
    hdis] with x hxcA hxA hxsm
  ext1 u
  apply lp.ext; funext h
  rw [smul_apply, lp.coeFn_smul, Pi.smul_apply,
    haagerupDisint_apply_coord hxcA, haagerupDisint_apply_coord hxA]
  have hsumA := (haagerupDisint_summable_memℓp hxA u).1 h
  have hcon : (fun g : DyadicG ↦
      disintOp sk (haagerupBlock (c • A) g h) x (u g)) =
      fun g : DyadicG ↦ c • disintOp sk (haagerupBlock A g h) x (u g) := by
    ext g; rw [hsm_blk, hxsm (g, h)]; rfl
  rw [hcon, hsumA.tsum_const_smul c]

lemma haagerupDisint_sub (sk : CountableSkeleton K N)
    (A B : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hA : ∀ n, A * lpDiagConst (sk.z n) = lpDiagConst (sk.z n) * A)
    (hB : ∀ n, B * lpDiagConst (sk.z n) = lpDiagConst (sk.z n) * B) :
    ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk (A - B) x = haagerupDisint sk A x - haagerupDisint sk B x := by
  have hneg : ∀ n, (-B) * lpDiagConst (sk.z n) = lpDiagConst (sk.z n) * (-B) :=
    fun n ↦ by simp [hB n]
  filter_upwards [haagerupDisint_add sk A (-B) hA hneg,
    haagerupDisint_smul sk (-1 : ℂ) B hB] with x h1 h2
  rw [sub_eq_add_neg, h1, show -B = (-1 : ℂ) • B by simp, h2]
  simp [sub_eq_add_neg]

omit [SeparableSpace K] in
private lemma haagerupBlock_star (A : HaagerupSpace K →L[ℂ] HaagerupSpace K) (g h : DyadicG) :
    haagerupBlock (star A) g h = star (haagerupBlock A h g) := by
  ext1 u
  apply ext_inner_right ℂ; intro v
  conv_rhs => rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  calc ⟪haagerupBlock (star A) g h u, v⟫_ℂ
      = ⟪(star A) (lp.single (E := fun _ : DyadicG ↦ K) 2 g u),
          lp.single (E := fun _ : DyadicG ↦ K) 2 h v⟫_ℂ := by
        rw [haagerupBlock_apply, lp.inner_single_right]
    _ = ⟪lp.single (E := fun _ : DyadicG ↦ K) 2 g u,
          A (lp.single (E := fun _ : DyadicG ↦ K) 2 h v)⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪u, haagerupBlock A h g v⟫_ℂ := by
        rw [lp.inner_single_left, haagerupBlock_apply]

lemma haagerupDisint_star (sk : CountableSkeleton K N)
    (A : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hA : ∀ n, A * lpDiagConst (sk.z n) = lpDiagConst (sk.z n) * A) :
    ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk (star A) x = star (haagerupDisint sk A x) := by
  have hAs : ∀ n, star A * lpDiagConst (sk.z n) = lpDiagConst (sk.z n) * star A := fun n ↦ by
    have hst := congrArg star (hA n)
    have hz_st : star (lpDiagConst (sk.z n)) = lpDiagConst (sk.z n) := by
      change star (lpDiagConstHom K (sk.z n)) = lpDiagConstHom K (sk.z n)
      rw [← map_star, (sk.hz_proj n).isSelfAdjoint.star_eq]
    simpa only [star_mul, hz_st] using hst.symm
  have hdis := ae_all_iff.mpr fun p : DyadicG × DyadicG ↦
    disintOp_star sk (haagerupBlock A p.1 p.2) (haagerupBlock_comm_z sk A hA p.1 p.2)
  filter_upwards [ae_hasHaagerupDisint sk (star A) hAs, ae_hasHaagerupDisint sk A hA,
    hdis] with x hxs hx hxst
  ext1 ξ
  apply ext_inner_right ℂ; intro η
  conv_rhs => rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  have hsingle_pair : ∀ (g h : DyadicG) (u v : fiberSubspace sk x),
      ⟪haagerupDisint sk (star A) x (lp.single 2 g u), lp.single 2 h v⟫_ℂ =
        ⟪lp.single 2 g u, haagerupDisint sk A x (lp.single 2 h v)⟫_ℂ := fun g h u v ↦ by
    rw [lp.inner_single_right, haagerupDisint_single hxs, haagerupBlock_star, hxst (h, g),
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      lp.inner_single_left, haagerupDisint_single hx]
  have hhas_left : ∀ {f : DyadicG → HaagerupSpace (fiberSubspace sk x)}
      {L : HaagerupSpace (fiberSubspace sk x)} (hf : HasSum f L)
      (w : HaagerupSpace (fiberSubspace sk x)),
      HasSum (fun i ↦ ⟪f i, w⟫_ℂ) ⟪L, w⟫_ℂ := fun hf w ↦ by
    have h1 := (hf.map (innerSL ℂ w) (innerSL ℂ w).continuous).map
      (starRingEnd ℂ : ℂ →+ ℂ) continuous_star
    simpa [Function.comp_def, inner_conj_symm] using h1
  have hhas_right : ∀ {f : DyadicG → HaagerupSpace (fiberSubspace sk x)}
      {L : HaagerupSpace (fiberSubspace sk x)} (hf : HasSum f L)
      (w : HaagerupSpace (fiberSubspace sk x)),
      HasSum (fun i ↦ ⟪w, f i⟫_ℂ) ⟪w, L⟫_ℂ := fun hf w ↦
    hf.map (innerSL ℂ w) (innerSL ℂ w).continuous
  have hsumL : HasSum (fun g : DyadicG ↦
      ⟪haagerupDisint sk (star A) x (lp.single 2 g (ξ g)), η⟫_ℂ)
      ⟪haagerupDisint sk (star A) x ξ, η⟫_ℂ :=
    hhas_left ((lp.hasSum_single (E := fun _ : DyadicG ↦ fiberSubspace sk x) (p := 2)
      (by norm_num) ξ).map (haagerupDisint sk (star A) x)
      (haagerupDisint sk (star A) x).continuous) η
  have hpair_single : ∀ (g : DyadicG) (u : fiberSubspace sk x)
      (η' : HaagerupSpace (fiberSubspace sk x)),
      ⟪haagerupDisint sk (star A) x (lp.single 2 g u), η'⟫_ℂ =
        ⟪lp.single 2 g u, haagerupDisint sk A x η'⟫_ℂ := fun g u η' ↦ by
    have hL : HasSum (fun h : DyadicG ↦
        ⟪haagerupDisint sk (star A) x (lp.single 2 g u), lp.single 2 h (η' h)⟫_ℂ)
        ⟪haagerupDisint sk (star A) x (lp.single 2 g u), η'⟫_ℂ :=
      hhas_right (lp.hasSum_single (p := 2) (by norm_num) η') _
    have hR : HasSum (fun h : DyadicG ↦
        ⟪lp.single 2 g u, haagerupDisint sk A x (lp.single 2 h (η' h))⟫_ℂ)
        ⟪lp.single 2 g u, haagerupDisint sk A x η'⟫_ℂ :=
      hhas_right ((lp.hasSum_single (p := 2) (by norm_num) η').map
        (haagerupDisint sk A x) (haagerupDisint sk A x).continuous) _
    exact hL.unique (hR.congr_fun fun h ↦ hsingle_pair g h u (η' h))
  have hsumR : HasSum (fun g : DyadicG ↦ ⟪lp.single 2 g (ξ g), haagerupDisint sk A x η⟫_ℂ)
      ⟪ξ, haagerupDisint sk A x η⟫_ℂ :=
    hhas_left (lp.hasSum_single (p := 2) (by norm_num) ξ) _
  exact hsumL.unique (hsumR.congr_fun fun g ↦ hpair_single g (ξ g) η)

private lemma continuous_lpSingle {E : Type*} [NormedAddCommGroup E]
    (g : DyadicG) :
    Continuous (fun w : E ↦ lp.single (E := fun _ : DyadicG ↦ E) 2 g w) := by
  rw [Metric.continuous_iff]
  intro w ε hε
  refine ⟨ε, hε, fun v hv ↦ ?_⟩
  rw [dist_eq_norm, ← lp.single_sub, lp.norm_single (by norm_num)]
  simpa [dist_eq_norm] using hv

private lemma haagerupSpace_ext_single_basis {sk : CountableSkeleton K N} {x : CantorSpace}
    {L₁ L₂ : HaagerupSpace (fiberSubspace sk x) →L[ℂ] HaagerupSpace (fiberSubspace sk x)}
    (h : ∀ (g : DyadicG) (m : ℕ),
      L₁ (lp.single (E := fun _ : DyadicG ↦ fiberSubspace sk x) 2 g
        (fiberSpanVec sk x (Finsupp.single m 1))) =
      L₂ (lp.single (E := fun _ : DyadicG ↦ fiberSubspace sk x) 2 g
        (fiberSpanVec sk x (Finsupp.single m 1)))) :
    L₁ = L₂ := by
  have hrat : ∀ (g : DyadicG) (f : ℕ →₀ ℚ × ℚ),
      L₁ (lp.single 2 g (fiberSpanVec sk x (ratToComplexFinsupp f))) =
      L₂ (lp.single 2 g (fiberSpanVec sk x (ratToComplexFinsupp f))) := fun g f ↦ by
    rw [fiberSpanVec_eq_sum (ratToComplexFinsupp f)]
    induction (ratToComplexFinsupp f).support using Finset.induction_on with
    | empty => simp
    | @insert m s hms ih =>
        rw [Finset.sum_insert hms, lp.single_add, map_add, map_add,
          lp.single_smul, map_smul, map_smul, h g m, ih]
  have hw : ∀ (g : DyadicG) (w : fiberSubspace sk x),
      L₁ (lp.single 2 g w) = L₂ (lp.single 2 g w) := fun g w ↦
    DenseRange.induction_on (denseRange_ratFiberSpanVec sk x) w
      (isClosed_eq (L₁.continuous.comp (continuous_lpSingle g))
        (L₂.continuous.comp (continuous_lpSingle g)))
      (hrat g)
  ext1 ξ
  have h1 : HasSum (fun g : DyadicG ↦ L₁ (lp.single 2 g (ξ g))) (L₁ ξ) :=
    (lp.hasSum_single (p := 2) (by norm_num) ξ).map L₁ L₁.continuous
  have h2 : HasSum (fun g : DyadicG ↦ L₂ (lp.single 2 g (ξ g))) (L₂ ξ) :=
    (lp.hasSum_single (p := 2) (by norm_num) ξ).map L₂ L₂.continuous
  exact h1.unique (h2.congr_fun fun g ↦ hw g (ξ g))

lemma haagerupDisint_mul (sk : CountableSkeleton K N)
    (A B : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hA : ∀ n, A * lpDiagConst (sk.z n) = lpDiagConst (sk.z n) * A)
    (hB : ∀ n, B * lpDiagConst (sk.z n) = lpDiagConst (sk.z n) * B) :
    ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk (A * B) x = haagerupDisint sk A x * haagerupDisint sk B x := by
  have hAB : ∀ n, (A * B) * lpDiagConst (sk.z n) = lpDiagConst (sk.z n) * (A * B) :=
    fun n ↦ by rw [mul_assoc, hB n, ← mul_assoc, hA n, mul_assoc]
  have hdis_AB : ∀ (g : DyadicG) (m : ℕ), ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk (A * B) x (disintHaagerupVec sk (lp.single 2 g (sk.v₀ m)) x) =
        disintHaagerupVec sk ((A * B) (lp.single 2 g (sk.v₀ m))) x :=
    fun g m ↦ haagerupDisint_disintHaagerupVec sk (A * B) hAB (lp.single 2 g (sk.v₀ m))
  have hdis_B : ∀ (g : DyadicG) (m : ℕ), ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk B x (disintHaagerupVec sk (lp.single 2 g (sk.v₀ m)) x) =
        disintHaagerupVec sk (B (lp.single 2 g (sk.v₀ m))) x :=
    fun g m ↦ haagerupDisint_disintHaagerupVec sk B hB (lp.single 2 g (sk.v₀ m))
  have hdis_A : ∀ (g : DyadicG) (m : ℕ), ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk A x (disintHaagerupVec sk (B (lp.single 2 g (sk.v₀ m))) x) =
        disintHaagerupVec sk (A (B (lp.single 2 g (sk.v₀ m)))) x :=
    fun g m ↦ haagerupDisint_disintHaagerupVec sk A hA (B (lp.single 2 g (sk.v₀ m)))
  have hsing : ∀ (g : DyadicG) (m : ℕ), ∀ᵐ x ∂skMeasure sk,
      disintHaagerupVec sk (lp.single 2 g (sk.v₀ m)) x =
        lp.single 2 g (fiberSpanVec sk x (Finsupp.single m 1)) := fun g m ↦ by
    filter_upwards [disintHaagerupVec_single sk g (sk.v₀ m), disintVec_v₀ sk m] with x hx hv
    rw [hx, hv]
  filter_upwards [ae_all_iff.mpr fun p : DyadicG × ℕ ↦ hdis_AB p.1 p.2,
    ae_all_iff.mpr fun p : DyadicG × ℕ ↦ hdis_B p.1 p.2,
    ae_all_iff.mpr fun p : DyadicG × ℕ ↦ hdis_A p.1 p.2,
    ae_all_iff.mpr fun p : DyadicG × ℕ ↦ hsing p.1 p.2] with x hxAB hxB hxA hxs
  refine haagerupSpace_ext_single_basis fun g m ↦ ?_
  have h1 := hxAB (g, m); dsimp only at h1
  have h2 := hxB (g, m); dsimp only at h2
  have h3 := hxA (g, m); dsimp only at h3
  have h4 := hxs (g, m); dsimp only at h4
  rw [← h4, h1, mul_apply_eq_comp, mul_apply_eq_comp, h2, h3]

lemma ae_haagerupDisint_sot_tendsto (sk : CountableSkeleton K N)
    (T : ℕ → HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (L : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hT_comm : ∀ j n, T j * lpDiagConst (sk.z n) = lpDiagConst (sk.z n) * T j)
    (hL_comm : ∀ n, L * lpDiagConst (sk.z n) = lpDiagConst (sk.z n) * L)
    (B : ℝ) (hB : 0 ≤ B) (hT_bd : ∀ j, ‖T j‖ ≤ B)
    (C : DyadicG → ℕ → ℝ) (hC_nn : ∀ g m, 0 ≤ C g m)
    (hfast : ∀ (g : DyadicG) (m j : ℕ),
      ‖(T j - L) (lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.v₀ m))‖ ^ 2 ≤
        C g m * (1 / 16 : ℝ) ^ j) :
    ∀ᵐ x ∂skMeasure sk, ∀ u : HaagerupSpace (fiberSubspace sk x),
      Tendsto (fun j ↦ haagerupDisint sk (T j) x u)
        atTop (𝓝 (haagerupDisint sk L x u)) := by
  have hsingle : ∀ p : DyadicG × ℕ, ∀ᵐ x ∂skMeasure sk,
      Tendsto (fun j ↦ haagerupDisint sk (T j) x
          (lp.single 2 p.1 (fiberSpanVec sk x (Finsupp.single p.2 1))))
        atTop (𝓝 (haagerupDisint sk L x
          (lp.single 2 p.1 (fiberSpanVec sk x (Finsupp.single p.2 1))))) := fun ⟨g, m⟩ ↦ by
    let ξ : HaagerupSpace K := lp.single 2 g (sk.v₀ m)
    have ht := ae_tendsto_disintHaagerupVec_of_geom sk (fun j ↦ T j ξ) (L ξ) (C g m)
      (hC_nn g m) (fun j ↦ by simpa [ξ] using hfast g m j)
    have hTj := ae_all_iff.mpr fun j ↦
      haagerupDisint_disintHaagerupVec sk (T j) (hT_comm j) ξ
    have hL := haagerupDisint_disintHaagerupVec sk L hL_comm ξ
    filter_upwards [ht, hTj, hL, disintHaagerupVec_single sk g (sk.v₀ m),
      disintVec_v₀ sk m] with x htx hxT hxL hxs hxv
    have hvec : disintHaagerupVec sk ξ x =
        lp.single 2 g (fiberSpanVec sk x (Finsupp.single m 1)) := by
      rw [hxs, hxv]
    rw [← hvec, hxL]
    exact htx.congr fun j ↦ (hxT j).symm
  filter_upwards [ae_all_iff.mpr hsingle] with x hx_m
  have hrat : ∀ (g : DyadicG) (f : ℕ →₀ ℚ × ℚ),
      Tendsto (fun j ↦ haagerupDisint sk (T j) x
          (lp.single 2 g (fiberSpanVec sk x (ratToComplexFinsupp f))))
        atTop (𝓝 (haagerupDisint sk L x
          (lp.single 2 g (fiberSpanVec sk x (ratToComplexFinsupp f))))) := fun g f ↦ by
    rw [fiberSpanVec_eq_sum (ratToComplexFinsupp f)]
    induction (ratToComplexFinsupp f).support using Finset.induction_on with
    | empty => simp
    | @insert m s hms ih =>
        rw [Finset.sum_insert hms, lp.single_add, lp.single_smul]
        simp_rw [map_add, map_smul]
        exact (tendsto_const_nhds.smul (hx_m (g, m))).add ih
  have hsingle_w : ∀ (g : DyadicG) (w : fiberSubspace sk x),
      Tendsto (fun j ↦ haagerupDisint sk (T j) x (lp.single 2 g w))
        atTop (𝓝 (haagerupDisint sk L x (lp.single 2 g w))) := fun g w ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M_bd : ℝ := B + ‖L‖ + 1
    have hM_pos : 0 < M_bd := by positivity
    obtain ⟨u_rat, hu_mem, hf⟩ := Metric.mem_closure_iff.mp
      ((denseRange_ratFiberSpanVec sk x).closure_eq ▸ Set.mem_univ w)
      (ε / (3 * M_bd)) (by positivity)
    obtain ⟨f, rfl⟩ := hu_mem
    rw [dist_eq_norm] at hf
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp (hrat g f) (ε / 3) (by positivity)
    refine ⟨J, fun j hj ↦ ?_⟩
    have h1 : ‖haagerupDisint sk (T j) x
        (lp.single 2 g w - lp.single 2 g (fiberSpanVec sk x (ratToComplexFinsupp f)))‖ <
        ε / 3 := by
      calc ‖haagerupDisint sk (T j) x
            (lp.single 2 g w - lp.single 2 g (fiberSpanVec sk x (ratToComplexFinsupp f)))‖
          ≤ ‖haagerupDisint sk (T j) x‖ *
              ‖lp.single (E := fun _ : DyadicG ↦ fiberSubspace sk x) 2 g w -
                lp.single 2 g (fiberSpanVec sk x (ratToComplexFinsupp f))‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ B * ‖w - fiberSpanVec sk x (ratToComplexFinsupp f)‖ := by
            rw [← lp.single_sub, lp.norm_single (by norm_num)]
            exact mul_le_mul ((norm_haagerupDisint_le sk (T j) x).trans (hT_bd j))
              le_rfl (norm_nonneg _) hB
        _ ≤ M_bd * ‖w - fiberSpanVec sk x (ratToComplexFinsupp f)‖ := by
            gcongr; dsimp [M_bd]; linarith [norm_nonneg L]
        _ < M_bd * (ε / (3 * M_bd)) := by gcongr
        _ = ε / 3 := by field_simp
    have h2 : ‖haagerupDisint sk (T j) x
          (lp.single 2 g (fiberSpanVec sk x (ratToComplexFinsupp f))) -
        haagerupDisint sk L x
          (lp.single 2 g (fiberSpanVec sk x (ratToComplexFinsupp f)))‖ < ε / 3 := by
      simpa [dist_eq_norm] using hJ j hj
    have h3 : ‖haagerupDisint sk L x
        (lp.single 2 g (fiberSpanVec sk x (ratToComplexFinsupp f)) - lp.single 2 g w)‖ <
        ε / 3 := by
      calc ‖haagerupDisint sk L x
            (lp.single 2 g (fiberSpanVec sk x (ratToComplexFinsupp f)) - lp.single 2 g w)‖
          ≤ ‖haagerupDisint sk L x‖ *
              ‖lp.single (E := fun _ : DyadicG ↦ fiberSubspace sk x) 2 g
                (fiberSpanVec sk x (ratToComplexFinsupp f)) - lp.single 2 g w‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖L‖ * ‖w - fiberSpanVec sk x (ratToComplexFinsupp f)‖ := by
            rw [← lp.single_sub, lp.norm_single (by norm_num), norm_sub_rev]
            exact mul_le_mul (norm_haagerupDisint_le sk L x)
              le_rfl (norm_nonneg _) (norm_nonneg L)
        _ ≤ M_bd * ‖w - fiberSpanVec sk x (ratToComplexFinsupp f)‖ := by
            gcongr; dsimp [M_bd]; linarith
        _ < M_bd * (ε / (3 * M_bd)) := by gcongr
        _ = ε / 3 := by field_simp
    rw [dist_eq_norm]
    calc ‖haagerupDisint sk (T j) x (lp.single 2 g w) -
            haagerupDisint sk L x (lp.single 2 g w)‖
        = ‖haagerupDisint sk (T j) x
              (lp.single 2 g w - lp.single 2 g (fiberSpanVec sk x (ratToComplexFinsupp f))) +
            (haagerupDisint sk (T j) x
                (lp.single 2 g (fiberSpanVec sk x (ratToComplexFinsupp f))) -
              haagerupDisint sk L x
                (lp.single 2 g (fiberSpanVec sk x (ratToComplexFinsupp f)))) +
            haagerupDisint sk L x
              (lp.single 2 g (fiberSpanVec sk x (ratToComplexFinsupp f)) - lp.single 2 g w)‖ := by
          simp only [map_sub]; congr 1; abel
      _ ≤ ‖haagerupDisint sk (T j) x
              (lp.single 2 g w - lp.single 2 g (fiberSpanVec sk x (ratToComplexFinsupp f)))‖ +
            ‖haagerupDisint sk (T j) x
                (lp.single 2 g (fiberSpanVec sk x (ratToComplexFinsupp f))) -
              haagerupDisint sk L x
                (lp.single 2 g (fiberSpanVec sk x (ratToComplexFinsupp f)))‖ +
            ‖haagerupDisint sk L x
              (lp.single 2 g (fiberSpanVec sk x (ratToComplexFinsupp f)) -
                lp.single 2 g w)‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr; exact norm_add_le _ _
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2) h3
      _ = ε := by ring
  have hfin : ∀ F : Finset DyadicG, ∀ u : HaagerupSpace (fiberSubspace sk x),
      Tendsto (fun j ↦ haagerupDisint sk (T j) x (∑ g ∈ F, lp.single 2 g (u g)))
        atTop (𝓝 (haagerupDisint sk L x (∑ g ∈ F, lp.single 2 g (u g)))) := fun F u ↦ by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert g s hgs ih =>
        simp_rw [Finset.sum_insert hgs, map_add]
        exact (hsingle_w g (u g)).add ih
  intro u
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M_bd : ℝ := B + ‖L‖ + 1
  have hM_pos : 0 < M_bd := by positivity
  have hhas := lp.hasSum_single (E := fun _ : DyadicG ↦ fiberSubspace sk x) (p := 2)
    (by norm_num) u
  rw [HasSum, Metric.tendsto_nhds] at hhas
  obtain ⟨F, hF⟩ := eventually_atTop.mp (hhas (ε / (3 * M_bd)) (by positivity))
  have hFu : ‖u - ∑ g ∈ F, lp.single 2 g (u g)‖ < ε / (3 * M_bd) := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact hF F Finset.Subset.rfl
  let uF : HaagerupSpace (fiberSubspace sk x) := ∑ g ∈ F, lp.single 2 g (u g)
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp (hfin F u) (ε / 3) (by positivity)
  refine ⟨J, fun j hj ↦ ?_⟩
  have h1 : ‖haagerupDisint sk (T j) x (u - uF)‖ < ε / 3 := by
    calc ‖haagerupDisint sk (T j) x (u - uF)‖
        ≤ ‖haagerupDisint sk (T j) x‖ * ‖u - uF‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ B * ‖u - uF‖ :=
          mul_le_mul_of_nonneg_right ((norm_haagerupDisint_le sk (T j) x).trans (hT_bd j))
            (norm_nonneg _)
      _ ≤ M_bd * ‖u - uF‖ := by gcongr; dsimp [M_bd]; linarith [norm_nonneg L]
      _ < M_bd * (ε / (3 * M_bd)) := by gcongr
      _ = ε / 3 := by field_simp
  have h2 : ‖haagerupDisint sk (T j) x uF - haagerupDisint sk L x uF‖ < ε / 3 := by
    simpa [uF, dist_eq_norm] using hJ j hj
  have h3 : ‖haagerupDisint sk L x (uF - u)‖ < ε / 3 := by
    calc ‖haagerupDisint sk L x (uF - u)‖
        ≤ ‖haagerupDisint sk L x‖ * ‖uF - u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖L‖ * ‖u - uF‖ := by
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_right (norm_haagerupDisint_le sk L x) (norm_nonneg _)
      _ ≤ M_bd * ‖u - uF‖ := by gcongr; dsimp [M_bd]; linarith
      _ < M_bd * (ε / (3 * M_bd)) := by gcongr
      _ = ε / 3 := by field_simp
  rw [dist_eq_norm]
  calc ‖haagerupDisint sk (T j) x u - haagerupDisint sk L x u‖
      = ‖haagerupDisint sk (T j) x (u - uF) +
          (haagerupDisint sk (T j) x uF - haagerupDisint sk L x uF) +
          haagerupDisint sk L x (uF - u)‖ := by
        simp only [map_sub]; congr 1; abel
    _ ≤ ‖haagerupDisint sk (T j) x (u - uF)‖ +
          ‖haagerupDisint sk (T j) x uF - haagerupDisint sk L x uF‖ +
          ‖haagerupDisint sk L x (uF - u)‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2) h3
    _ = ε := by ring

lemma haagerupDisint_lpDiagConst (sk : CountableSkeleton K N)
    (T : K →L[ℂ] K) (hT : ∀ n, T * sk.z n = sk.z n * T) :
    ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk (lpDiagConst T) x = lpDiagConst (disintOp sk T x) := by
  have hcomm : ∀ n, lpDiagConst T * lpDiagConst (sk.z n) =
      lpDiagConst (sk.z n) * lpDiagConst T := fun n ↦ by
    change lpDiagConstHom K T * lpDiagConstHom K (sk.z n) =
      lpDiagConstHom K (sk.z n) * lpDiagConstHom K T
    rw [← map_mul, ← map_mul, hT n]
  have hdis := ae_all_iff.mpr fun p : DyadicG × ℕ ↦
    haagerupDisint_disintHaagerupVec sk (lpDiagConst T) hcomm (lp.single 2 p.1 (sk.v₀ p.2))
  have hvec_op := ae_all_iff.mpr fun m : ℕ ↦ disintOp_disintVec sk T hT (sk.v₀ m)
  have hv₀ := ae_all_iff.mpr fun m : ℕ ↦ disintVec_v₀ sk m
  have hs_in := ae_all_iff.mpr fun p : DyadicG × ℕ ↦
    disintHaagerupVec_single sk p.1 (sk.v₀ p.2)
  have hs_out := ae_all_iff.mpr fun p : DyadicG × ℕ ↦
    disintHaagerupVec_single sk p.1 (T (sk.v₀ p.2))
  filter_upwards [hdis, hvec_op, hv₀, hs_in, hs_out] with x hdx hop hv hx_in hx_out
  refine haagerupSpace_ext_single_basis fun g m ↦ ?_
  have h1 := hdx (g, m); dsimp only at h1
  have h2 := hx_in (g, m); dsimp only at h2
  have h3 := hx_out (g, m); dsimp only at h3
  have hin : disintHaagerupVec sk (lp.single 2 g (sk.v₀ m)) x =
      lp.single 2 g (fiberSpanVec sk x (Finsupp.single m 1)) := by
    rw [h2, hv m]
  have hact : lpDiagConst T (lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.v₀ m)) =
      lp.single 2 g (T (sk.v₀ m)) := by
    apply lp.ext; funext g'
    rw [lpDiagConst_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    split_ifs with hg'
    · subst hg'; simp
    · simp
  have hrhs : lpDiagConst (disintOp sk T x)
      (lp.single 2 g (fiberSpanVec sk x (Finsupp.single m 1))) =
      lp.single 2 g (disintOp sk T x (fiberSpanVec sk x (Finsupp.single m 1))) := by
    apply lp.ext; funext g'
    rw [lpDiagConst_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    split_ifs with hg'
    · subst hg'; simp
    · simp
  rw [hrhs]
  conv_lhs => rw [← hin, h1, hact, h3]
  rw [← hv m, hop m]

lemma haagerupDisint_lpShift (sk : CountableSkeleton K N) (g : DyadicG) :
    ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk (lpShift (K := K) g) x = lpShift g := by
  have hcomm : ∀ n, lpShift (K := K) g * lpDiagConst (sk.z n) =
      lpDiagConst (sk.z n) * lpShift g :=
    fun n ↦ (lpShift_commute_lpDiagConst g (sk.z n)).symm
  have hdis := ae_all_iff.mpr fun p : DyadicG × ℕ ↦
    haagerupDisint_disintHaagerupVec sk (lpShift g) hcomm (lp.single 2 p.1 (sk.v₀ p.2))
  have hv₀ := ae_all_iff.mpr fun m : ℕ ↦ disintVec_v₀ sk m
  have hs_in := ae_all_iff.mpr fun p : DyadicG × ℕ ↦
    disintHaagerupVec_single sk p.1 (sk.v₀ p.2)
  have hs_out := ae_all_iff.mpr fun p : DyadicG × ℕ ↦
    disintHaagerupVec_single sk (p.1 + g) (sk.v₀ p.2)
  filter_upwards [hdis, hv₀, hs_in, hs_out] with x hdx hv hx_in hx_out
  refine haagerupSpace_ext_single_basis fun g' m ↦ ?_
  have h1 := hdx (g', m); dsimp only at h1
  have h2 := hx_in (g', m); dsimp only at h2
  have h3 := hx_out (g', m); dsimp only at h3
  have hin : disintHaagerupVec sk (lp.single 2 g' (sk.v₀ m)) x =
      lp.single 2 g' (fiberSpanVec sk x (Finsupp.single m 1)) := by
    rw [h2, hv m]
  rw [lpShift_single]
  conv_lhs => rw [← hin, h1, lpShift_single, h3, hv m]

lemma haagerupDisint_crossedRep (sk : CountableSkeleton K N)
    (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_comm : ∀ t n, U_mod t * sk.z n = sk.z n * U_mod t)
    (U_mod_x : ∀ x : CantorSpace, ℝ → (fiberSubspace sk x →L[ℂ] fiberSubspace sk x))
    (hx_unitary : ∀ x t,
      U_mod_x x t * star (U_mod_x x t) = 1 ∧ star (U_mod_x x t) * U_mod_x x t = 1)
    (hx_star : ∀ x t, star (U_mod_x x t) = U_mod_x x (-t))
    (hU_dis : ∀ g : DyadicG, ∀ᵐ x ∂skMeasure sk,
      disintOp sk (U_mod (dyadicToReal g)) x = U_mod_x x (dyadicToReal g))
    (T : K →L[ℂ] K) (hT : ∀ n, T * sk.z n = sk.z n * T) :
    ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk (crossedRep U_mod hU_unitary hU_star T) x =
        crossedRep (U_mod_x x) (hx_unitary x) (hx_star x) (disintOp sk T x) := by
  have hconj_comm : ∀ g : DyadicG, ∀ n,
      (U_mod (-dyadicToReal g) * T * U_mod (dyadicToReal g)) * sk.z n =
        sk.z n * (U_mod (-dyadicToReal g) * T * U_mod (dyadicToReal g)) := fun g n ↦ by
    calc (U_mod (-dyadicToReal g) * T * U_mod (dyadicToReal g)) * sk.z n
        = U_mod (-dyadicToReal g) * T * (sk.z n * U_mod (dyadicToReal g)) := by
          rw [mul_assoc, hU_comm]
      _ = U_mod (-dyadicToReal g) * (T * sk.z n) * U_mod (dyadicToReal g) := by
          simp only [mul_assoc]
      _ = U_mod (-dyadicToReal g) * (sk.z n * T) * U_mod (dyadicToReal g) := by rw [hT]
      _ = sk.z n * (U_mod (-dyadicToReal g) * T * U_mod (dyadicToReal g)) := by
          simp only [← mul_assoc, hU_comm]
  have hcomm : ∀ n, crossedRep U_mod hU_unitary hU_star T * lpDiagConst (sk.z n) =
      lpDiagConst (sk.z n) * crossedRep U_mod hU_unitary hU_star T := fun n ↦ by
    ext1 ξ; apply lp.ext; funext g
    simp only [mul_apply_eq_comp, crossedRep_apply, lpDiagConst_apply]
    have hc := congrArg (fun S : K →L[ℂ] K ↦ S (ξ g)) (hconj_comm g n)
    simpa [mul_apply_eq_comp] using hc
  have hdis := ae_all_iff.mpr fun p : DyadicG × ℕ ↦
    haagerupDisint_disintHaagerupVec sk (crossedRep U_mod hU_unitary hU_star T) hcomm
      (lp.single 2 p.1 (sk.v₀ p.2))
  have hv₀ := ae_all_iff.mpr fun m : ℕ ↦ disintVec_v₀ sk m
  have hs_in := ae_all_iff.mpr fun p : DyadicG × ℕ ↦
    disintHaagerupVec_single sk p.1 (sk.v₀ p.2)
  have hs_out := ae_all_iff.mpr fun p : DyadicG × ℕ ↦
    disintHaagerupVec_single sk p.1
      ((U_mod (-dyadicToReal p.1) * T * U_mod (dyadicToReal p.1)) (sk.v₀ p.2))
  have hop_conj := ae_all_iff.mpr fun p : DyadicG × ℕ ↦
    disintOp_disintVec sk (U_mod (-dyadicToReal p.1) * T * U_mod (dyadicToReal p.1))
      (hconj_comm p.1) (sk.v₀ p.2)
  have hmul1 := ae_all_iff.mpr fun g : DyadicG ↦
    disintOp_mul sk (U_mod (dyadicToReal g)) (U_mod (-dyadicToReal g) * T)
      (hU_comm _) (fun n ↦ by rw [mul_assoc, hT, ← mul_assoc, hU_comm, mul_assoc])
  have hmul2 := ae_all_iff.mpr fun g : DyadicG ↦
    disintOp_mul sk T (U_mod (-dyadicToReal g)) hT (hU_comm _)
  have hU_neg : ∀ g : DyadicG, ∀ᵐ x ∂skMeasure sk,
      disintOp sk (U_mod (-dyadicToReal g)) x = U_mod_x x (-dyadicToReal g) := fun g ↦ by
    have hdisg := hU_dis (-g)
    simpa [map_neg] using hdisg
  filter_upwards [hdis, hv₀, hs_in, hs_out, hop_conj, hmul1, hmul2,
    ae_all_iff.mpr hU_dis, ae_all_iff.mpr hU_neg]
    with x hdx hv hx_in hx_out hop hm1 hm2 hUp hUn
  refine haagerupSpace_ext_single_basis fun g m ↦ ?_
  have h1 := hdx (g, m); dsimp only at h1
  have h2 := hx_in (g, m); dsimp only at h2
  have h3 := hx_out (g, m); dsimp only at h3
  have h4 := hop (g, m); dsimp only at h4
  have hin : disintHaagerupVec sk (lp.single 2 g (sk.v₀ m)) x =
      lp.single 2 g (fiberSpanVec sk x (Finsupp.single m 1)) := by
    rw [h2, hv m]
  have hact : crossedRep U_mod hU_unitary hU_star T
      (lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.v₀ m)) =
      lp.single 2 g ((U_mod (-dyadicToReal g) * T * U_mod (dyadicToReal g)) (sk.v₀ m)) := by
    apply lp.ext; funext g'
    rw [crossedRep_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    split_ifs with hg'
    · subst hg'; simp
    · simp
  have hrhs : crossedRep (U_mod_x x) (hx_unitary x) (hx_star x) (disintOp sk T x)
      (lp.single 2 g (fiberSpanVec sk x (Finsupp.single m 1))) =
      lp.single 2 g ((U_mod_x x (-dyadicToReal g) * disintOp sk T x *
        U_mod_x x (dyadicToReal g)) (fiberSpanVec sk x (Finsupp.single m 1))) := by
    apply lp.ext; funext g'
    rw [crossedRep_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    split_ifs with hg'
    · subst hg'; simp
    · simp
  rw [hrhs]
  conv_lhs => rw [← hin, h1, hact, h3]
  rw [← hv m, ← h4, hm1 g, hm2 g, hUp g, hUn g]

end HaagerupOpDisintAlg

end VonNeumannAlgebra
