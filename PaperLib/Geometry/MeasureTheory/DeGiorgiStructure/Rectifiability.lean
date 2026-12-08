module

public import TauCeti.Analysis.BoundedVariation.Rectifiable
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary

import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.OneDim
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.BoundedVariation.LowerDensityEstimates

/-!
# Strict Countable `(n - 1)`-Rectifiability of the Reduced Boundary

This module proves the strict Lipschitz covering version of De Giorgi's structure theorem in all
finite dimensions `n ≥ 0`: for every additive Haar measure `μ` on a finite-dimensional real inner
product space `E`, open set `Ω ⊆ E`, and subset `s ⊆ E`, `TauCeti.reducedBoundary μ Ω s` is covered
everywhere (with no `μHE[n - 1]`-null remainder) by countably many Lipschitz maps defined on
subsets of `EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))`. Countable rectifiability itself
(`TauCeti.countablyRectifiable_reducedBoundary`) is re-exported from
`TauCeti.Analysis.BoundedVariation.Rectifiable`.

## Main declarations

- `TauCeti.exists_lipschitzWith_cover_reducedBoundary`: strict countable Lipschitz cover of
  `TauCeti.reducedBoundary μ Ω s` in all finite dimensions `n ≥ 0`.
-/

@[expose] public section

open Set Filter Metric Module MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace symmDiff Pointwise

namespace TauCeti

private lemma lipschitz_cover_of_cone_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (h1 : 1 ≤ finrank ℝ E) {v : E} (hv : ‖v‖ = 1)
    {P : Set E} (hcone : ∀ x ∈ P, ∀ y ∈ P, |⟪y - x, v⟫| ≤ (5 / 8 : ℝ) * ‖y - x‖) :
    ∃ (A : Set (EuclideanSpace ℝ (Fin (finrank ℝ E - 1)))) (f : A → E),
      LipschitzWith 2 f ∧ P ⊆ range f := by
  classical
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (hv ▸ one_ne_zero)
  have : Fact (finrank ℝ E = (finrank ℝ E - 1) + 1) := ⟨(Nat.sub_add_cancel h1).symm⟩
  let e : (ℝ ∙ v)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E - 1)) :=
    ((stdOrthonormalBasis ℝ (ℝ ∙ v)ᗮ).reindex
      (finCongr (Submodule.finrank_orthogonal_span_singleton hv0))).repr
  let π : E → (ℝ ∙ v)ᗮ := fun x ↦ ⟨x - ⟪x, v⟫ • v, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
    ring⟩
  let φ : E → EuclideanSpace ℝ (Fin (finrank ℝ E - 1)) := e ∘ π
  have hanti : ∀ x ∈ P, ∀ y ∈ P, ‖x - y‖ ≤ 2 * ‖φ x - φ y‖ := by
    intro x hx y hy
    have hw_orth : ⟪(x - y) - ⟪x - y, v⟫ • v, ⟪x - y, v⟫ • v⟫ = 0 := by
      rw [inner_sub_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hv]
      ring
    have hpy : ‖(π x - π y : (ℝ ∙ v)ᗮ)‖ ^ 2 = ‖x - y‖ ^ 2 - ⟪x - y, v⟫ ^ 2 := by
      have hsub : ((π x - π y : (ℝ ∙ v)ᗮ) : E) = (x - y) - ⟪x - y, v⟫ • v := by
        change (x - ⟪x, v⟫ • v) - (y - ⟪y, v⟫ • v) = (x - y) - ⟪x - y, v⟫ • v
        rw [inner_sub_left, sub_smul]; abel
      have hadd := norm_add_sq_real ((x - y) - ⟪x - y, v⟫ • v) (⟪x - y, v⟫ • v)
      rw [sub_add_cancel, hw_orth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hv,
        mul_one, sq_abs] at hadd
      change ‖((π x - π y : (ℝ ∙ v)ᗮ) : E)‖ ^ 2 = _
      rw [hsub]; linarith
    have hc := abs_le.mp (hcone y hy x hx)
    have hsq_in : ⟪x - y, v⟫ ^ 2 ≤ (25 / 64 : ℝ) * ‖x - y‖ ^ 2 := by nlinarith [norm_nonneg (x - y)]
    have hφ_norm : ‖φ x - φ y‖ = ‖(π x - π y : (ℝ ∙ v)ᗮ)‖ := by simp [φ, ← map_sub]
    have h4 : ‖x - y‖ ^ 2 ≤ 4 * ‖φ x - φ y‖ ^ 2 := by
      rw [hφ_norm, hpy]; linarith [sq_nonneg ‖x - y‖]
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by nlinarith [h4])
  let A : Set (EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) := φ '' P
  have hinj : InjOn φ P := fun x hx y hy hxy ↦ sub_eq_zero.mp <| norm_le_zero_iff.mp <| by
    simpa [hxy] using hanti x hx y hy
  choose g hgP hφg using fun a : A ↦ a.2
  refine ⟨A, g, LipschitzWith.of_dist_le_mul fun a b ↦ ?_, fun x hx ↦ ?_⟩
  · rw [NNReal.coe_ofNat, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa only [hφg a, hφg b] using hanti (g a) (hgP a) (g b) (hgP b)
  · exact ⟨⟨φ x, x, hx, rfl⟩, hinj (hgP ⟨φ x, x, hx, rfl⟩) hx (hφg ⟨φ x, x, hx, rfl⟩)⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma abs_inner_sub_outerNormal_le_half_norm {Ω : Opens E} {s : Set E} {C : ℝ≥0}
    {x y : E} {r : ℝ} (hxy : r = ‖y - x‖) (hr : 0 < r)
    (hy_in : ENNReal.ofReal ((r / 4) ^ finrank ℝ E) ≤ C * volume (s ∩ ball y (r / 4)))
    (hy_out : ENNReal.ofReal ((r / 4) ^ finrank ℝ E) ≤ C * volume (ball y (r / 4) \ s))
    (hblow : (C : ℝ≥0∞) * volume ((((fun w ↦ x + r • w) ⁻¹' s) ∆
      {w : E | ⟪w, outerNormal volume Ω s x⟫ < 0}) ∩ closedBall 0 2) <
      ENNReal.ofReal ((1 / 4 : ℝ) ^ finrank ℝ E))
    (hx_mem : x ∈ reducedBoundary volume Ω s) :
    |⟪y - x, outerNormal volume Ω s x⟫| ≤ r / 2 := by
  set ν := outerNormal volume Ω s x
  have hν1 : ‖ν‖ = 1 := norm_outerNormal hx_mem
  have hr_pow : ENNReal.ofReal (r ^ finrank ℝ E) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne'
  let Δ := (((fun w ↦ x + r • w) ⁻¹' s) ∆ {w : E | ⟪w, ν⟫ < 0}) ∩ closedBall 0 2
  have hvol_img : volume ((fun w : E ↦ x + r • w) '' Δ) =
      ENNReal.ofReal (r ^ finrank ℝ E) * volume Δ := by
    have himg : (fun w : E ↦ x + r • w) '' Δ = (fun z ↦ z + (-x)) ⁻¹' (r • Δ) := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩; simpa [add_comm x (r • w)] using Set.smul_mem_smul_set hw
      · rintro ⟨w, hw, hwz⟩
        exact ⟨w, hw, by
          have hz : z - x = r • w := by simpa [sub_eq_add_neg] using hwz.symm
          simpa [add_comm] using (eq_add_of_sub_eq hz).symm⟩
    rw [himg, measure_preimage_add_right, Measure.addHaar_smul volume, abs_of_pos (pow_pos hr _)]
  have hpow_eq : ENNReal.ofReal ((r / 4) ^ finrank ℝ E) =
      ENNReal.ofReal (r ^ finrank ℝ E) * ENNReal.ofReal ((1 / 4 : ℝ) ^ finrank ℝ E) := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.le _), ← mul_pow, mul_one_div]
  have hcb2 {z : E} (hzB : z ∈ ball y (r / 4)) :
      r⁻¹ • (z - x) ∈ closedBall (0 : E) 2 ∧ |⟪z - y, ν⟫| ≤ r / 4 := by
    have hzy : ‖z - y‖ < r / 4 := by simpa [dist_eq_norm] using hzB
    refine ⟨?_, (abs_real_inner_le_norm (z - y) ν).trans (by simpa [hν1] using hzy.le)⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (inv_mul_le_iff₀ hr).mpr <| by
      calc ‖z - x‖ = ‖(z - y) + (y - x)‖ := by congr 1; abel
        _ ≤ ‖z - y‖ + ‖y - x‖ := norm_add_le _ _
        _ ≤ r * 2 := by linarith [hxy]
  rw [abs_le]
  constructor
  · by_contra! hlt
    have hsub : ball y (r / 4) \ s ⊆ (fun w ↦ x + r • w) '' Δ := fun z ⟨hzB, hzs⟩ ↦ by
      obtain ⟨hcb, hin⟩ := hcb2 hzB
      refine ⟨r⁻¹ • (z - x), ⟨Or.inr ⟨?_, by simpa [smul_inv_smul₀ hr.ne'] using hzs⟩, hcb⟩,
        by simp [smul_inv_smul₀ hr.ne']⟩
      rw [mem_ofPred_eq, real_inner_smul_left, show z - x = (y - x) + (z - y) by abel,
        inner_add_left]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hr) (by linarith [abs_le.mp hin])
    have hle := hy_out.trans (mul_le_mul_right (measure_mono hsub) (C : ℝ≥0∞))
    rw [hvol_img, hpow_eq, ← mul_assoc, mul_comm (C : ℝ≥0∞), mul_assoc] at hle
    exact not_lt_of_ge ((ENNReal.mul_le_mul_iff_right hr_pow ENNReal.ofReal_ne_top).mp hle) hblow
  · by_contra! hgt
    have hsub : s ∩ ball y (r / 4) ⊆ (fun w ↦ x + r • w) '' Δ := fun z ⟨hzs, hzB⟩ ↦ by
      obtain ⟨hcb, hin⟩ := hcb2 hzB
      refine ⟨r⁻¹ • (z - x), ⟨Or.inl ⟨by simpa [smul_inv_smul₀ hr.ne'] using hzs, ?_⟩, hcb⟩,
        by simp [smul_inv_smul₀ hr.ne']⟩
      rw [mem_ofPred_eq, not_lt, real_inner_smul_left, show z - x = (y - x) + (z - y) by abel,
        inner_add_left]
      exact mul_nonneg (inv_nonneg.mpr hr.le) (by linarith [abs_le.mp hin])
    have hle := hy_in.trans (mul_le_mul_right (measure_mono hsub) (C : ℝ≥0∞))
    rw [hvol_img, hpow_eq, ← mul_assoc, mul_comm (C : ℝ≥0∞), mul_assoc] at hle
    exact not_lt_of_ge ((ENNReal.mul_le_mul_iff_right hr_pow ENNReal.ofReal_ne_top).mp hle) hblow

private lemma exists_lipschitzWith_cover_of_finrank_ge_two (hn : 2 ≤ finrank ℝ E)
    (Ω : Opens E) (s : Set E) :
    ∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin (finrank ℝ E - 1)))) (f : ∀ i, A i → E),
      (∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i)) ∧ reducedBoundary volume Ω s ⊆ ⋃ i, range (f i) := by
  classical
  set q := NNReal.conjExponent (finrank ℝ E)
  have hp : NNReal.HolderConjugate (finrank ℝ E) q := .conjExponent (by exact_mod_cast hn)
  let C₀ : ℝ≥0 :=
    ((1 + 2) * finrank ℝ E * eLpNormLESNormFDerivOneConst (volume : Measure E) q) ^ finrank ℝ E
  let C : ℝ≥0 := C₀ + 1
  have h1 : 1 ≤ finrank ℝ E := by omega
  let d : ℕ → E := TopologicalSpace.denseSeq E
  have hd_dense : DenseRange d := TopologicalSpace.denseRange_denseSeq E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  obtain ⟨v₀, hv₀_ne⟩ := exists_ne (0 : E)
  let u₀ : E := ‖v₀‖⁻¹ • v₀
  have hu₀ : ‖u₀‖ = 1 := by simp [u₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
  let vseq : ℕ → E := fun j ↦ if d j = 0 then u₀ else ‖d j‖⁻¹ • d j
  have hvseq_norm (j : ℕ) : ‖vseq j‖ = 1 := by
    dsimp only [vseq]; split_ifs with hdj
    · exact hu₀
    · simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdj)]
  have hvseq_approx {ν : E} (hν : ‖ν‖ = 1) : ∃ j : ℕ, ‖ν - vseq j‖ ≤ 1 / 8 := by
    obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hd_dense ν (1 / 16) (by norm_num)
    rw [dist_eq_norm] at hj
    have hdiff_norm : |‖d j‖ - 1| ≤ ‖d j - ν‖ := by simpa [hν] using abs_norm_sub_norm_le (d j) ν
    have hdj_pos : 0 < ‖d j‖ := by
      rw [norm_sub_rev] at hj; linarith [(abs_le.mp hdiff_norm).1]
    refine ⟨j, ?_⟩
    simp only [vseq, norm_ne_zero_iff.mp hdj_pos.ne', ↓reduceIte]
    have hdecomp : ν - ‖d j‖⁻¹ • d j = (ν - d j) + (‖d j‖ - 1) • (‖d j‖⁻¹ • d j) := by
      rw [sub_smul, smul_smul, mul_inv_cancel₀ hdj_pos.ne', one_smul, one_smul]; abel
    calc ‖ν - ‖d j‖⁻¹ • d j‖
        ≤ ‖ν - d j‖ + ‖(‖d j‖ - 1) • (‖d j‖⁻¹ • d j)‖ := hdecomp ▸ norm_add_le _ _
      _ = ‖ν - d j‖ + |‖d j‖ - 1| := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs,
            Real.norm_of_nonneg (inv_nonneg.mpr hdj_pos.le), inv_mul_cancel₀ hdj_pos.ne', mul_one]
      _ ≤ 1 / 8 := by rw [norm_sub_rev] at hdiff_norm; linarith
  let P (j m l : ℕ) : Set E := {x ∈ reducedBoundary volume Ω s ∩ ball (d l) ((2 * (m + 1 : ℝ))⁻¹) |
      ‖outerNormal volume Ω s x - vseq j‖ ≤ 1 / 8 ∧
      (∀ ρ ∈ Ioc 0 (2 * ((m + 1 : ℝ)⁻¹)),
        ENNReal.ofReal (ρ ^ finrank ℝ E) ≤ C * volume (s ∩ ball x ρ) ∧
        ENNReal.ofReal (ρ ^ finrank ℝ E) ≤ C * volume (ball x ρ \ s)) ∧
      (∀ r ∈ Ioc 0 (2 * ((m + 1 : ℝ)⁻¹)), (C : ℝ≥0∞) * volume ((((fun w ↦ x + r • w) ⁻¹' s) ∆
          {w : E | ⟪w, outerNormal volume Ω s x⟫ < 0}) ∩ closedBall 0 2) <
          ENNReal.ofReal ((1 / 4 : ℝ) ^ finrank ℝ E))}
  have hP_cone (j m l : ℕ) :
      ∀ x ∈ P j m l, ∀ y ∈ P j m l, |⟪y - x, vseq j⟫| ≤ (5 / 8 : ℝ) * ‖y - x‖ := by
    intro x hx y hy
    rcases eq_or_ne x y with rfl | hxy_ne
    · simp
    set r := ‖y - x‖
    have hr_pos : 0 < r := norm_sub_pos_iff.mpr hxy_ne.symm
    have hr_lt : r < ((m + 1 : ℝ)⁻¹) := by
      have hx_b : dist x (d l) < (2 * (m + 1 : ℝ))⁻¹ := hx.1.2
      have hy_b : dist y (d l) < (2 * (m + 1 : ℝ))⁻¹ := hy.1.2
      have hsum : (2 * (m + 1 : ℝ))⁻¹ + (2 * (m + 1 : ℝ))⁻¹ = ((m + 1 : ℝ)⁻¹) := by field_simp; ring
      calc r = dist y x := (dist_eq_norm y x).symm
        _ ≤ dist y (d l) + dist x (d l) := by rw [dist_comm x]; exact dist_triangle y (d l) x
        _ < ((m + 1 : ℝ)⁻¹) := by linarith
    have hr4_mem : r / 4 ∈ Ioc 0 (2 * ((m + 1 : ℝ)⁻¹)) :=
      ⟨by positivity, by linarith [show (0 : ℝ) < ((m + 1 : ℝ)⁻¹) by positivity]⟩
    have hr_mem : r ∈ Ioc 0 (2 * ((m + 1 : ℝ)⁻¹)) :=
      ⟨hr_pos, by linarith [show (0 : ℝ) < ((m + 1 : ℝ)⁻¹) by positivity]⟩
    have h12 := abs_inner_sub_outerNormal_le_half_norm rfl hr_pos
      (hy.2.2.1 (r / 4) hr4_mem).1 (hy.2.2.1 (r / 4) hr4_mem).2 (hx.2.2.2 r hr_mem) hx.1.1
    have herr : |⟪y - x, vseq j - outerNormal volume Ω s x⟫| ≤ (1 / 8 : ℝ) * r := by
      have hle1 : |⟪y - x, vseq j - outerNormal volume Ω s x⟫| ≤
          r * ‖outerNormal volume Ω s x - vseq j‖ := by
        simpa only [r, norm_sub_rev (vseq j)] using
          abs_real_inner_le_norm (y - x) (vseq j - outerNormal volume Ω s x)
      nlinarith [hx.2.1, hr_pos.le]
    rw [show ⟪y - x, vseq j⟫ = ⟪y - x, outerNormal volume Ω s x⟫ +
      ⟪y - x, vseq j - outerNormal volume Ω s x⟫ by rw [← inner_add_right, add_sub_cancel]]
    linarith [abs_add_le ⟪y - x, outerNormal volume Ω s x⟫
      ⟪y - x, vseq j - outerNormal volume Ω s x⟫]
  have hP_lip (j m l : ℕ) := lipschitz_cover_of_cone_bound h1 (hvseq_norm j) (hP_cone j m l)
  have hcov : reducedBoundary volume Ω s ⊆ ⋃ (j : ℕ) (m : ℕ) (l : ℕ), P j m l := fun x hx ↦ by
    obtain ⟨j, hj⟩ := hvseq_approx (norm_outerNormal hx)
    have hlow1 := eventually_ofReal_pow_le_mul_measure_inter_ball hp hx one_lt_two
    have hlow2 := eventually_ofReal_pow_le_mul_measure_ball_sdiff hp hx one_lt_two
    have hblow_lim : Tendsto (fun r : ℝ ↦ (C : ℝ≥0∞) * volume ((((fun w ↦ x + r • w) ⁻¹' s) ∆
        {w : E | ⟪w, outerNormal volume Ω s x⟫ < 0}) ∩ closedBall 0 2)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul
        (tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter hn hx
          (isCompact_closedBall 0 2)) (Or.inr ENNReal.coe_ne_top)
    have hev := (hlow1.and hlow2).and (hblow_lim.eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ finrank ℝ E))))
    obtain ⟨δ, hδ, hδ_ev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
    have hm_le : 2 * ((m + 1 : ℝ)⁻¹) < δ := by
      rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      nlinarith [(div_lt_iff₀ (show 0 < δ from hδ)).mp hm]
    obtain ⟨l, hl⟩ := Metric.denseRange_iff.mp hd_dense x ((2 * (m + 1 : ℝ))⁻¹) (by positivity)
    refine mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨l,
      ⟨hx, mem_ball.mpr hl⟩, hj, ?_, fun r hr ↦ (hδ_ev ⟨hr.1, hr.2.trans_lt hm_le⟩).2⟩⟩⟩
    intro ρ hρ
    obtain ⟨⟨h1', h2'⟩, _⟩ := hδ_ev ⟨hρ.1, hρ.2.trans_lt hm_le⟩
    have hC_le : (((1 + 2) * finrank ℝ E *
        eLpNormLESNormFDerivOneConst (volume : Measure E) q : ℝ≥0) : ℝ≥0∞) ^ finrank ℝ E ≤ C := by
      rw [← ENNReal.coe_pow]; exact ENNReal.coe_le_coe.mpr le_self_add
    exact ⟨h1'.trans (mul_le_mul_left hC_le _), h2'.trans (mul_le_mul_left hC_le _)⟩
  let dec (i : ℕ) : ℕ × ℕ × ℕ :=
    ((Nat.unpair i).1, (Nat.unpair (Nat.unpair i).2).1, (Nat.unpair (Nat.unpair i).2).2)
  choose A f hf_lip hf_cov using fun i : ℕ ↦ hP_lip (dec i).1 (dec i).2.1 (dec i).2.2
  refine ⟨A, f, fun i ↦ ⟨2, hf_lip i⟩, fun x hx ↦ ?_⟩
  rcases mem_iUnion.mp (hcov hx) with ⟨j, hx⟩; rcases mem_iUnion.mp hx with ⟨m, hx⟩
  rcases mem_iUnion.mp hx with ⟨l, hxl⟩
  let i : ℕ := Nat.pair j (Nat.pair m l)
  exact mem_iUnion.mpr ⟨i, hf_cov i (by simpa [dec, i] using hxl)⟩

/-- **Strict countable `(n - 1)`-rectifiability of the reduced boundary.** For every additive Haar
measure `μ` on a finite-dimensional real inner product space `E`, open set `Ω ⊆ E`, and subset
`s ⊆ E`, `TauCeti.reducedBoundary μ Ω s` is covered everywhere (without `μHE[n - 1]`-null
remainder) by countably many Lipschitz maps defined on subsets of
`EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))`. -/
theorem exists_lipschitzWith_cover_reducedBoundary {μ : Measure E} [μ.IsAddHaarMeasure]
    (Ω : Opens E) (s : Set E) :
    ∃ (A : ℕ → Set (EuclideanSpace ℝ (Fin (finrank ℝ E - 1)))) (f : ∀ i, A i → E),
      (∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i)) ∧ reducedBoundary μ Ω s ⊆ ⋃ i, range (f i) := by
  rw [reducedBoundary_eq_volume]
  rcases lt_trichotomy (finrank ℝ E) 1 with h0 | h1 | hn2
  · rw [reducedBoundary_eq_empty_of_finrank_eq_zero (by omega)]
    exact ⟨fun _ ↦ ∅, fun _ x ↦ x.2.elim, fun _ ↦ ⟨0, fun x ↦ x.2.elim⟩, empty_subset _⟩
  · have hcnt := countable_reducedBoundary_of_finrank_eq_one h1 Ω s
    rcases (reducedBoundary volume Ω s).eq_empty_or_nonempty with he | hne
    · rw [he]; exact ⟨fun _ ↦ ∅, fun _ x ↦ x.2.elim, fun _ ↦ ⟨0, fun x ↦ x.2.elim⟩, empty_subset _⟩
    · obtain ⟨g, hg⟩ := hcnt.exists_eq_range hne
      refine ⟨fun _ ↦ univ, fun i _ ↦ g i, fun i ↦ ⟨0, LipschitzWith.const (g i)⟩, ?_⟩
      rw [hg]; rintro _ ⟨i, rfl⟩; exact mem_iUnion.mpr ⟨i, ⟨0, mem_univ 0⟩, rfl⟩
  · exact exists_lipschitzWith_cover_of_finrank_ge_two hn2 Ω s

end TauCeti
