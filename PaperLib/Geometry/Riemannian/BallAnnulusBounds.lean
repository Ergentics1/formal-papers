/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.AsymptoticVolume
public import PaperLib.Geometry.Riemannian.FlatTorus

import PaperLib.Geometry.Riemannian.OptimalTransportStability
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bound

/-!
# Geodesic Ball and Annulus Volume Bounds on Compact Riemannian Manifolds

Formalization (under standard Lean axioms) of uniform two-sided polynomial geodesic ball volume
bounds
`c * r ^ N ≤ Vol_g(B(x, r)) ≤ C * r ^ N` and uniform radial Lipschitz geodesic annulus volume bounds
`Vol_g(B(x, r + δ) \ B(x, r)) ≤ C * δ` on arbitrary compact boundaryless smooth Riemannian
`N`-manifolds (`N ≥ 1`), together with the canonical Riemannian metric-space carrier and exact
closed-form ball and annulus volume formulas on the flat unit torus `𝕋ⁿ = (ℝ / ℤ)ⁿ`, and
domain-authentic non-vacuity and hypothesis-sharpness witnesses.

## Main declarations

- **Part 1 (`TauCeti.Manifold`)**:
  - `TauCeti.Manifold.exists_ricci_lower_bound_of_compactSpace`,
    `TauCeti.Manifold.radialAreaDensity_eq_one_of_finrank_eq_one_of_compactSpace`,
    `TauCeti.Manifold.exists_radialAreaDensity_le_of_compactSpace`: uniform Ricci lower bound and
    pre-cut radial area density bound on compact manifolds (`N ≥ 1`).
  - `TauCeti.Manifold.riemannianVolume_ball_ge_mul_pow`,
    `TauCeti.Manifold.riemannianVolume_annulus_le_mul_sub_of_nonneg`,
    `TauCeti.Manifold.riemannianVolume_annulus_le_mul_sub`,
    `TauCeti.Manifold.riemannianVolume_ball_le_mul_pow`,
    `TauCeti.Manifold.tendsto_riemannianVolume_ball_zero`: uniform ball lower, annulus upper
    (for `0 ≤ r` and `0 < r`), global ball upper, and small-radius vanishing volume bounds.
  - `TauCeti.Manifold.riemannianVolume_ball_div_totalVolume_bounds`,
    `TauCeti.Manifold.riemannianVolume_annulus_div_totalVolume_le_mul_sub_of_nonneg`,
    `TauCeti.Manifold.riemannianVolume_annulus_div_totalVolume_le_mul_sub`: normalized
    probability-volume ball and annulus bounds.
- **Part 2 (`UnitAddTorus`)**:
  - `UnitAddTorus.FlatRiemannian`, `UnitAddTorus.flatRiemannian_def`,
    `UnitAddTorus.ofEuclideanFlatRiemannian`,
    `UnitAddTorus.isLocalRiemannianIsometry_ofEuclideanFlatRiemannian`: canonical smooth Riemannian
    metric-space carrier on `𝕋ⁿ` and universal covering local Riemannian isometry.
  - `UnitAddTorus.riemannianTotalVolume_flatRiemannian`,
    `UnitAddTorus.ball_eq_image_torusBall`,
    `UnitAddTorus.riemannianVolume_ball_flatRiemannian_toReal`,
    `UnitAddTorus.riemannianVolume_annulus_flatRiemannian`: exact geodesic ball identification and
    closed-form total, ball, and annulus volume formulas on `FlatRiemannian n`.
- **Part 3 (`TauCeti.Manifold`)**:
  - `TauCeti.Manifold.riemannianVolume_euclideanSpace`,
    `TauCeti.Manifold.exists_ballAnnulusBounds_witness_flatTorus`,
    `TauCeti.Manifold.compactness_and_radius_sharpness_euclideanSpace_and_flatTorus`,
    `TauCeti.Manifold.finrank_pos_sharpness_euclideanSpace_zero`.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function InnerProductSpace Manifold MeasureTheory Metric
  Module Set
open PaperLib.Geometry.Riemannian
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace TauCeti
  Topology

/-! ### 1. Compact Riemannian `N`-manifold ball and annulus volume bounds (`N ≥ 1`) -/

namespace TauCeti.Manifold

section CompactVolumeBounds

private theorem sinh_le_mul_exp_aux {x : ℝ} : Real.sinh x ≤ x * Real.exp x := by
  rw [Real.sinh_eq]
  have h := mul_le_mul_of_nonneg_right
    (show 1 - 2 * x ≤ Real.exp (-2 * x) by linarith [Real.add_one_le_exp (-2 * x)])
    (Real.exp_pos x).le
  rw [← Real.exp_add, show -2 * x + x = -x by ring] at h; linarith

private theorem modelSine_neg_le_mul_exp_aux {κ : ℝ} (hκ : 0 ≤ κ) (r : ℝ) :
    modelSine (-κ) r ≤ r * Real.exp (Real.sqrt κ * r) := by
  rcases hκ.eq_or_lt with rfl | hκpos
  · simp
  · have hsq : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκpos
    rw [modelSine_of_neg (neg_lt_zero.mpr hκpos), neg_neg, div_le_iff₀ hsq]
    linarith [sinh_le_mul_exp_aux (x := Real.sqrt κ * r)]

private theorem toSphere_univ_eq_ofReal_unitSphereVolume {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere univ =
      ENNReal.ofReal (unitSphereVolume n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), Measure.toSphere_apply_univ, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, finrank_euclideanSpace_fin,
    ← modelBallVolume_zero_curvature hn zero_le_one, modelBallVolume_zero_eq hn zero_le_one]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  congr 1; field_simp [hn0]; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

omit [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [IsRiemannianManifold I M] in
/-- **Uniform Ricci curvature lower bound on compact Riemannian manifolds** (`N ≥ 2`):
`Ric_g(w, w) ≥ -(N - 1) * κ * ‖w‖²` for some `κ ≥ 0`. -/
theorem exists_ricci_lower_bound_of_compactSpace (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * (-κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨C₀, hC₀⟩ := CovariantDerivative.exists_norm_curvatureTensor_le_of_isCompact
    (F := E) (V := fun x : M ↦ TangentSpace I x) (leviCivitaConnection I M) isCompact_univ
  let C : ℝ := max 0 C₀
  let n := Module.finrank ℝ E
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdim
    linarith
  refine ⟨(n : ℝ) * C / ((n : ℝ) - 1),
    div_nonneg (mul_nonneg (Nat.cast_nonneg n) (le_max_left 0 C₀)) hn1_pos.le, fun x w ↦ ?_⟩
  let b := (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
    (finCongr (TauCeti.finrank_tangentSpace (I := I) x))
  rw [(leviCivitaConnection I M).ricciTensor_eq_sum_inner x b w w]
  have hterm : ∀ i : Fin n, -C * ‖w‖ ^ 2 ≤
      ⟪b i, (leviCivitaConnection I M).curvatureTensor x (b i) w w⟫_ℝ := fun i ↦ by
    have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    have hcurv : ‖(leviCivitaConnection I M).curvatureTensor x (b i) w w‖ ≤ C * ‖w‖ ^ 2 := by
      calc ‖(leviCivitaConnection I M).curvatureTensor x (b i) w w‖
          ≤ C₀ * ‖b i‖ * ‖w‖ * ‖w‖ := hC₀ x (mem_univ x) (b i) w w
        _ ≤ C * 1 * ‖w‖ * ‖w‖ := by rw [hbi]; gcongr; exact le_max_right 0 C₀
        _ = C * ‖w‖ ^ 2 := by ring
    have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (b i)
      ((leviCivitaConnection I M).curvatureTensor x (b i) w w))
    rw [hbi, one_mul] at hcs; linarith
  calc ((n : ℝ) - 1) * (-((n : ℝ) * C / ((n : ℝ) - 1))) * ‖w‖ ^ 2
      = ∑ _ : Fin n, (-C * ‖w‖ ^ 2) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn1_pos.ne']
    _ ≤ ∑ i : Fin n, ⟪b i, (leviCivitaConnection I M).curvatureTensor x (b i) w w⟫_ℝ :=
          Finset.sum_le_sum fun i _ ↦ hterm i

omit [MeasurableSpace M] [BorelSpace M] in
/-- **1D radial area density identity** (`finrank = 1`) on compact Riemannian manifolds:
`radialAreaDensity I M x u t = 1` for every unit tangent vector `‖u‖ = 1` and `t : ℝ`. -/
theorem radialAreaDensity_eq_one_of_finrank_eq_one_of_compactSpace
    (hdim1 : Module.finrank ℝ E = 1) (x : M) {u : TangentSpace I x} (hu : ‖u‖ = 1) (t : ℝ) :
    radialAreaDensity I M x u t = 1 := by
  have hexp : t • u ∈ expDomain I M x := by
    rw [expDomain_eq_univ_of_completeSpace]; exact mem_univ _
  let T : TangentSpace I x →ₗ[ℝ] TangentSpace I (riemannianExp I M x (t • u)) :=
    (mfderiv 𝓘(ℝ, TangentSpace I x) I (riemannianExp I M x) (t • u)).toLinearMap
  have hTu : ⟪T u, T u⟫_ℝ = 1 := inner_mfderiv_riemannianExp_unit_radial hexp hu
  have horth : Orthonormal ℝ (fun _ : Fin 1 ↦ u) := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i; fin_cases j
    simp only [↓reduceIte, real_inner_self_eq_norm_sq, hu, one_pow]
  have hfin : Module.finrank ℝ (TangentSpace I x) = 1 :=
    (TauCeti.finrank_tangentSpace (I := I) x).trans hdim1
  let b1 : OrthonormalBasis (Fin 1) ℝ (TangentSpace I x) := OrthonormalBasis.mk horth
    (horth.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hfin])).ge
  have hsq : T.normDet ^ 2 = 1 := by
    have hg := LinearMap.normDet_sq_eq_det_gram T b1
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hg
    have hmat : Matrix.gram ℝ (fun k : Fin 1 ↦ T (b1 k)) = 1 := by
      ext i j; fin_cases i; fin_cases j
      simp only [Matrix.gram_apply, Matrix.one_apply, ↓reduceIte, b1, OrthonormalBasis.coe_mk]
      exact hTu
    rw [hg, hmat, Matrix.det_one]
  rw [radialAreaDensity_def, hdim1, Nat.sub_self, pow_zero, one_mul]
  exact (sq_eq_sq₀ (LinearMap.normDet_nonneg T) zero_le_one).mp (by rwa [one_pow])

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Unified pre-cut radial area density bound on compact manifolds** (`N ≥ 1`). -/
theorem exists_radialAreaDensity_le_of_compactSpace (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ κ ≥ 0, ∃ D > 0, ∀ (x : M) (u : TangentSpace I x), ‖u‖ = 1 →
      ∀ t : ℝ, 0 < t → ENNReal.ofReal t < cutTime I M x u →
        radialAreaDensity I M x u t ≤
          Real.exp (((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt κ * D) *
            t ^ (Module.finrank ℝ E - 1) ∧
        radialAreaDensity I M x u t ≤
          Real.exp (((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt κ * D) *
            D ^ (Module.finrank ℝ E - 1) := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let D : ℝ := Metric.diam (univ : Set M) + 1
  have hD_pos : 0 < D := add_pos_of_nonneg_of_pos Metric.diam_nonneg zero_lt_one
  have ht_le_D : ∀ (x : M) (u : TangentSpace I x), ‖u‖ = 1 →
      ∀ t : ℝ, 0 < t → ENNReal.ofReal t < cutTime I M x u → t ≤ D := fun x u hu t ht hcut ↦ by
    have hdist : dist x (riemannianExp I M x (t • u)) = t :=
      dist_riemannianExp_eq_of_le_cutTime hu ht.le hcut.le
    have hdiam : dist x (riemannianExp I M x (t • u)) ≤ Metric.diam (univ : Set M) :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
    linarith
  rcases eq_or_lt_of_le hdim with hN1 | hN2
  · refine ⟨0, le_rfl, D, hD_pos, fun x u hu t ht _ ↦ ?_⟩
    rw [radialAreaDensity_eq_one_of_finrank_eq_one_of_compactSpace hN1.symm x hu t, ← hN1]; simp
  · obtain ⟨κ, hκ, hRic⟩ := exists_ricci_lower_bound_of_compactSpace (I := I) (M := M) hN2
    refine ⟨κ, hκ, D, hD_pos, fun x u hu t ht hcut ↦ ?_⟩
    have htD : t ≤ D := ht_le_D x u hu t ht hcut
    have hbg := radialAreaDensity_le_modelSine_pow hN2 hRic x hu ht hcut
    have hs_pos : 0 ≤ modelSine (-κ) t :=
      (modelSine_pos ht fun hneg ↦ absurd hneg (by linarith)).le
    have hs_le : modelSine (-κ) t ≤ t * Real.exp (Real.sqrt κ * D) :=
      (modelSine_neg_le_mul_exp_aux hκ t).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left htD (Real.sqrt_nonneg κ))) ht.le)
    have hpow1 : radialAreaDensity I M x u t ≤
        Real.exp (((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt κ * D) *
          t ^ (Module.finrank ℝ E - 1) := by
      calc radialAreaDensity I M x u t
          ≤ (modelSine (-κ) t) ^ (Module.finrank ℝ E - 1) := hbg
        _ ≤ (t * Real.exp (Real.sqrt κ * D)) ^ (Module.finrank ℝ E - 1) :=
            pow_le_pow_left₀ hs_pos hs_le _
        _ = Real.exp (((Module.finrank ℝ E : ℝ) - 1) * Real.sqrt κ * D) *
              t ^ (Module.finrank ℝ E - 1) := by
            rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_sub (by omega), Nat.cast_one,
              mul_comm (t ^ _)]
            congr 2; ring
    exact ⟨hpow1, hpow1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le htD _)
      (Real.exp_pos _).le)⟩

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Uniform geodesic ball volume lower bound on compact Riemannian manifolds** (`N ≥ 1`):
`c * r ^ N ≤ (Vol_g(B(x, r))).toReal` for all `x : M` and `0 < r < r₀`. -/
theorem riemannianVolume_ball_ge_mul_pow (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ c > 0, ∃ r₀ > 0, ∀ (x : M) (r : ℝ), 0 < r → r < r₀ →
      c * r ^ (Module.finrank ℝ E) ≤
        (TauCeti.riemannianVolume I M (Metric.ball x r)).toReal := by
  let n := Module.finrank ℝ E
  obtain ⟨r₀, hr₀, hnorm⟩ :=
    PaperLib.Geometry.Riemannian.exists_pos_normal_chart_metric_equiv_of_compactSpace
      (I := I) (M := M) (c := 1 / 2) (C := 2) (by norm_num) (by norm_num) (by norm_num)
  let β : ℝ := modelBallVolume n 0 1
  have hβ_pos : 0 < β := modelBallVolume_pos hdim zero_lt_one
  let κ_lo : ℝ := (2 : ℝ) ^ (-(n : ℝ) / 2)
  have hκ_pos : 0 < κ_lo := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨κ_lo * β, mul_pos hκ_pos hβ_pos, r₀, hr₀, fun x r hr hr_lt ↦ ?_⟩
  let e := tangentEquivEuclidean (I := I) x
  have hmet : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀,
      ∀ ξ : EuclideanSpace ℝ (Fin n),
        ‖ξ‖ ^ 2 ≤ (2 : ℝ) * ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
          (fun w ↦ riemannianExp I M x (e w)) v ξ‖ ^ 2 :=
    fun v hv ξ ↦ ((hnorm x).2 e v hv ξ).2
  have hlb := PaperLib.Geometry.Riemannian.normal_chart_volume_lower_bound_of_metric_equiv
    (by norm_num : (0 : ℝ) < 2) (hnorm x).1 e hmet
    (Metric.ball 0 r) Metric.isOpen_ball.measurableSet (Metric.ball_subset_ball hr_lt.le)
  rw [hlb.2] at hlb
  have himg : (fun w ↦ riemannianExp I M x (e w)) '' Metric.ball 0 r = Metric.ball x r := by
    have he_img : e '' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r =
        Metric.ball (0 : TangentSpace I x) r := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩; simpa [mem_ball_zero_iff] using hw
      · intro hz; exact ⟨e.symm z, by simpa [mem_ball_zero_iff] using hz, e.apply_symm_apply z⟩
    rw [show (fun w ↦ riemannianExp I M x (e w)) '' Metric.ball 0 r =
        riemannianExp I M x '' (e '' Metric.ball 0 r) from
        Set.image_comp (riemannianExp I M x) e (Metric.ball 0 r),
      he_img, (hnorm x).1.image_riemannianExp_ball (Metric.ball_subset_ball hr_lt.le),
      Metric.eball_ofReal]
  rw [himg] at hlb
  have heucl : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) =
      ENNReal.ofReal (β * r ^ n) := by
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hdim)
    have hb1 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal β := by
      rw [show β = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal from
        modelBallVolume_zero_curvature hdim zero_le_one,
        ENNReal.ofReal_toReal Metric.isBounded_ball.measure_lt_top.ne]
    rw [Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin n)) hr.le,
      finrank_euclideanSpace_fin, hb1, ← ENNReal.ofReal_mul (pow_nonneg hr.le n), mul_comm]
  have hfin : TauCeti.riemannianVolume I M (Metric.ball x r) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top _ univ) (measure_mono (subset_univ _))
  refine (ENNReal.ofReal_le_iff_le_toReal hfin).mp ?_
  calc ENNReal.ofReal (κ_lo * β * r ^ n)
      = ENNReal.ofReal κ_lo * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) := by
          rw [mul_assoc, ENNReal.ofReal_mul hκ_pos.le, heucl]
    _ ≤ TauCeti.riemannianVolume I M (Metric.ball x r) := hlb.1

/-- **Uniform geodesic annulus volume upper bound on compact Riemannian manifolds** (`N ≥ 1`,
including `r = 0`): `(Vol_g(B(x, r + δ) \ B(x, r))).toReal ≤ C * δ` for all `x : M`, `0 ≤ r`,
and `0 < δ`. -/
theorem riemannianVolume_annulus_le_mul_sub_of_nonneg (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ C > 0, ∀ (x : M) (r δ : ℝ), 0 ≤ r → 0 < δ →
      (TauCeti.riemannianVolume I M (Metric.ball x (r + δ) \ Metric.ball x r)).toReal ≤ C * δ := by
  let n := Module.finrank ℝ E
  obtain ⟨κ, _, D, hD_pos, hrad⟩ :=
    exists_radialAreaDensity_le_of_compactSpace (I := I) (M := M) hdim
  let M_area : ℝ := Real.exp (((n : ℝ) - 1) * Real.sqrt κ * D) * D ^ (n - 1)
  have hM_pos : 0 < M_area := mul_pos (Real.exp_pos _) (pow_pos hD_pos _)
  let C : ℝ := unitSphereVolume n * M_area
  have hC_pos : 0 < C := mul_pos (unitSphereVolume_pos hdim) hM_pos
  refine ⟨C, hC_pos, fun x r δ _ hδ ↦ ?_⟩
  let A : Set M := Metric.ball x (r + δ) \ Metric.ball x r
  have hA_meas : MeasurableSet A :=
    Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hpol := lintegral_riemannianVolume_eq_polar (I := I) hdim x (φ := A.indicator 1)
    (measurable_const.indicator hA_meas)
  rw [lintegral_indicator_one hA_meas] at hpol
  refine ENNReal.toReal_le_of_le_ofReal (mul_pos hC_pos hδ).le ?_
  rw [hpol]
  refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (M_area * δ)) fun v ↦ ?_).trans ?_
  · set u := tangentEquivEuclidean (I := I) x v.1
    have hu : ‖u‖ = 1 := by rw [LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.mp v.2]
    rw [← lintegral_indicator measurableSet_Ioi]
    refine (lintegral_mono (g := (Ico r (r + δ)).indicator fun _ ↦ ENNReal.ofReal M_area)
      fun t ↦ ?_).trans ?_
    · by_cases ht0 : 0 < t
      · simp only [indicator_of_mem (mem_Ioi.mpr ht0)]
        split_ifs with hcut
        · by_cases hmemA : riemannianExp I M x (t • u) ∈ A
          · have ht_dist : dist (riemannianExp I M x (t • u)) x = t := by
              rw [dist_comm]; exact dist_riemannianExp_eq_of_le_cutTime hu ht0.le hcut.le
            have htIco : t ∈ Ico r (r + δ) := by
              rcases hmemA with ⟨hlt, hnlt⟩
              rw [mem_ball, ht_dist] at hlt hnlt
              exact ⟨not_lt.mp hnlt, hlt⟩
            rw [indicator_of_mem hmemA, Pi.one_apply, mul_one,
              indicator_of_mem (f := fun _ ↦ ENNReal.ofReal M_area) htIco]
            exact ENNReal.ofReal_le_ofReal (hrad x u hu t ht0 hcut).2
          · rw [indicator_of_notMem hmemA, mul_zero]; exact bot_le
        · exact bot_le
      · rw [indicator_of_notMem (fun h : t ∈ Ioi 0 ↦ ht0 h)]; exact bot_le
    · rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico,
        add_sub_cancel_left, ← ENNReal.ofReal_mul hM_pos.le]
  · rw [lintegral_const, toSphere_univ_eq_ofReal_unitSphereVolume hdim, mul_comm,
      ← ENNReal.ofReal_mul (unitSphereVolume_pos hdim).le]
    exact le_of_eq (congrArg ENNReal.ofReal (by dsimp [C]; ring))

/-- **Uniform geodesic annulus volume upper bound on compact Riemannian manifolds** (`N ≥ 1`):
`(Vol_g(B(x, r + δ) \ B(x, r))).toReal ≤ C * δ` for all `x : M`, `0 < r`, and `0 < δ`. -/
theorem riemannianVolume_annulus_le_mul_sub (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ C > 0, ∀ (x : M) (r δ : ℝ), 0 < r → 0 < δ →
      (TauCeti.riemannianVolume I M (Metric.ball x (r + δ) \ Metric.ball x r)).toReal ≤ C * δ := by
  obtain ⟨C, hC, hbd⟩ := riemannianVolume_annulus_le_mul_sub_of_nonneg (I := I) (M := M) hdim
  exact ⟨C, hC, fun x r δ hr hδ ↦ hbd x r δ hr.le hδ⟩

/-- **Global geodesic ball volume upper bound on compact Riemannian manifolds** (`N ≥ 1`):
`(Vol_g(B(x, r))).toReal ≤ C * r ^ N` for all `x : M` and `0 < r`. -/
theorem riemannianVolume_ball_le_mul_pow (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ C > 0, ∀ (x : M) (r : ℝ), 0 < r →
      (TauCeti.riemannianVolume I M (Metric.ball x r)).toReal ≤
        C * r ^ (Module.finrank ℝ E) := by
  let n := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hdim
  obtain ⟨κ, _, D, _, hrad⟩ :=
    exists_radialAreaDensity_le_of_compactSpace (I := I) (M := M) hdim
  let M_exp : ℝ := Real.exp (((n : ℝ) - 1) * Real.sqrt κ * D)
  have hM_pos : 0 < M_exp := Real.exp_pos _
  let C : ℝ := (unitSphereVolume n / (n : ℝ)) * M_exp
  have hC_pos : 0 < C := mul_pos (div_pos (unitSphereVolume_pos hdim) hn_pos) hM_pos
  refine ⟨C, hC_pos, fun x r hr ↦ ?_⟩
  refine ENNReal.toReal_le_of_le_ofReal (mul_pos hC_pos (pow_pos hr n)).le ?_
  rw [riemannianVolume_ball_eq_lintegral_radialAreaDensity (I := I) hdim x r]
  refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (M_exp * (r ^ n / (n : ℝ))))
    fun v ↦ ?_).trans ?_
  · set u := tangentEquivEuclidean (I := I) x v.1
    have hu : ‖u‖ = 1 := by rw [LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.mp v.2]
    refine (setLIntegral_mono' measurableSet_Ioo
      (g := fun t ↦ ENNReal.ofReal (M_exp * t ^ (n - 1))) fun t ht ↦ ?_).trans ?_
    · split_ifs with hcut
      · exact ENNReal.ofReal_le_ofReal (hrad x u hu t ht.1 hcut).1
      · exact bot_le
    · have hint : IntegrableOn (fun t : ℝ ↦ M_exp * t ^ (n - 1)) (Ioc 0 r) volume :=
        ((continuous_const.mul (continuous_pow (n - 1))).continuousOn.intervalIntegrable_of_Icc
          hr.le).1
      have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hdim
      have hn1_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn1
      rw [restrict_Ioo_eq_restrict_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          mul_nonneg hM_pos.le (pow_nonneg ht.1.le _)),
        ← intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_const_mul,
        integral_pow, hn1, zero_pow (show n ≠ 0 by omega), sub_zero, hn1_cast]
  · rw [lintegral_const, toSphere_univ_eq_ofReal_unitSphereVolume hdim, mul_comm,
      ← ENNReal.ofReal_mul (unitSphereVolume_pos hdim).le]
    exact le_of_eq (congrArg ENNReal.ofReal (by dsimp [C]; ring))

/-- **Small-radius geodesic ball volume vanishing on compact Riemannian manifolds** (`N ≥ 1`):
`(Vol_g(B(x, r))).toReal → 0` as `r → 0⁺`. -/
theorem tendsto_riemannianVolume_ball_zero (hdim : 1 ≤ Module.finrank ℝ E) (x : M) :
    Tendsto (fun r : ℝ ↦ (TauCeti.riemannianVolume I M (Metric.ball x r)).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, _, hhi⟩ := riemannianVolume_ball_le_mul_pow (I := I) (M := M) hdim
  have hpow : Tendsto (fun r : ℝ ↦ C * r ^ Module.finrank ℝ E) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ ↦ C * r ^ Module.finrank ℝ E) (𝓝[>] 0)
        (𝓝 (C * (0 : ℝ) ^ Module.finrank ℝ E)) :=
      ((continuous_const.mul (continuous_pow (Module.finrank ℝ E))).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rwa [zero_pow (by omega), mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
    (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (eventually_nhdsWithin_of_forall fun r hr ↦ hhi x r hr)

/-- **Normalized probability-volume two-sided geodesic ball bounds** (`N ≥ 1`). -/
theorem riemannianVolume_ball_div_totalVolume_bounds (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ c > 0, ∃ C > 0, ∃ r₀ > 0, ∀ (x : M) (r : ℝ), 0 < r → r < r₀ →
      c * r ^ (Module.finrank ℝ E) ≤
        (TauCeti.riemannianVolume I M (Metric.ball x r)).toReal /
          TauCeti.riemannianTotalVolume I M ∧
      (TauCeti.riemannianVolume I M (Metric.ball x r)).toReal /
          TauCeti.riemannianTotalVolume I M ≤
        C * r ^ (Module.finrank ℝ E) := by
  obtain ⟨c₁, hc₁, r₀, hr₀, hlo⟩ := riemannianVolume_ball_ge_mul_pow (I := I) (M := M) hdim
  obtain ⟨C₁, hC₁, hhi⟩ := riemannianVolume_ball_le_mul_pow (I := I) (M := M) hdim
  by_cases hne : Nonempty M
  · have : Nonempty M := hne
    have hV : 0 < TauCeti.riemannianTotalVolume I M :=
      TauCeti.riemannianTotalVolume_pos (I := I) (M := M)
    refine ⟨c₁ / TauCeti.riemannianTotalVolume I M, div_pos hc₁ hV,
      C₁ / TauCeti.riemannianTotalVolume I M, div_pos hC₁ hV, r₀, hr₀, fun x r hr hr₀' ↦ ?_⟩
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact ⟨div_le_div_of_nonneg_right (hlo x r hr hr₀') hV.le,
      div_le_div_of_nonneg_right (hhi x r hr) hV.le⟩
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, r₀, hr₀, fun x ↦ (hne ⟨x⟩).elim⟩

/-- **Normalized probability-volume geodesic annulus upper bound** (`N ≥ 1`, including
`r = 0`). -/
theorem riemannianVolume_annulus_div_totalVolume_le_mul_sub_of_nonneg
    (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ C > 0, ∀ (x : M) (r δ : ℝ), 0 ≤ r → 0 < δ →
      (TauCeti.riemannianVolume I M (Metric.ball x (r + δ) \ Metric.ball x r)).toReal /
        TauCeti.riemannianTotalVolume I M ≤ C * δ := by
  obtain ⟨C₁, hC₁, hhi⟩ :=
    riemannianVolume_annulus_le_mul_sub_of_nonneg (I := I) (M := M) hdim
  by_cases hne : Nonempty M
  · have : Nonempty M := hne
    have hV : 0 < TauCeti.riemannianTotalVolume I M :=
      TauCeti.riemannianTotalVolume_pos (I := I) (M := M)
    refine ⟨C₁ / TauCeti.riemannianTotalVolume I M, div_pos hC₁ hV, fun x r δ hr hδ ↦ ?_⟩
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hhi x r δ hr hδ) hV.le
  · exact ⟨1, zero_lt_one, fun x ↦ (hne ⟨x⟩).elim⟩

/-- **Normalized probability-volume geodesic annulus upper bound** (`N ≥ 1`). -/
theorem riemannianVolume_annulus_div_totalVolume_le_mul_sub (hdim : 1 ≤ Module.finrank ℝ E) :
    ∃ C > 0, ∀ (x : M) (r δ : ℝ), 0 < r → 0 < δ →
      (TauCeti.riemannianVolume I M (Metric.ball x (r + δ) \ Metric.ball x r)).toReal /
        TauCeti.riemannianTotalVolume I M ≤ C * δ := by
  obtain ⟨C, hC, hbd⟩ :=
    riemannianVolume_annulus_div_totalVolume_le_mul_sub_of_nonneg (I := I) (M := M) hdim
  exact ⟨C, hC, fun x r δ hr hδ ↦ hbd x r δ hr.le hδ⟩

end CompactVolumeBounds

end TauCeti.Manifold

/-! ### 2. Canonical Riemannian metric space on the flat unit torus -/

namespace UnitAddTorus

section FlatRiemannian

open scoped FlatTorus

/-- The canonical smooth Riemannian unit torus carrier `𝕋ⁿ = (ℝ / ℤ)ⁿ` equipped with
`UnitAddTorus.flatMetric n` via `TauCeti.WithMetric`. -/
abbrev FlatRiemannian (n : ℕ) : Type :=
  TauCeti.WithMetric (UnitAddTorus.flatMetric n)

/-- Definitional unfolding of `UnitAddTorus.FlatRiemannian`. -/
theorem flatRiemannian_def (n : ℕ) :
    FlatRiemannian n = TauCeti.WithMetric (UnitAddTorus.flatMetric n) := by rfl

/-- `FlatRiemannian n` is a `T₃` topological space. -/
instance instT3SpaceFlatRiemannian (n : ℕ) : T3Space (FlatRiemannian n) :=
  (TauCeti.WithMetric.homeomorph (UnitAddTorus.flatMetric n)).symm.t3Space

/-- `FlatRiemannian n` is a connected topological space. -/
instance instConnectedSpaceFlatRiemannian (n : ℕ) : ConnectedSpace (FlatRiemannian n) :=
  (TauCeti.WithMetric.homeomorph (UnitAddTorus.flatMetric n)).symm.connectedSpace_iff.mp
    inferInstance

/-- Canonical Riemannian `MetricSpace` structure on `FlatRiemannian n`. -/
instance instMetricSpaceFlatRiemannian (n : ℕ) : MetricSpace (FlatRiemannian n) :=
  TauCeti.MetricSpace.ofRiemannianMetric
    (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (FlatRiemannian n)

/-- `FlatRiemannian n` satisfies `IsRiemannianManifold` with respect to its Riemannian distance. -/
instance instIsRiemannianManifoldFlatRiemannian (n : ℕ) :
    IsRiemannianManifold (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (FlatRiemannian n) :=
  inferInstance

/-- Additive `Zero` structure on `FlatRiemannian n` transported from `UnitAddTorus (Fin n)`. -/
instance instZeroFlatRiemannian (n : ℕ) : Zero (FlatRiemannian n) :=
  ⟨TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric n) 0⟩

/-- Normalization of `toWithMetric` at `0 : UnitAddTorus (Fin n)` to `0 : FlatRiemannian n`. -/
@[simp, grind =] theorem toWithMetric_zero_flatRiemannian (n : ℕ) :
    TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric n) 0 = (0 : FlatRiemannian n) := by
  rfl

/-- Projection of `0 : FlatRiemannian n` to `UnitAddTorus (Fin n)`. -/
@[simp, grind =] theorem ofWithMetric_zero_flatRiemannian (n : ℕ) :
    (0 : FlatRiemannian n).ofWithMetric = (0 : UnitAddTorus (Fin n)) := by rfl

/-- Universal Riemannian covering map `ℝⁿ → FlatRiemannian n`. -/
def ofEuclideanFlatRiemannian (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) : FlatRiemannian n :=
  TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric n) (ofEuclidean n v)

/-- Definitional unfolding of `UnitAddTorus.ofEuclideanFlatRiemannian`. -/
theorem ofEuclideanFlatRiemannian_def (n : ℕ) :
    ofEuclideanFlatRiemannian n = fun v : EuclideanSpace ℝ (Fin n) ↦
      TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric n) (ofEuclidean n v) := by rfl

/-- Evaluation of `UnitAddTorus.ofEuclideanFlatRiemannian`. -/
@[simp, grind =] theorem ofEuclideanFlatRiemannian_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    ofEuclideanFlatRiemannian n v =
      TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric n) (ofEuclidean n v) := by rfl

/-- Underlying torus element of `ofEuclideanFlatRiemannian n v`. -/
@[grind =] theorem ofWithMetric_ofEuclideanFlatRiemannian (n : ℕ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (ofEuclideanFlatRiemannian n v).ofWithMetric = ofEuclidean n v := by rfl

/-- `ofEuclideanFlatRiemannian n` maps `0` to `0`. -/
@[grind =] theorem ofEuclideanFlatRiemannian_zero (n : ℕ) :
    ofEuclideanFlatRiemannian n 0 = 0 := by ext i; simp

/-- `ofEuclideanFlatRiemannian n` is surjective onto `FlatRiemannian n`. -/
theorem surjective_ofEuclideanFlatRiemannian (n : ℕ) :
    Surjective (ofEuclideanFlatRiemannian n) := fun x ↦ by
  obtain ⟨v, hv⟩ := surjective_ofEuclidean n x.ofWithMetric
  exact ⟨v, by ext i; exact congrFun hv i⟩

/-- **Local Riemannian isometry of the universal cover onto `FlatRiemannian n`.** -/
theorem isLocalRiemannianIsometry_ofEuclideanFlatRiemannian {n : ℕ} :
    TauCeti.IsLocalRiemannianIsometry (𝓡 n)
      (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (ofEuclideanFlatRiemannian n) := by
  let Jn := ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)
  have hcomp : ofEuclideanFlatRiemannian n =
      TauCeti.WithMetric.toWithMetric (flatMetric n) ∘ ofEuclidean n := by ext v i; simp
  have hf_sm : ContMDiff (𝓡 n) Jn ∞ (ofEuclideanFlatRiemannian n) :=
    TauCeti.WithMetric.contMDiff_toWithMetric.comp (contMDiff_ofEuclidean ∞)
  have hmfd : ∀ x : EuclideanSpace ℝ (Fin n),
      mfderiv (𝓡 n) Jn (ofEuclideanFlatRiemannian n) x =
        mfderiv (𝓡 n) Jn (ofEuclidean n) x := fun x ↦ by
    rw [hcomp, mfderiv_comp x
      (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (g := flatMetric n)
        (ofEuclidean n x)).mdifferentiableAt
      ((contMDiff_ofEuclidean (∞ : ℕ∞ω)).mdifferentiableAt (by simp)),
      TauCeti.WithMetric.mfderiv_toWithMetric (g := flatMetric n)]
    rfl
  refine ⟨hf_sm, fun x ↦ ?_, fun x v w ↦ ?_⟩
  · rw [hmfd x]; exact (isLocalDiffeomorph_ofEuclidean ∞ x).isInvertible_mfderiv (by simp)
  · let vE : EuclideanSpace ℝ (Fin n) := v
    let wE : EuclideanSpace ℝ (Fin n) := w
    rw [TauCeti.WithMetric.inner_def]
    refine (flatMetric_inner (ofEuclideanFlatRiemannian n x).ofWithMetric _ _).trans ?_
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    have hv : (mfderiv (𝓡 n) Jn (ofEuclideanFlatRiemannian n) x v : Fin n → ℝ) = vE.ofLp :=
      (congrFun (congrArg DFunLike.coe (hmfd x)) v).trans (mfderiv_ofEuclidean_apply x vE)
    have hw : (mfderiv (𝓡 n) Jn (ofEuclideanFlatRiemannian n) x w : Fin n → ℝ) = wE.ofLp :=
      (congrFun (congrArg DFunLike.coe (hmfd x)) w).trans (mfderiv_ofEuclidean_apply x wE)
    rw [hv, hw]; change ∑ i, vE.ofLp i * wE.ofLp i = inner ℝ vE wE
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]

/-- `ofWithMetric` is measure-preserving from `riemannianVolume` on `FlatRiemannian n` to Haar
`volume` on `UnitAddTorus (Fin n)`. -/
theorem measurePreserving_ofWithMetric_flatRiemannian (n : ℕ) :
    MeasurePreserving (TauCeti.WithMetric.ofWithMetric : FlatRiemannian n → UnitAddTorus (Fin n))
      (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (FlatRiemannian n))
      (volume : Measure (UnitAddTorus (Fin n))) := by
  let Jn := ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)
  have hmp := (TauCeti.WithMetric.homeomorph (flatMetric n)).measurePreserving_riemannianVolume
    (I := Jn) (I' := Jn)
    (fun x v w ↦ by
      rw [TauCeti.WithMetric.coe_homeomorph, TauCeti.WithMetric.inner_def, inner_flatTorus]
      exact (flatMetric_inner x.ofWithMetric _ _).symm)
  rwa [TauCeti.WithMetric.coe_homeomorph, riemannianVolume_flatMetric_eq_volume (n := n)] at hmp

/-- Pushing a set `S ⊆ UnitAddTorus (Fin n)` into `FlatRiemannian n` preserves exact measure. -/
theorem riemannianVolume_image_toWithMetric_flatRiemannian {n : ℕ}
    (S : Set (UnitAddTorus (Fin n))) :
    TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (FlatRiemannian n)
        (TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric n) '' S) =
      volume S := by
  have hemb : MeasurableEmbedding
      (TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric n)) := by
    simpa only [TauCeti.WithMetric.coe_homeomorph_symm] using
      (TauCeti.WithMetric.homeomorph (UnitAddTorus.flatMetric n)).symm.measurableEmbedding
  have hmp_symm : MeasurePreserving (TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric n))
      (volume : Measure (UnitAddTorus (Fin n)))
      (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (FlatRiemannian n)) := by
    refine ⟨hemb.measurable, ?_⟩
    have h1 := (measurePreserving_ofWithMetric_flatRiemannian n).map_eq
    refine (TauCeti.WithMetric.homeomorph (flatMetric n)).measurableEmbedding.map_injective ?_
    rw [Measure.map_map (TauCeti.WithMetric.homeomorph (flatMetric n)).measurable hemb.measurable,
      TauCeti.WithMetric.coe_homeomorph,
      show (TauCeti.WithMetric.ofWithMetric : FlatRiemannian n → UnitAddTorus (Fin n)) ∘
          TauCeti.WithMetric.toWithMetric (flatMetric n) = id from funext fun _ ↦ rfl,
      Measure.map_id, h1]
  rw [← hmp_symm.map_eq, hemb.map_apply, hemb.injective.preimage_image]

/-- **Total Riemannian volume of `FlatRiemannian n` equals `1`.** -/
@[simp]
theorem riemannianTotalVolume_flatRiemannian (n : ℕ) :
    TauCeti.riemannianTotalVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (FlatRiemannian n) = 1 := by
  have himg : TauCeti.WithMetric.toWithMetric (flatMetric n) ''
      (univ : Set (UnitAddTorus (Fin n))) = univ := by
    rw [image_univ, ← TauCeti.WithMetric.coe_homeomorph_symm]
    exact (TauCeti.WithMetric.homeomorph (flatMetric n)).symm.surjective.range_eq
  rw [TauCeti.riemannianTotalVolume_def, Measure.real, ← himg,
    riemannianVolume_image_toWithMetric_flatRiemannian, ← riemannianVolume_flatMetric_eq_volume,
    riemannianVolume_flatMetric_univ, ENNReal.toReal_one]

/-- **Exact geodesic ball identification on `FlatRiemannian n`.** -/
theorem ball_eq_image_torusBall {n : ℕ} (x₀ : FlatRiemannian n) (r : ℝ) :
    Metric.ball x₀ r =
      TauCeti.WithMetric.toWithMetric (UnitAddTorus.flatMetric n) ''
        torusBall x₀.ofWithMetric r := by
  obtain ⟨c, rfl⟩ := surjective_ofEuclideanFlatRiemannian n x₀
  let Jn := ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)
  let _ : IsManifold (𝓡 n) 2 (EuclideanSpace ℝ (Fin n)) :=
    IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : IsManifold Jn 2 (FlatRiemannian n) :=
    IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  let _ : IsContMDiffRiemannianBundle Jn 1 (Fin n → ℝ)
      (fun x : FlatRiemannian n ↦ TangentSpace Jn x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hf := isLocalRiemannianIsometry_ofEuclideanFlatRiemannian (n := n)
  have hgeo_line : ∀ u : EuclideanSpace ℝ (Fin n),
      ofEuclideanFlatRiemannian n (c + u) =
        TauCeti.Manifold.riemannianExp Jn (FlatRiemannian n) (ofEuclideanFlatRiemannian n c)
          (mfderiv (𝓡 n) Jn (ofEuclideanFlatRiemannian n) c u) := fun u ↦ by
    let σ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ c + t • u
    have hσ_from : TauCeti.Manifold.IsGeodesicCurveOnFrom (𝓡 n) σ univ c u :=
      TauCeti.Manifold.isGeodesicCurveOnFrom_add_smul c u
    have hfσ_from : TauCeti.Manifold.IsGeodesicCurveOnFrom Jn
        (ofEuclideanFlatRiemannian n ∘ σ) univ (ofEuclideanFlatRiemannian n c)
        (mfderiv (𝓡 n) Jn (ofEuclideanFlatRiemannian n) c u) := by
      refine ⟨hf.isGeodesicCurveOn_comp hσ_from.isGeodesicCurveOn, mem_univ 0, ?_⟩
      have htm := TauCeti.Manifold.tangentMap_curveVelocityLiftWithin (I := 𝓡 n) (J := Jn)
        (u := univ) (hf.mdifferentiableAt (σ 0))
        (hσ_from.isGeodesicCurveOn.mdifferentiableOn 0 (mem_univ 0))
        uniqueDiffWithinAt_univ.uniqueMDiffWithinAt
      rw [TauCeti.Manifold.curveVelocityLiftWithin_apply,
        TauCeti.Manifold.curveVelocityLiftWithin_apply, hσ_from.initial_eq] at htm
      exact htm.symm
    have h1 := (hfσ_from.eq_maximalGeodesic_of_univ 1).symm
    rw [← TauCeti.Manifold.riemannianExp_def] at h1
    simpa only [σ, Function.comp_apply, one_smul] using h1
  ext q; constructor
  · intro hq
    rw [Metric.mem_ball, dist_comm] at hq
    have hexp_univ : TauCeti.Manifold.expDomain Jn (FlatRiemannian n)
        (ofEuclideanFlatRiemannian n c) = univ :=
      TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := Jn) (ofEuclideanFlatRiemannian n c)
    obtain ⟨w, hwq, hwnorm⟩ :=
      TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist hexp_univ q
    obtain ⟨L_c, hLc⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv c
    let uT : TangentSpace (𝓡 n) c := L_c.symm w
    let u : EuclideanSpace ℝ (Fin n) := uT
    have hfu : mfderiv (𝓡 n) Jn (ofEuclideanFlatRiemannian n) c u = w := by
      change mfderiv (𝓡 n) Jn (ofEuclideanFlatRiemannian n) c uT = w
      rw [← hLc uT]; exact L_c.apply_symm_apply w
    have hu_norm : ‖u‖ = dist (ofEuclideanFlatRiemannian n c) q := by
      have h1 : ‖u‖ = ‖uT‖ := by rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]; rfl
      exact (h1.trans (L_c.symm.norm_map w)).trans hwnorm
    refine ⟨(ofEuclideanFlatRiemannian n c).ofWithMetric + ofEuclidean n u,
      mem_torusBall_iff.mpr ⟨u, hu_norm.trans_lt hq, rfl⟩, ?_⟩
    calc TauCeti.WithMetric.toWithMetric (flatMetric n)
          ((ofEuclideanFlatRiemannian n c).ofWithMetric + ofEuclidean n u)
        = ofEuclideanFlatRiemannian n (c + u) := by
            rw [ofWithMetric_ofEuclideanFlatRiemannian, ← ofEuclidean_add]; rfl
      _ = q := by rw [hgeo_line u, hfu, hwq]
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨u, hu_lt, rfl⟩ := mem_torusBall_iff.mp hz
    rw [Metric.mem_ball, dist_comm,
      show TauCeti.WithMetric.toWithMetric (flatMetric n)
          ((ofEuclideanFlatRiemannian n c).ofWithMetric + ofEuclidean n u) =
        ofEuclideanFlatRiemannian n (c + u) by
        rw [ofWithMetric_ofEuclideanFlatRiemannian, ← ofEuclidean_add]; rfl,
      hgeo_line u]
    let uT : TangentSpace (𝓡 n) c := u
    let w : TangentSpace Jn (ofEuclideanFlatRiemannian n c) :=
      mfderiv (𝓡 n) Jn (ofEuclideanFlatRiemannian n) c u
    have hw_norm : ‖w‖ = ‖u‖ := by
      refine (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg u)).mp ?_
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact hf.inner_mfderiv c uT uT
    have hd_le : dist (ofEuclideanFlatRiemannian n c)
        (TauCeti.Manifold.riemannianExp Jn (FlatRiemannian n)
          (ofEuclideanFlatRiemannian n c) w) ≤ ‖w‖ := by
      rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg w), ← edist_dist, ofReal_norm]
      exact TauCeti.Manifold.edist_riemannianExp_le (I := Jn) (ofEuclideanFlatRiemannian n c) w
    exact hd_le.trans_lt (hw_norm.trans_lt hu_lt)

/-- **Closed-form `ℝ≥0∞` geodesic ball volume on `FlatRiemannian n` (`r < 1 / 2`).** -/
theorem riemannianVolume_ball_flatRiemannian {n : ℕ} (x₀ : FlatRiemannian n) {r : ℝ}
    (hr : r < 1 / 2) :
    TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (FlatRiemannian n)
        (Metric.ball x₀ r) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) := by
  rw [ball_eq_image_torusBall, riemannianVolume_image_toWithMetric_flatRiemannian,
    volume_torusBall x₀.ofWithMetric hr]

/-- **Closed-form real geodesic ball volume on `FlatRiemannian n` (`r < 1 / 2`).** -/
theorem riemannianVolume_ball_flatRiemannian_toReal {n : ℕ} (x₀ : FlatRiemannian n) {r : ℝ}
    (hr : r < 1 / 2) :
    (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (FlatRiemannian n)
        (Metric.ball x₀ r)).toReal =
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)).toReal := by
  rw [riemannianVolume_ball_flatRiemannian x₀ hr]

/-- **Closed-form geodesic annulus volume on `FlatRiemannian n` (`1 ≤ n`, `0 ≤ r`, `0 ≤ δ`,
`r + δ < 1 / 2`).** -/
theorem riemannianVolume_annulus_flatRiemannian {n : ℕ} (hn : 1 ≤ n) (x₀ : FlatRiemannian n)
    {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hrδ : r + δ < 1 / 2) :
    (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (FlatRiemannian n)
        (Metric.ball x₀ (r + δ) \ Metric.ball x₀ r)).toReal =
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
        ((r + δ) ^ n - r ^ n) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; exact hn)
  have hsub : Metric.ball x₀ r ⊆ Metric.ball x₀ (r + δ) :=
    Metric.ball_subset_ball (by linarith)
  have hfin_r : TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (FlatRiemannian n) (Metric.ball x₀ r) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top _ univ) (measure_mono (subset_univ _))
  have hfin_rδ : TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ))
      (FlatRiemannian n) (Metric.ball x₀ (r + δ)) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top _ univ) (measure_mono (subset_univ _))
  rw [measure_sdiff hsub Metric.isOpen_ball.measurableSet.nullMeasurableSet hfin_r,
    ENNReal.toReal_sub_of_le (measure_mono hsub) hfin_rδ,
    riemannianVolume_ball_flatRiemannian_toReal x₀ hrδ,
    riemannianVolume_ball_flatRiemannian_toReal x₀ (by linarith),
    Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin n)) (add_nonneg hr hδ),
    Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin n)) hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (add_nonneg hr hδ) n),
    ENNReal.toReal_ofReal (pow_nonneg hr n)]
  ring

/-- **Closed-form geodesic annulus volume on `FlatRiemannian n` for `0 < r` (valid in all
dimensions `n : ℕ`).** -/
theorem riemannianVolume_annulus_flatRiemannian_of_pos {n : ℕ} (x₀ : FlatRiemannian n)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (hrδ : r + δ < 1 / 2) :
    (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)) (FlatRiemannian n)
        (Metric.ball x₀ (r + δ) \ Metric.ball x₀ r)).toReal =
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal *
        ((r + δ) ^ n - r ^ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (FlatRiemannian 0) :=
      (TauCeti.WithMetric.equiv (flatMetric 0)).subsingleton
    have hball : ∀ s > 0, Metric.ball x₀ s = univ := fun s hs ↦ by
      ext y; simpa [Subsingleton.elim y x₀] using hs
    rw [hball (r + δ) (by linarith), hball r hr, Set.sdiff_self, measure_empty,
      ENNReal.toReal_zero, pow_zero, pow_zero, sub_self, mul_zero]
  · exact riemannianVolume_annulus_flatRiemannian hn x₀ hr.le hδ hrδ

end FlatRiemannian

end UnitAddTorus

/-! ### 3. Domain-authentic witnesses and hypothesis-sharpness counterexamples -/

namespace TauCeti.Manifold

section WitnessesAndSharpness

/-- On Euclidean space `ℝⁿ`, the Riemannian volume measure coincides with Lebesgue `volume`. -/
@[simp]
theorem riemannianVolume_euclideanSpace (n : ℕ) :
    TauCeti.riemannianVolume (𝓡 n) (EuclideanSpace ℝ (Fin n)) = volume := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  refine Measure.ext fun s hs ↦ ?_
  have hcov := b.setLIntegral_riemannianVolume_image_of_injOn
    (I := 𝓡 n) (M := EuclideanSpace ℝ (Fin n)) rfl hs injective_id.injOn
    (fun _ _ ↦ mdifferentiableAt_id) (fun _ ↦ 1)
  have hjac (x : EuclideanSpace ℝ (Fin n)) :
      TauCeti.riemannianJacobian (I := 𝓡 n) b (@id (EuclideanSpace ℝ (Fin n))) x = 1 := by
    rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
    have hgram : Matrix.gram ℝ (fun i : Fin n ↦
        mfderiv (𝓡 n) (𝓡 n) (@id (EuclideanSpace ℝ (Fin n))) x (b i)) = 1 := by
      ext i j; rw [Matrix.gram_apply, Matrix.one_apply, mfderiv_id]
      exact (orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal) i j
    rw [hgram, Matrix.det_one, Real.sqrt_one]
  simp only [image_id, setLIntegral_one, mul_one] at hcov
  rw [hcov, setLIntegral_congr_fun hs (fun x _ ↦ by rw [hjac x, ENNReal.ofReal_one]),
    setLIntegral_one, OrthonormalBasis.addHaar_eq_volume]

/-- **Non-vacuity witness on `UnitAddTorus.FlatRiemannian n` (`1 ≤ n`).** All five Part 1 volume
bounds instantiate directly on `FlatRiemannian n`, whose global exponential map at `0` is
non-injective (`∃ v ≠ 0, exp_0(v) = 0`). -/
theorem exists_ballAnnulusBounds_witness_flatTorus {n : ℕ} (hn : 1 ≤ n) :
    let Jn := ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)
    let Tn := UnitAddTorus.FlatRiemannian n
    (∃ c > 0, ∃ r₀ > 0, ∀ (x : Tn) (r : ℝ), 0 < r → r < r₀ →
      c * r ^ n ≤ (TauCeti.riemannianVolume Jn Tn (Metric.ball x r)).toReal) ∧
    (∃ C > 0, ∀ (x : Tn) (r δ : ℝ), 0 < r → 0 < δ →
      (TauCeti.riemannianVolume Jn Tn (Metric.ball x (r + δ) \ Metric.ball x r)).toReal ≤ C * δ) ∧
    (∃ C > 0, ∀ (x : Tn) (r : ℝ), 0 < r →
      (TauCeti.riemannianVolume Jn Tn (Metric.ball x r)).toReal ≤ C * r ^ n) ∧
    (∃ c > 0, ∃ C > 0, ∃ r₀ > 0, ∀ (x : Tn) (r : ℝ), 0 < r → r < r₀ →
      c * r ^ n ≤ (TauCeti.riemannianVolume Jn Tn (Metric.ball x r)).toReal /
        TauCeti.riemannianTotalVolume Jn Tn ∧
      (TauCeti.riemannianVolume Jn Tn (Metric.ball x r)).toReal /
        TauCeti.riemannianTotalVolume Jn Tn ≤ C * r ^ n) ∧
    (∃ C > 0, ∀ (x : Tn) (r δ : ℝ), 0 < r → 0 < δ →
      (TauCeti.riemannianVolume Jn Tn (Metric.ball x (r + δ) \ Metric.ball x r)).toReal /
        TauCeti.riemannianTotalVolume Jn Tn ≤ C * δ) ∧
    (∃ v : TangentSpace Jn (0 : Tn), v ≠ 0 ∧ riemannianExp Jn Tn 0 v = 0) := by
  intro Jn Tn
  have hdim : 1 ≤ Module.finrank ℝ (Fin n → ℝ) := by simpa [Module.finrank_fin_fun] using hn
  refine ⟨?_, riemannianVolume_annulus_le_mul_sub (I := Jn) (M := Tn) hdim, ?_, ?_,
    riemannianVolume_annulus_div_totalVolume_le_mul_sub (I := Jn) (M := Tn) hdim, ?_⟩
  · simpa only [Module.finrank_fin_fun] using
      riemannianVolume_ball_ge_mul_pow (I := Jn) (M := Tn) hdim
  · simpa only [Module.finrank_fin_fun] using
      riemannianVolume_ball_le_mul_pow (I := Jn) (M := Tn) hdim
  · simpa only [Module.finrank_fin_fun] using
      riemannianVolume_ball_div_totalVolume_bounds (I := Jn) (M := Tn) hdim
  · let _ : IsManifold (𝓡 n) 2 (EuclideanSpace ℝ (Fin n)) :=
      IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    let _ : IsManifold Jn 2 Tn :=
      IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EuclideanSpace ℝ (Fin n))
        (fun x : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) x) :=
      IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    let _ : IsContMDiffRiemannianBundle Jn 1 (Fin n → ℝ) (fun x : Tn ↦ TangentSpace Jn x) :=
      IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
    have hf0 : UnitAddTorus.ofEuclideanFlatRiemannian n 0 = (0 : Tn) :=
      UnitAddTorus.ofEuclideanFlatRiemannian_zero n
    rw [← hf0]
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    let e₀T : TangentSpace (𝓡 n) (0 : EuclideanSpace ℝ (Fin n)) := e₀
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have hf := UnitAddTorus.isLocalRiemannianIsometry_ofEuclideanFlatRiemannian (n := n)
    let w₀ : TangentSpace Jn (UnitAddTorus.ofEuclideanFlatRiemannian n 0) :=
      mfderiv (𝓡 n) Jn (UnitAddTorus.ofEuclideanFlatRiemannian n) 0 e₀
    have hw₀_norm : ‖w₀‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg w₀) zero_le_one).mp ?_
      rw [one_pow, ← real_inner_self_eq_norm_sq, hf.inner_mfderiv 0 e₀T e₀T]
      change inner ℝ e₀ e₀ = 1
      rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
    let σ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (0 : EuclideanSpace ℝ (Fin n)) + t • e₀
    have hσ_from : IsGeodesicCurveOnFrom (𝓡 n) σ univ 0 e₀ := isGeodesicCurveOnFrom_add_smul 0 e₀
    have hfσ_from : IsGeodesicCurveOnFrom Jn
        (UnitAddTorus.ofEuclideanFlatRiemannian n ∘ σ) univ
        (UnitAddTorus.ofEuclideanFlatRiemannian n 0) w₀ := by
      refine ⟨hf.isGeodesicCurveOn_comp hσ_from.isGeodesicCurveOn, mem_univ 0, ?_⟩
      have htm := tangentMap_curveVelocityLiftWithin (I := 𝓡 n) (J := Jn) (u := univ)
        (hf.mdifferentiableAt (σ 0)) (hσ_from.isGeodesicCurveOn.mdifferentiableOn 0 (mem_univ 0))
        uniqueDiffWithinAt_univ.uniqueMDiffWithinAt
      rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply, hσ_from.initial_eq] at htm
      exact htm.symm
    refine ⟨w₀, fun hw0 ↦ by rw [hw0, norm_zero] at hw₀_norm; exact zero_ne_one hw₀_norm,
      (riemannianExp_def _ _).trans ((hfσ_from.eq_maximalGeodesic_of_univ 1).trans ?_)⟩
    simp only [σ, Function.comp_apply, zero_add, one_smul]; rw [hf0]; ext j
    simp only [UnitAddTorus.ofWithMetric_ofEuclideanFlatRiemannian, UnitAddTorus.ofEuclidean_apply,
      UnitAddTorus.ofWithMetric_zero_flatRiemannian, Pi.zero_apply, e₀]
    by_cases hj : j = ⟨0, hn⟩ <;> simp [hj, AddCircle.coe_period]

/-- **Sharpness of compactness (`ℝ²`) and of the small-radius cap `r < r₀`
(`FlatRiemannian n`).** On noncompact `ℝ²`, total volume is infinite and the uniform radial
Lipschitz annulus bound (`riemannianVolume_annulus_le_mul_sub`) fails as `r → ∞`; on the compact
flat torus `FlatRiemannian n`, the polynomial ball lower bound (`riemannianVolume_ball_ge_mul_pow`)
cannot hold without the small-radius cap `r < r₀`. -/
theorem compactness_and_radius_sharpness_euclideanSpace_and_flatTorus {n : ℕ} (hn : 1 ≤ n) :
    let F2 := EuclideanSpace ℝ (Fin 2)
    let Jn := ModelWithCorners.pi fun _ : Fin n ↦ 𝓘(ℝ)
    let Tn := UnitAddTorus.FlatRiemannian n
    ¬ CompactSpace F2 ∧
    TauCeti.riemannianVolume (𝓡 2) F2 univ = ⊤ ∧
    (¬ ∃ C > 0, ∀ (x : F2) (r δ : ℝ), 0 < r → 0 < δ →
      (TauCeti.riemannianVolume (𝓡 2) F2
        (Metric.ball x (r + δ) \ Metric.ball x r)).toReal ≤ C * δ) ∧
    (¬ ∃ c > 0, ∀ (x : Tn) (r : ℝ), 0 < r →
      c * r ^ n ≤ (TauCeti.riemannianVolume Jn Tn (Metric.ball x r)).toReal) := by
  intro F2 Jn Tn
  have hb1_pos : 0 < modelBallVolume 2 0 1 := modelBallVolume_pos (by omega) zero_lt_one
  have hb1_eq := modelBallVolume_zero_curvature (n := 2) (by omega) zero_le_one
  have hvol_top : TauCeti.riemannianVolume (𝓡 2) F2 univ = ⊤ := by
    rw [riemannianVolume_euclideanSpace 2]
    by_contra hfin
    let V : ℝ := (volume (univ : Set F2)).toReal
    let R : ℝ := |V| / modelBallVolume 2 0 1 + 1
    have hR1 : 1 ≤ R := by dsimp [R]; linarith [div_nonneg (abs_nonneg V) hb1_pos.le]
    have hle : (volume (Metric.ball (0 : F2) R)).toReal ≤ V :=
      ENNReal.toReal_mono hfin (measure_mono (subset_univ _))
    rw [Measure.addHaar_ball volume (0 : F2) (by linarith), finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← hb1_eq] at hle
    have hVR : |V| + modelBallVolume 2 0 1 ≤ R ^ 2 * modelBallVolume 2 0 1 := by
      calc |V| + modelBallVolume 2 0 1 = R * modelBallVolume 2 0 1 := by
              dsimp [R]; field_simp [hb1_pos.ne']
        _ ≤ R ^ 2 * modelBallVolume 2 0 1 :=
              mul_le_mul_of_nonneg_right (le_self_pow₀ hR1 (by omega)) hb1_pos.le
    linarith [le_abs_self V]
  refine ⟨not_compactSpace_iff.mpr inferInstance, hvol_top, ?_, ?_⟩
  · rintro ⟨C, hC, hbd⟩
    let r : ℝ := C / modelBallVolume 2 0 1 + 1
    have hr : 0 < r := by dsimp [r]; positivity
    have hle := hbd 0 r 1 hr zero_lt_one
    rw [riemannianVolume_euclideanSpace 2] at hle
    have hsub : Metric.ball (0 : F2) r ⊆ Metric.ball (0 : F2) (r + 1) :=
      Metric.ball_subset_ball (by linarith)
    have hfin_r : volume (Metric.ball (0 : F2) r) ≠ ⊤ :=
      Metric.isBounded_ball.measure_lt_top.ne
    have hfin_r1 : volume (Metric.ball (0 : F2) (r + 1)) ≠ ⊤ :=
      Metric.isBounded_ball.measure_lt_top.ne
    rw [measure_sdiff hsub Metric.isOpen_ball.measurableSet.nullMeasurableSet hfin_r,
      ENNReal.toReal_sub_of_le (measure_mono hsub) hfin_r1,
      Measure.addHaar_ball volume (0 : F2) (by linarith),
      Measure.addHaar_ball volume (0 : F2) hr.le, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity), ← hb1_eq] at hle
    have hcalc : (r + 1) ^ 2 * modelBallVolume 2 0 1 - r ^ 2 * modelBallVolume 2 0 1 =
        2 * C + 3 * modelBallVolume 2 0 1 := by
      dsimp [r]; field_simp [hb1_pos.ne']; ring
    linarith
  · rintro ⟨c, hc, hbd⟩
    let r : ℝ := c⁻¹ + 1
    have hr1 : 1 ≤ r := by dsimp [r]; linarith [inv_pos.mpr hc]
    have hle1 : (TauCeti.riemannianVolume Jn Tn (Metric.ball (0 : Tn) r)).toReal ≤ 1 := by
      have htot := UnitAddTorus.riemannianTotalVolume_flatRiemannian n
      rw [TauCeti.riemannianTotalVolume_def, Measure.real] at htot
      exact (ENNReal.toReal_mono (measure_ne_top _ univ)
        (measure_mono (subset_univ _))).trans_eq htot
    have hcr : 1 + c ≤ c * r ^ n := by
      calc 1 + c = c * r := by dsimp [r]; field_simp [hc.ne']
        _ ≤ c * r ^ n := mul_le_mul_of_nonneg_left (le_self_pow₀ hr1 (by omega)) hc.le
    linarith [hbd 0 r (by linarith)]

/-- **Sharpness of positive dimension `N ≥ 1` on compact `0`-dimensional `ℝ⁰`.**
On compact `0`-dimensional `ℝ⁰`, every positive-radius ball is `{0}` with volume `1 = r ^ 0` and
every strict-positive-radius annulus `B(0, r + δ) \ B(0, r)` (`0 < r`) is empty, so the strict
`0 < r` bounds hold trivially; however, `N ≥ 1` is sharp for small-radius volume vanishing
(`tendsto_riemannianVolume_ball_zero`) and the `0 ≤ r` radial Lipschitz annulus bound
(`riemannianVolume_annulus_le_mul_sub_of_nonneg`), both of which fail on `ℝ⁰` because
`r ↦ Vol_g(B(0, r))` has a jump discontinuity of height `1` at `r = 0`. -/
theorem finrank_pos_sharpness_euclideanSpace_zero :
    let F0 := EuclideanSpace ℝ (Fin 0)
    CompactSpace F0 ∧
    Module.finrank ℝ F0 = 0 ∧
    (∀ r : ℝ, 0 < r → Metric.ball (0 : F0) r = {0} ∧
      (TauCeti.riemannianVolume (𝓡 0) F0 (Metric.ball 0 r)).toReal = 1) ∧
    (∀ r δ : ℝ, 0 < r → 0 < δ → Metric.ball (0 : F0) (r + δ) \ Metric.ball 0 r = ∅) ∧
    Tendsto (fun r : ℝ ↦ (TauCeti.riemannianVolume (𝓡 0) F0 (Metric.ball 0 r)).toReal)
      (𝓝[>] 0) (𝓝 1) ∧
    ¬ Tendsto (fun r : ℝ ↦ (TauCeti.riemannianVolume (𝓡 0) F0 (Metric.ball 0 r)).toReal)
      (𝓝[>] 0) (𝓝 0) ∧
    (¬ ∃ C > 0, ∀ (x : F0) (r δ : ℝ), 0 ≤ r → 0 < δ →
      (TauCeti.riemannianVolume (𝓡 0) F0
        (Metric.ball x (r + δ) \ Metric.ball x r)).toReal ≤ C * δ) := by
  intro F0
  have hvol_univ : (TauCeti.riemannianVolume (𝓡 0) F0 univ).toReal = 1 := by
    have hmp : MeasurePreserving (EuclideanSpace.equiv (Fin 0) ℝ)
        (volume : Measure F0) (volume : Measure (Fin 0 → ℝ)) :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)
    have huniv : (volume : Measure F0) univ = 1 := by
      rw [show (univ : Set F0) = (EuclideanSpace.equiv (Fin 0) ℝ) ⁻¹' univ from rfl,
        hmp.measure_preimage MeasurableSet.univ.nullMeasurableSet,
        show (univ : Set (Fin 0 → ℝ)) = univ.pi fun _ : Fin 0 ↦ univ by ext x; simp,
        MeasureTheory.volume_pi_pi]
      simp
    rw [riemannianVolume_euclideanSpace 0, huniv, ENNReal.toReal_one]
  have hball_eq : ∀ r : ℝ, 0 < r → Metric.ball (0 : F0) r = univ := fun r hr ↦ by
    ext x; simpa [Subsingleton.elim x 0] using hr
  have hball_vol : ∀ r : ℝ, 0 < r →
      (TauCeti.riemannianVolume (𝓡 0) F0 (Metric.ball 0 r)).toReal = 1 := fun r hr ↦ by
    rw [hball_eq r hr, hvol_univ]
  have htend1 : Tendsto
      (fun r : ℝ ↦ (TauCeti.riemannianVolume (𝓡 0) F0 (Metric.ball 0 r)).toReal)
      (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun r hr ↦ (hball_vol r hr).symm)
  refine ⟨inferInstance, finrank_euclideanSpace_fin, fun r hr ↦ ⟨?_, hball_vol r hr⟩,
    fun r δ hr hδ ↦ ?_, htend1, fun htend0 ↦ one_ne_zero (tendsto_nhds_unique htend1 htend0), ?_⟩
  · ext x; simpa [Subsingleton.elim x 0] using hr
  · rw [hball_eq (r + δ) (by linarith), hball_eq r hr, Set.sdiff_self]
  · rintro ⟨C, hC, hbd⟩
    have hδ_pos : 0 < (2 * C)⁻¹ := inv_pos.mpr (by positivity)
    have hle := hbd 0 0 (2 * C)⁻¹ le_rfl hδ_pos
    rw [zero_add, Metric.ball_zero, sdiff_empty, hball_vol _ hδ_pos] at hle
    have hmul : C * (2 * C)⁻¹ = 1 / 2 := by field_simp [hC.ne']
    linarith

end WitnessesAndSharpness
end TauCeti.Manifold
end

