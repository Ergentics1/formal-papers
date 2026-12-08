module

public import PaperLib.Analysis.AnisotropicOrlicz.SobolevCompactness
public import PaperLib.Analysis.AnisotropicOrlicz.SymplecticGFunction

/-!
# Symplectic Orlicz Embeddings and Quadratic Form Lower Bounds

Continuous symplectic embedding `J : L^G((0, T), ℝ^{2n}) →L[ℝ] L^{G⋆}((0, T), ℝ^{2n})` for
semi-symplectic Trudinger $G$-functions `G` (`symplecticEmbedding`), the induced weak symplectic
Banach structure `(L^G((0, T), ℝ^{2n}), ω)` (`symplecticBilForm`,
`isSymplecticBanachSpace_anisoOrlicz`), and the quadratic form lower bound
`∫₀ᵀ ⟪J u'(t), u(t)⟫ dt ≥ -C₁ ∫₀ᵀ G(T u'(t)) dt - C₂` on periodic Orlicz–Sobolev paths
(`exists_integral_inner_symplecticJ_deriv_ge`).

## Main declarations

* `MeasureTheory.symplecticEmbedding`, `MeasureTheory.symplecticEmbedding_apply`,
  `MeasureTheory.symplecticEmbedding_norm_le`.
* `MeasureTheory.symplecticBilForm`, `MeasureTheory.symplecticBilForm_apply`,
  `MeasureTheory.isSymplecticBanachSpace_anisoOrlicz`.
* `MeasureTheory.symplecticQuadConst₁`, `MeasureTheory.symplecticQuadConst₁_def`,
  `MeasureTheory.symplecticQuadConst₁_pos`,
  `MeasureTheory.integral_inner_symplecticJ_deriv_ge_of_const`,
  `MeasureTheory.exists_integral_inner_symplecticJ_deriv_ge`.
* `MeasureTheory.nontrivial_symplecticEmbedding_quadratic`,
  `MeasureTheory.isSymplecticBanachSpace_anisoOrlicz_quadratic`.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace MeasureTheory

public noncomputable section

section SymplecticEmbeddingAndForm

private lemma memAnisoOrlicz_symplecticJ_of_semiSymplectic {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hG : IsSemiSymplecticGFunction G)
    [Fact (IsRealGFunction G)] [Fact (IsRealGFunction (realGConj G))]
    {T : ℝ} (hT : 0 < T)
    (u : AnisoOrliczSpace (EuclideanSpace ℝ (Fin n ⊕ Fin n)) G (volume.restrict (Set.Ioo 0 T))) :
    MemAnisoOrlicz (realGConj G) (fun t ↦ symplecticJ n (u t)) (volume.restrict (Set.Ioo 0 T)) ∧
      ∃ K > (0 : ℝ), ∃ C ≥ (0 : ℝ),
        (∀ x, realGConj G (symplecticJ n x) ≤ G (K • x) + C) ∧
        anisoLuxemburgNorm (realGConj G) (fun t ↦ symplecticJ n (u t))
          (volume.restrict (Set.Ioo 0 T)) ≤ K * (C * T + 1) * ‖u‖ := by
  obtain ⟨K, hK, C, hC, hdom⟩ := hG.realGConj_symplecticJ_le
  have hmeas : AEStronglyMeasurable (fun t ↦ symplecticJ n (u t))
      (volume.restrict (Set.Ioo 0 T)) :=
    (symplecticJ n).continuous.comp_aestronglyMeasurable (AnisoOrliczSpace.aestronglyMeasurable u)
  rcases eq_or_ne u 0 with rfl | hu_ne
  · have hae : (fun t ↦ symplecticJ n ((0 : AnisoOrliczSpace _ G _) t)) =ᵐ[
        volume.restrict (Set.Ioo 0 T)] 0 :=
      (AnisoOrliczSpace.coeFn_zero (E := EuclideanSpace ℝ (Fin n ⊕ Fin n)) (φ := G)
        (μ := volume.restrict (Set.Ioo 0 T))).mono fun t ht ↦ by
          change symplecticJ n ((0 : AnisoOrliczSpace (EuclideanSpace ℝ (Fin n ⊕ Fin n)) G
            (volume.restrict (Set.Ioo 0 T))) t) = 0
          rw [ht, Pi.zero_apply, map_zero]
    have h0 : anisoELuxemburgNorm (realGConj G)
        (fun t ↦ symplecticJ n ((0 : AnisoOrliczSpace (EuclideanSpace ℝ (Fin n ⊕ Fin n)) G
          (volume.restrict (Set.Ioo 0 T))) t))
        (volume.restrict (Set.Ioo 0 T)) = 0 := by
      rw [anisoELuxemburgNorm_congr_ae hae,
        anisoELuxemburgNorm_zero (Fact.out : IsRealGFunction (realGConj G)).map_zero]
    refine ⟨memAnisoOrlicz_iff.2 ⟨hmeas, by rw [h0]; exact ENNReal.zero_lt_top⟩,
      K, hK, C, hC, hdom, ?_⟩
    rw [anisoLuxemburgNorm_apply, h0, ENNReal.toReal_zero, norm_zero, mul_zero]
  · set N : ℝ := ‖u‖
    have hN_pos : 0 < N := norm_pos_iff.2 hu_ne
    have hmod_u : anisoModular G (fun t ↦ N⁻¹ • u t) (volume.restrict (Set.Ioo 0 T)) ≤ 1 :=
      anisoModular_div_anisoLuxemburgNorm_le_one hG.isRealGFunction
        (AnisoOrliczSpace.memAnisoOrlicz u) hN_pos.ne'
    set R : ℝ := K * (C * T + 1) * N
    have hR_pos : 0 < R := by positivity
    set s : ℝ := (C * T + 1)⁻¹
    have hs_pos : 0 < s := by positivity
    have hs_le_one : s ≤ 1 := (inv_le_one₀ (by positivity)).2 (by nlinarith)
    have hrew : (fun t ↦ R⁻¹ • symplecticJ n (u t)) =
        fun t ↦ s • symplecticJ n ((K * N)⁻¹ • u t) := by
      funext t
      rw [map_smul, smul_smul]
      congr 1
      dsimp [R, s]
      field_simp [hK.ne', hN_pos.ne']
    have hmod_J : anisoModular (realGConj G) (fun t ↦ R⁻¹ • symplecticJ n (u t))
        (volume.restrict (Set.Ioo 0 T)) ≤ 1 := by
      rw [hrew]
      refine (anisoModular_smul_le_of_le_one Fact.out hs_pos.le hs_le_one _ _).trans ?_
      have hbase : anisoModular (realGConj G)
          (fun t ↦ symplecticJ n ((K * N)⁻¹ • u t))
          (volume.restrict (Set.Ioo 0 T)) ≤ ENNReal.ofReal (C * T + 1) := by
        rw [anisoModular_apply]
        calc ∫⁻ t in Set.Ioo 0 T, ENNReal.ofReal
              (realGConj G (symplecticJ n ((K * N)⁻¹ • u t)))
            ≤ ∫⁻ t in Set.Ioo 0 T, (ENNReal.ofReal (G (N⁻¹ • u t)) + ENNReal.ofReal C) := by
              refine lintegral_mono fun t ↦ ?_
              rw [← ENNReal.ofReal_add (hG.isRealGFunction.nonneg _) hC]
              refine ENNReal.ofReal_le_ofReal ?_
              have hKc : K • ((K * N)⁻¹ • u t) = N⁻¹ • u t := by
                rw [smul_smul]; congr 1; field_simp [hK.ne', hN_pos.ne']
              simpa only [hKc] using hdom ((K * N)⁻¹ • u t)
          _ = anisoModular G (fun t ↦ N⁻¹ • u t) (volume.restrict (Set.Ioo 0 T)) +
                ENNReal.ofReal C * volume (Set.Ioo 0 T) := by
              rw [lintegral_add_right _ measurable_const, lintegral_const,
                Measure.restrict_apply_univ, anisoModular_apply]
          _ ≤ 1 + ENNReal.ofReal C * ENNReal.ofReal T := by
              gcongr
              rw [Real.volume_Ioo, sub_zero]
          _ = ENNReal.ofReal (C * T + 1) := by
              rw [add_comm, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_one,
                ← ENNReal.ofReal_add (mul_nonneg hC hT.le) zero_le_one]
      refine (mul_le_mul_of_nonneg_left hbase zero_le).trans ?_
      rw [← ENNReal.ofReal_mul hs_pos.le, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by
        dsimp [s]; rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]; linarith)
    have he : anisoELuxemburgNorm (realGConj G) (fun t ↦ symplecticJ n (u t))
        (volume.restrict (Set.Ioo 0 T)) ≤ ENNReal.ofReal R :=
      (anisoELuxemburgNorm_le_ofReal_iff Fact.out hmeas hR_pos).2 hmod_J
    refine ⟨memAnisoOrlicz_iff.2 ⟨hmeas, he.trans_lt ENNReal.ofReal_lt_top⟩, K, hK, C, hC, hdom, ?_⟩
    rw [anisoLuxemburgNorm_apply]
    simpa [hR_pos.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he

private lemma symplecticEmbedding_norm_bound {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hG : IsSemiSymplecticGFunction G)
    [Fact (IsRealGFunction G)] [Fact (IsRealGFunction (realGConj G))] {T : ℝ} (hT : 0 < T)
    (u : AnisoOrliczSpace (EuclideanSpace ℝ (Fin n ⊕ Fin n)) G (volume.restrict (Set.Ioo 0 T))) :
    let K : ℝ := Classical.choose hG.realGConj_symplecticJ_le
    let C : ℝ := Classical.choose (Classical.choose_spec hG.realGConj_symplecticJ_le).2
    ‖(memAnisoOrlicz_symplecticJ_of_semiSymplectic hG hT u).1.toAnisoOrliczSpace
      (fun t ↦ symplecticJ n (u t))‖ ≤ K * (C * T + 1) * ‖u‖ := by
  dsimp only
  let K : ℝ := Classical.choose hG.realGConj_symplecticJ_le
  let C : ℝ := Classical.choose (Classical.choose_spec hG.realGConj_symplecticJ_le).2
  have hK : 0 < K := (Classical.choose_spec hG.realGConj_symplecticJ_le).1
  have hC : 0 ≤ C := (Classical.choose_spec (Classical.choose_spec hG.realGConj_symplecticJ_le).2).1
  have hdom : ∀ x, realGConj G (symplecticJ n x) ≤ G (K • x) + C :=
    (Classical.choose_spec (Classical.choose_spec hG.realGConj_symplecticJ_le).2).2
  rw [AnisoOrliczSpace.norm_toAnisoOrliczSpace]
  rcases eq_or_ne u 0 with rfl | hu_ne
  · have hae : (fun t ↦ symplecticJ n ((0 : AnisoOrliczSpace _ G _) t)) =ᵐ[
        volume.restrict (Set.Ioo 0 T)] 0 :=
      (AnisoOrliczSpace.coeFn_zero (E := EuclideanSpace ℝ (Fin n ⊕ Fin n)) (φ := G)
        (μ := volume.restrict (Set.Ioo 0 T))).mono fun t ht ↦ by
          change symplecticJ n ((0 : AnisoOrliczSpace (EuclideanSpace ℝ (Fin n ⊕ Fin n)) G
            (volume.restrict (Set.Ioo 0 T))) t) = 0
          rw [ht, Pi.zero_apply, map_zero]
    rw [anisoLuxemburgNorm_congr_ae hae,
      anisoLuxemburgNorm_zero (Fact.out : IsRealGFunction (realGConj G)).map_zero, norm_zero,
      mul_zero]
  · set N : ℝ := ‖u‖
    have hN_pos : 0 < N := norm_pos_iff.2 hu_ne
    have hmod_u : anisoModular G (fun t ↦ N⁻¹ • u t) (volume.restrict (Set.Ioo 0 T)) ≤ 1 :=
      anisoModular_div_anisoLuxemburgNorm_le_one hG.isRealGFunction
        (AnisoOrliczSpace.memAnisoOrlicz u) hN_pos.ne'
    set R : ℝ := K * (C * T + 1) * N
    have hR_pos : 0 < R := by positivity
    set s : ℝ := (C * T + 1)⁻¹
    have hs_pos : 0 < s := by positivity
    have hs_le_one : s ≤ 1 := (inv_le_one₀ (by positivity)).2 (by nlinarith)
    have hrew : (fun t ↦ R⁻¹ • symplecticJ n (u t)) =
        fun t ↦ s • symplecticJ n ((K * N)⁻¹ • u t) := by
      funext t; rw [map_smul, smul_smul]; congr 1; dsimp [R, s]; field_simp [hK.ne', hN_pos.ne']
    have hmod_J : anisoModular (realGConj G) (fun t ↦ R⁻¹ • symplecticJ n (u t))
        (volume.restrict (Set.Ioo 0 T)) ≤ 1 := by
      rw [hrew]
      refine (anisoModular_smul_le_of_le_one Fact.out hs_pos.le hs_le_one _ _).trans ?_
      have hbase : anisoModular (realGConj G)
          (fun t ↦ symplecticJ n ((K * N)⁻¹ • u t))
          (volume.restrict (Set.Ioo 0 T)) ≤ ENNReal.ofReal (C * T + 1) := by
        rw [anisoModular_apply]
        calc ∫⁻ t in Set.Ioo 0 T, ENNReal.ofReal
              (realGConj G (symplecticJ n ((K * N)⁻¹ • u t)))
            ≤ ∫⁻ t in Set.Ioo 0 T, (ENNReal.ofReal (G (N⁻¹ • u t)) + ENNReal.ofReal C) := by
              refine lintegral_mono fun t ↦ ?_
              rw [← ENNReal.ofReal_add (hG.isRealGFunction.nonneg _) hC]
              refine ENNReal.ofReal_le_ofReal ?_
              have hKc : K • ((K * N)⁻¹ • u t) = N⁻¹ • u t := by
                rw [smul_smul]; congr 1; field_simp [hK.ne', hN_pos.ne']
              simpa only [hKc] using hdom ((K * N)⁻¹ • u t)
          _ = anisoModular G (fun t ↦ N⁻¹ • u t) (volume.restrict (Set.Ioo 0 T)) +
                ENNReal.ofReal C * volume (Set.Ioo 0 T) := by
              rw [lintegral_add_right _ measurable_const, lintegral_const,
                Measure.restrict_apply_univ, anisoModular_apply]
          _ ≤ 1 + ENNReal.ofReal C * ENNReal.ofReal T := by
              gcongr
              rw [Real.volume_Ioo, sub_zero]
          _ = ENNReal.ofReal (C * T + 1) := by
              rw [add_comm, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_one,
                ← ENNReal.ofReal_add (mul_nonneg hC hT.le) zero_le_one]
      refine (mul_le_mul_of_nonneg_left hbase zero_le).trans ?_
      rw [← ENNReal.ofReal_mul hs_pos.le, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by
        dsimp [s]; rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]; linarith)
    have he : anisoELuxemburgNorm (realGConj G) (fun t ↦ symplecticJ n (u t))
        (volume.restrict (Set.Ioo 0 T)) ≤ ENNReal.ofReal R :=
      (anisoELuxemburgNorm_le_ofReal_iff Fact.out
        (memAnisoOrlicz_symplecticJ_of_semiSymplectic hG hT u).1.aestronglyMeasurable
        hR_pos).2 hmod_J
    rw [anisoLuxemburgNorm_apply]
    simpa [hR_pos.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he

/-- **Continuous symplectic embedding** `J : L^G((0, T), ℝ^{2n}) →L[ℝ] L^{G⋆}((0, T), ℝ^{2n})`
for a semi-symplectic Trudinger $G$-function `G` (`0 < T`). -/
def symplecticEmbedding {n : ℕ} {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hG : IsSemiSymplecticGFunction G) [Fact (IsRealGFunction G)]
    [Fact (IsRealGFunction (realGConj G))] {T : ℝ} (hT : 0 < T) :
    AnisoOrliczSpace (EuclideanSpace ℝ (Fin n ⊕ Fin n)) G (volume.restrict (Set.Ioo 0 T)) →L[ℝ]
      AnisoOrliczSpace (EuclideanSpace ℝ (Fin n ⊕ Fin n)) (realGConj G)
        (volume.restrict (Set.Ioo 0 T)) :=
  let K : ℝ := Classical.choose hG.realGConj_symplecticJ_le
  let C : ℝ := Classical.choose (Classical.choose_spec hG.realGConj_symplecticJ_le).2
  LinearMap.mkContinuous
    { toFun := fun u ↦
        (memAnisoOrlicz_symplecticJ_of_semiSymplectic hG hT u).1.toAnisoOrliczSpace
          (fun t ↦ symplecticJ n (u t))
      map_add' := fun u v ↦ by
        rw [AnisoOrliczSpace.ext_iff]
        refine (AnisoOrliczSpace.coeFn_toAnisoOrliczSpace _).trans ?_
        filter_upwards [AnisoOrliczSpace.coeFn_add u v,
          AnisoOrliczSpace.coeFn_add
            ((memAnisoOrlicz_symplecticJ_of_semiSymplectic hG hT u).1.toAnisoOrliczSpace
              (fun t ↦ symplecticJ n (u t)))
            ((memAnisoOrlicz_symplecticJ_of_semiSymplectic hG hT v).1.toAnisoOrliczSpace
              (fun t ↦ symplecticJ n (v t))),
          AnisoOrliczSpace.coeFn_toAnisoOrliczSpace
            (memAnisoOrlicz_symplecticJ_of_semiSymplectic hG hT u).1,
          AnisoOrliczSpace.coeFn_toAnisoOrliczSpace
            (memAnisoOrlicz_symplecticJ_of_semiSymplectic hG hT v).1] with t huv hadd hu hv
        dsimp only [Pi.add_apply] at huv hadd
        rw [huv, hadd, hu, hv, map_add]
      map_smul' := fun c u ↦ by
        rw [AnisoOrliczSpace.ext_iff]
        refine (AnisoOrliczSpace.coeFn_toAnisoOrliczSpace _).trans ?_
        filter_upwards [AnisoOrliczSpace.coeFn_smul c u,
          AnisoOrliczSpace.coeFn_smul c
            ((memAnisoOrlicz_symplecticJ_of_semiSymplectic hG hT u).1.toAnisoOrliczSpace
              (fun t ↦ symplecticJ n (u t))),
          AnisoOrliczSpace.coeFn_toAnisoOrliczSpace
            (memAnisoOrlicz_symplecticJ_of_semiSymplectic hG hT u).1] with t hcu hsmul hu
        simp only [RingHom.id_apply] at *
        dsimp only [Pi.smul_apply] at hcu hsmul
        rw [hcu, hsmul, hu, map_smul] }
    (K * (C * T + 1))
    (fun u ↦ symplecticEmbedding_norm_bound hG hT u)

/-- Almost-everywhere evaluation of `symplecticEmbedding`. -/
theorem symplecticEmbedding_apply {n : ℕ} {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hG : IsSemiSymplecticGFunction G) [Fact (IsRealGFunction G)]
    [Fact (IsRealGFunction (realGConj G))] {T : ℝ} (hT : 0 < T)
    (u : AnisoOrliczSpace (EuclideanSpace ℝ (Fin n ⊕ Fin n)) G (volume.restrict (Set.Ioo 0 T))) :
    (symplecticEmbedding hG hT u : ℝ → EuclideanSpace ℝ (Fin n ⊕ Fin n)) =ᵐ[
      volume.restrict (Set.Ioo 0 T)] fun t ↦ symplecticJ n (u t) :=
  AnisoOrliczSpace.coeFn_toAnisoOrliczSpace _

/-- Quantitative norm bound `‖symplecticEmbedding hG hT u‖ ≤ K * (C * T + 1) * ‖u‖`. -/
theorem symplecticEmbedding_norm_le {n : ℕ} {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hG : IsSemiSymplecticGFunction G) [Fact (IsRealGFunction G)]
    [Fact (IsRealGFunction (realGConj G))] {T : ℝ} (hT : 0 < T) :
    ∃ K > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      (∀ x, realGConj G (symplecticJ n x) ≤ G (K • x) + C) ∧
      ∀ u : AnisoOrliczSpace (EuclideanSpace ℝ (Fin n ⊕ Fin n)) G
          (volume.restrict (Set.Ioo 0 T)),
        ‖symplecticEmbedding hG hT u‖ ≤ K * (C * T + 1) * ‖u‖ := by
  let K : ℝ := Classical.choose hG.realGConj_symplecticJ_le
  let C : ℝ := Classical.choose (Classical.choose_spec hG.realGConj_symplecticJ_le).2
  have hK : 0 < K := (Classical.choose_spec hG.realGConj_symplecticJ_le).1
  have hC : 0 ≤ C := (Classical.choose_spec (Classical.choose_spec hG.realGConj_symplecticJ_le).2).1
  have hdom : ∀ x, realGConj G (symplecticJ n x) ≤ G (K • x) + C :=
    (Classical.choose_spec (Classical.choose_spec hG.realGConj_symplecticJ_le).2).2
  refine ⟨K, hK, C, hC, hdom, fun u ↦ ?_⟩
  change ‖(memAnisoOrlicz_symplecticJ_of_semiSymplectic hG hT u).1.toAnisoOrliczSpace
    (fun t ↦ symplecticJ n (u t))‖ ≤ K * (C * T + 1) * ‖u‖
  exact symplecticEmbedding_norm_bound hG hT u

/-- The canonical weak symplectic bilinear form
`ω[u, v] = ∫ t in Set.Ioo 0 T, ⟪symplecticJ n (v t), u t⟫_ℝ` on `L^G((0, T), ℝ^{2n})`. -/
def symplecticBilForm {n : ℕ} {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ}
    (hG : IsSemiSymplecticGFunction G) [Fact (IsRealGFunction G)]
    [Fact (IsRealGFunction (realGConj G))] {T : ℝ} (hT : 0 < T) :
    AnisoOrliczSpace (EuclideanSpace ℝ (Fin n ⊕ Fin n)) G (volume.restrict (Set.Ioo 0 T)) →ₗ[ℝ]
      AnisoOrliczSpace (EuclideanSpace ℝ (Fin n ⊕ Fin n)) G (volume.restrict (Set.Ioo 0 T)) →ₗ[ℝ]
        ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ∫ t in Set.Ioo 0 T, ⟪symplecticJ n (v t), u t⟫_ℝ)
    (fun u₁ u₂ v ↦ by
      have hi1 : IntegrableOn (fun t ↦ ⟪symplecticJ n (v t), u₁ t⟫_ℝ) (Set.Ioo 0 T) := by
        refine (AnisoOrliczSpace.integrable_inner hG.gConj_ne_top u₁
          (symplecticEmbedding hG hT v)).congr ?_
        filter_upwards [symplecticEmbedding_apply hG hT v] with t ht
        rw [ht, real_inner_comm]
      have hi2 : IntegrableOn (fun t ↦ ⟪symplecticJ n (v t), u₂ t⟫_ℝ) (Set.Ioo 0 T) := by
        refine (AnisoOrliczSpace.integrable_inner hG.gConj_ne_top u₂
          (symplecticEmbedding hG hT v)).congr ?_
        filter_upwards [symplecticEmbedding_apply hG hT v] with t ht
        rw [ht, real_inner_comm]
      rw [← integral_add hi1 hi2]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [ae_imp_of_ae_restrict (AnisoOrliczSpace.coeFn_add u₁ u₂)] with t ht ht_mem
      have ht' := ht ht_mem
      dsimp only [Pi.add_apply] at ht'
      rw [ht', inner_add_right])
    (fun c u v ↦ by
      rw [smul_eq_mul, ← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [ae_imp_of_ae_restrict (AnisoOrliczSpace.coeFn_smul c u)] with t ht ht_mem
      have ht' := ht ht_mem
      dsimp only [Pi.smul_apply] at ht'
      rw [ht', real_inner_smul_right])
    (fun u v₁ v₂ ↦ by
      have hi1 : IntegrableOn (fun t ↦ ⟪symplecticJ n (v₁ t), u t⟫_ℝ) (Set.Ioo 0 T) := by
        refine (AnisoOrliczSpace.integrable_inner hG.gConj_ne_top u
          (symplecticEmbedding hG hT v₁)).congr ?_
        filter_upwards [symplecticEmbedding_apply hG hT v₁] with t ht
        rw [ht, real_inner_comm]
      have hi2 : IntegrableOn (fun t ↦ ⟪symplecticJ n (v₂ t), u t⟫_ℝ) (Set.Ioo 0 T) := by
        refine (AnisoOrliczSpace.integrable_inner hG.gConj_ne_top u
          (symplecticEmbedding hG hT v₂)).congr ?_
        filter_upwards [symplecticEmbedding_apply hG hT v₂] with t ht
        rw [ht, real_inner_comm]
      rw [← integral_add hi1 hi2]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [ae_imp_of_ae_restrict (AnisoOrliczSpace.coeFn_add v₁ v₂)] with t ht ht_mem
      have ht' := ht ht_mem
      dsimp only [Pi.add_apply] at ht'
      rw [ht', map_add, inner_add_left])
    (fun c u v ↦ by
      rw [smul_eq_mul, ← integral_const_mul]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [ae_imp_of_ae_restrict (AnisoOrliczSpace.coeFn_smul c v)] with t ht ht_mem
      have ht' := ht ht_mem
      dsimp only [Pi.smul_apply] at ht'
      rw [ht', map_smul, real_inner_smul_left])

@[simp, grind =] theorem symplecticBilForm_apply {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hG : IsSemiSymplecticGFunction G)
    [Fact (IsRealGFunction G)] [Fact (IsRealGFunction (realGConj G))]
    {T : ℝ} (hT : 0 < T)
    (u v : AnisoOrliczSpace (EuclideanSpace ℝ (Fin n ⊕ Fin n)) G (volume.restrict (Set.Ioo 0 T))) :
    symplecticBilForm hG hT u v = ∫ t in Set.Ioo 0 T, ⟪symplecticJ n (v t), u t⟫_ℝ := by rfl

/-- For any semi-symplectic Trudinger $G$-function `G` and `0 < T`,
`(L^G((0, T), ℝ^{2n}), symplecticBilForm hG hT)` is an infinite-dimensional symplectic Banach
space. -/
theorem isSymplecticBanachSpace_anisoOrlicz {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hG : IsSemiSymplecticGFunction G)
    [Fact (IsRealGFunction G)] [Fact (IsRealGFunction (realGConj G))]
    {T : ℝ} (hT : 0 < T) :
    IsSymplecticBanachSpace
      (AnisoOrliczSpace (EuclideanSpace ℝ (Fin n ⊕ Fin n)) G (volume.restrict (Set.Ioo 0 T)))
      (symplecticBilForm hG hT) := by
  obtain ⟨K, _, C, _, _, hnorm⟩ := symplecticEmbedding_norm_le hG hT
  refine isSymplecticBanachSpace_of_bound (C := 2 * K * (C * T + 1)) (fun u v ↦ ?_)
    (fun u v ↦ ?_) (fun u hu ↦ ?_)
  · have heq : symplecticBilForm hG hT u v =
        ∫ t, ⟪u t, (symplecticEmbedding hG hT v) t⟫_ℝ ∂volume.restrict (Set.Ioo 0 T) := by
      rw [symplecticBilForm_apply]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [ae_imp_of_ae_restrict (symplecticEmbedding_apply hG hT v)] with t ht ht_mem
      have ht' := ht ht_mem
      rw [ht', real_inner_comm]
    rw [heq]
    calc |∫ t, ⟪u t, (symplecticEmbedding hG hT v) t⟫_ℝ ∂volume.restrict (Set.Ioo 0 T)|
        ≤ 2 * ‖u‖ * ‖symplecticEmbedding hG hT v‖ :=
          AnisoOrliczSpace.abs_integral_inner_le hG.gConj_ne_top u (symplecticEmbedding hG hT v)
      _ ≤ 2 * ‖u‖ * (K * (C * T + 1) * ‖v‖) := by gcongr; exact hnorm v
      _ = 2 * K * (C * T + 1) * ‖u‖ * ‖v‖ := by ring
  · simp only [symplecticBilForm_apply, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [inner_symplecticJ_left, real_inner_comm]
  · rw [AnisoOrliczSpace.eq_zero_iff_ae_eq_zero]
    have hcoord : ∀ idx : Fin n ⊕ Fin n,
        (fun t ↦ (u t).ofLp idx) =ᵐ[volume.restrict (Set.Ioo 0 T)] 0 := by
      intro idx
      let e_idx : EuclideanSpace ℝ (Fin n ⊕ Fin n) := EuclideanSpace.single idx 1
      have hrew_coord : (fun t ↦ (u t).ofLp idx) =
          fun t ↦ ⟪e_idx, u t⟫_ℝ := by
        ext t; simp [e_idx, EuclideanSpace.inner_single_left]
      rw [hrew_coord]
      refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
        (f := fun t ↦ ⟪e_idx, u t⟫_ℝ) (μ := volume.restrict (Set.Ioo 0 T))
        (fun s hs hμs ↦
          ((AnisoOrliczSpace.integrableOn_of_measure_ne_top u hμs.ne).norm.const_mul
            ‖e_idx‖).mono'
            (continuous_inner.comp_aestronglyMeasurable
              (aestronglyMeasurable_const.prodMk
                (AnisoOrliczSpace.aestronglyMeasurable u).restrict))
            (Eventually.of_forall fun t ↦ by
              rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _))
        fun s hs _ ↦ ?_
      have hμ_fin : (volume.restrict (Set.Ioo 0 T)) (s ∩ Set.Ioo 0 T) ≠ ∞ := by
        rw [Measure.restrict_apply (hs.inter measurableSet_Ioo)]
        exact (measure_mono Set.inter_subset_right).trans_lt (by simp) |>.ne
      let v := AnisoOrliczSpace.indicatorConst (E := EuclideanSpace ℝ (Fin n ⊕ Fin n))
        (φ := G) (μ := volume.restrict (Set.Ioo 0 T)) (hs.inter measurableSet_Ioo)
        hμ_fin (-symplecticJ n e_idx)
      have hv0 := hu v
      rw [symplecticBilForm_apply] at hv0
      have hae_v : (fun t ↦ symplecticJ n (v t)) =ᵐ[volume.restrict (Set.Ioo 0 T)]
          (s ∩ Set.Ioo 0 T).indicator (fun _ ↦ e_idx) := by
        filter_upwards [AnisoOrliczSpace.coeFn_indicatorConst
          (E := EuclideanSpace ℝ (Fin n ⊕ Fin n)) (φ := G)
          (μ := volume.restrict (Set.Ioo 0 T)) (hs.inter measurableSet_Ioo)
          hμ_fin (-symplecticJ n e_idx)] with t ht
        rw [ht]
        by_cases hts : t ∈ s ∩ Set.Ioo 0 T
        · simp [hts]
        · simp [hts]
      have hint_eq : ∫ t in Set.Ioo 0 T, ⟪symplecticJ n (v t), u t⟫_ℝ =
          ∫ t in s, ⟪e_idx, u t⟫_ℝ ∂volume.restrict (Set.Ioo 0 T) := by
        have h1 : ∫ t in Set.Ioo 0 T, ⟪symplecticJ n (v t), u t⟫_ℝ =
            ∫ t in Set.Ioo 0 T, ⟪(s ∩ Set.Ioo 0 T).indicator (fun _ ↦ e_idx) t, u t⟫_ℝ :=
          setIntegral_congr_ae measurableSet_Ioo
            (ae_imp_of_ae_restrict (hae_v.mono fun t ht ↦ by dsimp only at ht; rw [ht]))
        rw [h1]
        have h2 : (fun t ↦ ⟪(s ∩ Set.Ioo 0 T).indicator (fun _ ↦ e_idx) t, u t⟫_ℝ) =
            (s ∩ Set.Ioo 0 T).indicator (fun t ↦ ⟪e_idx, u t⟫_ℝ) := by
          ext t
          by_cases hts : t ∈ s ∩ Set.Ioo 0 T
          · simp [hts]
          · simp [hts]
        have hmeas_eq : volume.restrict (Set.Ioo 0 T ∩ (s ∩ Set.Ioo 0 T)) =
            (volume.restrict (Set.Ioo 0 T)).restrict s := by
          rw [Measure.restrict_restrict hs]
          congr 1
          ext x
          simp only [Set.mem_inter_iff]
          tauto
        rw [h2, setIntegral_indicator (hs.inter measurableSet_Ioo)]
        congr 1
      rw [hint_eq] at hv0
      exact hv0
    filter_upwards [ae_all_iff.2 hcoord] with t ht
    ext idx
    exact ht idx

end SymplecticEmbeddingAndForm

section SymplecticQuadraticLowerBound

/-- The leading quadratic lower-bound constant `2 * K / T` appearing in Lemma `lem:form_quad`. -/
def symplecticQuadConst₁ (K T : ℝ) : ℝ := 2 * K / T

theorem symplecticQuadConst₁_def (K T : ℝ) : symplecticQuadConst₁ K T = 2 * K / T := by rfl

@[simp, grind =] theorem symplecticQuadConst₁_apply (K T : ℝ) :
    symplecticQuadConst₁ K T = 2 * K / T := by rfl

theorem symplecticQuadConst₁_pos {K T : ℝ} (hK : 0 < K) (hT : 0 < T) :
    0 < symplecticQuadConst₁ K T := by
  rw [symplecticQuadConst₁_apply]
  positivity

/-- **Quadratic form lower bound (explicit constants)**: if `G` is a semi-symplectic Trudinger
$G$-function with `realGConj G (symplecticJ n x) ≤ G (K • x) + C` (`K > 0`, `C ≥ 0`), `0 < T`, and
`u ∈ AnisoOrliczSobolevPeriodic (EuclideanSpace ℝ (Fin n ⊕ Fin n)) G T` has
`IntegrableOn (fun t ↦ G (T • u.derivOrlicz t)) (Set.Ioo 0 T)`, then
`∫ t in 0..T, ⟪symplecticJ n (u.derivOrlicz t), u t⟫_ℝ ≥`
`-symplecticQuadConst₁ K T * ∫ t in 0..T, G (T • u.derivOrlicz t) - (K * C + 1)`. -/
theorem integral_inner_symplecticJ_deriv_ge_of_const {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hG : IsSemiSymplecticGFunction G)
    [Fact (IsRealGFunction G)] {K C : ℝ} (hK : 0 < K) (_hC : 0 ≤ C)
    (hdom : ∀ x, realGConj G (symplecticJ n x) ≤ G (K • x) + C)
    {T : ℝ} (hT : 0 < T)
    {u : AnisoOrliczSobolevPeriodic (EuclideanSpace ℝ (Fin n ⊕ Fin n)) G T}
    (hintG : IntegrableOn
      (fun t ↦ G (T • (u : AnisoOrliczSobolev _ G T).derivOrlicz t)) (Set.Ioo 0 T)) :
    -(symplecticQuadConst₁ K T *
        ∫ t in (0 : ℝ)..T, G (T • (u : AnisoOrliczSobolev _ G T).derivOrlicz t)) -
      (K * C + 1) ≤
      ∫ t in (0 : ℝ)..T,
        ⟪symplecticJ n ((u : AnisoOrliczSobolev _ G T).derivOrlicz t), (u : ℝ → _) t⟫_ℝ := by
  let u₀ : AnisoOrliczSobolev (EuclideanSpace ℝ (Fin n ⊕ Fin n)) G T := u
  have hu_per : u₀ 0 = u₀ T := mem_anisoOrliczSobolevPeriodic_iff.1 u.2
  have hu'_int : IntegrableOn (fun t ↦ u₀.derivOrlicz t) (Set.Ioo 0 T) := by
    simpa [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo] using
      AnisoOrliczSpace.integrableOn_of_measure_ne_top u₀.derivOrlicz (s := Set.Ioo 0 T) (by simp)
  have hint_u'_zero : ∫ t in Set.Ioo 0 T, u₀.derivOrlicz t = 0 := by
    have hftcT := u₀.ftc_apply (Set.right_mem_Icc.2 hT.le)
    rw [← hu_per, left_eq_add, intervalIntegral.integral_of_le hT.le,
      integral_Ioc_eq_integral_Ioo] at hftcT
    exact hftcT
  have hmean_orth :
      ∫ t in Set.Ioo 0 T, ⟪symplecticJ n (u₀.derivOrlicz t), intervalMean T u₀⟫_ℝ = 0 := by
    have hlin : (fun t ↦ ⟪symplecticJ n (u₀.derivOrlicz t), intervalMean T u₀⟫_ℝ) =
        fun t ↦ ((innerSL ℝ (intervalMean T u₀)).comp (symplecticJ n).toContinuousLinearMap)
          (u₀.derivOrlicz t) := by
      ext t; simp [real_inner_comm, intervalMean_apply, real_inner_smul_left]
    rw [hlin, ContinuousLinearMap.integral_comp_comm _ hu'_int, hint_u'_zero, map_zero]
  have hosc_cont : Continuous (fun t ↦ intervalOscillation T u₀ t) := by
    rw [funext (fun t ↦ intervalOscillation_apply T u₀ t)]
    exact u₀.continuous.sub continuous_const
  have hint_tilde : IntegrableOn (fun t ↦ G (intervalOscillation T u₀ t)) (Set.Ioo 0 T) := by
    have hbd_val : ∀ t ∈ Set.Ioo 0 T,
        ‖G (intervalOscillation T u₀ t)‖ ≤
          T⁻¹ * ∫ s in (0 : ℝ)..T, G (T • u₀.derivOrlicz s) := by
      intro t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (hG.isRealGFunction.nonneg _)]
      exact aniso_poincare_wirtinger_bochner hG.isRealGFunction hT hu'_int
        (fun s hs ↦ u₀.ftc_apply hs) hintG (Set.Ioo_subset_Icc_self ht)
    exact integrableOn_const (hs := by simp) |>.mono'
      (hG.isRealGFunction.continuous.comp_aestronglyMeasurable
        (hosc_cont.aestronglyMeasurable.mono_measure Measure.restrict_le_self))
      (ae_restrict_of_forall_mem measurableSet_Ioo hbd_val)
  have hpt_young : ∀ t ∈ Set.Ioo 0 T,
      -⟪symplecticJ n (u₀.derivOrlicz t), intervalOscillation T u₀ t⟫_ℝ ≤
        (K / T) * (G (T • u₀.derivOrlicz t) + C + G (intervalOscillation T u₀ t)) := by
    intro t _
    have hy := hG.isRealGFunction.inner_le_add_gConj (intervalOscillation T u₀ t)
      (hG.gConj_ne_top (symplecticJ n ((-(T / K)) • u₀.derivOrlicz t)))
    have hdom_t := hdom ((-(T / K)) • u₀.derivOrlicz t)
    have hKc : K • ((-(T / K)) • u₀.derivOrlicz t) = -(T • u₀.derivOrlicz t) := by
      rw [smul_smul, ← neg_smul]; congr 1; field_simp [hK.ne']
    rw [hKc, hG.isRealGFunction.map_neg] at hdom_t
    have hinner_rew :
        ⟪intervalOscillation T u₀ t, symplecticJ n ((-(T / K)) • u₀.derivOrlicz t)⟫_ℝ =
          -(T / K) * ⟪symplecticJ n (u₀.derivOrlicz t), intervalOscillation T u₀ t⟫_ℝ := by
      rw [map_smul, real_inner_smul_right, real_inner_comm]
    rw [hinner_rew] at hy
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      -(T / K) * ⟪symplecticJ n (u₀.derivOrlicz t), intervalOscillation T u₀ t⟫_ℝ ≤
        G (T • u₀.derivOrlicz t) + C + G (intervalOscillation T u₀ t)) (by positivity : 0 ≤ K / T)
    have hcancel : (K / T) * (-(T / K) *
        ⟪symplecticJ n (u₀.derivOrlicz t), intervalOscillation T u₀ t⟫_ℝ) =
        -⟪symplecticJ n (u₀.derivOrlicz t), intervalOscillation T u₀ t⟫_ℝ := by
      field_simp [hK.ne', hT.ne']
    linarith
  have hint_osc_inner :
      IntegrableOn (fun t ↦ ⟪symplecticJ n (u₀.derivOrlicz t), intervalOscillation T u₀ t⟫_ℝ)
        (Set.Ioo 0 T) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hosc_cont.norm.continuousOn
    refine (hu'_int.norm.const_mul (max M 0)).mono'
      (continuous_inner.comp_aestronglyMeasurable
        (((symplecticJ n).continuous.comp_aestronglyMeasurable hu'_int.1).prodMk
          (hosc_cont.aestronglyMeasurable.mono_measure Measure.restrict_le_self)))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |⟪symplecticJ n (u₀.derivOrlicz t), intervalOscillation T u₀ t⟫_ℝ|
        ≤ ‖symplecticJ n (u₀.derivOrlicz t)‖ * ‖intervalOscillation T u₀ t‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖u₀.derivOrlicz t‖ * ‖intervalOscillation T u₀ t‖ := by rw [norm_symplecticJ]
      _ ≤ max M 0 * ‖u₀.derivOrlicz t‖ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((hM ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩).trans (le_max_left M 0)) (norm_nonneg _)
  have hint_mean_inner :
      IntegrableOn (fun t ↦ ⟪symplecticJ n (u₀.derivOrlicz t), intervalMean T u₀⟫_ℝ)
        (Set.Ioo 0 T) := by
    refine (hu'_int.norm.const_mul ‖intervalMean T u₀‖).mono'
      (continuous_inner.comp_aestronglyMeasurable
        (((symplecticJ n).continuous.comp_aestronglyMeasurable hu'_int.1).prodMk
          aestronglyMeasurable_const))
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, mul_comm]
    exact (abs_real_inner_le_norm _ _).trans (by rw [norm_symplecticJ])
  have hsplit : ∫ t in Set.Ioo 0 T, ⟪symplecticJ n (u₀.derivOrlicz t), u₀ t⟫_ℝ =
      ∫ t in Set.Ioo 0 T, ⟪symplecticJ n (u₀.derivOrlicz t), intervalOscillation T u₀ t⟫_ℝ := by
    have heq_fn : (fun t ↦ ⟪symplecticJ n (u₀.derivOrlicz t), u₀ t⟫_ℝ) =
        fun t ↦ ⟪symplecticJ n (u₀.derivOrlicz t), intervalMean T u₀⟫_ℝ +
          ⟪symplecticJ n (u₀.derivOrlicz t), intervalOscillation T u₀ t⟫_ℝ := by
      ext t
      have hdecomp : u₀ t = intervalMean T u₀ + intervalOscillation T u₀ t := by
        simp [intervalOscillation_apply]
      conv_lhs => rw [hdecomp, inner_add_right]
    rw [heq_fn, integral_add hint_mean_inner hint_osc_inner, hmean_orth, zero_add]
  have hpw_int : ∫ t in Set.Ioo 0 T, G (intervalOscillation T u₀ t) ≤
      ∫ t in Set.Ioo 0 T, G (T • u₀.derivOrlicz t) := by
    calc ∫ t in Set.Ioo 0 T, G (intervalOscillation T u₀ t)
        ≤ ∫ _ in Set.Ioo 0 T, (T⁻¹ * ∫ s in (0 : ℝ)..T, G (T • u₀.derivOrlicz s)) :=
          setIntegral_mono_on hint_tilde (integrableOn_const (hs := by simp))
            measurableSet_Ioo fun t ht ↦
              aniso_poincare_wirtinger_bochner hG.isRealGFunction hT hu'_int
                (fun s hs ↦ u₀.ftc_apply hs) hintG (Set.Ioo_subset_Icc_self ht)
      _ = ∫ t in Set.Ioo 0 T, G (T • u₀.derivOrlicz t) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hT.le, intervalIntegral.integral_of_le hT.le,
            integral_Ioc_eq_integral_Ioo]
          field_simp [hT.ne']
  have hint_rhs : IntegrableOn
      (fun t ↦ (K / T) * (G (T • u₀.derivOrlicz t) + C + G (intervalOscillation T u₀ t)))
      (Set.Ioo 0 T) :=
    ((hintG.add (integrableOn_const (hs := by simp))).add hint_tilde).const_mul (K / T)
  have hbound_neg : -(∫ t in Set.Ioo 0 T, ⟪symplecticJ n (u₀.derivOrlicz t),
      intervalOscillation T u₀ t⟫_ℝ) ≤
      (symplecticQuadConst₁ K T * ∫ t in Set.Ioo 0 T, G (T • u₀.derivOrlicz t)) + (K * C + 1) := by
    rw [← integral_neg]
    calc ∫ t in Set.Ioo 0 T, -⟪symplecticJ n (u₀.derivOrlicz t), intervalOscillation T u₀ t⟫_ℝ
        ≤ ∫ t in Set.Ioo 0 T,
            (K / T) * (G (T • u₀.derivOrlicz t) + C + G (intervalOscillation T u₀ t)) :=
          setIntegral_mono_on hint_osc_inner.neg hint_rhs measurableSet_Ioo hpt_young
      _ = (K / T) * ((∫ t in Set.Ioo 0 T, G (T • u₀.derivOrlicz t)) + C * T +
            ∫ t in Set.Ioo 0 T, G (intervalOscillation T u₀ t)) := by
          rw [integral_const_mul,
            integral_add (f := fun t ↦ G (T • u₀.derivOrlicz t) + C)
              (g := fun t ↦ G (intervalOscillation T u₀ t))
              (hintG.add (integrableOn_const (hs := by simp))) hint_tilde,
            integral_add (f := fun t ↦ G (T • u₀.derivOrlicz t)) (g := fun _ ↦ C)
              hintG (integrableOn_const (hs := by simp)),
            setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hT.le, mul_comm T C]
      _ ≤ (K / T) * ((∫ t in Set.Ioo 0 T, G (T • u₀.derivOrlicz t)) + C * T +
            ∫ t in Set.Ioo 0 T, G (T • u₀.derivOrlicz t)) := by
          gcongr
      _ = (symplecticQuadConst₁ K T * ∫ t in Set.Ioo 0 T, G (T • u₀.derivOrlicz t)) + K * C := by
          rw [symplecticQuadConst₁_apply]
          field_simp [hT.ne']
          ring
      _ ≤ (symplecticQuadConst₁ K T *
            ∫ t in Set.Ioo 0 T, G (T • u₀.derivOrlicz t)) + (K * C + 1) := by
          linarith
  rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  change -(symplecticQuadConst₁ K T * ∫ t in Set.Ioo 0 T, G (T • u₀.derivOrlicz t)) - (K * C + 1) ≤
    ∫ t in Set.Ioo 0 T, ⟪symplecticJ n (u₀.derivOrlicz t), u₀ t⟫_ℝ
  rw [hsplit]
  linarith

/-- **Quadratic form lower bound (`lem:form_quad`)**: for any semi-symplectic Trudinger
$G$-function `G` and `0 < T`, there exist `C₁ > 0` and `C₂ > 0` depending only on `G` and `T`
such that for every periodic path `u ∈ AnisoOrliczSobolevPeriodic _ G T` with
`IntegrableOn (fun t ↦ G (T • u.derivOrlicz t)) (Set.Ioo 0 T)`,
`∫ t in 0..T, ⟪symplecticJ n (u.derivOrlicz t), u t⟫_ℝ ≥`
`-(C₁ * ∫ t in 0..T, G (T • u.derivOrlicz t)) - C₂`. -/
theorem exists_integral_inner_symplecticJ_deriv_ge {n : ℕ}
    {G : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} (hG : IsSemiSymplecticGFunction G)
    [Fact (IsRealGFunction G)] {T : ℝ} (hT : 0 < T) :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      ∀ u : AnisoOrliczSobolevPeriodic (EuclideanSpace ℝ (Fin n ⊕ Fin n)) G T,
        IntegrableOn
          (fun t ↦ G (T • (u : AnisoOrliczSobolev _ G T).derivOrlicz t)) (Set.Ioo 0 T) →
        -(C₁ * ∫ t in (0 : ℝ)..T, G (T • (u : AnisoOrliczSobolev _ G T).derivOrlicz t)) - C₂ ≤
          ∫ t in (0 : ℝ)..T,
            ⟪symplecticJ n ((u : AnisoOrliczSobolev _ G T).derivOrlicz t), (u : ℝ → _) t⟫_ℝ := by
  obtain ⟨K, hK, C, hC, hdom⟩ := hG.realGConj_symplecticJ_le
  exact ⟨symplecticQuadConst₁ K T, symplecticQuadConst₁_pos hK hT, K * C + 1, by positivity,
    fun _ hintG ↦ integral_inner_symplecticJ_deriv_ge_of_const hG hK hC hdom hT hintG⟩

end SymplecticQuadraticLowerBound

section Witnesses

/-- **Nontriviality witness 1**: for `G(x) = ‖x‖^2` on `ℝ^2` and `T = 1`, the symplectic embedding
`symplecticEmbedding` sends nonzero constant elements to nonzero elements. -/
theorem nontrivial_symplecticEmbedding_quadratic :
    ∃ (hG : IsSemiSymplecticGFunction
        (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ ‖x‖ ^ 2)),
      let : Fact (IsRealGFunction
          (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ ‖x‖ ^ 2)) :=
        ⟨hG.isRealGFunction⟩
      let : Fact (IsRealGFunction
          (realGConj (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ ‖x‖ ^ 2))) :=
        ⟨hG.realGConj⟩
      ∃ u : AnisoOrliczSpace (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
          (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ ‖x‖ ^ 2)
          (volume.restrict (Set.Ioo 0 1)),
        symplecticEmbedding hG zero_lt_one u ≠ 0 := by
  have hG : IsSemiSymplecticGFunction
      (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ ‖x‖ ^ 2) :=
    isSemiSymplecticGFunction_norm_sq 1
  refine ⟨hG, ?_⟩
  let : Fact (IsRealGFunction
      (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ ‖x‖ ^ 2)) :=
    ⟨hG.isRealGFunction⟩
  let : Fact (IsRealGFunction
      (realGConj (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ ‖x‖ ^ 2))) :=
    ⟨hG.realGConj⟩
  let e₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := EuclideanSpace.single (Sum.inl 0) 1
  have hμ_fin : (volume.restrict (Set.Ioo (0 : ℝ) 1)) (Set.Ioo 0 1) ≠ ∞ := by simp
  let u := AnisoOrliczSpace.indicatorConst (E := EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (φ := fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ ‖x‖ ^ 2)
    (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) measurableSet_Ioo hμ_fin e₀
  refine ⟨u, fun h0 ↦ ?_⟩
  have hae0 : ((symplecticEmbedding hG zero_lt_one u :
      AnisoOrliczSpace _ _ _) : ℝ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) =ᵐ[
      volume.restrict (Set.Ioo 0 1)] 0 := by
    rw [h0]; exact AnisoOrliczSpace.coeFn_zero
  have hu_t : (u : ℝ → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      (Set.Ioo 0 1).indicator (fun _ ↦ e₀) :=
    AnisoOrliczSpace.coeFn_indicatorConst (E := EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
      (φ := fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ ‖x‖ ^ 2)
      (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) measurableSet_Ioo hμ_fin e₀
  have hint_pos : ∫ t in Set.Ioo (0 : ℝ) 1, ⟪symplecticJ 1 e₀,
      (symplecticEmbedding hG zero_lt_one u : AnisoOrliczSpace _ _ _) t⟫_ℝ = 1 := by
    have h1 : ∫ t in Set.Ioo (0 : ℝ) 1, ⟪symplecticJ 1 e₀,
        (symplecticEmbedding hG zero_lt_one u : AnisoOrliczSpace _ _ _) t⟫_ℝ =
        ∫ t in Set.Ioo (0 : ℝ) 1, ⟪symplecticJ 1 e₀, symplecticJ 1 (u t)⟫_ℝ :=
      setIntegral_congr_ae measurableSet_Ioo
        (ae_imp_of_ae_restrict ((symplecticEmbedding_apply hG zero_lt_one u).mono fun s hs ↦ by
          change ((symplecticEmbedding hG zero_lt_one u : AnisoOrliczSpace _ _ _) s) = _ at hs
          rw [hs]))
    have h2 : ∫ t in Set.Ioo (0 : ℝ) 1, ⟪symplecticJ 1 e₀, symplecticJ 1 (u t)⟫_ℝ =
        ∫ t in Set.Ioo (0 : ℝ) 1, ⟪e₀, (Set.Ioo 0 1).indicator (fun _ ↦ e₀) t⟫_ℝ :=
      setIntegral_congr_ae measurableSet_Ioo
        (ae_imp_of_ae_restrict (hu_t.mono fun s hs ↦ by
          change (u s) = _ at hs
          rw [inner_symplecticJ_symplecticJ, hs]))
    rw [h1, h2, setIntegral_congr_fun
      (f := fun s ↦ ⟪e₀, (Set.Ioo (0 : ℝ) 1).indicator (fun _ ↦ e₀) s⟫_ℝ)
      (g := fun _ ↦ (1 : ℝ)) measurableSet_Ioo (fun s hs ↦ by simp [hs, e₀]),
      setIntegral_const]
    simp [Measure.real]
  have hint_zero : ∫ t in Set.Ioo (0 : ℝ) 1, ⟪symplecticJ 1 e₀,
      (symplecticEmbedding hG zero_lt_one u : AnisoOrliczSpace _ _ _) t⟫_ℝ = 0 := by
    rw [setIntegral_congr_ae measurableSet_Ioo
      (ae_imp_of_ae_restrict (hae0.mono fun s hs ↦ by
        change ((symplecticEmbedding hG zero_lt_one u : AnisoOrliczSpace _ _ _) s) = _ at hs
        rw [hs, Pi.zero_apply, inner_zero_right]))]
    simp
  linarith

/-- **Nontriviality witness 2**: `(L^{‖·‖^2}((0, 1), ℝ^2), symplecticBilForm)` is an
infinite-dimensional symplectic Banach space. -/
theorem isSymplecticBanachSpace_anisoOrlicz_quadratic :
    ∃ (hG : IsSemiSymplecticGFunction
        (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ ‖x‖ ^ 2)),
      let : Fact (IsRealGFunction
          (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ ‖x‖ ^ 2)) :=
        ⟨hG.isRealGFunction⟩
      let : Fact (IsRealGFunction
          (realGConj (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ ‖x‖ ^ 2))) :=
        ⟨hG.realGConj⟩
      IsSymplecticBanachSpace
        (AnisoOrliczSpace (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
          (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ ‖x‖ ^ 2)
          (volume.restrict (Set.Ioo 0 1)))
        (symplecticBilForm hG zero_lt_one) := by
  have hG : IsSemiSymplecticGFunction
      (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ ‖x‖ ^ 2) :=
    isSemiSymplecticGFunction_norm_sq 1
  refine ⟨hG, ?_⟩
  let : Fact (IsRealGFunction
      (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ ‖x‖ ^ 2)) :=
    ⟨hG.isRealGFunction⟩
  let : Fact (IsRealGFunction
      (realGConj (fun x : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ ‖x‖ ^ 2))) :=
    ⟨hG.realGConj⟩
  exact isSymplecticBanachSpace_anisoOrlicz hG zero_lt_one

end Witnesses

end

end MeasureTheory
