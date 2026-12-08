/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
public import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
public import PaperLib.Analysis.OperatorAlgebraClassification.FactorTrace
public import PaperLib.Analysis.OperatorAlgebraClassification.GroupVonNeumann
public import PaperLib.Analysis.OperatorAlgebraClassification.LpMatrixAmplification.Basic
public import PaperLib.Analysis.OperatorAlgebraClassification.LpMatrixAmplification.Functoriality
public import PaperLib.Analysis.OperatorAlgebraClassification.LpMatrixAmplification.SpatialDecomposition

import PaperLib.Analysis.VonNeumannAlgebra.KaplanskyDensity

/-!
# Order Isomorphisms and Automatic Strong-Operator Continuity of $*$-Isomorphisms

This module establishes the order-theoretic and strong-operator continuity foundations for
transferring structural properties along $*$-isomorphisms of concrete von Neumann algebras:
* `VonNeumannAlgebra.starAlgEquivOrderIso`: every $*$-isomorphism between concrete von Neumann
  algebras is an order isomorphism.
* `VonNeumannAlgebra.starAlgEquiv_map_projSupFamily`: every $*$-isomorphism preserves suprema of
  countable pairwise orthogonal families of $*$-projections.
* `VonNeumannAlgebra.starAlgEquiv_sot_tendsto_zero`: automatic strong-operator continuity on
  bounded filters for any $*$-isomorphism from a concrete von Neumann algebra on a separable
  complex Hilbert space to an arbitrary concrete von Neumann algebra.

The downstream permanence theorems for `VonNeumannAlgebra.IsAFD` built on this module reside in
`PaperLib.Analysis.OperatorAlgebraClassification.AFDStructure` (`IsAFD.of_starAlgEquiv`,
`isAFD_iff_of_starAlgEquiv`, `IsAFD.of_isAbelian`, `isAFD_of_central_proj_partition`) and
`PaperLib.Analysis.OperatorAlgebraClassification.AFDMatrix` (`IsAFD.matrixVNA`,
`IsAFD.lpMatrixVNA`).
-/

@[expose] public section

open scoped ComplexOrder ENNReal InnerProductSpace Topology
open Filter TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section OrderAndProjSup

private lemma vna_le_iff_isSelfAdjoint_re {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {X Y : M} :
    X ≤ Y ↔ IsSelfAdjoint (Y.1 - X.1) ∧ ∀ x : H, 0 ≤ (⟪x, (Y.1 - X.1) x⟫_ℂ).re := by
  rw [← Subtype.coe_le_coe]
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff,
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  refine and_congr_right fun hsym ↦ forall_congr' fun x ↦ ?_
  have him : (⟪x, (Y.1 - X.1) x⟫_ℂ).im = 0 := by
    have hconj : starRingEnd ℂ ⟪x, (Y.1 - X.1) x⟫_ℂ = ⟪x, (Y.1 - X.1) x⟫_ℂ := by
      rw [inner_conj_symm]; exact hsym x x
    exact Complex.conj_eq_iff_im.mp hconj
  rw [show ⟪(Y.1 - X.1) x, x⟫_ℂ = ⟪x, (Y.1 - X.1) x⟫_ℂ from hsym x x,
    Complex.nonneg_iff, and_iff_left him.symm]

private lemma isLUB_of_monotone_wot_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {A : ℕ → M} (h0 : 0 ≤ A 0) (hmono : Monotone A) {A_inf : M}
    (hsa : IsSelfAdjoint A_inf)
    (hwot : ∀ x : H, Tendsto (fun m ↦ ⟪x, (A m).1 x⟫_ℂ) atTop (𝓝 ⟪x, A_inf.1 x⟫_ℂ)) :
    IsLUB (Set.range A) A_inf := by
  have hsa_inf : IsSelfAdjoint A_inf.1 := congrArg Subtype.val hsa
  have hA_nonneg (m : ℕ) : 0 ≤ A m := h0.trans (hmono (Nat.zero_le m))
  have hsa_A (m : ℕ) : IsSelfAdjoint (A m).1 := by
    simpa using (vna_le_iff_isSelfAdjoint_re.mp (hA_nonneg m)).1
  have hre_tendsto (x : H) :
      Tendsto (fun m ↦ (⟪x, (A m).1 x⟫_ℂ).re) atTop (𝓝 (⟪x, A_inf.1 x⟫_ℂ).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hwot x)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨m, rfl⟩
    rw [vna_le_iff_isSelfAdjoint_re]
    refine ⟨hsa_inf.sub (hsa_A m), fun x ↦ ?_⟩
    have hev : ∀ᶠ n in atTop, (⟪x, (A m).1 x⟫_ℂ).re ≤ (⟪x, (A n).1 x⟫_ℂ).re := by
      refine (eventually_ge_atTop m).mono fun n hmn ↦ ?_
      have hmn_re := (vna_le_iff_isSelfAdjoint_re.mp (hmono hmn)).2 x
      simpa [sub_apply, inner_sub_right] using hmn_re
    have hle : (⟪x, (A m).1 x⟫_ℂ).re ≤ (⟪x, A_inf.1 x⟫_ℂ).re :=
      ge_of_tendsto (hre_tendsto x) hev
    simpa [sub_apply, inner_sub_right] using sub_nonneg.mpr hle
  · intro B hB
    have hAB (m : ℕ) : A m ≤ B := hB ⟨m, rfl⟩
    have hsa_B : IsSelfAdjoint B.1 := by
      have h0B : 0 ≤ B := (hA_nonneg 0).trans (hAB 0)
      simpa using (vna_le_iff_isSelfAdjoint_re.mp h0B).1
    rw [vna_le_iff_isSelfAdjoint_re]
    refine ⟨hsa_B.sub hsa_inf, fun x ↦ ?_⟩
    have hle : (⟪x, A_inf.1 x⟫_ℂ).re ≤ (⟪x, B.1 x⟫_ℂ).re :=
      le_of_tendsto (hre_tendsto x) <| Eventually.of_forall fun m ↦ by
        have hm_re := (vna_le_iff_isSelfAdjoint_re.mp (hAB m)).2 x
        simpa [sub_apply, inner_sub_right] using hm_re
    simpa [sub_apply, inner_sub_right] using sub_nonneg.mpr hle

/-- Every $*$-isomorphism between concrete von Neumann algebras is an order isomorphism. -/
noncomputable def starAlgEquivOrderIso {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (θ : M₁ ≃⋆ₐ[ℂ] M₂) : M₁ ≃o M₂ where
  toEquiv := θ.toEquiv
  map_rel_iff' {a b} := by
    let φ := θ.toNonUnitalStarAlgHom
    let ψ := θ.symm.toNonUnitalStarAlgHom
    change θ a ≤ θ b ↔ a ≤ b
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← sub_nonneg] at h ⊢
      have hsub : θ b - θ a = φ (b - a) := (map_sub θ.toRingEquiv b a).symm
      rw [hsub, CStarAlgebra.nonneg_iff_eq_star_mul_self] at h
      obtain ⟨y, hy⟩ := h
      rw [CStarAlgebra.nonneg_iff_eq_star_mul_self]
      refine ⟨ψ y, ?_⟩
      calc b - a = ψ (φ (b - a)) := (θ.symm_apply_apply (b - a)).symm
        _ = ψ (star y * y) := by rw [hy]
        _ = star (ψ y) * ψ y := by rw [map_mul ψ, map_star ψ]
    · rw [← sub_nonneg] at h ⊢
      obtain ⟨x, hx⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
      have hsub : θ b - θ a = φ (b - a) := (map_sub θ.toRingEquiv b a).symm
      rw [hsub, CStarAlgebra.nonneg_iff_eq_star_mul_self]
      exact ⟨φ x, by rw [hx, map_mul φ, map_star φ]⟩

private lemma isStarProjection_map {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (θ : M₁ ≃⋆ₐ[ℂ] M₂) {p : M₁} (hp : IsStarProjection p) : IsStarProjection (θ p) := by
  let φ := θ.toNonUnitalStarAlgHom
  refine ⟨?_, ?_⟩
  · change φ p * φ p = φ p
    rw [← map_mul φ p p, hp.isIdempotentElem.eq]
  · change star (φ p) = φ p
    rw [← map_star φ p, hp.isSelfAdjoint.star_eq]

private lemma projSupFamily_isStarProjection {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {p : ℕ → M} : IsStarProjection (projSupFamily p) :=
  isStarProjection_projSupFamily p

private lemma projSupFamily_isLUB {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {p : ℕ → M} (hp : ∀ n, IsStarProjection (p n))
    (horth : ∀ i j, i ≠ j → p i * p j = 0) :
    IsLUB (Set.range fun N : ℕ ↦ ∑ n ∈ Finset.range N, p n) (projSupFamily p) := by
  let A : ℕ → M := fun N ↦ ∑ n ∈ Finset.range N, p n
  refine isLUB_of_monotone_wot_tendsto (A := A) (by simp [A]) ?_
    (projSupFamily_isStarProjection.isSelfAdjoint) fun x ↦ ?_
  · refine monotone_nat_of_le_succ fun N ↦ ?_
    simp only [A, Finset.sum_range_succ, le_add_iff_nonneg_right]
    have hnn : 0 ≤ star (p N) * p N := star_mul_self_nonneg (p N)
    rwa [(hp N).isSelfAdjoint.star_eq, (hp N).isIdempotentElem.eq] at hnn
  · have hsum := (hasSum_projSupFamily_apply hp horth x).1.tendsto_sum_nat
    have hinner : Tendsto (fun N ↦ ⟪x, ∑ n ∈ Finset.range N, (p n).1 x⟫_ℂ)
        atTop (𝓝 ⟪x, (projSupFamily p).1 x⟫_ℂ) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp hsum
    refine hinner.congr fun N ↦ ?_
    have hcoe : (A N).1 = ∑ n ∈ Finset.range N, (p n : H →L[ℂ] H) :=
      map_sum M.toStarSubalgebra.subtype p (Finset.range N)
    rw [hcoe, sum_apply]

/-- Any $*$-isomorphism between concrete von Neumann algebras preserves countable orthogonal
projection suprema. -/
theorem starAlgEquiv_map_projSupFamily {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (θ : M₁ ≃⋆ₐ[ℂ] M₂) {p : ℕ → M₁} (hp : ∀ n, IsStarProjection (p n))
    (horth : ∀ i j, i ≠ j → p i * p j = 0) :
    θ (projSupFamily p) = projSupFamily (fun n ↦ θ (p n)) := by
  have hLUB₁ := (starAlgEquivOrderIso θ).isLUB_image'.mpr (projSupFamily_isLUB hp horth)
  have hLUB₂ := projSupFamily_isLUB (fun n ↦ isStarProjection_map θ (hp n))
    (fun i j hij ↦ by rw [← map_mul, horth i j hij, map_zero])
  have him : (starAlgEquivOrderIso θ '' Set.range fun N ↦ ∑ n ∈ Finset.range N, p n) =
      Set.range fun N ↦ ∑ n ∈ Finset.range N, θ (p n) := by
    rw [← Set.range_comp]
    refine congrArg Set.range (funext fun N ↦ ?_)
    exact map_sum θ p (Finset.range N)
  rw [him] at hLUB₁
  exact hLUB₁.unique hLUB₂

end OrderAndProjSup

section AutomaticNormality

private lemma norm_starAlgEquiv_le {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (θ : M₁ ≃⋆ₐ[ℂ] M₂) (x : M₁) : ‖θ x‖ ≤ ‖x‖ :=
  NonUnitalStarAlgHom.norm_apply_le θ.toNonUnitalStarAlgHom x

private lemma norm_starAlgEquiv_eq {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (θ : M₁ ≃⋆ₐ[ℂ] M₂) (x : M₁) : ‖θ x‖ = ‖x‖ :=
  le_antisymm (norm_starAlgEquiv_le θ x) <| by
    simpa using norm_starAlgEquiv_le θ.symm (θ x)

private lemma inner_re_nonneg_of_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {x : M} (hx : 0 ≤ x)
    (v : H) : 0 ≤ (⟪v, x.1 v⟫_ℂ).re := by
  have h1 := (vna_le_iff_isSelfAdjoint_re.mp hx).2 v
  simpa using h1

private lemma inner_apply_proj_re {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) (v : H) : (⟪v, p.1 v⟫_ℂ).re = ‖p.1 v‖ ^ 2 := by
  have hp' : IsStarProjection (p : H →L[ℂ] H) :=
    ⟨congrArg Subtype.val hp.isIdempotentElem.eq, congrArg Subtype.val hp.isSelfAdjoint.star_eq⟩
  have hEq : ⟪v, p.1 v⟫_ℂ = ((‖p.1 v‖ ^ 2 : ℝ) : ℂ) := by
    calc ⟪v, p.1 v⟫_ℂ = ⟪v, (p.1 * p.1) v⟫_ℂ := by rw [hp'.isIdempotentElem.eq]
      _ = ⟪p.1 v, p.1 v⟫_ℂ := by
          rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
            ← ContinuousLinearMap.star_eq_adjoint, hp'.isSelfAdjoint.star_eq]
      _ = ((‖p.1 v‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp
  rw [hEq, Complex.ofReal_re]

private lemma norm_proj_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {p : M}
    (hp : IsStarProjection p) : ‖p‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have hsq : ‖p.1 v‖ ^ 2 ≤ ‖v‖ * ‖p.1 v‖ := by
    calc ‖p.1 v‖ ^ 2 = (⟪v, p.1 v⟫_ℂ).re := (inner_apply_proj_re hp v).symm
      _ ≤ ‖⟪v, p.1 v⟫_ℂ‖ := Complex.abs_re_le_norm _ |>.trans' (le_abs_self _)
      _ ≤ ‖v‖ * ‖p.1 v‖ := norm_inner_le_norm _ _
  rw [one_mul]
  by_cases hv : ‖p.1 v‖ = 0
  · change ‖p.1 v‖ ≤ ‖v‖; rw [hv]; exact norm_nonneg v
  · have hpos : 0 < ‖p.1 v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv)
    exact le_of_mul_le_mul_right (by calc ‖p.1 v‖ * ‖p.1 v‖ = ‖p.1 v‖ ^ 2 := (sq _).symm
      _ ≤ ‖v‖ * ‖p.1 v‖ := hsq) hpos

private lemma spectralProjGt_projLe_of_corner' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {q A : M}
    (hq : IsStarProjection q) (hA : 0 ≤ A) (hAq : q * A = A) {t : ℝ} (ht : 0 < t) :
    StarProjection.ProjLe (spectralProjGt A hA t) q :=
  spectralProjGt_projLe_of_corner hq hA hAq ht

private lemma le_of_proj_bound_spectral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    (f g : M → ℝ) (hf_add : ∀ a b, f (a + b) = f a + f b)
    (hf_smul : ∀ (r : ℝ) (a : M), f ((r : ℂ) • a) = r * f a)
    (hf_mono : ∀ ⦃a b : M⦄, a ≤ b → f a ≤ f b)
    (hg_add : ∀ a b, g (a + b) = g a + g b)
    (hg_smul : ∀ (r : ℝ) (a : M), g ((r : ℂ) • a) = r * g a)
    (hg_mono : ∀ ⦃a b : M⦄, a ≤ b → g a ≤ g b)
    {q z : M} (hq : IsStarProjection q) (hz : 0 ≤ z) (hzq : q * z = z)
    {B : ℝ} (hB : 0 < B) (hz_le : z ≤ (B : ℂ) • (1 : M))
    {C : ℝ} (hC : 0 ≤ C) (hfg : ∀ r : M, IsStarProjection r → StarProjection.ProjLe r q →
      f r ≤ C * g r) :
    f z ≤ C * g z := by
  have hf_sum (s : Finset ℕ) (p : ℕ → M) : f (∑ k ∈ s, p k) = ∑ k ∈ s, f (p k) := by
    classical
    have hf0 : f 0 = 0 := by simpa using hf_smul 0 0
    refine Finset.induction_on s hf0 fun a t ha ih ↦ ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hf_add, ih]
  have hg_sum (s : Finset ℕ) (p : ℕ → M) : g (∑ k ∈ s, p k) = ∑ k ∈ s, g (p k) := by
    classical
    have hg0 : g 0 = 0 := by simpa using hg_smul 0 0
    refine Finset.induction_on s hg0 fun a t ha ih ↦ ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hg_add, ih]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hCg_nn : 0 ≤ C * g (1 : M) := by
    have h0g : g 0 ≤ g 1 := hg_mono zero_le_one
    have hg0 : g 0 = 0 := by simpa using hg_smul 0 0
    rw [hg0] at h0g; exact mul_nonneg hC h0g
  obtain ⟨N, hN_pos, hN_eps⟩ : ∃ N : ℕ, 0 < N ∧ (B / N) * (f (1 : M) + C * g (1 : M)) ≤ ε := by
    have hD : 0 ≤ f (1 : M) + C * g (1 : M) := by
      have h0f : f 0 ≤ f 1 := hf_mono zero_le_one
      have hf0 : f 0 = 0 := by simpa using hf_smul 0 0
      rw [hf0] at h0f
      linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (B * (f (1 : M) + C * g (1 : M) + 1) / ε)
    have hN1 : 0 < N + 1 := Nat.succ_pos N
    refine ⟨N + 1, hN1, ?_⟩
    have hN_cast : (B * (f (1 : M) + C * g (1 : M) + 1) / ε) < ((N + 1 : ℕ) : ℝ) :=
      hN.trans (by exact_mod_cast Nat.lt_succ_self N)
    have hNpos_r : (0 : ℝ) < (N + 1 : ℕ) := Nat.cast_pos.mpr hN1
    rw [div_lt_iff₀ hε] at hN_cast
    calc (B / (N + 1 : ℕ)) * (f (1 : M) + C * g (1 : M))
        = (B * (f (1 : M) + C * g (1 : M))) / (N + 1 : ℕ) := by ring
      _ ≤ (B * (f (1 : M) + C * g (1 : M) + 1)) / (N + 1 : ℕ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hB.le) hNpos_r.le
      _ ≤ ε := by rw [div_le_iff₀ hNpos_r]; linarith
  obtain ⟨hlo, hhi⟩ := spectral_sandwich hz hB hz_le hN_pos
  let p : ℕ → M := fun k ↦ spectralProjGt z hz ((k : ℝ) * B / N)
  have hp_proj (k : ℕ) : IsStarProjection (p k) := isStarProjection_spectralProjGt z hz _
  have hdiff : z ≤ (((B / N : ℝ) : ℂ) • ∑ k ∈ Finset.Ico 1 N, p k) +
      (((B / N : ℝ) : ℂ) • p 0) := by
    refine hhi.trans_eq ?_
    have hrange : Finset.range N = insert 0 (Finset.Ico 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), smul_add, add_comm]
  have hf_z : f z ≤ (B / N) * (∑ k ∈ Finset.Ico 1 N, f (p k)) + (B / N) * f (1 : M) := by
    have h1 := hf_mono hdiff
    rw [hf_add, hf_smul, hf_smul, hf_sum] at h1
    have hp0_le : p 0 ≤ (1 : M) := by
      rw [← sub_nonneg]
      have h1sub : (1 : M) - p 0 = star ((1 : M) - p 0) * ((1 : M) - p 0) := by
        rw [(hp_proj 0).one_sub.isSelfAdjoint.star_eq, (hp_proj 0).one_sub.isIdempotentElem.eq]
      rw [h1sub]; exact star_mul_self_nonneg _
    have hBN : 0 ≤ B / (N : ℝ) := div_nonneg hB.le (Nat.cast_nonneg N)
    nlinarith [hf_mono hp0_le]
  have hsum_fg : ∑ k ∈ Finset.Ico 1 N, f (p k) ≤ C * ∑ k ∈ Finset.Ico 1 N, g (p k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_pos : 0 < (k : ℝ) * B / N := by
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      positivity
    exact hfg (p k) (hp_proj k) (spectralProjGt_projLe_of_corner' hq hz hzq hk_pos)
  have hg_lo : (B / N) * ∑ k ∈ Finset.Ico 1 N, g (p k) ≤ g z := by
    have h2 := hg_mono hlo
    rwa [hg_smul, hg_sum] at h2
  have hBN : 0 ≤ B / (N : ℝ) := div_nonneg hB.le (Nat.cast_nonneg N)
  calc f z ≤ (B / N) * (∑ k ∈ Finset.Ico 1 N, f (p k)) + (B / N) * f (1 : M) := hf_z
    _ ≤ (B / N) * (C * ∑ k ∈ Finset.Ico 1 N, g (p k)) + (B / N) * f (1 : M) := by gcongr
    _ = C * ((B / N) * ∑ k ∈ Finset.Ico 1 N, g (p k)) + (B / N) * f (1 : M) := by ring
    _ ≤ C * g z + (B / N) * (f (1 : M) + C * g (1 : M)) := by nlinarith
    _ ≤ C * g z + ε := by linarith

private lemma tendsto_finset_range_sum_zero {α : Type*} {l : Filter α}
    (u : ℕ → α → ℝ) (hu : ∀ k : ℕ, Tendsto (u k) l (𝓝 0)) (K : ℕ) :
    Tendsto (fun i ↦ ∑ k ∈ Finset.range K, u k i) l (𝓝 0) := by
  induction K with
  | zero => simp [tendsto_const_nhds]
  | succ K ih =>
    simp_rw [Finset.sum_range_succ]
    simpa only [add_zero] using ih.add (hu K)

private lemma sot_norm_term_tendsto_zero {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (θ : M₁ ≃⋆ₐ[ℂ] M₂) {α : Type*} {l : Filter α} {f : α → M₁} {B' : ℝ} (hB1 : 0 < B')
    (hB : ∀ᶠ i in l, ‖(f i : H₁ →L[ℂ] H₁)‖ ≤ B')
    (hsot : ∀ v : H₁, Tendsto (fun i ↦ (f i : H₁ →L[ℂ] H₁) v) l (𝓝 0))
    (η : H₂) (ξ : ℕ → H₁) (w : ℕ → ℝ) (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable (fun k ↦ w k * (‖ξ k‖ ^ 2 * B' ^ 2)))
    (ψ φ : M₁ → ℝ)
    (hψ_def : ∀ x : M₁, ψ x = ∑' k : ℕ, w k * (⟪ξ k, x.1 (ξ k)⟫_ℂ).re)
    (hφ_def : ∀ x : M₁, φ x = (⟪η, (θ x).1 η⟫_ℂ).re)
    (hψ_add : ∀ a b, ψ (a + b) = ψ a + ψ b) (hψ_smul : ∀ (r : ℝ) a, ψ ((r : ℂ) • a) = r * ψ a)
    (hψ_mono : ∀ {a b}, a ≤ b → ψ a ≤ ψ b)
    (hφ_add : ∀ a b, φ (a + b) = φ a + φ b) (hφ_smul : ∀ (r : ℝ) a, φ ((r : ℂ) • a) = r * φ a)
    (hφ_mono : ∀ {a b}, a ≤ b → φ a ≤ φ b)
    (qn : M₁) (hqn_proj : IsStarProjection qn) (C : ℝ) (hC : 0 ≤ C)
    (hC_maj : ∀ r : M₁, IsStarProjection r → StarProjection.ProjLe r qn → φ r ≤ C * ψ r) :
    Tendsto (fun i ↦ ‖(θ (f i)).1 ((θ qn).1 η)‖) l (𝓝 0) := by
  let g : ℕ → ℝ := fun k ↦ w k * (‖ξ k‖ ^ 2 * B' ^ 2)
  have hqn_adj : ContinuousLinearMap.adjoint qn.1 = qn.1 := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact congrArg Subtype.val hqn_proj.isSelfAdjoint.star_eq
  have hψ_term (i : α) (k : ℕ) :
      w k * (⟪ξ k, (qn * (star (f i) * f i) * qn).1 (ξ k)⟫_ℂ).re =
        w k * ‖(f i).1 (qn.1 (ξ k))‖ ^ 2 := by
    have hcoe : (qn * (star (f i) * f i) * qn).1 = qn.1 * (star (f i).1 * (f i).1) * qn.1 := rfl
    have h1 : ⟪ξ k, (qn * (star (f i) * f i) * qn).1 (ξ k)⟫_ℂ =
        ⟪(f i).1 (qn.1 (ξ k)), (f i).1 (qn.1 (ξ k))⟫_ℂ := by
      rw [hcoe, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_left qn.1, hqn_adj,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [h1, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hlim_ψ : Tendsto (fun i ↦ ψ (qn * (star (f i) * f i) * qn)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hw_sum.hasSum.tendsto_sum_nat
      (δ / 2) (half_pos hδ)
    have htail_sum : ∑' k : ℕ, g (k + K) < δ / 2 := by
      have hsplit := hw_sum.sum_add_tsum_nat_add K
      have hdist := hK K le_rfl
      rw [Real.dist_eq, abs_lt] at hdist
      linarith [hdist.1]
    have hfin_tend :
        Tendsto (fun i ↦ ∑ k ∈ Finset.range K, w k * ‖(f i).1 (qn.1 (ξ k))‖ ^ 2) l (𝓝 0) := by
      refine tendsto_finset_range_sum_zero (fun k i ↦ w k * ‖(f i).1 (qn.1 (ξ k))‖ ^ 2)
        (fun k ↦ ?_) K
      have h0 : Tendsto (fun i ↦ (f i).1 (qn.1 (ξ k))) l (𝓝 0) := hsot (qn.1 (ξ k))
      simpa using (h0.norm.pow 2).const_mul (w k)
    have hfin_ev :
        ∀ᶠ i in l, ∑ k ∈ Finset.range K, w k * ‖(f i).1 (qn.1 (ξ k))‖ ^ 2 < δ / 2 :=
      hfin_tend.eventually (gt_mem_nhds (half_pos hδ))
    filter_upwards [hB, hfin_ev] with i hiB hifin
    have hle_g (k : ℕ) : w k * ‖(f i).1 (qn.1 (ξ k))‖ ^ 2 ≤ g k := by
      have hnorm_k : ‖(f i).1 (qn.1 (ξ k))‖ ≤ ‖ξ k‖ * B' := by
        calc ‖(f i).1 (qn.1 (ξ k))‖
            ≤ ‖(f i).1‖ * ‖qn.1 (ξ k)‖ := (f i).1.le_opNorm _
          _ ≤ B' * (‖qn.1‖ * ‖ξ k‖) :=
              mul_le_mul hiB (qn.1.le_opNorm _) (norm_nonneg _) hB1.le
          _ ≤ B' * (1 * ‖ξ k‖) := by gcongr; exact norm_proj_le_one hqn_proj
          _ = ‖ξ k‖ * B' := by ring
      have hsq_k : ‖(f i).1 (qn.1 (ξ k))‖ ^ 2 ≤ ‖ξ k‖ ^ 2 * B' ^ 2 := by
        nlinarith [sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖ξ k‖ * B') |>.mpr hnorm_k]
      exact mul_le_mul_of_nonneg_left hsq_k (hw_pos k).le
    have hsumm_i : Summable (fun k : ℕ ↦ w k * ‖(f i).1 (qn.1 (ξ k))‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw_pos k).le (sq_nonneg _)) hle_g hw_sum
    have hψ_val : ψ (qn * (star (f i) * f i) * qn) =
        ∑' k : ℕ, w k * ‖(f i).1 (qn.1 (ξ k))‖ ^ 2 := by
      rw [hψ_def]; congr 1; ext k; exact hψ_term i k
    have htail_le : (∑' k : ℕ, w (k + K) * ‖(f i).1 (qn.1 (ξ (k + K)))‖ ^ 2) ≤
        ∑' k : ℕ, g (k + K) :=
      (hsumm_i.comp_injective (add_left_injective K)).tsum_le_tsum (fun k ↦ hle_g (k + K))
        (hw_sum.comp_injective (add_left_injective K))
    have hnonneg : 0 ≤ ψ (qn * (star (f i) * f i) * qn) := by
      rw [hψ_val]; exact tsum_nonneg fun k ↦ mul_nonneg (hw_pos k).le (sq_nonneg _)
    have hsplit_i := (hsumm_i.sum_add_tsum_nat_add K).symm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, hψ_val, hsplit_i]
    linarith
  have hnorm_ev :
      ∀ᶠ i in l, ‖(θ (f i)).1 ((θ qn).1 η)‖ ≤
        Real.sqrt (C * ψ (qn * (star (f i) * f i) * qn)) := by
    filter_upwards [hB] with i hiB
    let z : M₁ := qn * (star (f i) * f i) * qn
    have hz_eq : z = star (f i * qn) * (f i * qn) := by
      simp only [z, star_mul, hqn_proj.isSelfAdjoint.star_eq, mul_assoc]
    have hz_nonneg : 0 ≤ z := by rw [hz_eq]; exact star_mul_self_nonneg _
    have hzq : qn * z = z := by simp only [z, ← mul_assoc, hqn_proj.isIdempotentElem.eq]
    have hz_sa : IsSelfAdjoint z.1 := by rw [hz_eq]; exact IsSelfAdjoint.star_mul_self _
    have hB_sa : IsSelfAdjoint (((B' ^ 2 : ℝ) : ℂ) • (1 : H₁ →L[ℂ] H₁)) := by
      rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, star_one]
    have hz_le : z ≤ ((B' ^ 2 : ℝ) : ℂ) • (1 : M₁) := by
      rw [vna_le_iff_isSelfAdjoint_re]
      refine ⟨hB_sa.sub hz_sa, fun v ↦ ?_⟩
      have hz_inn : ⟪v, z.1 v⟫_ℂ = ⟪(f i).1 (qn.1 v), (f i).1 (qn.1 v)⟫_ℂ := by
        have hcoe : z.1 = qn.1 * (star (f i).1 * (f i).1) * qn.1 := rfl
        rw [hcoe, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
          ← ContinuousLinearMap.adjoint_inner_left qn.1, hqn_adj,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      have h1 : (⟪v, (((B' ^ 2 : ℝ) : ℂ) • (1 : H₁ →L[ℂ] H₁) - z.1) v⟫_ℂ).re =
          B' ^ 2 * ‖v‖ ^ 2 - ‖(f i).1 (qn.1 v)‖ ^ 2 := by
        simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
          Complex.sub_re, Complex.re_ofReal_mul, hz_inn, inner_self_eq_norm_sq_to_K]
        norm_cast
      change 0 ≤ (⟪v, (((B' ^ 2 : ℝ) : ℂ) • (1 : H₁ →L[ℂ] H₁) - z.1) v⟫_ℂ).re
      rw [h1, sub_nonneg]
      have hv : ‖(f i).1 (qn.1 v)‖ ≤ B' * ‖v‖ := by
        calc ‖(f i).1 (qn.1 v)‖ ≤ ‖(f i).1‖ * ‖qn.1 v‖ := (f i).1.le_opNorm _
          _ ≤ B' * (‖qn.1‖ * ‖v‖) := mul_le_mul hiB (qn.1.le_opNorm v) (norm_nonneg _) hB1.le
          _ ≤ B' * (1 * ‖v‖) := by gcongr; exact norm_proj_le_one hqn_proj
          _ = B' * ‖v‖ := by ring
      nlinarith [sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ B' * ‖v‖) |>.mpr hv]
    have hφz : φ z ≤ C * ψ z :=
      le_of_proj_bound_spectral φ ψ hφ_add hφ_smul (fun _ _ h ↦ hφ_mono h)
        hψ_add hψ_smul (fun _ _ h ↦ hψ_mono h) hqn_proj hz_nonneg hzq (sq_pos_of_pos hB1)
        hz_le hC hC_maj
    have hφ_eq : φ z = ‖(θ (f i)).1 ((θ qn).1 η)‖ ^ 2 := by
      rw [hφ_def]
      have hθq_adj : ContinuousLinearMap.adjoint (θ qn).1 = (θ qn).1 := by
        rw [← ContinuousLinearMap.star_eq_adjoint]
        exact congrArg Subtype.val (isStarProjection_map θ hqn_proj).isSelfAdjoint.star_eq
      let φh := θ.toNonUnitalStarAlgHom
      have hθz : (θ z).1 = (θ qn).1 * (star (θ (f i)).1 * (θ (f i)).1) * (θ qn).1 := by
        change (φh (qn * (star (f i) * f i) * qn)).1 = _
        rw [map_mul φh, map_mul φh, map_mul φh, map_star φh]
        rfl
      have h1 : ⟪η, (θ z).1 η⟫_ℂ = ⟪(θ (f i)).1 ((θ qn).1 η), (θ (f i)).1 ((θ qn).1 η)⟫_ℂ := by
        rw [hθz, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
          ← ContinuousLinearMap.adjoint_inner_left (θ qn).1, hθq_adj,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      rw [h1, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [← Real.sqrt_sq (norm_nonneg _), ← hφ_eq]
    exact Real.sqrt_le_sqrt hφz
  have hsqrt_tend :
      Tendsto (fun i ↦ Real.sqrt (C * ψ (qn * (star (f i) * f i) * qn))) l (𝓝 0) := by
    simpa using (hlim_ψ.const_mul C).sqrt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_tend
    (Eventually.of_forall fun i ↦ norm_nonneg _) hnorm_ev

private lemma sot_norm_tail_combine {H₂ : Type*} [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] {α : Type*} {l : Filter α}
    (T : α → (H₂ →L[ℂ] H₂)) (B' : ℝ) (hB1 : 0 < B')
    (hTB : ∀ᶠ i in l, ‖T i‖ ≤ B') (η : H₂)
    (qη : ℕ → H₂) (hq_has : HasSum qη η)
    (hterm : ∀ n : ℕ, Tendsto (fun i ↦ ‖T i (qη n)‖) l (𝓝 0)) :
    Tendsto (fun i ↦ T i η) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hq_has.tendsto_sum_nat
    (ε / (2 * (B' + 1))) (div_pos hε (by positivity))
  have htail_norm : ‖η - ∑ n ∈ Finset.range N, qη n‖ < ε / (2 * (B' + 1)) := by
    simpa only [dist_comm, dist_eq_norm] using hN N le_rfl
  have hsum_tend : Tendsto (fun i ↦ ∑ n ∈ Finset.range N, ‖T i (qη n)‖) l (𝓝 0) :=
    tendsto_finset_range_sum_zero (fun n i ↦ ‖T i (qη n)‖) hterm N
  have hsum_ev : ∀ᶠ i in l, ∑ n ∈ Finset.range N, ‖T i (qη n)‖ < ε / 2 :=
    hsum_tend.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hTB, hsum_ev] with i hiB hisum
  let v₁ : H₂ := ∑ n ∈ Finset.range N, qη n
  let v₂ : H₂ := η - v₁
  have hsplit : η = v₁ + v₂ := (add_sub_cancel v₁ η).symm
  have h1 : ‖T i v₁‖ < ε / 2 := by
    dsimp only [v₁]
    rw [map_sum]
    exact (norm_sum_le _ _).trans_lt hisum
  have h2 : ‖T i v₂‖ < ε / 2 := by
    calc ‖T i v₂‖ ≤ ‖T i‖ * ‖v₂‖ := (T i).le_opNorm _
      _ ≤ B' * (ε / (2 * (B' + 1))) := mul_le_mul hiB htail_norm.le (norm_nonneg _) hB1.le
      _ < ε / 2 := by
          have hlt : B' / (B' + 1) < 1 := (div_lt_one (add_pos hB1 zero_lt_one)).mpr (lt_add_one B')
          have heq : B' * (ε / (2 * (B' + 1))) = (B' / (B' + 1)) * (ε / 2) := by field_simp
          rw [heq]
          simpa only [one_mul] using mul_lt_mul_of_pos_right hlt (half_pos hε)
  rw [dist_zero_right]
  calc ‖T i η‖ = ‖T i (v₁ + v₂)‖ := congrArg (fun v ↦ ‖T i v‖) hsplit
    _ ≤ ‖T i v₁‖ + ‖T i v₂‖ := by rw [map_add]; exact norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Automatic strong-operator continuity on bounded filters: any $*$-isomorphism
`θ : M₁ ≃⋆ₐ[ℂ] M₂` from a concrete von Neumann algebra on a separable complex Hilbert space `H₁`
to a concrete von Neumann algebra on an arbitrary complex Hilbert space `H₂` sends every
norm-bounded SOT-null filter in `M₁` to an SOT-null filter in `M₂`. -/
theorem starAlgEquiv_sot_tendsto_zero {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [SeparableSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (θ : M₁ ≃⋆ₐ[ℂ] M₂) {α : Type*} {l : Filter α} {f : α → M₁} {B : ℝ}
    (hB : ∀ᶠ i in l, ‖(f i : H₁ →L[ℂ] H₁)‖ ≤ B)
    (hsot : ∀ v : H₁, Tendsto (fun i ↦ (f i : H₁ →L[ℂ] H₁) v) l (𝓝 0))
    (η : H₂) :
    Tendsto (fun i ↦ (θ (f i) : H₂ →L[ℂ] H₂) η) l (𝓝 0) := by
  by_cases hH₁ : Subsingleton H₁
  · have : Subsingleton M₁ := inferInstance
    have h0 : f = 0 := funext fun i ↦ Subsingleton.elim _ _
    simp only [h0, Pi.zero_apply, map_zero, ZeroMemClass.coe_zero, zero_apply]
    exact tendsto_const_nhds
  rw [not_subsingleton_iff_nontrivial] at hH₁
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense H₁
  have hD_ne : D.Nonempty := hD_dense.nonempty
  obtain ⟨ξ₀, hξ₀_surj⟩ := hD_count.exists_surjective hD_ne
  let ξ : ℕ → H₁ := fun k ↦ (ξ₀ k).1
  have hξ_surj : ∀ d ∈ D, ∃ k : ℕ, ξ k = d := fun d hdD ↦ by
    obtain ⟨k, hk⟩ := hξ₀_surj ⟨d, hdD⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  let w : ℕ → ℝ := fun k ↦ ((2 : ℝ)⁻¹ ^ (k + 1)) / (‖ξ k‖ ^ 2 + 1)
  have hw_pos (k : ℕ) : 0 < w k := by positivity
  have hψ_summable (x : M₁) :
      Summable fun k : ℕ ↦ w k * (⟪ξ k, x.1 (ξ k)⟫_ℂ).re := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ ‖x.1‖ * (2 : ℝ)⁻¹ ^ (k + 1)) ?_ ?_
    · convert ((summable_geometric_two).comp_injective Nat.succ_injective).mul_left ‖x.1‖ using 1
      ext k; simp [one_div]
    · intro k
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos k)]
      have hre : |(⟪ξ k, x.1 (ξ k)⟫_ℂ).re| ≤ ‖x.1‖ * ‖ξ k‖ ^ 2 := by
        calc |(⟪ξ k, x.1 (ξ k)⟫_ℂ).re| ≤ ‖⟪ξ k, x.1 (ξ k)⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖ξ k‖ * ‖x.1 (ξ k)‖ := norm_inner_le_norm _ _
          _ ≤ ‖ξ k‖ * (‖x.1‖ * ‖ξ k‖) :=
              mul_le_mul_of_nonneg_left (x.1.le_opNorm _) (norm_nonneg _)
          _ = ‖x.1‖ * ‖ξ k‖ ^ 2 := by ring
      have hdiv : ‖ξ k‖ ^ 2 / (‖ξ k‖ ^ 2 + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      calc w k * |(⟪ξ k, x.1 (ξ k)⟫_ℂ).re|
          ≤ w k * (‖x.1‖ * ‖ξ k‖ ^ 2) := mul_le_mul_of_nonneg_left hre (hw_pos k).le
        _ = ‖x.1‖ * ((2 : ℝ)⁻¹ ^ (k + 1)) * (‖ξ k‖ ^ 2 / (‖ξ k‖ ^ 2 + 1)) := by
            simp only [w]; ring
        _ ≤ ‖x.1‖ * ((2 : ℝ)⁻¹ ^ (k + 1)) * 1 :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = ‖x.1‖ * (2 : ℝ)⁻¹ ^ (k + 1) := mul_one _
  let ψ : M₁ → ℝ := fun x ↦ ∑' k : ℕ, w k * (⟪ξ k, x.1 (ξ k)⟫_ℂ).re
  let φ : M₁ → ℝ := fun x ↦ (⟪η, (θ x).1 η⟫_ℂ).re
  have hψ_add (a b : M₁) : ψ (a + b) = ψ a + ψ b := by
    dsimp only [ψ]
    have hfun : (fun k ↦ w k * (⟪ξ k, (a + b).1 (ξ k)⟫_ℂ).re) =
        fun k ↦ w k * (⟪ξ k, a.1 (ξ k)⟫_ℂ).re + w k * (⟪ξ k, b.1 (ξ k)⟫_ℂ).re := by
      ext k; change w k * (⟪ξ k, (a.1 + b.1) (ξ k)⟫_ℂ).re = _
      rw [add_apply, inner_add_right, Complex.add_re, mul_add]
    rw [hfun, (hψ_summable a).tsum_add (hψ_summable b)]
  have hψ_smul (r : ℝ) (a : M₁) : ψ ((r : ℂ) • a) = r * ψ a := by
    dsimp only [ψ]
    have hfun : (fun k ↦ w k * (⟪ξ k, ((r : ℂ) • a).1 (ξ k)⟫_ℂ).re) =
        fun k ↦ r * (w k * (⟪ξ k, a.1 (ξ k)⟫_ℂ).re) := by
      ext k; change w k * (⟪ξ k, ((r : ℂ) • a.1) (ξ k)⟫_ℂ).re = _
      rw [smul_apply, inner_smul_right, Complex.re_ofReal_mul]; ring
    rw [hfun, tsum_mul_left]
  have hψ_nonneg {a : M₁} (ha : 0 ≤ a) : 0 ≤ ψ a :=
    tsum_nonneg fun k ↦ mul_nonneg (hw_pos k).le (inner_re_nonneg_of_nonneg ha (ξ k))
  have hψ_mono {a b : M₁} (hab : a ≤ b) : ψ a ≤ ψ b := by
    have hdiff : 0 ≤ ψ (b - a) := hψ_nonneg (sub_nonneg.mpr hab)
    have hba : ψ b = ψ a + ψ (b - a) := by
      calc ψ b = ψ (a + (b - a)) := by rw [add_sub_cancel]
        _ = ψ a + ψ (b - a) := hψ_add a (b - a)
    linarith
  have hφ_add (a b : M₁) : φ (a + b) = φ a + φ b := by
    dsimp only [φ]
    let φh := θ.toNonUnitalStarAlgHom
    have h1 : (θ (a + b)).1 = (θ a).1 + (θ b).1 := congrArg Subtype.val (map_add φh a b)
    rw [h1, add_apply, inner_add_right, Complex.add_re]
  have hφ_smul (r : ℝ) (a : M₁) : φ ((r : ℂ) • a) = r * φ a := by
    dsimp only [φ]
    let φh := θ.toNonUnitalStarAlgHom
    have h1 : (θ ((r : ℂ) • a)).1 = (r : ℂ) • (θ a).1 :=
      congrArg Subtype.val (map_smul φh (r : ℂ) a)
    rw [h1, smul_apply, inner_smul_right, Complex.re_ofReal_mul]
  have hφ_nonneg {a : M₁} (ha : 0 ≤ a) : 0 ≤ φ a := by
    have hθ : (0 : M₂) ≤ θ a := by
      rw [← map_zero θ.toNonUnitalStarAlgHom]
      exact (starAlgEquivOrderIso θ).map_rel_iff.mpr ha
    exact inner_re_nonneg_of_nonneg hθ η
  have hφ_mono {a b : M₁} (hab : a ≤ b) : φ a ≤ φ b := by
    have ha0 : 0 ≤ b - a := sub_nonneg.mpr hab
    have hθ : (0 : M₂) ≤ θ (b - a) := by
      rw [← map_zero θ.toNonUnitalStarAlgHom]
      exact (starAlgEquivOrderIso θ).map_rel_iff.mpr ha0
    have h0 : 0 ≤ φ (b - a) := inner_re_nonneg_of_nonneg hθ η
    have hba : φ b = φ a + φ (b - a) := by
      calc φ b = φ (a + (b - a)) := by rw [add_sub_cancel]
        _ = φ a + φ (b - a) := hφ_add a (b - a)
    linarith
  have hψ_proj_pos {p : M₁} (hp : IsStarProjection p) (hp0 : p ≠ 0) : 0 < ψ p := by
    have hne : ∃ v : H₁, p.1 v ≠ 0 := by
      by_contra hall; push Not at hall
      exact hp0 (Subtype.ext (ContinuousLinearMap.ext hall))
    obtain ⟨v, hv⟩ := hne
    have hopen : IsOpen {x : H₁ | p.1 x ≠ 0} := isOpen_ne.preimage p.1.continuous
    obtain ⟨d, hdD, hd⟩ := hD_dense.exists_mem_open hopen ⟨v, hv⟩
    obtain ⟨k, rfl⟩ := hξ_surj d hdD
    have hterm : 0 < w k * (⟪ξ k, p.1 (ξ k)⟫_ℂ).re := by
      rw [inner_apply_proj_re hp (ξ k)]
      exact mul_pos (hw_pos k) (sq_pos_of_pos (norm_pos_iff.mpr hd))
    exact lt_of_lt_of_le hterm <|
      (hψ_summable p).le_tsum k fun j _ ↦
        mul_nonneg (hw_pos j).le (inner_re_nonneg_of_nonneg (by
          have : 0 ≤ star p * p := star_mul_self_nonneg p
          rwa [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at this) (ξ j))
  have hψ_sup {p : ℕ → M₁} (hp : ∀ n, IsStarProjection (p n))
      (horth : ∀ i j, i ≠ j → p i * p j = 0) :
      ψ (projSupFamily p) = ∑' n : ℕ, ψ (p n) := by
    have hterm (k : ℕ) : HasSum (fun n : ℕ ↦ w k * (⟪ξ k, (p n).1 (ξ k)⟫_ℂ).re)
        (w k * (⟪ξ k, (projSupFamily p).1 (ξ k)⟫_ℂ).re) := by
      simp_rw [fun n ↦ inner_apply_proj_re (hp n) (ξ k),
        inner_apply_proj_re projSupFamily_isStarProjection (ξ k)]
      exact ((hasSum_projSupFamily_apply hp horth (ξ k)).2).mul_left (w k)
    have hsum_nn (k n : ℕ) : 0 ≤ w k * (⟪ξ k, (p n).1 (ξ k)⟫_ℂ).re := by
      rw [inner_apply_proj_re (hp n) (ξ k)]
      exact mul_nonneg (hw_pos k).le (sq_nonneg _)
    have htsum_k (k : ℕ) : (∑' n : ℕ, w k * (⟪ξ k, (p n).1 (ξ k)⟫_ℂ).re) =
        w k * (⟪ξ k, (projSupFamily p).1 (ξ k)⟫_ℂ).re := (hterm k).tsum_eq
    have hs1 : Summable (fun k : ℕ ↦ ∑' n : ℕ, w k * (⟪ξ k, (p n).1 (ξ k)⟫_ℂ).re) := by
      simpa only [htsum_k] using hψ_summable (projSupFamily p)
    have hs2 : ∀ n : ℕ, Summable (fun k : ℕ ↦ w k * (⟪ξ k, (p n).1 (ξ k)⟫_ℂ).re) :=
      fun n ↦ hψ_summable (p n)
    have hs_prod : Summable (fun kn : ℕ × ℕ ↦ w kn.1 * (⟪ξ kn.1, (p kn.2).1 (ξ kn.1)⟫_ℂ).re) :=
      (summable_prod_of_nonneg (f := fun kn : ℕ × ℕ ↦
        w kn.1 * (⟪ξ kn.1, (p kn.2).1 (ξ kn.1)⟫_ℂ).re) fun ⟨k, n⟩ ↦ hsum_nn k n).mpr
        ⟨fun k ↦ (hterm k).summable, hs1⟩
    have h_lhs : ψ (projSupFamily p) =
        ∑' k : ℕ, ∑' n : ℕ, w k * (⟪ξ k, (p n).1 (ξ k)⟫_ℂ).re := by
      dsimp only [ψ]; simp_rw [htsum_k]
    have h_rhs : (∑' n : ℕ, ψ (p n)) =
        ∑' n : ℕ, ∑' k : ℕ, w k * (⟪ξ k, (p n).1 (ξ k)⟫_ℂ).re := rfl
    rw [h_lhs, h_rhs]
    exact (Summable.tsum_comm' (f := fun k n : ℕ ↦ w k * (⟪ξ k, (p n).1 (ξ k)⟫_ℂ).re)
      hs_prod (fun k ↦ (hterm k).summable) hs2).symm
  have hφ_sup {p : ℕ → M₁} (hp : ∀ n, IsStarProjection (p n))
      (horth : ∀ i j, i ≠ j → p i * p j = 0) :
      φ (projSupFamily p) = ∑' n : ℕ, φ (p n) := by
    have hmap := starAlgEquiv_map_projSupFamily θ hp horth
    have hp' (n : ℕ) : IsStarProjection (θ (p n)) := isStarProjection_map θ (hp n)
    have horth' (i j : ℕ) (hij : i ≠ j) : θ (p i) * θ (p j) = 0 := by
      rw [← map_mul, horth i j hij, map_zero]
    have hhas := (hasSum_projSupFamily_apply hp' horth' η).2
    simp_rw [← inner_apply_proj_re (hp' _) η] at hhas
    rw [← inner_apply_proj_re projSupFamily_isStarProjection η, ← hmap] at hhas
    exact hhas.tsum_eq.symm
  let IsMaj (q : M₁) : Prop :=
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : M₁, IsStarProjection r → StarProjection.ProjLe r q → φ r ≤ C * ψ r
  let Coll : Set (Set M₁) :=
    {S : Set M₁ | (∀ q ∈ S, IsStarProjection q ∧ q ≠ 0 ∧ IsMaj q) ∧
      S.Pairwise fun a b ↦ a * b = 0}
  have hZorn : ∃ S₀ ∈ Coll, ∀ S ∈ Coll, S₀ ⊆ S → S = S₀ := by
    obtain ⟨S₀, hS₀_max⟩ := zorn_subset Coll fun C hC_sub hC_chain ↦ by
      refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun S hS ↦ Set.subset_sUnion_of_mem hS⟩
      · rintro q ⟨S, hSC, hqS⟩
        exact (hC_sub hSC).1 q hqS
      · rintro a ⟨S₁, hS₁, ha⟩ b ⟨S₂, hS₂, hb⟩ hab
        rcases hC_chain.total hS₁ hS₂ with h12 | h21
        · exact (hC_sub hS₂).2 (h12 ha) hb hab
        · exact (hC_sub hS₁).2 ha (h21 hb) hab
    exact ⟨S₀, hS₀_max.prop, fun S hS hsub ↦ (hS₀_max.le_of_ge hS hsub).antisymm hsub⟩
  obtain ⟨S₀, hS₀_coll, hS₀_max⟩ := hZorn
  have countable_of_orthog {T : Set M₁} (hT_proj : ∀ q ∈ T, IsStarProjection q ∧ q ≠ 0)
      (hT_orth : T.Pairwise fun a b ↦ a * b = 0) : T.Countable := by
    classical
    have hsum_T : Summable fun q : T ↦ ψ q.1 := by
      refine summable_of_sum_le (fun q ↦ hψ_nonneg (by
        have : 0 ≤ star q.1 * q.1 := star_mul_self_nonneg q.1
        rwa [(hT_proj q.1 q.2).1.isSelfAdjoint.star_eq,
          (hT_proj q.1 q.2).1.isIdempotentElem.eq] at this)) (c := ψ 1) fun F ↦ ?_
      have hF_sum : (∑ q ∈ F, ψ q.1) = ψ (∑ q ∈ F, q.1) := by
        induction F using Finset.induction_on with
        | empty => simp [show ψ 0 = 0 from by simpa using hψ_smul 0 0]
        | @insert a F ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hψ_add, ih]
      rw [hF_sum]
      refine hψ_mono ?_
      have hP : IsStarProjection (∑ q ∈ F, q.1) :=
        isStarProjection_finset_sum F Subtype.val (fun q _ ↦ (hT_proj q.1 q.2).1)
          (fun a _ b _ hab ↦ hT_orth a.2 b.2 (fun h ↦ hab (Subtype.ext h)))
      rw [← sub_nonneg]
      have h1sub : (1 : M₁) - ∑ q ∈ F, q.1 =
          star ((1 : M₁) - ∑ q ∈ F, q.1) * ((1 : M₁) - ∑ q ∈ F, q.1) := by
        rw [hP.one_sub.isSelfAdjoint.star_eq, hP.one_sub.isIdempotentElem.eq]
      rw [h1sub]; exact star_mul_self_nonneg _
    have hsupp := hsum_T.countable_support
    have huniv : Function.support (fun q : T ↦ ψ q.1) = Set.univ := by
      ext ⟨q, hq⟩; simp only [Function.mem_support, ne_eq, Set.mem_univ, iff_true]
      exact (hψ_proj_pos (hT_proj q hq).1 (hT_proj q hq).2).ne'
    rw [huniv] at hsupp
    exact Set.countable_univ_iff.mp hsupp
  have hS₀_count : S₀.Countable :=
    countable_of_orthog (fun q hq ↦ ⟨(hS₀_coll.1 q hq).1, (hS₀_coll.1 q hq).2.1⟩) hS₀_coll.2
  have seq_of_orthog {T : Set M₁} (hT_count : T.Countable)
      (hT_proj : ∀ q ∈ T, IsStarProjection q ∧ q ≠ 0)
      (hT_orth : T.Pairwise fun a b ↦ a * b = 0) :
      ∃ q : ℕ → M₁, (∀ n, IsStarProjection (q n)) ∧ (∀ i j, i ≠ j → q i * q j = 0) ∧
        (∀ n, q n = 0 ∨ q n ∈ T) ∧ (∀ x ∈ T, ∃ n, q n = x) := by
    classical
    have _ : Countable T := hT_count.to_subtype
    obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat T
    let q : ℕ → M₁ := fun n ↦ if h : ∃ a : T, e a = n then h.choose.1 else 0
    refine ⟨q, fun n ↦ ?_, fun i j hij ↦ ?_, fun n ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp only [q]; split_ifs with h
      · exact (hT_proj h.choose.1 h.choose.2).1
      · exact ⟨mul_zero 0, star_zero M₁⟩
    · dsimp only [q]; split_ifs with hi hj hj
      · refine hT_orth hi.choose.2 hj.choose.2 fun heq ↦ hij ?_
        rw [← hi.choose_spec, ← hj.choose_spec]
        exact congrArg e (Subtype.ext heq)
      · simp
      · simp
      · simp
    · dsimp only [q]; split_ifs with h
      · exact Or.inr h.choose.2
      · exact Or.inl rfl
    · refine ⟨e ⟨x, hx⟩, ?_⟩
      dsimp only [q]; split_ifs with h
      · exact congrArg Subtype.val (he_inj h.choose_spec)
      · exact absurd ⟨⟨x, hx⟩, rfl⟩ h
  obtain ⟨q, hq_proj, hq_orth, hq_mem, hq_surj⟩ :=
    seq_of_orthog hS₀_count (fun x hx ↦ ⟨(hS₀_coll.1 x hx).1, (hS₀_coll.1 x hx).2.1⟩) hS₀_coll.2
  let Q := projSupFamily q
  have hQ_proj : IsStarProjection Q := projSupFamily_isStarProjection
  let p := (1 : M₁) - Q
  have hp_proj : IsStarProjection p := hQ_proj.one_sub
  have hp_eq0 : p = 0 := by
    by_contra hp0
    have hψp : 0 < ψ p := hψ_proj_pos hp_proj hp0
    let C : ℝ := max 0 (φ p / ψ p + 1)
    have hC_pos : 0 < C := lt_of_lt_of_le (by
      have h0 : 0 ≤ φ p := hφ_nonneg (by
        have : 0 ≤ star p * p := star_mul_self_nonneg p
        rwa [hp_proj.isSelfAdjoint.star_eq, hp_proj.isIdempotentElem.eq] at this)
      positivity) (le_max_right _ _)
    have hφp_lt : φ p < C * ψ p := by
      have h1 : φ p / ψ p + 1 ≤ C := le_max_right _ _
      have h2 := (div_lt_iff₀ hψp).mp (by linarith : φ p / ψ p < C)
      exact h2
    let Coll₂ : Set (Set M₁) :=
      {T : Set M₁ | (∀ r ∈ T, IsStarProjection r ∧ r ≠ 0 ∧ StarProjection.ProjLe r p ∧
          C * ψ r < φ r) ∧ T.Pairwise fun a b ↦ a * b = 0}
    have hZorn₂ : ∃ T₀ ∈ Coll₂, ∀ T ∈ Coll₂, T₀ ⊆ T → T = T₀ := by
      obtain ⟨T₀, hT₀_max⟩ := zorn_subset Coll₂ fun C₂ hC₂_sub hC₂_chain ↦ by
        refine ⟨⋃₀ C₂, ⟨?_, ?_⟩, fun T hT ↦ Set.subset_sUnion_of_mem hT⟩
        · rintro r ⟨T, hTC, hrT⟩; exact (hC₂_sub hTC).1 r hrT
        · rintro a ⟨T₁, hT₁, ha⟩ b ⟨T₂, hT₂, hb⟩ hab
          rcases hC₂_chain.total hT₁ hT₂ with h12 | h21
          · exact (hC₂_sub hT₂).2 (h12 ha) hb hab
          · exact (hC₂_sub hT₁).2 ha (h21 hb) hab
      exact ⟨T₀, hT₀_max.prop, fun T hT hsub ↦ (hT₀_max.le_of_ge hT hsub).antisymm hsub⟩
    obtain ⟨T₀, hT₀_coll, hT₀_max⟩ := hZorn₂
    have hT₀_count : T₀.Countable :=
      countable_of_orthog (fun r hr ↦ ⟨(hT₀_coll.1 r hr).1, (hT₀_coll.1 r hr).2.1⟩) hT₀_coll.2
    obtain ⟨r, hr_proj, hr_orth, hr_mem, hr_surj⟩ :=
      seq_of_orthog hT₀_count (fun x hx ↦ ⟨(hT₀_coll.1 x hx).1, (hT₀_coll.1 x hx).2.1⟩) hT₀_coll.2
    let r₀ := projSupFamily r
    have hr₀_proj : IsStarProjection r₀ := projSupFamily_isStarProjection
    have hr₀_le_p : StarProjection.ProjLe r₀ p :=
      projSupFamily_projLe hr_proj hp_proj fun n ↦ by
        rcases hr_mem n with h0 | hn
        · rw [h0, StarProjection.projLe_iff, zero_mul]
        · exact (hT₀_coll.1 _ hn).2.2.1
    have hC_r₀ : C * ψ r₀ ≤ φ r₀ := by
      have hterm (n : ℕ) : C * ψ (r n) ≤ φ (r n) := by
        rcases hr_mem n with h0 | hn
        · have hψ0 : ψ 0 = 0 := by simpa using hψ_smul 0 0
          have hφ0 : φ 0 = 0 := by simpa using hφ_smul 0 0
          rw [h0, hψ0, hφ0, mul_zero]
        · exact (hT₀_coll.1 _ hn).2.2.2.le
      rw [hψ_sup hr_proj hr_orth, hφ_sup hr_proj hr_orth, ← tsum_mul_left]
      have hs1 : Summable (fun n ↦ C * ψ (r n)) := by
        refine Summable.mul_left C ?_
        refine summable_of_sum_le (fun n ↦ hψ_nonneg (by
          have : 0 ≤ star (r n) * r n := star_mul_self_nonneg (r n)
          rwa [(hr_proj n).isSelfAdjoint.star_eq, (hr_proj n).isIdempotentElem.eq] at this))
          (c := ψ 1) fun F ↦ ?_
        have hF_sum : (∑ n ∈ F, ψ (r n)) = ψ (∑ n ∈ F, r n) := by
          induction F using Finset.induction_on with
          | empty => simp [show ψ 0 = 0 from by simpa using hψ_smul 0 0]
          | @insert a F ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hψ_add, ih]
        rw [hF_sum]; refine hψ_mono ?_
        have hP := isStarProjection_finset_sum F r (fun n _ ↦ hr_proj n)
          (fun i _ j _ hij ↦ hr_orth i j hij)
        rw [← sub_nonneg]
        have h1sub : (1 : M₁) - ∑ n ∈ F, r n =
            star ((1 : M₁) - ∑ n ∈ F, r n) * ((1 : M₁) - ∑ n ∈ F, r n) := by
          rw [hP.one_sub.isSelfAdjoint.star_eq, hP.one_sub.isIdempotentElem.eq]
        rw [h1sub]; exact star_mul_self_nonneg _
      have hs2 : Summable (fun n ↦ φ (r n)) := by
        refine summable_of_sum_le (fun n ↦ hφ_nonneg (by
          have : 0 ≤ star (r n) * r n := star_mul_self_nonneg (r n)
          rwa [(hr_proj n).isSelfAdjoint.star_eq, (hr_proj n).isIdempotentElem.eq] at this))
          (c := φ 1) fun F ↦ ?_
        have hF_sum : (∑ n ∈ F, φ (r n)) = φ (∑ n ∈ F, r n) := by
          induction F using Finset.induction_on with
          | empty => simp [show φ 0 = 0 from by simpa using hφ_smul 0 0]
          | @insert a F ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hφ_add, ih]
        rw [hF_sum]; refine hφ_mono ?_
        have hP := isStarProjection_finset_sum F r (fun n _ ↦ hr_proj n)
          (fun i _ j _ hij ↦ hr_orth i j hij)
        rw [← sub_nonneg]
        have h1sub : (1 : M₁) - ∑ n ∈ F, r n =
            star ((1 : M₁) - ∑ n ∈ F, r n) * ((1 : M₁) - ∑ n ∈ F, r n) := by
          rw [hP.one_sub.isSelfAdjoint.star_eq, hP.one_sub.isIdempotentElem.eq]
        rw [h1sub]; exact star_mul_self_nonneg _
      exact hs1.tsum_le_tsum hterm hs2
    let s := p - r₀
    have hpr₀ : p * r₀ = r₀ := by
      have h := congrArg star hr₀_le_p.mul_eq
      rwa [star_mul, hp_proj.isSelfAdjoint.star_eq, hr₀_proj.isSelfAdjoint.star_eq] at h
    have hs_proj : IsStarProjection s := by
      refine ⟨?_, hp_proj.isSelfAdjoint.sub hr₀_proj.isSelfAdjoint⟩
      change s * s = s
      calc (p - r₀) * (p - r₀) = p * p - p * r₀ - r₀ * p + r₀ * r₀ := by noncomm_ring
        _ = p - r₀ - r₀ + r₀ := by
          rw [hp_proj.isIdempotentElem.eq, hr₀_proj.isIdempotentElem.eq, hr₀_le_p.mul_eq, hpr₀]
        _ = p - r₀ := by abel
    have hs0 : s ≠ 0 := by
      intro h0
      have hpr : p = r₀ := sub_eq_zero.mp h0
      rw [← hpr] at hC_r₀
      linarith
    have hs_orth_Q : s * Q = 0 := by
      have hpQ : p * Q = 0 := by simp [p, sub_mul, hQ_proj.isIdempotentElem.eq]
      have hrQ : r₀ * Q = 0 := by
        calc r₀ * Q = (r₀ * p) * Q := by rw [hr₀_le_p.mul_eq]
          _ = r₀ * (p * Q) := by rw [mul_assoc]
          _ = 0 := by rw [hpQ, mul_zero]
      dsimp only [s]; rw [sub_mul, hpQ, hrQ, sub_zero]
    have hs_orth_S₀ : ∀ a ∈ S₀, a * s = 0 ∧ s * a = 0 := fun a ha ↦ by
      obtain ⟨n, hn⟩ := hq_surj a ha
      have hle_Q : StarProjection.ProjLe a Q := hn ▸ projLe_projSupFamily q hq_proj n
      have hQa : Q * a = a := by
        have h := congrArg star hle_Q.mul_eq
        rwa [star_mul, hQ_proj.isSelfAdjoint.star_eq, (hS₀_coll.1 a ha).1.isSelfAdjoint.star_eq]
          at h
      have has : a * s = 0 := by
        calc a * s = (a * Q) * s := by rw [hle_Q.mul_eq]
          _ = a * (Q * s) := by rw [mul_assoc]
          _ = a * 0 := by
              rw [StarProjection.mul_eq_zero_symm_of_isStarProjection hs_proj hQ_proj hs_orth_Q]
          _ = 0 := mul_zero a
      exact ⟨has,
        StarProjection.mul_eq_zero_symm_of_isStarProjection (hS₀_coll.1 a ha).1 hs_proj has⟩
    have hs_maj : IsMaj s := by
      refine ⟨C, hC_pos.le, fun u hu hu_le ↦ ?_⟩
      by_contra hu_gt
      push Not at hu_gt
      have hu0 : u ≠ 0 := fun h0 ↦ by
        have hψ0 : ψ 0 = 0 := by simpa using hψ_smul 0 0
        have hφ0 : φ 0 = 0 := by simpa using hφ_smul 0 0
        rw [h0, hψ0, hφ0, mul_zero] at hu_gt
        exact (lt_irrefl 0) hu_gt
      have hu_le_p : StarProjection.ProjLe u p := by
        rw [StarProjection.projLe_iff]
        calc u * p = (u * s) * p := by rw [hu_le.mul_eq]
          _ = u * (s * p) := by rw [mul_assoc]
          _ = u * s := by
              congr 1
              have hs_le_p : StarProjection.ProjLe s p := by
                rw [StarProjection.projLe_iff]
                dsimp only [s]
                rw [sub_mul, hp_proj.isIdempotentElem.eq, hr₀_le_p.mul_eq]
              exact hs_le_p.mul_eq
          _ = u := hu_le.mul_eq
      have hu_orth_r₀ : u * r₀ = 0 := by
        have hus : u * s = u := hu_le.mul_eq
        have hsr : s * r₀ = 0 := by
          dsimp only [s]
          rw [sub_mul, hpr₀, hr₀_proj.isIdempotentElem.eq, sub_self]
        calc u * r₀ = (u * s) * r₀ := by rw [hus]
          _ = u * (s * r₀) := by rw [mul_assoc]
          _ = 0 := by rw [hsr, mul_zero]
      have hu_orth_T₀ : ∀ a ∈ T₀, a * u = 0 ∧ u * a = 0 := fun a ha ↦ by
        obtain ⟨n, hn⟩ := hr_surj a ha
        have hle_r₀ : StarProjection.ProjLe a r₀ := hn ▸ projLe_projSupFamily r hr_proj n
        have hua : u * a = 0 := by
          calc u * a = u * (r₀ * a) := by
                congr 1
                have h := congrArg star hle_r₀.mul_eq
                rw [star_mul, hr₀_proj.isSelfAdjoint.star_eq,
                  (hT₀_coll.1 a ha).1.isSelfAdjoint.star_eq] at h
                exact h.symm
            _ = (u * r₀) * a := by rw [← mul_assoc]
            _ = 0 := by rw [hu_orth_r₀, zero_mul]
        exact ⟨StarProjection.mul_eq_zero_symm_of_isStarProjection hu (hT₀_coll.1 a ha).1 hua, hua⟩
      have hT_mem : insert u T₀ ∈ Coll₂ := by
        refine ⟨fun b hb ↦ ?_, ?_⟩
        · rcases Set.mem_insert_iff.mp hb with rfl | hbT
          · exact ⟨hu, hu0, hu_le_p, hu_gt⟩
          · exact hT₀_coll.1 b hbT
        · rw [Set.pairwise_insert]
          exact ⟨hT₀_coll.2, fun b hb _ ↦ ⟨(hu_orth_T₀ b hb).2, (hu_orth_T₀ b hb).1⟩⟩
      have hEq := hT₀_max (insert u T₀) hT_mem (Set.subset_insert u T₀)
      have huT₀ : u ∈ T₀ := hEq ▸ Set.mem_insert u T₀
      have huu : u * u = 0 := (hu_orth_T₀ u huT₀).1
      rw [hu.isIdempotentElem.eq] at huu
      exact hu0 huu
    have hS_mem : insert s S₀ ∈ Coll := by
      refine ⟨fun b hb ↦ ?_, ?_⟩
      · rcases Set.mem_insert_iff.mp hb with rfl | hbS
        · exact ⟨hs_proj, hs0, hs_maj⟩
        · exact hS₀_coll.1 b hbS
      · rw [Set.pairwise_insert]
        exact ⟨hS₀_coll.2, fun b hb _ ↦ ⟨(hs_orth_S₀ b hb).2, (hs_orth_S₀ b hb).1⟩⟩
    have hEq := hS₀_max (insert s S₀) hS_mem (Set.subset_insert s S₀)
    have hsS₀ : s ∈ S₀ := hEq ▸ Set.mem_insert s S₀
    have hss : s * s = 0 := (hs_orth_S₀ s hsS₀).1
    rw [hs_proj.isIdempotentElem.eq] at hss
    exact hs0 hss
  have hQ_one : Q = 1 := by
    have h : (1 : M₁) - Q = 0 := hp_eq0
    exact (sub_eq_zero.mp h).symm
  have hθQ_one : projSupFamily (fun n ↦ θ (q n)) = 1 := by
    rw [← starAlgEquiv_map_projSupFamily θ hq_proj hq_orth]
    change θ Q = 1
    rw [hQ_one, map_one]
  have hB1 : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  set B' := max B 1
  have hhas_η := (hasSum_projSupFamily_apply (fun n ↦ isStarProjection_map θ (hq_proj n))
    (fun i j hij ↦ by rw [← map_mul, hq_orth i j hij, map_zero]) η).1
  rw [hθQ_one] at hhas_η
  change HasSum (fun n ↦ (θ (q n)).1 η) ((1 : H₂ →L[ℂ] H₂) η) at hhas_η
  rw [one_apply_eq_self] at hhas_η
  have hB' : ∀ᶠ i in l, ‖(f i : H₁ →L[ℂ] H₁)‖ ≤ B' := hB.mono fun _ hi ↦ hi.trans (le_max_left B 1)
  have hθB' : ∀ᶠ i in l, ‖(θ (f i) : H₂ →L[ℂ] H₂)‖ ≤ B' :=
    hB'.mono fun i hi ↦ by
      rw [show (θ (f i) : H₂ →L[ℂ] H₂) = (θ (f i)).1 from rfl]
      change ‖θ (f i)‖ ≤ B'
      rwa [norm_starAlgEquiv_eq]
  have hw_sum : Summable (fun k ↦ w k * (‖ξ k‖ ^ 2 * B' ^ 2)) := by
    have hg_eq : (fun k ↦ w k * (‖ξ k‖ ^ 2 * B' ^ 2)) = fun k ↦ B' ^ 2 * (w k * ‖ξ k‖ ^ 2) := by
      ext k; ring
    rw [hg_eq]
    refine Summable.mul_left _ ?_
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      ((summable_geometric_two).comp_injective Nat.succ_injective)
    have hdiv : ‖ξ k‖ ^ 2 / (‖ξ k‖ ^ 2 + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc w k * ‖ξ k‖ ^ 2 = ((2 : ℝ)⁻¹ ^ (k + 1)) * (‖ξ k‖ ^ 2 / (‖ξ k‖ ^ 2 + 1)) := by
          simp only [w]; ring
      _ ≤ (2 : ℝ)⁻¹ ^ (k + 1) * 1 := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = ((1 / 2 : ℝ) ^ (k + 1)) := by norm_num
  have hterm_tendsto (n : ℕ) :
      Tendsto (fun i ↦ ‖(θ (f i)).1 ((θ (q n)).1 η)‖) l (𝓝 0) := by
    rcases hq_mem n with h0 | hqn
    · simp only [h0, map_zero, ZeroMemClass.coe_zero, zero_apply, norm_zero]
      exact tendsto_const_nhds
    · obtain ⟨C, hC, hC_maj⟩ := (hS₀_coll.1 (q n) hqn).2.2
      exact sot_norm_term_tendsto_zero θ hB1 hB' hsot η ξ w hw_pos hw_sum ψ φ
        (fun _ ↦ rfl) (fun _ ↦ rfl) hψ_add hψ_smul hψ_mono hφ_add hφ_smul hφ_mono
        (q n) (hq_proj n) C hC hC_maj
  exact sot_norm_tail_combine (fun i ↦ (θ (f i) : H₂ →L[ℂ] H₂)) B' hB1 hθB' η
    (fun n ↦ (θ (q n)).1 η) hhas_η hterm_tendsto

end AutomaticNormality

end VonNeumannAlgebra
