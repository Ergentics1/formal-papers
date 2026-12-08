/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.AFDTransfer
public import PaperLib.Analysis.OperatorAlgebraClassification.HaagerupBridge
public import PaperLib.Analysis.OperatorAlgebraClassification.StateStandardForm
public import PaperLib.Analysis.OperatorAlgebraClassification.TracialAFD
public import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIISplit

import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
import PaperLib.Analysis.OperatorAlgebraClassification.TracialSlice
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Completely Positive Approximation Properties for von Neumann Algebras

This module defines the point-ultraweak and point-SOT unital contractive completely positive
matrix approximation properties for concrete von Neumann algebras and establishes their basic
properties:
* `VonNeumannAlgebra.HasUltraweakCPAP` and `VonNeumannAlgebra.HasStrongCPAP`: point-ultraweak
  and point-SOT u.c.p. matrix factorization approximation properties, shown to be equivalent via
  `HasStrongCPAP.hasUltraweakCPAP` and `HasUltraweakCPAP.hasStrongCPAP`.
* `HasUltraweakCPAP.isInjective`: point-ultraweak matrix approximation implies injectivity
  (`VonNeumannAlgebra.IsInjective`).
* `HasStrongCPAP.of_starAlgEquiv` and `HasUltraweakCPAP.of_starAlgEquiv`: transfer along
  $*$-isomorphisms when the source Hilbert space is separable.
* `HasStrongCPAP.of_isAbelian`: every abelian concrete von Neumann algebra (`M ≤ M.commutant`)
  satisfies `HasStrongCPAP`.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Topology
open Filter Metric TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section CPAPDefinitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Point-ultraweak unital contractive completely positive matrix approximation property
(Effros–Lance semidiscreteness). -/
def HasUltraweakCPAP (M : VonNeumannAlgebra H) : Prop :=
  ∀ (F : Finset M) (G : Finset (Hlp H × Hlp H)) {ε : ℝ}, 0 < ε →
    ∃ (n : ℕ) (φ : M →CP CStarMatrix (Fin n) (Fin n) ℂ)
      (ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP M), φ.IsContractive ∧ ψ.IsContractive ∧
      φ 1 = 1 ∧ ψ 1 = 1 ∧ ∀ x ∈ F, ∀ p ∈ G,
        ‖⟪p.2, lp.ampliation ℕ 2
          ((ψ (φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H)) p.1⟫_ℂ‖ < ε

/-- Point-SOT unital contractive completely positive matrix approximation property. -/
def HasStrongCPAP (M : VonNeumannAlgebra H) : Prop :=
  ∀ (F : Finset M) (V : Finset H) {ε : ℝ}, 0 < ε →
    ∃ (n : ℕ) (φ : M →CP CStarMatrix (Fin n) (Fin n) ℂ)
      (ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP M), φ.IsContractive ∧ ψ.IsContractive ∧
      φ 1 = 1 ∧ ψ 1 = 1 ∧ ∀ x ∈ F, ∀ v ∈ V,
        ‖((ψ (φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H)) v‖ < ε

omit [CompleteSpace H] in
lemma norm_ampliation_nat_le (T : H →L[ℂ] H) :
    ‖lp.ampliation ℕ 2 T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun u ↦ ?_
  have hsum_u : HasSum (fun i : ℕ ↦ ‖u i‖ ^ 2) (‖u‖ ^ 2) := by
    simpa using lp.hasSum_norm (p := 2) (by norm_num) u
  have hsum_Tu :
      HasSum (fun i : ℕ ↦ ‖T (u i)‖ ^ 2) (‖lp.ampliation ℕ 2 T u‖ ^ 2) := by
    simpa [lp.ampliation_apply_apply] using
      lp.hasSum_norm (p := 2) (by norm_num) (lp.ampliation ℕ 2 T u)
  have hle : ∀ i : ℕ, ‖T (u i)‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖u i‖ ^ 2 := fun i ↦ by
    have h1 := T.le_opNorm (u i)
    have h2 : 0 ≤ ‖T‖ * ‖u i‖ := mul_nonneg (norm_nonneg T) (norm_nonneg (u i))
    nlinarith [sq_le_sq₀ (norm_nonneg (T (u i))) h2 |>.mpr h1]
  have hsq : ‖lp.ampliation ℕ 2 T u‖ ^ 2 ≤ (‖T‖ * ‖u‖) ^ 2 := by
    calc ‖lp.ampliation ℕ 2 T u‖ ^ 2 = ∑' i : ℕ, ‖T (u i)‖ ^ 2 := hsum_Tu.tsum_eq.symm
      _ ≤ ∑' i : ℕ, ‖T‖ ^ 2 * ‖u i‖ ^ 2 :=
          hsum_Tu.summable.tsum_le_tsum hle (hsum_u.summable.mul_left _)
      _ = ‖T‖ ^ 2 * ∑' i : ℕ, ‖u i‖ ^ 2 := tsum_mul_left
      _ = (‖T‖ * ‖u‖) ^ 2 := by rw [hsum_u.tsum_eq, mul_pow]
  have hnn : 0 ≤ ‖T‖ * ‖u‖ := mul_nonneg (norm_nonneg T) (norm_nonneg u)
  nlinarith [norm_nonneg (lp.ampliation ℕ 2 T u), hnn]

omit [CompleteSpace H] in
private lemma inner_ampliation_trunc (T : H →L[ℂ] H) (u v : Hlp H) (R : ℕ) :
    ⟪v, lp.ampliation ℕ 2 T u⟫_ℂ =
      ⟪v - ∑ i ∈ Finset.range R, lpIncl i (v i), lp.ampliation ℕ 2 T u⟫_ℂ +
        ∑ i ∈ Finset.range R, ⟪v i, T (u i)⟫_ℂ := by
  have hsum : ⟪∑ i ∈ Finset.range R, lpIncl i (v i), lp.ampliation ℕ 2 T u⟫_ℂ =
      ∑ i ∈ Finset.range R, ⟪v i, T (u i)⟫_ℂ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_lpIncl_left, lp.ampliation_apply_apply]
  rw [← hsum, inner_sub_left, sub_add_cancel]

/-- Strong SOT matrix approximation implies point-ultraweak matrix approximation. -/
theorem HasStrongCPAP.hasUltraweakCPAP {M : VonNeumannAlgebra H} (hM : M.HasStrongCPAP) :
    M.HasUltraweakCPAP := by
  classical
  intro F G ε hε
  set C : ℝ := 1 + ∑ x ∈ F, ‖(x : H →L[ℂ] H)‖
  have hC_pos : 0 < C := by
    have hnn : 0 ≤ ∑ x ∈ F, ‖(x : H →L[ℂ] H)‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [C]; linarith
  have hev_p : ∀ p ∈ G, ∀ᶠ R : ℕ in atTop,
      ‖p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i)‖ * (2 * C) * ‖p.1‖ < ε / 2 :=
    fun p _ ↦ by
    have hlim : Tendsto (fun R : ℕ ↦ ‖p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i)‖)
        atTop (𝓝 0) := by
      have ht := (hasSum_lpIncl p.2).tendsto_sum_nat
      simpa only [norm_sub_rev] using (tendsto_iff_norm_sub_tendsto_zero.mp ht)
    have hmul : Tendsto (fun R : ℕ ↦
        ‖p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i)‖ * (2 * C) * ‖p.1‖)
        atTop (𝓝 0) := by
      simpa using (hlim.mul_const (2 * C)).mul_const ‖p.1‖
    exact hmul.eventually (gt_mem_nhds (half_pos hε))
  have hev_all : ∀ᶠ R : ℕ in atTop, ∀ p ∈ G,
      ‖p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i)‖ * (2 * C) * ‖p.1‖ < ε / 2 := by
    induction G using Finset.induction_on with
    | empty => exact Eventually.of_forall fun _ _ h ↦ (Finset.notMem_empty _ h).elim
    | insert a s _ ih =>
      have ha := hev_p a (Finset.mem_insert_self a s)
      have hs := ih fun p hp ↦ hev_p p (Finset.mem_insert_of_mem hp)
      exact (ha.and hs).mono fun R ⟨hRa, hRs⟩ p hp ↦ by
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact hRa
        · exact hRs p hp'
  obtain ⟨R, hR_tail⟩ := hev_all.exists
  set M2 : ℝ := 1 + ∑ p ∈ G, ‖p.2‖
  have hM2_pos : 0 < M2 := by
    have hnn : 0 ≤ ∑ p ∈ G, ‖p.2‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [M2]; linarith
  set δ : ℝ := ε / (2 * ((R : ℝ) + 1) * M2)
  have hδ_pos : 0 < δ := by positivity
  let V : Finset H := G.biUnion fun p ↦ (Finset.range R).image fun i ↦ p.1 i
  obtain ⟨n, φ, ψ, hφc, hψc, hφ1, hψ1, happrox⟩ := hM F V hδ_pos
  refine ⟨n, φ, ψ, hφc, hψc, hφ1, hψ1, fun x hx p hp ↦ ?_⟩
  let T : H →L[ℂ] H := (ψ (φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H)
  have hT_norm : ‖T‖ ≤ 2 * C := by
    have hψφ : ‖(ψ (φ x) : H →L[ℂ] H)‖ ≤ ‖(x : H →L[ℂ] H)‖ :=
      (hψc (φ x)).trans (hφc x)
    have hx_le : ‖(x : H →L[ℂ] H)‖ ≤ C := by
      have := Finset.single_le_sum (f := fun y : M ↦ ‖(y : H →L[ℂ] H)‖)
        (fun _ _ ↦ norm_nonneg _) hx
      dsimp only [C]; linarith
    calc ‖T‖
        ≤ ‖(ψ (φ x) : H →L[ℂ] H)‖ + ‖(x : H →L[ℂ] H)‖ := norm_sub_le _ _
      _ ≤ ‖(x : H →L[ℂ] H)‖ + ‖(x : H →L[ℂ] H)‖ := add_le_add hψφ le_rfl
      _ ≤ 2 * C := by linarith
  have htail_bd :
      ‖⟪p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i),
        lp.ampliation ℕ 2 T p.1⟫_ℂ‖ < ε / 2 := by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (E := Hlp H)
      (p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i)) (lp.ampliation ℕ 2 T p.1)
    have h2 : ‖lp.ampliation ℕ 2 T p.1‖ ≤ (2 * C) * ‖p.1‖ :=
      ((lp.ampliation ℕ 2 T).le_opNorm p.1).trans
        (mul_le_mul_of_nonneg_right ((norm_ampliation_nat_le T).trans hT_norm) (norm_nonneg p.1))
    have h3 :
        ‖p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i)‖ * ‖lp.ampliation ℕ 2 T p.1‖ ≤
        ‖p.2 - ∑ i ∈ Finset.range R, lpIncl i (p.2 i)‖ * (2 * C) * ‖p.1‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    exact (h1.trans h3).trans_lt (hR_tail p hp)
  have hsum_bd : ‖∑ i ∈ Finset.range R, ⟪p.2 i, T (p.1 i)⟫_ℂ‖ < ε / 2 := by
    have hp2_le_M2 : ‖p.2‖ < M2 := by
      have := Finset.single_le_sum (f := fun q : Hlp H × Hlp H ↦ ‖q.2‖)
        (fun _ _ ↦ norm_nonneg _) hp
      dsimp only [M2]; linarith
    have hterm_lt : ∀ i ∈ Finset.range R,
        ‖⟪p.2 i, T (p.1 i)⟫_ℂ‖ ≤ ‖p.2‖ * δ := fun i hi ↦ by
      have hp2i : ‖p.2 i‖ ≤ ‖p.2‖ := by
        simpa only [lpCoord_apply, one_mul] using
          (lpCoord (K := H) i).le_opNorm p.2 |>.trans
            (mul_le_mul_of_nonneg_right (norm_lpCoord_le i) (norm_nonneg p.2))
      have hv : p.1 i ∈ V :=
        Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
      have hTi : ‖T (p.1 i)‖ ≤ δ := (happrox x hx (p.1 i) hv).le
      exact (norm_inner_le_norm _ _).trans (mul_le_mul hp2i hTi (norm_nonneg _) (norm_nonneg _))
    calc ‖∑ i ∈ Finset.range R, ⟪p.2 i, T (p.1 i)⟫_ℂ‖
        ≤ ∑ i ∈ Finset.range R, ‖⟪p.2 i, T (p.1 i)⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range R, ‖p.2‖ * δ := Finset.sum_le_sum hterm_lt
      _ = (R : ℝ) * (‖p.2‖ * δ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ < ((R : ℝ) + 1) * (M2 * δ) := by
          by_cases hR0 : R = 0
          · subst hR0; simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]
            exact mul_pos hM2_pos hδ_pos
          · have hR_pos : (0 : ℝ) < R := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hR0)
            have hm1 : (R : ℝ) * (‖p.2‖ * δ) ≤ (R : ℝ) * (M2 * δ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp2_le_M2.le hδ_pos.le)
                hR_pos.le
            have hm2 : (R : ℝ) * (M2 * δ) < ((R : ℝ) + 1) * (M2 * δ) :=
              mul_lt_mul_of_pos_right (lt_add_one (R : ℝ)) (mul_pos hM2_pos hδ_pos)
            exact hm1.trans_lt hm2
      _ = ε / 2 := by dsimp only [δ]; field_simp
  rw [inner_ampliation_trunc T p.1 p.2 R]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- Canonical $*$-isomorphism between `CStarMatrix (Fin n) (Fin n) ℂ` and `End(ℂ^n)`. -/
private noncomputable def cstarMatrixEquivEuclideanCLM (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) ℂ ≃⋆ₐ[ℂ]
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) where
  toFun A := (Matrix.toEuclideanLin (CStarMatrix.ofMatrix.symm A)).toContinuousLinearMap
  invFun T := CStarMatrix.ofMatrix (Matrix.toEuclideanLin.symm T.toLinearMap)
  left_inv A := by
    change CStarMatrix.ofMatrix (Matrix.toEuclideanLin.symm
      (Matrix.toEuclideanLin (CStarMatrix.ofMatrix.symm A))) = A
    simp
  right_inv T := ContinuousLinearMap.ext fun _ ↦ by
    simp [LinearMap.toContinuousLinearMap]
  map_mul' A B := by
    have hmul : CStarMatrix.ofMatrix.symm (A * B) =
        CStarMatrix.ofMatrix.symm A * CStarMatrix.ofMatrix.symm B := by
      ext i j; rfl
    apply ContinuousLinearMap.coe_injective
    change Matrix.toEuclideanLin (CStarMatrix.ofMatrix.symm (A * B)) =
      (Matrix.toEuclideanLin (CStarMatrix.ofMatrix.symm A)).comp
        (Matrix.toEuclideanLin (CStarMatrix.ofMatrix.symm B))
    rw [hmul, Matrix.toLpLin_mul_same]
  map_add' A B := by
    have hadd : CStarMatrix.ofMatrix.symm (A + B) =
        CStarMatrix.ofMatrix.symm A + CStarMatrix.ofMatrix.symm B := by
      ext i j; rfl
    apply ContinuousLinearMap.coe_injective
    change Matrix.toEuclideanLin (CStarMatrix.ofMatrix.symm (A + B)) = _
    rw [hadd, map_add]; rfl
  map_smul' c A := by
    have hsmul : CStarMatrix.ofMatrix.symm (c • A) = c • CStarMatrix.ofMatrix.symm A := by
      ext i j; rfl
    apply ContinuousLinearMap.coe_injective
    change Matrix.toEuclideanLin (CStarMatrix.ofMatrix.symm (c • A)) = _
    rw [hsmul, map_smul]; rfl
  map_star' A := by
    have hstar : CStarMatrix.ofMatrix.symm (star A) =
        (CStarMatrix.ofMatrix.symm A)ᴴ := by
      ext i j; rfl
    apply ContinuousLinearMap.coe_injective
    change (Matrix.toEuclideanLin (CStarMatrix.ofMatrix.symm (star A)) :
        EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) =
      (star ((Matrix.toEuclideanLin (CStarMatrix.ofMatrix.symm A)).toContinuousLinearMap) :
        EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).toLinearMap
    rw [hstar, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_toLinearMap]
    rfl

end CPAPDefinitions

section CPAPIdx

private def cpapIdx (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) :=
  Finset M × Finset H × {ε : ℝ // 0 < ε}

private instance instPreorderCpapIdx {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Preorder (cpapIdx H M) where
  le a b := a.1 ⊆ b.1 ∧ a.2.1 ⊆ b.2.1 ∧ b.2.2.1 ≤ a.2.2.1
  le_refl _ := ⟨Finset.Subset.rfl, Finset.Subset.rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h2.2.2.trans h1.2.2⟩

private instance instIsDirectedCpapIdx {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : IsDirectedOrder (cpapIdx H M) where
  directed a b := by
    classical
    refine ⟨⟨a.1 ∪ b.1, a.2.1 ∪ b.2.1,
      ⟨min a.2.2.1 b.2.2.1, lt_min a.2.2.2 b.2.2.2⟩⟩,
      ⟨Finset.subset_union_left, Finset.subset_union_left, min_le_left _ _⟩,
      ⟨Finset.subset_union_right, Finset.subset_union_right, min_le_right _ _⟩⟩

private instance instNonemptyCpapIdx {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Nonempty (cpapIdx H M) :=
  ⟨(∅, ∅, ⟨1, one_pos⟩)⟩

end CPAPIdx

section CPAPDefinitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Point-ultraweak matrix approximation (semidiscreteness) implies injectivity. -/
theorem HasUltraweakCPAP.isInjective {M : VonNeumannAlgebra H} (hM : M.HasUltraweakCPAP) :
    M.IsInjective := by
  classical
  have hex : ∀ a : cpapIdx H M, ∃ Φa : (H →L[ℂ] H) →CP (H →L[ℂ] H),
      (∀ T, Φa T ∈ M) ∧ (∀ T, ‖Φa T‖ ≤ ‖T‖) ∧
      ∀ x ∈ a.1, ∀ ξ ∈ a.2.1, ∀ η ∈ a.2.1,
        ‖⟪ξ, (Φa x.1 - x.1) η⟫_ℂ‖ < a.2.2.1 := fun a ↦ by
    let G : Finset (Hlp H × Hlp H) :=
      (a.2.1 ×ˢ a.2.1).image fun p ↦ (lpIncl 0 p.2, lpIncl 0 p.1)
    obtain ⟨n, φ, ψ, _, hψc, hφ1, _, happrox⟩ := hM a.1 G a.2.2.2
    let e := cstarMatrixEquivEuclideanCLM n
    let φE : M →CP (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
      (CompletelyPositiveMap.ofNonUnitalStarAlgHom e.toNonUnitalStarAlgHom).comp φ
    obtain ⟨φ_extE, hφ_extE⟩ :=
      PaperLib.CStarAlgebra.arveson_extension_euclideanSpace
        (ι := M.toStarSubalgebra.subtype) Subtype.val_injective φE
    let φ_ext : (H →L[ℂ] H) →CP CStarMatrix (Fin n) (Fin n) ℂ :=
      (CompletelyPositiveMap.ofNonUnitalStarAlgHom e.symm.toNonUnitalStarAlgHom).comp φ_extE
    have hφ_ext_1 : φ_ext 1 = 1 := by
      change e.symm (φ_extE (M.toStarSubalgebra.subtype 1)) = 1
      rw [hφ_extE 1]
      change e.symm (e (φ 1)) = 1
      rw [hφ1, e.symm_apply_apply]
    have hφ_ext_c : φ_ext.IsContractive := by
      rw [CompletelyPositiveMap.isContractive_iff_norm_map_one_le, hφ_ext_1]
      by_cases hn : n = 0
      · subst hn
        have : Subsingleton (CStarMatrix (Fin 0) (Fin 0) ℂ) :=
          ⟨fun A B ↦ CStarMatrix.ext fun i _ ↦ Fin.elim0 i⟩
        rw [Subsingleton.elim (1 : CStarMatrix (Fin 0) (Fin 0) ℂ) 0, norm_zero]
        exact zero_le_one
      · have : Nontrivial (CStarMatrix (Fin n) (Fin n) ℂ) := by
          refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
          have h0 := congrArg (fun M : CStarMatrix (Fin n) (Fin n) ℂ ↦
            M ⟨0, Nat.pos_of_ne_zero hn⟩ ⟨0, Nat.pos_of_ne_zero hn⟩) h
          simp at h0
        exact norm_one.le
    let inclM : M →CP (H →L[ℂ] H) :=
      CompletelyPositiveMap.ofNonUnitalStarAlgHom M.toStarSubalgebra.subtype.toNonUnitalStarAlgHom
    let Φa : (H →L[ℂ] H) →CP (H →L[ℂ] H) := inclM.comp (ψ.comp φ_ext)
    refine ⟨Φa, fun T ↦ (ψ (φ_ext T)).2, fun T ↦ ?_, fun x hx ξ hξ η hη ↦ ?_⟩
    · change ‖(ψ (φ_ext T) : H →L[ℂ] H)‖ ≤ ‖T‖
      exact (hψc (φ_ext T)).trans (hφ_ext_c T)
    · have hΦx : Φa x.1 = (ψ (φ x) : H →L[ℂ] H) := by
        change (ψ (e.symm (φ_extE (M.toStarSubalgebra.subtype x))) : H →L[ℂ] H) = _
        rw [hφ_extE x]
        change (ψ (e.symm (e (φ x))) : H →L[ℂ] H) = _
        rw [e.symm_apply_apply]
      have hpG : (lpIncl 0 η, lpIncl 0 ξ) ∈ G :=
        Finset.mem_image.mpr ⟨(ξ, η), Finset.mem_product.mpr ⟨hξ, hη⟩, rfl⟩
      have hbd := happrox x hx (lpIncl 0 η, lpIncl 0 ξ) hpG
      have heq : ⟪ξ, (Φa x.1 - x.1) η⟫_ℂ =
          ⟪lpIncl 0 ξ, lp.ampliation ℕ 2 ((ψ (φ x) : H →L[ℂ] H) - (x : H →L[ℂ] H))
            (lpIncl 0 η)⟫_ℂ := by
        rw [hΦx, inner_lpIncl_left, lp.ampliation_apply_apply, lpIncl_apply, lp.single_apply,
          Pi.single_eq_same]
      rwa [heq]
  choose Φ hΦ_mem hΦ_norm hΦ_approx using hex
  refine PaperLib.VonNeumannAlgebra.isInjective_of_cp_wot_approx Φ hΦ_mem hΦ_norm
    fun b hb ξ η ↦ ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_atTop]
  refine ⟨({⟨b, hb⟩}, {ξ, η}, ⟨ε, hε⟩), fun a ha ↦ ?_⟩
  have hb_a : ⟨b, hb⟩ ∈ a.1 := ha.1 (Finset.mem_singleton_self _)
  have hξ_a : ξ ∈ a.2.1 := ha.2.1 (by simp)
  have hη_a : η ∈ a.2.1 := ha.2.1 (by simp)
  have hlt := (hΦ_approx a ⟨b, hb⟩ hb_a ξ hξ_a η hη_a).trans_le ha.2.2
  rw [Complex.dist_eq, show ⟪ξ, Φ a b η⟫_ℂ - ⟪ξ, b η⟫_ℂ =
      ⟪ξ, (Φ a b - b) η⟫_ℂ by rw [sub_apply, inner_sub_right]]
  exact hlt

end CPAPDefinitions

section StrongCPAPTransfer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma smul_nonneg_of_nonneg_cstar {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a : ℝ} (ha : 0 ≤ a) {x : A} (hx : 0 ≤ x) :
    0 ≤ (a : ℂ) • x := by
  obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  have heq : (a : ℂ) • (star y * y) =
      star ((Real.sqrt a : ℂ) • y) * ((Real.sqrt a : ℂ) • y) := by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm]
    congr 1
    exact_mod_cast (Real.mul_self_sqrt ha).symm
  rw [heq]
  exact star_mul_self_nonneg _

private noncomputable def cpMix {A B : Type*}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (φ₁ φ₂ : A →CP B) : A →CP B where
  toLinearMap := (a : ℂ) • φ₁.toLinearMap + (b : ℂ) • φ₂.toLinearMap
  map_cstarMatrix_nonneg' k M hM := by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v
    have h1 := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
      (φ₁.map_cstarMatrix_nonneg' k M hM) v
    have h2 := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp
      (φ₂.map_cstarMatrix_nonneg' k M hM) v
    have hsplit : (∑ i : Fin k, ∑ j : Fin k,
        star (v i) * ((a : ℂ) • φ₁ (M i j) + (b : ℂ) • φ₂ (M i j)) * v j) =
        (a : ℂ) • (∑ i : Fin k, ∑ j : Fin k, star (v i) * φ₁ (M i j) * v j) +
        (b : ℂ) • (∑ i : Fin k, ∑ j : Fin k, star (v i) * φ₂ (M i j) * v j) := by
      simp_rw [mul_add, add_mul, Finset.sum_add_distrib, mul_smul_comm, smul_mul_assoc,
        ← Finset.smul_sum]
    change 0 ≤ ∑ i : Fin k, ∑ j : Fin k,
      star (v i) * ((a : ℂ) • φ₁ (M i j) + (b : ℂ) • φ₂ (M i j)) * v j
    rw [hsplit]
    exact add_nonneg (smul_nonneg_of_nonneg_cstar ha h1) (smul_nonneg_of_nonneg_cstar hb h2)

private lemma convex_proj_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {C : Set E} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C)
    {x₀ : E} (hx₀ : x₀ ∉ closure C) :
    ∃ w : E, 0 < ‖w‖ ^ 2 ∧ ∀ c ∈ C, ‖w‖ ^ 2 ≤ (⟪w, x₀ - c⟫_ℂ).re := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hC_ne.closure isClosed_closure.isComplete
      hC_conv.closure x₀
  refine ⟨x₀ - c₀, sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
      hx₀ (by rwa [sub_eq_zero.mp h0])), fun c hc ↦ ?_⟩
  have hre_le : (⟪x₀ - c₀, c - c₀⟫_ℂ).re ≤ 0 := by
    by_contra hgt
    push Not at hgt
    let t : ℝ :=
      min (1 / 2 : ℝ) ((⟪x₀ - c₀, c - c₀⟫_ℂ).re / (‖c - c₀‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hgt (by positivity))
    have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hct_mem : (1 - t) • c₀ + t • c ∈ closure C :=
      hC_conv.closure hc₀_mem (subset_closure hc) (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
    have hmin_t : ‖x₀ - c₀‖ ^ 2 ≤ ‖(x₀ - c₀) - t • (c - c₀)‖ ^ 2 := by
      have hle : ‖x₀ - c₀‖ ≤ ‖x₀ - ((1 - t) • c₀ + t • c)‖ := by
        rw [hc₀_min]
        exact ciInf_le (f := fun z : closure C ↦ ‖x₀ - z.1‖)
          ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
          ⟨(1 - t) • c₀ + t • c, hct_mem⟩
      have hsub : x₀ - ((1 - t) • c₀ + t • c) = (x₀ - c₀) - t • (c - c₀) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [← hsub]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
    have hexp : ‖(x₀ - c₀) - t • (c - c₀)‖ ^ 2 =
        ‖x₀ - c₀‖ ^ 2 - 2 * t * (⟪x₀ - c₀, c - c₀⟫_ℂ).re +
          t ^ 2 * ‖c - c₀‖ ^ 2 := by
      rw [← algebraMap_smul ℂ t (c - c₀), norm_sub_sq (𝕜 := ℂ), inner_smul_right,
        RCLike.re_eq_complex_re, Complex.coe_algebraMap, Complex.re_ofReal_mul, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      ring
    rw [hexp] at hmin_t
    have ht_bound : t * ‖c - c₀‖ ^ 2 ≤ (⟪x₀ - c₀, c - c₀⟫_ℂ).re := by
      have ht2 : t ≤ (⟪x₀ - c₀, c - c₀⟫_ℂ).re / (‖c - c₀‖ ^ 2 + 1) :=
        min_le_right _ _
      have hden : 0 < ‖c - c₀‖ ^ 2 + 1 := by positivity
      calc t * ‖c - c₀‖ ^ 2 ≤ t * (‖c - c₀‖ ^ 2 + 1) := by nlinarith [ht_pos]
        _ ≤ ((⟪x₀ - c₀, c - c₀⟫_ℂ).re / (‖c - c₀‖ ^ 2 + 1)) *
              (‖c - c₀‖ ^ 2 + 1) :=
            mul_le_mul_of_nonneg_right ht2 hden.le
        _ = (⟪x₀ - c₀, c - c₀⟫_ℂ).re := div_mul_cancel₀ _ hden.ne'
    nlinarith [ht_pos]
  have hsplit : x₀ - c = (x₀ - c₀) - (c - c₀) := by abel
  have hself_re : (⟪x₀ - c₀, x₀ - c₀⟫_ℂ).re = ‖x₀ - c₀‖ ^ 2 :=
    real_inner_self_eq_norm_sq (x₀ - c₀)
  rw [hsplit, inner_sub_right, Complex.sub_re, hself_re]
  linarith

/-- Point-ultraweak matrix approximation implies strong SOT matrix approximation via convexity
and Hilbert-space separation. -/
theorem HasUltraweakCPAP.hasStrongCPAP {M : VonNeumannAlgebra H} (hM : M.HasUltraweakCPAP) :
    M.HasStrongCPAP := by
  classical
  intro F V δ hδ
  let E := PiLp 2 (fun _ : F × V ↦ H)
  let _ : NormedAddCommGroup E := inferInstance
  let _ : InnerProductSpace ℂ E := inferInstance
  let _ : CompleteSpace E := inferInstance
  let C : Set E := {c : E | ∃ (n : ℕ) (φ : M →CP CStarMatrix (Fin n) (Fin n) ℂ)
      (ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP M),
      φ.IsContractive ∧ ψ.IsContractive ∧ φ 1 = 1 ∧ ψ 1 = 1 ∧
      ∀ p : F × V, c p = (ψ (φ p.1)).1 p.2}
  have hC_ne : C.Nonempty := by
    obtain ⟨n, φ, ψ, hφc, hψc, hφ1, hψ1, _⟩ := hM ∅ ∅ one_pos
    exact ⟨WithLp.toLp 2 (fun p : F × V ↦ (ψ (φ p.1)).1 p.2),
      n, φ, ψ, hφc, hψc, hφ1, hψ1, fun _ ↦ rfl⟩
  have hC_conv : Convex ℝ C := by
    rintro c₁ ⟨n₁, φ₁, ψ₁, hφ₁c, hψ₁c, hφ₁1, hψ₁1, hc₁⟩
      c₂ ⟨n₂, φ₂, ψ₂, hφ₂c, hψ₂c, hφ₂1, hψ₂1, hc₂⟩ a b ha hb hab
    let incl :
        (CStarMatrix (Fin n₁) (Fin n₁) ℂ × CStarMatrix (Fin n₂) (Fin n₂) ℂ) →CP
          CStarMatrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ :=
      CompletelyPositiveMap.ofNonUnitalStarAlgHom (CStarMatrix.blockDiagStarAlgHom n₁ n₂)
    let φ : M →CP CStarMatrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ :=
      incl.comp (φ₁.prod φ₂)
    let ψ : CStarMatrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ →CP M :=
      cpMix a b ha hb (ψ₁.comp (CStarMatrix.compressLeftCP n₁ n₂))
        (ψ₂.comp (CStarMatrix.compressRightCP n₁ n₂))
    have hφ_c : φ.IsContractive :=
      (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _).comp (hφ₁c.prod hφ₂c)
    have hφ_1 : φ 1 = 1 := by
      change CStarMatrix.blockDiagStarAlgHom n₁ n₂ (φ₁ 1, φ₂ 1) = 1
      rw [hφ₁1, hφ₂1]
      ext i j
      rw [CStarMatrix.blockDiagStarAlgHom_apply, CStarMatrix.ofMatrix_apply]
      change Matrix.finBlockDiag (1 : Matrix (Fin n₁) (Fin n₁) ℂ)
        (1 : Matrix (Fin n₂) (Fin n₂) ℂ) i j =
        (1 : CStarMatrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℂ) i j
      refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
        (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
      · simp [CStarMatrix.one_apply, Matrix.one_apply]
      · have hne : Fin.castAdd n₂ i₁ ≠ Fin.natAdd n₁ j₂ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      · have hne : Fin.natAdd n₁ i₂ ≠ Fin.castAdd n₂ j₁ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      · simp [CStarMatrix.one_apply, Matrix.one_apply]
    have hψ_1 : ψ 1 = 1 := by
      have hl1 : CStarMatrix.compressLeftCP n₁ n₂ 1 = 1 := by
        ext i j; simp [CStarMatrix.one_apply, Fin.castAdd_inj]
      have hr1 : CStarMatrix.compressRightCP n₁ n₂ 1 = 1 := by
        ext i j; simp [CStarMatrix.one_apply, Fin.natAdd_inj]
      change (a : ℂ) • ψ₁ (CStarMatrix.compressLeftCP n₁ n₂ 1) +
        (b : ℂ) • ψ₂ (CStarMatrix.compressRightCP n₁ n₂ 1) = 1
      rw [hl1, hr1, hψ₁1, hψ₂1, ← add_smul]
      norm_cast; rw [hab, one_smul]
    have hψ_c : ψ.IsContractive := by
      rw [CompletelyPositiveMap.isContractive_iff_norm_map_one_le, hψ_1]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    refine ⟨n₁ + n₂, φ, ψ, hφ_c, hψ_c, hφ_1, hψ_1, fun p ↦ ?_⟩
    have hL : CStarMatrix.compressLeftCP n₁ n₂ (φ p.1) = φ₁ p.1 :=
      CStarMatrix.compressLeftCP_blockDiag n₁ n₂ (φ₁ p.1) (φ₂ p.1)
    have hR : CStarMatrix.compressRightCP n₁ n₂ (φ p.1) = φ₂ p.1 :=
      CStarMatrix.compressRightCP_blockDiag n₁ n₂ (φ₁ p.1) (φ₂ p.1)
    have hmix :
        ψ (φ p.1) = (a : ℂ) • ψ₁ (φ₁ p.1) + (b : ℂ) • ψ₂ (φ₂ p.1) := by
      change (a : ℂ) • ψ₁ (CStarMatrix.compressLeftCP n₁ n₂ (φ p.1)) +
        (b : ℂ) • ψ₂ (CStarMatrix.compressRightCP n₁ n₂ (φ p.1)) = _
      rw [hL, hR]
    change a • c₁.ofLp p + b • c₂.ofLp p = (ψ (φ p.1)).1 p.2
    rw [hmix, hc₁ p, hc₂ p]
    change a • (ψ₁ (φ₁ p.1)).1 p.2 + b • (ψ₂ (φ₂ p.1)).1 p.2 =
      ((a : ℂ) • (ψ₁ (φ₁ p.1)).1 + (b : ℂ) • (ψ₂ (φ₂ p.1)).1) p.2
    simp
  let x₀ : E := WithLp.toLp 2 (fun p : F × V ↦ p.1.1.1 p.2.1)
  have hx₀_mem : x₀ ∈ closure C := by
    by_contra hx₀_nmem
    obtain ⟨w, hw_pos, hproj_le⟩ := convex_proj_ineq hC_ne hC_conv hx₀_nmem
    let Np : ℕ := (Finset.univ : Finset (F × V)).card
    let ε : ℝ := ‖w‖ ^ 2 / (2 * ((Np : ℝ) + 1))
    have hε : 0 < ε := by positivity
    let G : Finset (Hlp H × Hlp H) :=
      (Finset.univ : Finset (F × V)).image fun p ↦ (lpIncl 0 p.2.1, lpIncl 0 (w p))
    obtain ⟨n, φ, ψ, hφc, hψc, hφ1, hψ1, happrox⟩ := hM F G hε
    let c : E := WithLp.toLp 2 (fun p : F × V ↦ (ψ (φ p.1.1)).1 p.2.1)
    have hc_mem : c ∈ C := ⟨n, φ, ψ, hφc, hψc, hφ1, hψ1, fun _ ↦ rfl⟩
    have hlt_sum : (⟪w, x₀ - c⟫_ℂ).re < ‖w‖ ^ 2 := by
      have hinner_eq : ⟪w, x₀ - c⟫_ℂ =
          ∑ p : F × V, ⟪w.ofLp p, x₀.ofLp p - c.ofLp p⟫_ℂ :=
        PiLp.inner_apply (𝕜 := ℂ) w (x₀ - c)
      rw [hinner_eq, Complex.re_sum]
      have hterm : ∀ p ∈ (Finset.univ : Finset (F × V)),
          (⟪w.ofLp p, x₀.ofLp p - c.ofLp p⟫_ℂ).re ≤ ε := fun p _ ↦ by
        have hpG : (lpIncl 0 p.2.1, lpIncl 0 (w p)) ∈ G :=
          Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
        have hbd := happrox p.1.1 p.1.2 (lpIncl 0 p.2.1, lpIncl 0 (w p)) hpG
        have heq : ⟪lpIncl 0 (w p), lp.ampliation ℕ 2
            ((ψ (φ p.1.1) : H →L[ℂ] H) - (p.1.1 : H →L[ℂ] H)) (lpIncl 0 p.2.1)⟫_ℂ =
            -(⟪w.ofLp p, x₀.ofLp p - c.ofLp p⟫_ℂ) := by
          rw [inner_lpIncl_left, lp.ampliation_apply_apply, lpIncl_apply, lp.single_apply,
            Pi.single_eq_same, sub_apply, inner_sub_right, ← neg_sub, inner_sub_right]
        rw [heq, norm_neg] at hbd
        exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hbd.le)
      have hsum_le :
          ∑ p : F × V, (⟪w.ofLp p, x₀.ofLp p - c.ofLp p⟫_ℂ).re ≤ (Np : ℝ) * ε := by
        simpa [Np, Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm
      have hlt_w : (Np : ℝ) * ε < ‖w‖ ^ 2 := by
        dsimp only [ε]
        have hden : (0 : ℝ) < 2 * ((Np : ℝ) + 1) := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hden]
        nlinarith [hw_pos]
      exact hsum_le.trans_lt hlt_w
    exact absurd (hproj_le c hc_mem) (not_le_of_gt hlt_sum)
  obtain ⟨c, ⟨n, φ, ψ, hφc, hψc, hφ1, hψ1, hc⟩, hc_dist⟩ :=
    Metric.mem_closure_iff.mp hx₀_mem δ hδ
  refine ⟨n, φ, ψ, hφc, hψc, hφ1, hψ1, fun x hx v hv ↦ ?_⟩
  let p : F × V := (⟨x, hx⟩, ⟨v, hv⟩)
  have hcomp : ‖(ψ (φ x) - x : M).1 v‖ ≤ ‖c - x₀‖ := by
    have hnorm := PiLp.norm_apply_le (c - x₀) p
    have heq : (c - x₀).ofLp p = (ψ (φ x) - x : M).1 v := by
      change c.ofLp p - x₀.ofLp p = (ψ (φ x)).1 v - x.1 v
      rw [hc p]
    rwa [← heq]
  exact hcomp.trans_lt (by rw [norm_sub_rev, ← dist_eq_norm]; exact hc_dist)

private def sotIdx (H₁ : Type*) := Finset H₁ × {ε : ℝ // 0 < ε}

private instance instPreorderSotIdx (H₁ : Type*) : Preorder (sotIdx H₁) where
  le a b := a.1 ⊆ b.1 ∧ b.2.1 ≤ a.2.1
  le_refl _ := ⟨Finset.Subset.rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

private instance instIsDirectedSotIdx (H₁ : Type*) : IsDirectedOrder (sotIdx H₁) where
  directed a b := by
    classical
    refine ⟨(a.1 ∪ b.1, ⟨min a.2.1 b.2.1, lt_min a.2.2 b.2.2⟩),
      ⟨Finset.subset_union_left, min_le_left _ _⟩,
      ⟨Finset.subset_union_right, min_le_right _ _⟩⟩

private instance instNonemptySotIdx (H₁ : Type*) : Nonempty (sotIdx H₁) :=
  ⟨(∅, ⟨1, one_pos⟩)⟩

/-- Strong SOT matrix approximation transfers along $*$-isomorphisms when the source Hilbert
space is separable. -/
theorem HasStrongCPAP.of_starAlgEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [SeparableSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (θ : M₁ ≃⋆ₐ[ℂ] M₂) (hM₁ : M₁.HasStrongCPAP) : M₂.HasStrongCPAP := by
  classical
  intro F₂ V₂ δ hδ
  let F₁ : Finset M₁ := F₂.image θ.symm
  have hex : ∀ a : sotIdx H₁,
      ∃ (n : ℕ) (φ : M₁ →CP CStarMatrix (Fin n) (Fin n) ℂ)
        (ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP M₁),
        φ.IsContractive ∧ ψ.IsContractive ∧ φ 1 = 1 ∧ ψ 1 = 1 ∧
        ∀ x ∈ F₁, ∀ v ∈ a.1, ‖(ψ (φ x) - x : M₁).1 v‖ < a.2.1 :=
    fun a ↦ hM₁ F₁ a.1 a.2.2
  choose n φ₁ ψ₁ hφ₁c hψ₁c hφ₁1 hψ₁1 happrox₁ using hex
  have htend : ∀ x ∈ F₁, ∀ v ∈ V₂,
      Tendsto (fun a : sotIdx H₁ ↦ (θ (ψ₁ a (φ₁ a x) - x) : H₂ →L[ℂ] H₂) v)
        atTop (𝓝 0) := by
    intro x hx v _
    refine starAlgEquiv_sot_tendsto_zero θ (B := 2 * ‖x.1‖) ?_ ?_ v
    · refine Eventually.of_forall fun a ↦ ?_
      have h1 : ‖(ψ₁ a (φ₁ a x) : H₁ →L[ℂ] H₁)‖ ≤ ‖x.1‖ :=
        (hψ₁c a (φ₁ a x)).trans (hφ₁c a x)
      exact (norm_sub_le _ _).trans (by linarith)
    · intro u
      rw [Metric.tendsto_nhds]
      intro ε hε
      rw [eventually_atTop]
      refine ⟨({u}, ⟨ε, hε⟩), fun a ha ↦ ?_⟩
      rw [dist_zero_right]
      exact (happrox₁ a x hx u (ha.1 (Finset.mem_singleton_self u))).trans_le ha.2
  have hev : ∀ p ∈ F₁ ×ˢ V₂,
      ∀ᶠ a : sotIdx H₁ in atTop,
        ‖(θ (ψ₁ a (φ₁ a p.1) - p.1) : H₂ →L[ℂ] H₂) p.2‖ < δ := fun p hp ↦ by
    have hnorm := (htend p.1 (Finset.mem_product.mp hp).1 p.2
      (Finset.mem_product.mp hp).2).norm
    rw [norm_zero] at hnorm
    exact hnorm.eventually (gt_mem_nhds hδ)
  have hev_sub : ∀ s : Finset (M₁ × H₂), (∀ p ∈ s, p ∈ F₁ ×ˢ V₂) →
      ∀ᶠ a : sotIdx H₁ in atTop,
        ∀ p ∈ s, ‖(θ (ψ₁ a (φ₁ a p.1) - p.1) : H₂ →L[ℂ] H₂) p.2‖ < δ := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact Eventually.of_forall fun _ _ h ↦ (Finset.notMem_empty _ h).elim
    | @insert q s _ ih =>
      have hq := hev q (hs q (Finset.mem_insert_self q s))
      have hs' := ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
      exact (hq.and hs').mono fun a ⟨hqa, hsa⟩ p hp ↦ by
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact hqa
        · exact hsa p hp'
  obtain ⟨a, ha⟩ := (hev_sub (F₁ ×ˢ V₂) fun _ h ↦ h).exists
  let φ : M₂ →CP CStarMatrix (Fin (n a)) (Fin (n a)) ℂ :=
    (φ₁ a).comp (CompletelyPositiveMap.ofNonUnitalStarAlgHom θ.symm.toNonUnitalStarAlgHom)
  let ψ : CStarMatrix (Fin (n a)) (Fin (n a)) ℂ →CP M₂ :=
    (CompletelyPositiveMap.ofNonUnitalStarAlgHom θ.toNonUnitalStarAlgHom).comp (ψ₁ a)
  refine ⟨n a, φ, ψ,
    (hφ₁c a).comp (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _),
    (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _).comp (hψ₁c a), ?_, ?_,
    fun y hy v hv ↦ ?_⟩
  · change φ₁ a (θ.symm 1) = 1
    rw [map_one, hφ₁1 a]
  · change θ (ψ₁ a 1) = 1
    rw [hψ₁1 a, map_one]
  · have hy1 : θ.symm y ∈ F₁ := Finset.mem_image.mpr ⟨y, hy, rfl⟩
    have hbd := ha (θ.symm y, v) (Finset.mem_product.mpr ⟨hy1, hv⟩)
    have heq : (ψ (φ y) - y : M₂).1 =
        (θ (ψ₁ a (φ₁ a (θ.symm y)) - θ.symm y) : H₂ →L[ℂ] H₂) := by
      change (θ (ψ₁ a (φ₁ a (θ.symm y))) - y : M₂).1 = _
      rw [map_sub θ, θ.apply_symm_apply]
    change ‖((ψ (φ y) - y : M₂) : H₂ →L[ℂ] H₂) v‖ < δ
    rw [heq]
    exact hbd

/-- Point-ultraweak matrix approximation transfers along $*$-isomorphisms between separable
Hilbert spaces. -/
theorem HasUltraweakCPAP.of_starAlgEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [SeparableSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (θ : M₁ ≃⋆ₐ[ℂ] M₂) (hM₁ : M₁.HasUltraweakCPAP) : M₂.HasUltraweakCPAP :=
  (hM₁.hasStrongCPAP.of_starAlgEquiv θ).hasUltraweakCPAP

end StrongCPAPTransfer

section AbelianStrongCPAP

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_le_of_nonneg_le_smul_one {M : VonNeumannAlgebra H}
    {a : M} (ha0 : 0 ≤ a) {r : ℝ} (hr : 0 < r) (har : a ≤ (r : ℂ) • (1 : M)) :
    ‖a‖ ≤ r := by
  have h0 : (0 : M) ≤ ((r⁻¹ : ℝ) : ℂ) • a :=
    smul_nonneg_of_nonneg_cstar (inv_nonneg.mpr hr.le) ha0
  have h1 : ((r⁻¹ : ℝ) : ℂ) • a ≤ (1 : M) := by
    have hsub : 0 ≤ (r : ℂ) • (1 : M) - a := sub_nonneg.mpr har
    have hsm := smul_nonneg_of_nonneg_cstar (inv_nonneg.mpr hr.le) hsub
    rw [smul_sub, smul_smul, show ((r⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1 from by
      exact_mod_cast inv_mul_cancel₀ hr.ne', one_smul, sub_nonneg] at hsm
    exact hsm
  have hnorm : ‖((r⁻¹ : ℝ) : ℂ) • a‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ h0).mpr h1
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hnorm
  exact (inv_mul_le_iff₀ hr).mp hnorm |>.trans_eq (mul_one r)

private lemma mul_nonneg_of_central_proj {M : VonNeumannAlgebra H}
    {p a b : M} (hp : StarProjection.IsCentralStarProjection p) (hab : a ≤ b) :
    p * a ≤ p * b := by
  obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hab)
  have heq : p * b - p * a = star (p * y) * (p * y) := by
    rw [← mul_sub, hy, star_mul, hp.isStarProjection.isSelfAdjoint.star_eq]
    calc p * (star y * y) = (p * star y) * y := (mul_assoc _ _ _).symm
      _ = (star y * p) * y := by rw [hp.mul_comm (star y)]
      _ = star y * ((p * p) * y) := by rw [hp.isStarProjection.isIdempotentElem.eq, mul_assoc]
      _ = (star y * p) * (p * y) := by simp only [mul_assoc]
  exact sub_nonneg.mp (heq ▸ star_mul_self_nonneg _)

private lemma shiftBounds_pos {M : VonNeumannAlgebra H} (a : M) (ha : IsSelfAdjoint a) :
    let s : ℝ := (2 * (‖a‖ + 1))⁻¹
    0 ≤ (s : ℂ) • (a + ((‖a‖ + 1 : ℝ) : ℂ) • (1 : M)) ∧
    (s : ℂ) • (a + ((‖a‖ + 1 : ℝ) : ℂ) • (1 : M)) ≤ 1 := by
  intro s
  have hnorm_le : -(((‖a‖ + 1 : ℝ) : ℂ) • (1 : M)) ≤ a ∧
      a ≤ ((‖a‖ + 1 : ℝ) : ℂ) • (1 : M) := by
    have h1 : a ≤ (‖a‖ : ℂ) • (1 : M) := by
      simpa [Algebra.algebraMap_eq_smul_one] using ha.le_algebraMap_norm_self
    have h2 : -a ≤ (‖a‖ : ℂ) • (1 : M) := by
      simpa [Algebra.algebraMap_eq_smul_one, norm_neg] using ha.neg.le_algebraMap_norm_self
    have hle1 : (‖a‖ : ℂ) • (1 : M) ≤ ((‖a‖ + 1 : ℝ) : ℂ) • (1 : M) := by
      rw [← sub_nonneg, ← sub_smul]
      convert smul_nonneg_of_nonneg_cstar zero_le_one (zero_le_one : (0 : M) ≤ 1) using 2
      push_cast; ring
    refine ⟨neg_le.mp (h2.trans hle1), h1.trans hle1⟩
  have hpos : 0 < 2 * (‖a‖ + 1 : ℝ) := by positivity
  have hs_nn : 0 ≤ s := inv_nonneg.mpr hpos.le
  have h0 : 0 ≤ a + ((‖a‖ + 1 : ℝ) : ℂ) • (1 : M) := by
    rw [← sub_neg_eq_add]; exact sub_nonneg.mpr hnorm_le.1
  have h2 : a + ((‖a‖ + 1 : ℝ) : ℂ) • (1 : M) ≤
      ((2 * (‖a‖ + 1) : ℝ) : ℂ) • (1 : M) := by
    have hadd := add_le_add hnorm_le.2 (le_refl (((‖a‖ + 1 : ℝ) : ℂ) • (1 : M)))
    rwa [← add_smul, show ((‖a‖ + 1 : ℝ) : ℂ) + ((‖a‖ + 1 : ℝ) : ℂ) =
      ((2 * (‖a‖ + 1) : ℝ) : ℂ) from by push_cast; ring] at hadd
  refine ⟨smul_nonneg_of_nonneg_cstar hs_nn h0, ?_⟩
  rw [← sub_nonneg]
  have hsub := smul_nonneg_of_nonneg_cstar hs_nn (sub_nonneg.mpr h2)
  have hsr : (s : ℂ) * ((2 * (‖a‖ + 1) : ℝ) : ℂ) = 1 := by
    exact_mod_cast inv_mul_cancel₀ hpos.ne'
  rw [smul_sub, smul_smul, hsr, one_smul] at hsub
  exact hsub

private noncomputable def abelianCPMapPhi (M : VonNeumannAlgebra H) {n : ℕ}
    (u : Fin n → H) : M →CP CStarMatrix (Fin n) (Fin n) ℂ where
  toLinearMap :=
    { toFun := fun a ↦ CStarMatrix.ofMatrix (Matrix.of fun i j ↦
        if i = j then ⟪u i, a.1 (u i)⟫_ℂ else 0)
      map_add' := fun a b ↦ by
        ext i j
        simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, AddMemClass.coe_add,
          add_apply, inner_add_right]
        split_ifs with h <;> simp [h]
      map_smul' := fun c a ↦ by
        ext i j
        simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, SetLike.val_smul,
          smul_apply, inner_smul_right]
        split_ifs with h <;> simp [h] }
  map_cstarMatrix_nonneg' := fun k X hX ↦ by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro y
    have hterm (i : Fin n) :
        0 ≤ ∑ r : Fin k, ∑ s : Fin k,
          star (∑ a : Fin n, v r i a * y a) * ⟪u i, (X r s).1 (u i)⟫_ℂ *
          (∑ b : Fin n, v s i b * y b) := by
      let c : Fin k → M := fun r ↦ (∑ a : Fin n, v r i a * y a) • (1 : M)
      have hXnn := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hX c
      have hre_nn :
          0 ≤ ⟪u i, (∑ r : Fin k, ∑ s : Fin k, star (c r) * X r s * c s).1 (u i)⟫_ℂ :=
        inner_nonneg_of_nonneg hXnn (u i)
      have hsum_eq :
          ⟪u i, (∑ r : Fin k, ∑ s : Fin k, star (c r) * X r s * c s).1 (u i)⟫_ℂ =
          ∑ r : Fin k, ∑ s : Fin k,
            star (∑ a : Fin n, v r i a * y a) * ⟪u i, (X r s).1 (u i)⟫_ℂ *
            (∑ b : Fin n, v s i b * y b) := by
        have hcoe_sum :
            (∑ r : Fin k, ∑ s : Fin k, star (c r) * X r s * c s).1 =
              ∑ r : Fin k, ∑ s : Fin k, (star (c r) * X r s * c s).1 := by
          change M.toStarSubalgebra.subtype
            (∑ r : Fin k, ∑ s : Fin k, star (c r) * X r s * c s) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun r _ ↦ map_sum M.toStarSubalgebra.subtype _ _
        rw [hcoe_sum, sum_apply]
        simp only [c, star_smul, star_one, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
          SetLike.val_smul, sum_apply, smul_apply, inner_sum, inner_smul_right]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        ring
      rwa [← hsum_eq]
    have hmul_entry : ∀ r s : Fin k, ∀ a b : Fin n,
        ((star (v r) * CStarMatrix.ofMatrix (Matrix.of fun i j ↦
            if i = j then ⟪u i, (X r s).1 (u i)⟫_ℂ else 0) * v s) a b) =
        ∑ i : Fin n, star (v r i a) * ⟪u i, (X r s).1 (u i)⟫_ℂ * v s i b := by
      intro r s a b
      simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply,
        CStarMatrix.ofMatrix_apply, Matrix.of_apply]
      calc ∑ j : Fin n, (∑ i : Fin n, star (v r i a) *
              (if i = j then ⟪u i, (X r s).1 (u i)⟫_ℂ else 0)) * v s j b
          = ∑ j : Fin n, (star (v r j a) * ⟪u j, (X r s).1 (u j)⟫_ℂ) * v s j b := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [hij]
            · intro hj; exact absurd (Finset.mem_univ j) hj
        _ = ∑ i : Fin n, star (v r i a) * ⟪u i, (X r s).1 (u i)⟫_ℂ * v s i b := rfl
    have hinner_ab (a b : Fin n) :
        star (y a) * ((∑ r : Fin k, ∑ s : Fin k,
          star (v r) * CStarMatrix.ofMatrix (Matrix.of fun i j ↦
            if i = j then ⟪u i, (X r s).1 (u i)⟫_ℂ else 0) * v s) a b) * y b =
        ∑ r : Fin k, ∑ s : Fin k, ∑ i : Fin n,
          star (y a) * (star (v r i a) * ⟪u i, (X r s).1 (u i)⟫_ℂ * v s i b) * y b := by
      simp only [CStarMatrix.sum_apply, hmul_entry, Finset.mul_sum, Finset.sum_mul]
    have htotal :
        (∑ a : Fin n, ∑ b : Fin n,
          star (y a) * ((∑ r : Fin k, ∑ s : Fin k,
            star (v r) * CStarMatrix.ofMatrix (Matrix.of fun i j ↦
              if i = j then ⟪u i, (X r s).1 (u i)⟫_ℂ else 0) * v s) a b) * y b) =
        ∑ i : Fin n, ∑ r : Fin k, ∑ s : Fin k,
          star (∑ a : Fin n, v r i a * y a) * ⟪u i, (X r s).1 (u i)⟫_ℂ *
          (∑ b : Fin n, v s i b * y b) := by
      simp_rw [hinner_ab]
      calc ∑ a : Fin n, ∑ b : Fin n, ∑ r : Fin k, ∑ s : Fin k, ∑ i : Fin n,
              star (y a) * (star (v r i a) * ⟪u i, (X r s).1 (u i)⟫_ℂ * v s i b) * y b
          = ∑ r : Fin k, ∑ s : Fin k, ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              star (y a) *
                (star (v r i a) * ⟪u i, (X r s).1 (u i)⟫_ℂ * v s i b) * y b := by
            trans ∑ a : Fin n, ∑ r : Fin k, ∑ b : Fin n, ∑ s : Fin k, ∑ i : Fin n,
                star (y a) * (star (v r i a) * ⟪u i, (X r s).1 (u i)⟫_ℂ * v s i b) * y b
            · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            trans ∑ a : Fin n, ∑ s : Fin k, ∑ b : Fin n, ∑ i : Fin n,
                star (y a) * (star (v r i a) * ⟪u i, (X r s).1 (u i)⟫_ℂ * v s i b) * y b
            · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            trans ∑ a : Fin n, ∑ i : Fin n, ∑ b : Fin n,
                star (y a) * (star (v r i a) * ⟪u i, (X r s).1 (u i)⟫_ℂ * v s i b) * y b
            · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
            exact Finset.sum_comm
        _ = ∑ i : Fin n, ∑ r : Fin k, ∑ s : Fin k,
              star (∑ a : Fin n, v r i a * y a) * ⟪u i, (X r s).1 (u i)⟫_ℂ *
              (∑ b : Fin n, v s i b * y b) := by
            have hsw :
                (∑ r : Fin k, ∑ s : Fin k, ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n,
                  star (y a) * (star (v r i a) * ⟪u i, (X r s).1 (u i)⟫_ℂ * v s i b) * y b) =
                ∑ i : Fin n, ∑ r : Fin k, ∑ s : Fin k, ∑ a : Fin n, ∑ b : Fin n,
                  star (y a) * (star (v r i a) *
                    ⟪u i, (X r s).1 (u i)⟫_ℂ * v s i b) * y b := by
              trans ∑ r : Fin k, ∑ i : Fin n, ∑ s : Fin k, ∑ a : Fin n, ∑ b : Fin n,
                  star (y a) * (star (v r i a) * ⟪u i, (X r s).1 (u i)⟫_ℂ * v s i b) * y b
              · exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
              rw [Finset.sum_comm]
            rw [hsw]
            refine Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
            simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            ring
    change 0 ≤ ∑ a : Fin n, ∑ b : Fin n,
      star (y a) * ((∑ r : Fin k, ∑ s : Fin k,
        star (v r) * CStarMatrix.ofMatrix (Matrix.of fun i j ↦
          if i = j then ⟪u i, (X r s).1 (u i)⟫_ℂ else 0) * v s) a b) * y b
    rw [htotal]
    exact Finset.sum_nonneg fun i _ ↦ hterm i

private noncomputable def abelianCPMapPsi {M : VonNeumannAlgebra H} {n : ℕ}
    (p : Fin n → M) (hp : ∀ i, IsStarProjection (p i)) :
    CStarMatrix (Fin n) (Fin n) ℂ →CP M where
  toLinearMap :=
    { toFun := fun A ↦ ∑ i : Fin n, A i i • p i
      map_add' := fun A B ↦ by
        simp only [CStarMatrix.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c A ↦ by
        simp only [CStarMatrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
          RingHom.id_apply] }
  map_cstarMatrix_nonneg' := fun k X hX ↦ by
    rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
    intro v
    have hX_sa : ∀ r s : Fin k, star (X s r) = X r s := fun r s ↦ by
      have h := congrArg (fun M : CStarMatrix (Fin k) (Fin k) (CStarMatrix (Fin n) (Fin n) ℂ) ↦
        M r s) (IsSelfAdjoint.of_nonneg hX).star_eq
      simpa [CStarMatrix.star_apply] using h
    have hdiag_nn (i : Fin n) :
        0 ≤ (cstarMatrixEquivEuclideanCLM k
          (CStarMatrix.ofMatrix (Matrix.of fun r s ↦ (X r s) i i))) := by
      let A : CStarMatrix (Fin k) (Fin k) ℂ :=
        CStarMatrix.ofMatrix (Matrix.of fun r s ↦ (X r s) i i)
      rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff']
      refine ⟨?_, fun c ↦ ?_⟩
      · rw [IsSelfAdjoint, ← map_star]
        congr 1
        ext r s
        have h := congrArg (fun M : CStarMatrix (Fin n) (Fin n) ℂ ↦ M i i) (hX_sa r s)
        simpa [A, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply] using h
      · let w : Fin k → CStarMatrix (Fin n) (Fin n) ℂ := fun r ↦
          CStarMatrix.ofMatrix (Matrix.of fun j a ↦ if j = i ∧ a = i then c r else 0)
        have hX_w := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hX w
        have hy := CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hX_w
          (fun a ↦ if a = i then 1 else 0)
        have hy_eq : (∑ a : Fin n, ∑ b : Fin n,
              star (if a = i then (1 : ℂ) else 0) *
                ((∑ r : Fin k, ∑ s : Fin k, star (w r) * X r s * w s) a b) *
                (if b = i then (1 : ℂ) else 0)) =
            (∑ r : Fin k, ∑ s : Fin k, star (w r) * X r s * w s) i i := by
          simp
        have hii : (∑ r : Fin k, ∑ s : Fin k, star (w r) * X r s * w s) i i =
            ∑ r : Fin k, ∑ s : Fin k, star (c r) * (X r s) i i * c s := by
          simp only [CStarMatrix.sum_apply]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
          · rw [CStarMatrix.mul_apply, Finset.sum_eq_single i]
            · simp [w, CStarMatrix.star_apply]
            · intro a _ ha; simp [w, CStarMatrix.star_apply, ha]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
          · intro x _ hx; simp [w, hx]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        have hinner_eq : ⟪cstarMatrixEquivEuclideanCLM k A c, c⟫_ℂ =
            ∑ r : Fin k, ∑ s : Fin k, star (c r) * (X r s) i i * c s := by
          rw [PiLp.inner_apply]
          have hcoord (r : Fin k) :
              ((cstarMatrixEquivEuclideanCLM k A) c).ofLp r = ∑ s : Fin k, A r s * c s := by
            change (Matrix.toLpLin 2 2 (CStarMatrix.ofMatrix.symm A) c).ofLp r = _
            rw [Matrix.toLpLin_apply]
            rfl
          simp_rw [hcoord, RCLike.inner_apply, starRingEnd_apply, star_sum, star_mul,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          have hsa : star (A r s) = (X s r) i i := by
            have h := congrArg (fun M : CStarMatrix (Fin n) (Fin n) ℂ ↦ M i i) (hX_sa s r)
            simpa [A, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply] using h
          rw [hsa]
          change c.ofLp r * (star (c.ofLp s) * (X s r) i i) =
            star (c.ofLp s) * (X s r) i i * c.ofLp r
          ring
        rw [hinner_eq, ← hii, ← hy_eq]
        exact hy
    have hterm (i : Fin n) :
        0 ≤ ∑ r : Fin k, ∑ s : Fin k, (X r s) i i • (star (v r) * p i * v s) := by
      obtain ⟨S, hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hdiag_nn i)
      let Y : CStarMatrix (Fin k) (Fin k) ℂ := (cstarMatrixEquivEuclideanCLM k).symm S
      have hY : CStarMatrix.ofMatrix (Matrix.of fun r s ↦ (X r s) i i) = star Y * Y := by
        apply (cstarMatrixEquivEuclideanCLM k).injective
        change (cstarMatrixEquivEuclideanCLM k)
            (CStarMatrix.ofMatrix (Matrix.of fun r s ↦ (X r s) i i)) =
          (cstarMatrixEquivEuclideanCLM k) (star Y * Y)
        rw [hS, map_mul, map_star]
        simp [Y]
      have hentry (r s : Fin k) : (X r s) i i = ∑ t : Fin k, star (Y t r) * Y t s := by
        have h := congrArg (fun M : CStarMatrix (Fin k) (Fin k) ℂ ↦ M r s) hY
        simpa [CStarMatrix.mul_apply, CStarMatrix.star_apply] using h
      simp_rw [hentry]
      have hsq : (∑ r : Fin k, ∑ s : Fin k,
            (∑ t : Fin k, star (Y t r) * Y t s) • (star (v r) * p i * v s)) =
          ∑ t : Fin k,
            star (∑ r : Fin k, Y t r • (p i * v r)) *
              (∑ s : Fin k, Y t s • (p i * v s)) := by
        calc ∑ r : Fin k, ∑ s : Fin k,
              (∑ t : Fin k, star (Y t r) * Y t s) • (star (v r) * p i * v s)
            = ∑ r : Fin k, ∑ s : Fin k, ∑ t : Fin k,
                (star (Y t r) * Y t s) • (star (v r) * p i * v s) := by
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.sum_smul]
          _ = ∑ t : Fin k, ∑ r : Fin k, ∑ s : Fin k,
                (star (Y t r) * Y t s) • (star (v r) * p i * v s) := by
              trans ∑ r : Fin k, ∑ t : Fin k, ∑ s : Fin k,
                  (star (Y t r) * Y t s) • (star (v r) * p i * v s)
              · exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
              exact Finset.sum_comm
          _ = ∑ t : Fin k,
                star (∑ r : Fin k, Y t r • (p i * v r)) *
                  (∑ s : Fin k, Y t s • (p i * v s)) := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              calc ∑ r : Fin k, ∑ s : Fin k,
                    (star (Y t r) * Y t s) • (star (v r) * p i * v s)
                  = ∑ r : Fin k, ∑ s : Fin k,
                      (star (Y t r) • (star (v r) * p i)) * (Y t s • (p i * v s)) := by
                    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
                    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
                      mul_assoc (star (v r)) (p i) (p i * v s),
                      ← mul_assoc (p i) (p i) (v s), (hp i).isIdempotentElem.eq,
                      ← mul_assoc (star (v r)) (p i) (v s)]
                _ = (∑ r : Fin k, star (Y t r) • (star (v r) * p i)) *
                      (∑ s : Fin k, Y t s • (p i * v s)) := by
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun r _ ↦ ?_
                    rw [Finset.mul_sum]
                _ = star (∑ r : Fin k, Y t r • (p i * v r)) *
                      (∑ s : Fin k, Y t s • (p i * v s)) := by
                    congr 1
                    simp only [star_sum, star_smul, star_mul, (hp i).isSelfAdjoint.star_eq]
      rw [hsq]
      exact Finset.sum_nonneg fun t _ ↦ star_mul_self_nonneg _
    have hsplit : (∑ r : Fin k, ∑ s : Fin k,
          star (v r) * (∑ i : Fin n, (X r s) i i • p i) * v s) =
        ∑ i : Fin n, ∑ r : Fin k, ∑ s : Fin k,
          (X r s) i i • (star (v r) * p i * v s) := by
      calc ∑ r : Fin k, ∑ s : Fin k,
            star (v r) * (∑ i : Fin n, (X r s) i i • p i) * v s
          = ∑ r : Fin k, ∑ s : Fin k, ∑ i : Fin n,
              (X r s) i i • (star (v r) * p i * v s) := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
            simp only [Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm]
        _ = ∑ i : Fin n, ∑ r : Fin k, ∑ s : Fin k,
              (X r s) i i • (star (v r) * p i * v s) := by
            trans ∑ r : Fin k, ∑ i : Fin n, ∑ s : Fin k,
                (X r s) i i • (star (v r) * p i * v s)
            · exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
            exact Finset.sum_comm
    change 0 ≤ ∑ r : Fin k, ∑ s : Fin k,
      star (v r) * (∑ i : Fin n, (X r s) i i • p i) * v s
    rw [hsplit]
    exact Finset.sum_nonneg fun i _ ↦ hterm i

private lemma abelianCP_coord_norm {M : VonNeumannAlgebra H} {d K n : ℕ} (hK_pos : 0 < K)
    (z : Fin d → M) (q : Fin d → Fin K → M)
    (hql : ∀ (l : Fin d) (j : Fin K),
      ((((j : ℕ) : ℝ) / K : ℝ) : ℂ) • q l j ≤ q l j * z l)
    (hqu : ∀ (l : Fin d) (j : Fin K),
      q l j * z l ≤ (((((j : ℕ) + 1 : ℕ) : ℝ) / K : ℝ) : ℂ) • q l j)
    (w : (Fin d → Fin K) → M)
    (hwc : ∀ f, StarProjection.IsCentralStarProjection (w f))
    (hwo : Pairwise fun f g ↦ w f * w g = 0)
    (hws : ∑ f, w f = 1)
    (hwm : ∀ f l, w f * q l (f l) = w f)
    {S : Finset (Fin d → Fin K)} (hS_def : ∀ f, f ∈ S ↔ w f ≠ 0)
    (eS : Fin n ≃ S) (hw_sum_S : ∑ i : Fin n, w (eS i).1 = 1)
    (u : Fin n → H) (hu_norm : ∀ i, ‖u i‖ = 1) (hu_fix : ∀ i, (w (eS i).1).1 (u i) = u i)
    (l : Fin d) :
    ‖abelianCPMapPsi (fun i ↦ w (eS i).1) (fun i ↦ (hwc (eS i).1).isStarProjection)
        (abelianCPMapPhi M u (z l)) - z l‖ ≤ 2 / (K : ℝ) := by
  let ψ := abelianCPMapPsi (fun i ↦ w (eS i).1) (fun i ↦ (hwc (eS i).1).isStarProjection)
  let φ := abelianCPMapPhi M u
  let avg : M := ∑ i : Fin n, (((((eS i).1 l : ℕ) : ℝ) / K : ℝ) : ℂ) • w (eS i).1
  have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have hlow_f : ∀ f, ((((f l : ℕ) : ℝ) / K : ℝ) : ℂ) • w f ≤ w f * z l := fun f ↦ by
    have h1 := mul_nonneg_of_central_proj (hwc f) (hql l (f l))
    have h2 : w f * (q l (f l) * z l) = w f * z l := by rw [← mul_assoc, hwm f l]
    have h3 : w f * ((((f l : ℕ) : ℝ) / K : ℝ) : ℂ) • q l (f l) =
        ((((f l : ℕ) : ℝ) / K : ℝ) : ℂ) • w f := by
      rw [mul_smul_comm, hwm f l]
    rwa [h2, h3] at h1
  have hupp_f : ∀ f, w f * z l ≤ (((((f l : ℕ) + 1 : ℕ) : ℝ) / K : ℝ) : ℂ) • w f :=
    fun f ↦ by
      have h1 := mul_nonneg_of_central_proj (hwc f) (hqu l (f l))
      have h2 : w f * (q l (f l) * z l) = w f * z l := by rw [← mul_assoc, hwm f l]
      have h3 : w f * (((((f l : ℕ) + 1 : ℕ) : ℝ) / K : ℝ) : ℂ) • q l (f l) =
          (((((f l : ℕ) + 1 : ℕ) : ℝ) / K : ℝ) : ℂ) • w f := by
        rw [mul_smul_comm, hwm f l]
      rwa [h2, h3] at h1
  have hdiff_f (f : Fin d → Fin K) :
      0 ≤ w f * z l - ((((f l : ℕ) : ℝ) / K : ℝ) : ℂ) • w f ∧
      w f * z l - ((((f l : ℕ) : ℝ) / K : ℝ) : ℂ) • w f ≤
        ((1 / K : ℝ) : ℂ) • w f := by
    refine ⟨sub_nonneg.mpr (hlow_f f), ?_⟩
    have hle := sub_le_sub_right (hupp_f f) (((((f l : ℕ) : ℝ) / K : ℝ) : ℂ) • w f)
    have hcoeff : (((((f l : ℕ) + 1 : ℕ) : ℝ) / K : ℝ) : ℂ) -
        ((((f l : ℕ) : ℝ) / K : ℝ) : ℂ) = ((1 / K : ℝ) : ℂ) := by
      push_cast; ring
    rwa [← sub_smul, hcoeff] at hle
  have havg_norm : ‖z l - avg‖ ≤ 1 / (K : ℝ) := by
    have hsum_wf : z l - avg = ∑ f : Fin d → Fin K,
        (w f * z l - ((((f l : ℕ) : ℝ) / K : ℝ) : ℂ) • w f) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hws, one_mul]
      congr 1
      dsimp only [avg]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d → Fin K))
        (fun f ↦ f ∈ S)]
      have h0 : ∑ f ∈ Finset.univ.filter (fun f ↦ f ∉ S),
          ((((f l : ℕ) : ℝ) / K : ℝ) : ℂ) • w f = 0 :=
        Finset.sum_eq_zero fun f hf ↦ by
          have hw0 : w f = 0 := by
            by_contra hne
            exact (Finset.mem_filter.mp hf).2 ((hS_def f).mpr hne)
          rw [hw0, smul_zero]
      have hflt : Finset.univ.filter (fun f ↦ f ∈ S) = S := by ext f; simp
      rw [h0, add_zero, hflt, ← Finset.sum_coe_sort S]
      exact Fintype.sum_equiv eS _ _ (fun _ ↦ rfl)
    have h0 : 0 ≤ z l - avg := by
      rw [hsum_wf]; exact Finset.sum_nonneg fun f _ ↦ (hdiff_f f).1
    have h1 : z l - avg ≤ ((1 / K : ℝ) : ℂ) • (1 : M) := by
      rw [hsum_wf]
      calc ∑ f : Fin d → Fin K,
              (w f * z l - ((((f l : ℕ) : ℝ) / K : ℝ) : ℂ) • w f)
          ≤ ∑ f : Fin d → Fin K, ((1 / K : ℝ) : ℂ) • w f :=
            Finset.sum_le_sum fun f _ ↦ (hdiff_f f).2
        _ = ((1 / K : ℝ) : ℂ) • ∑ f : Fin d → Fin K, w f := by
            rw [Finset.smul_sum]
        _ = ((1 / K : ℝ) : ℂ) • (1 : M) := by rw [hws]
    exact norm_le_of_nonneg_le_smul_one h0 (one_div_pos.mpr hK_real) h1
  have hcoeff_bd (i : Fin n) :
      ‖⟪u i, (z l).1 (u i)⟫_ℂ -
        (((((eS i).1 l : ℕ) : ℝ) / K : ℝ) : ℂ)‖ ≤ 1 / (K : ℝ) := by
    have hwi : (w (eS i).1 * z l).1 (u i) = (z l).1 (u i) := by
      change (w (eS i).1).1 ((z l).1 (u i)) = _
      have hcomm := congrArg (fun a : M ↦ a.1 (u i)) ((hwc (eS i).1).mul_comm (z l))
      calc (w (eS i).1).1 ((z l).1 (u i))
          = (z l).1 ((w (eS i).1).1 (u i)) := hcomm.symm
        _ = (z l).1 (u i) := by rw [hu_fix i]
    have hre_0 : 0 ≤ (⟪u i, (w (eS i).1 * z l -
        (((((eS i).1 l : ℕ) : ℝ) / K : ℝ) : ℂ) • w (eS i).1).1 (u i)⟫_ℂ).re := by
      have h := inner_nonneg_of_nonneg (Subtype.coe_le_coe.mpr (hdiff_f (eS i).1).1) (u i)
      rw [Complex.nonneg_iff] at h
      exact h.1
    have hre_1 : (⟪u i, (w (eS i).1 * z l -
        (((((eS i).1 l : ℕ) : ℝ) / K : ℝ) : ℂ) • w (eS i).1).1 (u i)⟫_ℂ).re ≤
        1 / (K : ℝ) := by
      have hsub : 0 ≤ ((1 / K : ℝ) : ℂ) • w (eS i).1 - (w (eS i).1 * z l -
          (((((eS i).1 l : ℕ) : ℝ) / K : ℝ) : ℂ) • w (eS i).1) :=
        sub_nonneg.mpr (hdiff_f (eS i).1).2
      have h := (Complex.nonneg_iff.mp
        (inner_nonneg_of_nonneg (Subtype.coe_le_coe.mpr hsub) (u i))).1
      have hinn :
          ⟪u i, (((1 / K : ℝ) : ℂ) • w (eS i).1).1 (u i)⟫_ℂ =
            ((1 / K : ℝ) : ℂ) := by
        rw [SetLike.val_smul, smul_apply, inner_smul_right, hu_fix i,
          inner_self_eq_norm_sq_to_K, hu_norm i]
        simp
      have hcoe_sub : ∀ a b : M, (a - b : M).1 = a.1 - b.1 := fun _ _ ↦ rfl
      rw [hcoe_sub, sub_apply, inner_sub_right, hinn,
        Complex.sub_re, Complex.ofReal_re, sub_nonneg] at h
      exact h
    have him_0 : (⟪u i, (w (eS i).1 * z l -
        (((((eS i).1 l : ℕ) : ℝ) / K : ℝ) : ℂ) • w (eS i).1).1 (u i)⟫_ℂ).im = 0 := by
      have h := inner_nonneg_of_nonneg (Subtype.coe_le_coe.mpr (hdiff_f (eS i).1).1) (u i)
      rw [Complex.nonneg_iff] at h
      exact h.2.symm
    have heq : ⟪u i, (w (eS i).1 * z l -
        (((((eS i).1 l : ℕ) : ℝ) / K : ℝ) : ℂ) • w (eS i).1).1 (u i)⟫_ℂ =
        ⟪u i, (z l).1 (u i)⟫_ℂ - (((((eS i).1 l : ℕ) : ℝ) / K : ℝ) : ℂ) := by
      have hcoe_sub : ∀ a b : M, (a - b : M).1 = a.1 - b.1 := fun _ _ ↦ rfl
      rw [hcoe_sub, sub_apply, inner_sub_right, hwi,
        SetLike.val_smul, smul_apply, inner_smul_right, hu_fix i,
        inner_self_eq_norm_sq_to_K, hu_norm i]
      simp
    rw [← heq]
    have hreal : ⟪u i, (w (eS i).1 * z l -
        (((((eS i).1 l : ℕ) : ℝ) / K : ℝ) : ℂ) • w (eS i).1).1 (u i)⟫_ℂ =
        ((⟪u i, (w (eS i).1 * z l -
          (((((eS i).1 l : ℕ) : ℝ) / K : ℝ) : ℂ) •
            w (eS i).1).1 (u i)⟫_ℂ).re : ℂ) :=
      Complex.ext rfl him_0
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg hre_0]
    exact hre_1
  have hdiag_norm : ‖ψ (φ (z l)) - avg‖ ≤ 1 / (K : ℝ) := by
    have hsum_diff : ψ (φ (z l)) - avg =
        ∑ i : Fin n,
          (⟪u i, (z l).1 (u i)⟫_ℂ - (((((eS i).1 l : ℕ) : ℝ) / K : ℝ) : ℂ)) •
            w (eS i).1 := by
      change (∑ i : Fin n, (if i = i then ⟪u i, (z l).1 (u i)⟫_ℂ else 0) • w (eS i).1) -
          (∑ i : Fin n, (((((eS i).1 l : ℕ) : ℝ) / K : ℝ) : ℂ) • w (eS i).1) = _
      simp only [↓reduceIte, ← Finset.sum_sub_distrib, ← sub_smul]
    refine ContinuousLinearMap.opNorm_le_bound _ (one_div_nonneg.mpr hK_real.le) fun v ↦ ?_
    have hsq : ‖(ψ (φ (z l)) - avg).1 v‖ ^ 2 ≤ ((1 / (K : ℝ)) * ‖v‖) ^ 2 := by
      rw [hsum_diff]
      let t : Fin n → H := fun i ↦
        ((⟪u i, (z l).1 (u i)⟫_ℂ - (((((eS i).1 l : ℕ) : ℝ) / K : ℝ) : ℂ)) •
          (w (eS i).1).1 v)
      have hsum_v : (∑ i : Fin n,
          (⟪u i, (z l).1 (u i)⟫_ℂ - (((((eS i).1 l : ℕ) : ℝ) / K : ℝ) : ℂ)) •
            w (eS i).1).1 v = ∑ i : Fin n, t i := by
        change (M.toStarSubalgebra.subtype (∑ i : Fin n,
          (⟪u i, (z l).1 (u i)⟫_ℂ - (((((eS i).1 l : ℕ) : ℝ) / K : ℝ) : ℂ)) •
            w (eS i).1)) v = _
        rw [map_sum]
        simp [t]
      have horth_t : ∀ i j : Fin n, i ≠ j → ⟪t i, t j⟫_ℂ = 0 := fun i j hij ↦ by
        dsimp only [t]
        rw [inner_smul_left, inner_smul_right]
        have hww : ⟪(w (eS i).1).1 v, (w (eS j).1).1 v⟫_ℂ = 0 := by
          have hadj : ContinuousLinearMap.adjoint (w (eS i).1).1 = (w (eS i).1).1 := by
            rw [← ContinuousLinearMap.star_eq_adjoint]
            exact congrArg Subtype.val (hwc (eS i).1).isStarProjection.isSelfAdjoint.star_eq
          rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
          have h0' : (w (eS i).1 * w (eS j).1).1 = 0 := by
            rw [hwo (fun h ↦ hij (eS.injective (Subtype.ext h)))]; rfl
          change ⟪v, (w (eS i).1 * w (eS j).1).1 v⟫_ℂ = 0
          rw [h0', zero_apply, inner_zero_right]
        rw [hww, mul_zero, mul_zero]
      have hpyth : ‖∑ i : Fin n, t i‖ ^ 2 = ∑ i : Fin n, ‖t i‖ ^ 2 :=
        norm_sum_sq_of_orth Finset.univ t fun i _ j _ hij ↦ horth_t i j hij
      have hv_orth : ‖v‖ ^ 2 = ∑ i : Fin n, ‖(w (eS i).1).1 v‖ ^ 2 := by
        have hsum1 : v = ∑ i : Fin n, (w (eS i).1).1 v := by
          have h1 : (∑ i : Fin n, w (eS i).1).1 v = v :=
            congrArg (fun a : M ↦ a.1 v) hw_sum_S
          change (M.toStarSubalgebra.subtype (∑ i : Fin n, w (eS i).1)) v = v at h1
          rw [map_sum] at h1
          simpa using h1.symm
        conv_lhs => rw [hsum1]
        exact norm_sum_sq_of_orth Finset.univ (fun i ↦ (w (eS i).1).1 v)
          fun i _ j _ hij ↦ by
            have hadj : ContinuousLinearMap.adjoint (w (eS i).1).1 = (w (eS i).1).1 := by
              rw [← ContinuousLinearMap.star_eq_adjoint]
              exact congrArg Subtype.val (hwc (eS i).1).isStarProjection.isSelfAdjoint.star_eq
            rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
            have h0' : (w (eS i).1 * w (eS j).1).1 = 0 := by
              rw [hwo (fun h ↦ hij (eS.injective (Subtype.ext h)))]; rfl
            change ⟪v, (w (eS i).1 * w (eS j).1).1 v⟫_ℂ = 0
            rw [h0', zero_apply, inner_zero_right]
      rw [hsum_v, hpyth]
      calc ∑ i : Fin n, ‖t i‖ ^ 2
          ≤ ∑ i : Fin n, (1 / (K : ℝ)) ^ 2 * ‖(w (eS i).1).1 v‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            dsimp only [t]
            rw [norm_smul, mul_pow]
            exact mul_le_mul_of_nonneg_right
              (sq_le_sq₀ (norm_nonneg _) (one_div_nonneg.mpr hK_real.le) |>.mpr (hcoeff_bd i))
              (sq_nonneg _)
        _ = (1 / (K : ℝ)) ^ 2 * ∑ i : Fin n, ‖(w (eS i).1).1 v‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
        _ = ((1 / (K : ℝ)) * ‖v‖) ^ 2 := by rw [← hv_orth]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (one_div_nonneg.mpr hK_real.le)
      (norm_nonneg _))).mp hsq
  calc ‖ψ (φ (z l)) - z l‖
      = ‖(ψ (φ (z l)) - avg) - (z l - avg)‖ := by congr 1; abel
    _ ≤ ‖ψ (φ (z l)) - avg‖ + ‖z l - avg‖ := norm_sub_le _ _
    _ ≤ 1 / (K : ℝ) + 1 / (K : ℝ) := add_le_add hdiag_norm havg_norm
    _ = 2 / (K : ℝ) := by ring

/-- Every abelian concrete von Neumann algebra (`M ≤ M.commutant`) satisfies `HasStrongCPAP`. -/
theorem HasStrongCPAP.of_isAbelian {M : VonNeumannAlgebra H} (hM : M ≤ M.commutant) :
    M.HasStrongCPAP := by
  classical
  intro F V δ hδ
  by_cases hH : Subsingleton H
  · have _ : Subsingleton (CStarMatrix (Fin 0) (Fin 0) ℂ) :=
      ⟨fun a b ↦ by ext i; exact i.elim0⟩
    refine ⟨0, 0, 0, CompletelyPositiveMap.isContractive_zero,
      CompletelyPositiveMap.isContractive_zero, Subsingleton.elim _ _, Subsingleton.elim _ _,
      fun x _ v _ ↦ by
        have hv : v = 0 := Subsingleton.elim v 0
        simpa [hv] using hδ⟩
  rw [not_subsingleton_iff_nontrivial] at hH
  let m : ℕ := Fintype.card F
  let eF : Fin m ≃ F := (Fintype.equivFin F).symm
  let hR : Fin m → M := fun j ↦ (1 / 2 : ℂ) • ((eF j).1 + star (eF j).1)
  let hI : Fin m → M := fun j ↦ (-(Complex.I / 2)) • ((eF j).1 - star (eF j).1)
  have hhR_sa (j : Fin m) : IsSelfAdjoint (hR j) := by
    dsimp only [hR]
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
    congr 1
    simp
  have hhI_sa (j : Fin m) : IsSelfAdjoint (hI j) := by
    dsimp only [hI]
    rw [IsSelfAdjoint, star_smul, star_sub, star_star]
    have hconj : star (-(Complex.I / 2)) = Complex.I / 2 := by simp; ring
    rw [hconj, neg_smul, ← smul_neg, neg_sub]
  let cR : Fin m → ℝ := fun j ↦ ‖hR j‖ + 1
  let cI : Fin m → ℝ := fun j ↦ ‖hI j‖ + 1
  have hcR_pos (j : Fin m) : 0 < cR j := by positivity
  have hcI_pos (j : Fin m) : 0 < cI j := by positivity
  let zR : Fin m → M :=
    fun j ↦ (((2 * cR j)⁻¹ : ℝ) : ℂ) • (hR j + (cR j : ℂ) • (1 : M))
  let zI : Fin m → M :=
    fun j ↦ (((2 * cI j)⁻¹ : ℝ) : ℂ) • (hI j + (cI j : ℂ) • (1 : M))
  let z : Fin (m + m) → M := Fin.append zR zI
  have hz_nn (l : Fin (m + m)) : 0 ≤ z l := by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) l
    · dsimp only [z]; rw [Fin.append_left]
      exact (shiftBounds_pos (hR j) (hhR_sa j)).1
    · dsimp only [z]; rw [Fin.append_right]
      exact (shiftBounds_pos (hI j) (hhI_sa j)).1
  have hz_1 (l : Fin (m + m)) : z l ≤ 1 := by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) l
    · dsimp only [z]; rw [Fin.append_left]
      exact (shiftBounds_pos (hR j) (hhR_sa j)).2
    · dsimp only [z]; rw [Fin.append_right]
      exact (shiftBounds_pos (hI j) (hhI_sa j)).2
  have hz_cent (l : Fin (m + m)) : IsCentral (z l) := fun a ↦
    Subtype.ext (mem_commutant_iff.mp (hM (z l).2) a.1 a.2).symm
  let B : ℝ := 1 + ∑ j : Fin m, (2 * cR j + 2 * cI j)
  let MV : ℝ := 1 + ∑ v ∈ V, ‖v‖
  have hB_pos : 0 < B := by
    have : 0 ≤ ∑ j : Fin m, (2 * cR j + 2 * cI j) :=
      Finset.sum_nonneg fun j _ ↦ by linarith [hcR_pos j, hcI_pos j]
    dsimp only [B]; linarith
  have hMV_pos : 0 < MV := by
    have : 0 ≤ ∑ v ∈ V, ‖v‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [MV]; linarith
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (2 * B * MV / δ)
  have hK_pos : 0 < K := by
    have : (0 : ℝ) < 2 * B * MV / δ := by positivity
    exact_mod_cast (this.trans hK_gt)
  have hK_bd : 2 * B * MV / K < δ := by
    have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
    rw [div_lt_iff₀ hK_real]
    exact (div_lt_iff₀ hδ).mp hK_gt |>.trans_eq (mul_comm _ _)
  choose q hqc hqo hqs hql hqu using
    fun l : Fin (m + m) ↦
      spectral_center_interval_partition (hz_nn l) (hz_cent l) (hz_1 l) hK_pos
  obtain ⟨w, hwc, hwo, hws, hwm⟩ := exists_central_product_partition q hqc hqo hqs
  let S : Finset (Fin (m + m) → Fin K) := Finset.univ.filter fun f ↦ w f ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hS0
    rw [Finset.not_nonempty_iff_eq_empty] at hS0
    have hall : ∀ f, w f = 0 := fun f ↦ by
      by_contra hne
      have hfS : f ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hne⟩
      rw [hS0] at hfS; exact Finset.notMem_empty f hfS
    have h10 : (1 : M) = 0 := by rw [← hws]; exact Finset.sum_eq_zero fun f _ ↦ hall f
    exact one_ne_zero h10
  let n : ℕ := Fintype.card S
  let eS : Fin n ≃ S := (Fintype.equivFin S).symm
  have hw_sum_S : ∑ i : Fin n, w (eS i).1 = 1 := by
    have h1 : ∑ i : Fin n, w (eS i).1 = ∑ f ∈ S, w f := by
      rw [← Finset.sum_coe_sort S]
      exact Fintype.sum_equiv eS (fun i ↦ w (eS i).1) (fun f ↦ w f.1) (fun _ ↦ rfl)
    have h2 : ∑ f ∈ S, w f = ∑ f : Fin (m + m) → Fin K, w f := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (m + m) → Fin K))
        (fun f ↦ w f ≠ 0)]
      have h0 : ∑ f ∈ Finset.univ.filter (fun f ↦ ¬(w f ≠ 0)), w f = 0 :=
        Finset.sum_eq_zero fun f hf ↦ not_not.mp (Finset.mem_filter.mp hf).2
      rw [h0, add_zero]
    rw [h1, h2, hws]
  have hu_ex : ∀ i : Fin n, ∃ u : H, ‖u‖ = 1 ∧ (w (eS i).1).1 u = u := fun i ↦ by
    have hne : w (eS i).1 ≠ 0 := (Finset.mem_filter.mp (eS i).2).2
    obtain ⟨v, hv⟩ : ∃ v : H, (w (eS i).1).1 v ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (Subtype.ext (ContinuousLinearMap.ext hall))
    let u : H := ((‖(w (eS i).1).1 v‖⁻¹ : ℝ) : ℂ) • (w (eS i).1).1 v
    refine ⟨u, ?_, ?_⟩
    · dsimp only [u]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    · dsimp only [u]
      rw [map_smul]
      congr 1
      have hid := congrArg (fun a : M ↦ a.1 v) (hwc (eS i).1).isStarProjection.isIdempotentElem.eq
      exact hid
  choose u hu_norm hu_fix using hu_ex
  let φ : M →CP CStarMatrix (Fin n) (Fin n) ℂ := abelianCPMapPhi M u
  let ψ : CStarMatrix (Fin n) (Fin n) ℂ →CP M :=
    abelianCPMapPsi (fun i ↦ w (eS i).1) (fun i ↦ (hwc (eS i).1).isStarProjection)
  have hφ_1 : φ 1 = 1 := by
    ext i j
    change (if i = j then ⟪u i, (1 : H →L[ℂ] H) (u i)⟫_ℂ else 0) =
      (1 : CStarMatrix (Fin n) (Fin n) ℂ) i j
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, hu_norm i]
    norm_num [CStarMatrix.one_apply]
  have hψ_1 : ψ 1 = 1 := by
    change ∑ i : Fin n, (1 : CStarMatrix (Fin n) (Fin n) ℂ) i i • w (eS i).1 = 1
    simpa [CStarMatrix.one_apply] using hw_sum_S
  have hφ_c : φ.IsContractive := by
    rw [CompletelyPositiveMap.isContractive_iff_norm_map_one_le, hφ_1]
    have hsq : ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ *
        ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ =
        ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ := by
      calc ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ *
            ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖
          = ‖star (1 : CStarMatrix (Fin n) (Fin n) ℂ) * 1‖ :=
            (CStarRing.norm_star_mul_self).symm
        _ = ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ := by simp
    nlinarith [norm_nonneg (1 : CStarMatrix (Fin n) (Fin n) ℂ)]
  have hψ_c : ψ.IsContractive := by
    rw [CompletelyPositiveMap.isContractive_iff_norm_map_one_le, hψ_1]
    exact norm_one.le
  have hzl_norm (l : Fin (m + m)) : ‖ψ (φ (z l)) - z l‖ ≤ 2 / (K : ℝ) :=
    abelianCP_coord_norm hK_pos z q hql hqu w hwc (fun _ _ hne ↦ hwo _ _ hne) hws hwm
      (fun f ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ f)))
      eS hw_sum_S u hu_norm hu_fix l
  refine ⟨n, φ, ψ, hφ_c, hψ_c, hφ_1, hψ_1, fun x hx v hv ↦ ?_⟩
  let j : Fin m := eF.symm ⟨x, hx⟩
  have hx_eq : x = (eF j).1 := by simp [j]
  have hdecomp : (eF j).1 = ((2 * cR j : ℝ) : ℂ) • zR j +
      (((2 * cI j : ℝ) : ℂ) * Complex.I) • zI j +
      (-((cR j : ℂ) + Complex.I * (cI j : ℂ))) • (1 : M) := by
    have hR_eq : hR j = ((2 * cR j : ℝ) : ℂ) • zR j - (cR j : ℂ) • (1 : M) := by
      dsimp only [zR]
      rw [smul_smul]
      have hne : ((2 * cR j : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (by positivity : 0 < 2 * cR j).ne'
      have hmul1 : ((2 * cR j : ℝ) : ℂ) * (((2 * cR j)⁻¹ : ℝ) : ℂ) = 1 := by
        exact_mod_cast mul_inv_cancel₀ (by positivity : 0 < 2 * cR j).ne'
      rw [hmul1, one_smul, add_sub_cancel_right]
    have hI_eq : hI j = ((2 * cI j : ℝ) : ℂ) • zI j - (cI j : ℂ) • (1 : M) := by
      dsimp only [zI]
      rw [smul_smul]
      have hmul1 : ((2 * cI j : ℝ) : ℂ) * (((2 * cI j)⁻¹ : ℝ) : ℂ) = 1 := by
        exact_mod_cast mul_inv_cancel₀ (by positivity : 0 < 2 * cI j).ne'
      rw [hmul1, one_smul, add_sub_cancel_right]
    have hRI : (eF j).1 = hR j + Complex.I • hI j := by
      dsimp only [hR, hI]
      rw [smul_smul, show Complex.I * -(Complex.I / 2) = 1 / 2 by
        calc Complex.I * -(Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
          _ = -(-1) / 2 := by rw [Complex.I_mul_I]
          _ = 1 / 2 := by ring]
      module
    calc (eF j).1
        = hR j + Complex.I • hI j := hRI
      _ = (((2 * cR j : ℝ) : ℂ) • zR j - (cR j : ℂ) • (1 : M)) +
            Complex.I • (((2 * cI j : ℝ) : ℂ) • zI j - (cI j : ℂ) • (1 : M)) := by
          rw [hR_eq, hI_eq]
      _ = ((2 * cR j : ℝ) : ℂ) • zR j +
            (((2 * cI j : ℝ) : ℂ) * Complex.I) • zI j +
            (-((cR j : ℂ) + Complex.I * (cI j : ℂ))) • (1 : M) := by
          module
  have hψφ_1 : ψ (φ 1) = 1 := by rw [hφ_1, hψ_1]
  have hdiff_op : ψ (φ x) - x =
      ((2 * cR j : ℝ) : ℂ) • (ψ (φ (zR j)) - zR j) +
      (((2 * cI j : ℝ) : ℂ) * Complex.I) • (ψ (φ (zI j)) - zI j) := by
    rw [hx_eq, hdecomp]
    simp only [map_add, map_smul, hψφ_1, smul_sub]
    abel
  have hzR_eq : zR j = z (Fin.castAdd m j) := (Fin.append_left zR zI j).symm
  have hzI_eq : zI j = z (Fin.natAdd m j) := (Fin.append_right zR zI j).symm
  have hnorm_op : ‖ψ (φ x) - x‖ ≤ (2 * cR j + 2 * cI j) * (2 / (K : ℝ)) := by
    rw [hdiff_op]
    have h1 : ‖((2 * cR j : ℝ) : ℂ) • (ψ (φ (zR j)) - zR j)‖ ≤
        (2 * cR j) * (2 / (K : ℝ)) := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hzR_eq ▸ hzl_norm (Fin.castAdd m j)) (by positivity)
    have h2 : ‖(((2 * cI j : ℝ) : ℂ) * Complex.I) • (ψ (φ (zI j)) - zI j)‖ ≤
        (2 * cI j) * (2 / (K : ℝ)) := by
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_I, mul_one]
      exact mul_le_mul_of_nonneg_left (hzI_eq ▸ hzl_norm (Fin.natAdd m j)) (by positivity)
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hsum_le_B : 2 * cR j + 2 * cI j ≤ B := by
    have := Finset.single_le_sum (f := fun j' : Fin m ↦ 2 * cR j' + 2 * cI j')
      (fun j' _ ↦ by linarith [hcR_pos j', hcI_pos j']) (Finset.mem_univ j)
    dsimp only [B]; linarith
  have hv_le_MV : ‖v‖ ≤ MV := by
    have := Finset.single_le_sum (f := fun v' : H ↦ ‖v'‖) (fun _ _ ↦ norm_nonneg _) hv
    dsimp only [MV]; linarith
  calc ‖(ψ (φ x) - x : M).1 v‖
      ≤ ‖ψ (φ x) - x‖ * ‖v‖ := (ψ (φ x) - x).1.le_opNorm v
    _ ≤ ((2 * cR j + 2 * cI j) * (2 / (K : ℝ))) * MV :=
        mul_le_mul hnorm_op hv_le_MV (norm_nonneg _) (by positivity)
    _ ≤ (B * (2 / (K : ℝ))) * MV :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum_le_B (by positivity))
          hMV_pos.le
    _ = 2 * B * MV / K := by ring
    _ < δ := hK_bd

end AbelianStrongCPAP

end VonNeumannAlgebra

