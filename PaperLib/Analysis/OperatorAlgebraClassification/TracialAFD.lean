/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.TracialExhaustion
public import PaperLib.Analysis.OperatorAlgebraClassification.TypeIAFD

import PaperLib.Analysis.OperatorAlgebraClassification.MatrixEmbedding
import PaperLib.Analysis.OperatorAlgebraClassification.StandardGNS
import PaperLib.Analysis.OperatorAlgebraClassification.StandardHypertrace
import PaperLib.Analysis.OperatorAlgebraClassification.TracialSlice
import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIInftyPartition.CantorBernstein
import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIInftyPartition.ColumnPartition

/-!
# Tracial GNS Separability and Matrix Sum Stages

This module provides infrastructure for approximating tracial von Neumann algebras by finite direct
sums of matrix subalgebras in the GNS representation:
* `VonNeumannAlgebra.separableSpace_gns_of_isUltraweakNormLimit`: separability of the GNS space for
  an ultraweak-norm-limit positive linear functional on a von Neumann algebra on a separable
  Hilbert space.
* `VonNeumannAlgebra.gnsRangeVNAOfUw` and `VonNeumannAlgebra.gnsRangeEquivOfUw`: the GNS range von
  Neumann algebra and its canonical `*`-isomorphism for a faithful ultraweak-norm-limit tracial
  state.
* `VonNeumannAlgebra.MatrixSumStage`: finite direct sums of matrix subalgebras, their
  finite-dimensional GNS subalgebras (`VonNeumannAlgebra.finiteDimensional_stage_subalg`),
  commutant equality for GNS-dense sequences
  (`VonNeumannAlgebra.commutant_matrixSum_eq_commutant_rep`), and central-slice carving
  (`VonNeumannAlgebra.MatrixSumStage.exists_central_slice_carving`).
-/

@[expose] public section

open scoped ComplexOrder ENNReal InnerProductSpace Matrix Topology
open Filter Metric TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section TracialGNS

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {M : VonNeumannAlgebra H}

omit [CompleteSpace K] in
private lemma separableSpace_of_dense_gns_ul [SeparableSpace H] {τ : M →ₚ[ℂ] ℂ}
    (ι : M →L[ℂ] K) (hnorm_sq : ∀ a : M, ‖ι a‖ ^ 2 = (τ (star a * a)).re)
    (hdense : DenseRange ι) (huw : IsUltraweakNormLimit τ) :
    SeparableSpace K := by
  choose Nn vn wn hηn using fun n : ℕ ↦ huw ((n + 1 : ℝ)⁻¹) (by positivity)
  let ι_idx := Σ n : ℕ, Fin (Nn n)
  let Φ : M → (ι_idx → H × H) := fun x p ↦
    ((x : H →L[ℂ] H) (vn p.1 p.2), (x : H →L[ℂ] H) (wn p.1 p.2))
  have hball_sep : ∀ k : ℕ, ∃ C : Set M, C.Countable ∧
      ∀ x : M, ‖x‖ ≤ k → ∀ ε : ℝ, 0 < ε →
        ∃ y ∈ C, ‖ι y - ι x‖ < ε := fun k ↦ by
    let Mk : Set M := {x : M | ‖x‖ ≤ k}
    let Sk : Set (ι_idx → H × H) := Φ '' Mk
    have : SecondCountableTopology (ι_idx → H × H) := inferInstance
    have : SeparableSpace Sk := inferInstance
    obtain ⟨Ds, hDs_cnt, hDs_dense⟩ := exists_countable_dense Sk
    have : Countable Ds := hDs_cnt.to_subtype
    choose pre hpre_mem hpre_eq using fun z : Ds ↦ z.1.2
    refine ⟨Set.range pre, Set.countable_range pre, fun x hx ε hε ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ((2 * (k : ℝ)) ^ 2 / (ε ^ 2 / 2))
    have hn_err : ((n + 1 : ℝ)⁻¹) * (2 * (k : ℝ)) ^ 2 < ε ^ 2 / 2 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [inv_mul_lt_iff₀ hn_pos]
      have h1 : (2 * (k : ℝ)) ^ 2 < (ε ^ 2 / 2) * (n : ℝ) := by
        have := (div_lt_iff₀ (by positivity : 0 < ε ^ 2 / 2)).mp hn
        linarith
      nlinarith [sq_nonneg ε]
    set δ : ℝ := Real.sqrt ((ε ^ 2 / 2) / ((Nn n : ℝ) + 1))
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    let U : Set (ι_idx → H × H) :=
      Set.pi (Finset.image (fun j : Fin (Nn n) ↦ (⟨n, j⟩ : ι_idx)) Finset.univ : Set ι_idx)
        (fun p ↦ Metric.ball ((Φ x p).1) δ ×ˢ Metric.ball ((Φ x p).2) δ)
    have hU_open : IsOpen U :=
      isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ Metric.isOpen_ball.prod Metric.isOpen_ball
    have hU_mem : Φ x ∈ U := fun p _ ↦
      ⟨Metric.mem_ball_self hδ_pos, Metric.mem_ball_self hδ_pos⟩
    have hU_sub : IsOpen ((Subtype.val : Sk → ι_idx → H × H) ⁻¹' U) :=
      hU_open.preimage continuous_subtype_val
    have hU_nonempty : ((Subtype.val : Sk → ι_idx → H × H) ⁻¹' U).Nonempty :=
      ⟨⟨Φ x, ⟨x, hx, rfl⟩⟩, hU_mem⟩
    obtain ⟨z, hzU, hzD⟩ := hDs_dense.inter_open_nonempty _ hU_sub hU_nonempty
    let y : M := pre ⟨z, hzD⟩
    have hyMk : y ∈ Mk := hpre_mem ⟨z, hzD⟩
    have hyΦ : Φ y = z.1 := hpre_eq ⟨z, hzD⟩
    refine ⟨y, ⟨⟨z, hzD⟩, rfl⟩, ?_⟩
    have hdiff_norm : ‖y - x‖ ≤ 2 * (k : ℝ) := by
      calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
        _ ≤ (k : ℝ) + (k : ℝ) := add_le_add hyMk hx
        _ = 2 * (k : ℝ) := by ring
    have hsq : ‖ι y - ι x‖ ^ 2 < ε ^ 2 := by
      rw [← map_sub, hnorm_sq]
      set d : M := y - x
      have hvec_le : ∀ j : Fin (Nn n),
          (⟪vn n j, ((star d * d : M) : H →L[ℂ] H) (wn n j)⟫_ℂ).re ≤
            ‖(d : H →L[ℂ] H) (vn n j)‖ * ‖(d : H →L[ℂ] H) (wn n j)‖ := fun j ↦ by
        have h1 : ⟪vn n j, ((star d * d : M) : H →L[ℂ] H) (wn n j)⟫_ℂ =
            ⟪(d : H →L[ℂ] H) (vn n j), (d : H →L[ℂ] H) (wn n j)⟫_ℂ := by
          change ⟪vn n j, (star (d : H →L[ℂ] H) * (d : H →L[ℂ] H)) (wn n j)⟫_ℂ = _
          rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right]
        rw [h1]
        exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      have hap := hηn n (star d * d)
      have hre_le : (τ (star d * d)).re ≤
          (∑ j : Fin (Nn n), ‖(d : H →L[ℂ] H) (vn n j)‖ * ‖(d : H →L[ℂ] H) (wn n j)‖) +
            ((n + 1 : ℝ)⁻¹) * ‖star d * d‖ := by
        have hre1 : (τ (star d * d) -
            ∑ j : Fin (Nn n),
              ⟪vn n j, ((star d * d : M) : H →L[ℂ] H) (wn n j)⟫_ℂ).re ≤
              ((n + 1 : ℝ)⁻¹) * ‖star d * d‖ :=
          (Complex.re_le_norm _).trans hap
        rw [Complex.sub_re, Complex.re_sum] at hre1
        have hsum_le : ∑ j : Fin (Nn n),
            (⟪vn n j, ((star d * d : M) : H →L[ℂ] H) (wn n j)⟫_ℂ).re ≤
            ∑ j : Fin (Nn n), ‖(d : H →L[ℂ] H) (vn n j)‖ * ‖(d : H →L[ℂ] H) (wn n j)‖ :=
          Finset.sum_le_sum fun j _ ↦ hvec_le j
        linarith
      have hsum_lt :
          ∑ j : Fin (Nn n), ‖(d : H →L[ℂ] H) (vn n j)‖ * ‖(d : H →L[ℂ] H) (wn n j)‖ <
            ε ^ 2 / 2 := by
        have hterm : ∀ j : Fin (Nn n),
            ‖(d : H →L[ℂ] H) (vn n j)‖ * ‖(d : H →L[ℂ] H) (wn n j)‖ < δ ^ 2 := fun j ↦ by
          have hmem : (⟨n, j⟩ : ι_idx) ∈
              (Finset.image (fun j : Fin (Nn n) ↦ (⟨n, j⟩ : ι_idx)) Finset.univ :
                Set ι_idx) := by simp
          have hball := hzU ⟨n, j⟩ hmem
          rw [← hyΦ] at hball
          rw [Set.mem_prod, Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm] at hball
          have hsub1 : (Φ y ⟨n, j⟩).1 - (Φ x ⟨n, j⟩).1 = (d : H →L[ℂ] H) (vn n j) := by
            change (y : H →L[ℂ] H) (vn n j) - (x : H →L[ℂ] H) (vn n j) =
              ((y : H →L[ℂ] H) - (x : H →L[ℂ] H)) (vn n j)
            rw [sub_apply]
          have hsub2 : (Φ y ⟨n, j⟩).2 - (Φ x ⟨n, j⟩).2 = (d : H →L[ℂ] H) (wn n j) := by
            change (y : H →L[ℂ] H) (wn n j) - (x : H →L[ℂ] H) (wn n j) =
              ((y : H →L[ℂ] H) - (x : H →L[ℂ] H)) (wn n j)
            rw [sub_apply]
          rw [hsub1, hsub2] at hball
          calc ‖(d : H →L[ℂ] H) (vn n j)‖ * ‖(d : H →L[ℂ] H) (wn n j)‖
              < δ * δ := mul_lt_mul'' hball.1 hball.2 (norm_nonneg _) (norm_nonneg _)
            _ = δ ^ 2 := (sq δ).symm
        calc ∑ j : Fin (Nn n), ‖(d : H →L[ℂ] H) (vn n j)‖ * ‖(d : H →L[ℂ] H) (wn n j)‖
            ≤ ∑ _j : Fin (Nn n), δ ^ 2 := Finset.sum_le_sum fun j _ ↦ (hterm j).le
          _ = (Nn n : ℝ) * δ ^ 2 := by simp
          _ = (Nn n : ℝ) * ((ε ^ 2 / 2) / ((Nn n : ℝ) + 1)) := by
              rw [Real.sq_sqrt (by positivity)]
          _ < ((Nn n : ℝ) + 1) * ((ε ^ 2 / 2) / ((Nn n : ℝ) + 1)) :=
              mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ = ε ^ 2 / 2 := by field_simp
      have hnorm_d : ‖star d * d‖ ≤ (2 * (k : ℝ)) ^ 2 := by
        rw [CStarRing.norm_star_mul_self, ← sq]
        exact pow_le_pow_left₀ (norm_nonneg d) hdiff_norm 2
      have herr_lt : ((n + 1 : ℝ)⁻¹) * ‖star d * d‖ < ε ^ 2 / 2 :=
        (mul_le_mul_of_nonneg_left hnorm_d (by positivity)).trans_lt hn_err
      linarith
    nlinarith [norm_nonneg (ι y - ι x)]
  choose Ck hCk_cnt hCk_dense using hball_sep
  refine ⟨⟨⋃ k : ℕ, ι '' Ck k,
    Set.countable_iUnion fun k ↦ (hCk_cnt k).image _, ?_⟩⟩
  rw [Metric.dense_iff]
  intro w ε hε
  obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp hdense w (ε / 2) (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
  obtain ⟨y, hyC, hy⟩ := hCk_dense k x hk (ε / 2) (by linarith)
  refine ⟨ι y, ?_, Set.mem_iUnion.mpr ⟨k, ⟨y, hyC, rfl⟩⟩⟩
  rw [Metric.mem_ball]
  calc dist (ι y) w ≤ dist (ι y) (ι x) + dist (ι x) w := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by rwa [dist_eq_norm]) (by rwa [dist_comm])
    _ = ε := add_halves ε

/-- If `H` is separable and `τ : M →ₚ[ℂ] ℂ` is ultraweak-norm-approximable, then `τ.GNS` is
separable. -/
theorem separableSpace_gns_of_isUltraweakNormLimit [SeparableSpace H] {τ : M →ₚ[ℂ] ℂ}
    (huw : IsUltraweakNormLimit τ) : SeparableSpace τ.GNS :=
  separableSpace_of_dense_gns_ul τ.toGNS (norm_toGNS_sq_eq_re τ) τ.denseRange_toGNS huw

end TracialGNS

section MatrixSumStages

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

lemma gnsRange_cc_of_uw {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hfaith : τ.IsFaithful) (huw : IsUltraweakNormLimit τ) :
    ((τ.gnsStarAlgHom.range : StarSubalgebra ℂ (τ.GNS →L[ℂ] τ.GNS)) :
        Set (τ.GNS →L[ℂ] τ.GNS)).centralizer.centralizer =
      (τ.gnsStarAlgHom.range : Set (τ.GNS →L[ℂ] τ.GNS)) :=
  leftRep_double_commutant hτ hfaith huw τ.gnsStarAlgHom τ.gnsVector
    τ.inner_gnsStarAlgHom_gnsVector
    (by
      rw [show (fun a : M ↦ τ.gnsStarAlgHom a τ.gnsVector) = fun a : M ↦ τ.toGNS a from
        funext (gnsStarAlgHom_apply_gnsVector τ)]
      exact τ.denseRange_toGNS)

/-- GNS range von Neumann algebra for an ultraweakly continuous faithful tracial state. -/
noncomputable def gnsRangeVNAOfUw {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hfaith : τ.IsFaithful) (huw : IsUltraweakNormLimit τ) :
    VonNeumannAlgebra τ.GNS where
  toStarSubalgebra := τ.gnsStarAlgHom.range
  centralizer_centralizer' := gnsRange_cc_of_uw hτ hfaith huw

/-- Canonical $*$-isomorphism onto `gnsRangeVNAOfUw`. -/
noncomputable def gnsRangeEquivOfUw {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hfaith : τ.IsFaithful) (huw : IsUltraweakNormLimit τ) :
    M ≃⋆ₐ[ℂ] gnsRangeVNAOfUw hτ hfaith huw :=
  StarAlgEquiv.ofBijective
    ({ toFun := fun a ↦ ⟨τ.gnsStarAlgHom a, ⟨a, rfl⟩⟩
       map_one' := Subtype.ext (map_one τ.gnsStarAlgHom)
       map_mul' := fun a b ↦ Subtype.ext (map_mul τ.gnsStarAlgHom a b)
       map_zero' := Subtype.ext (map_zero τ.gnsStarAlgHom)
       map_add' := fun a b ↦ Subtype.ext (map_add τ.gnsStarAlgHom a b)
       commutes' := fun c ↦ Subtype.ext (τ.gnsStarAlgHom.commutes c)
       map_star' := fun a ↦ Subtype.ext (map_star τ.gnsStarAlgHom a) } :
      M →⋆ₐ[ℂ] gnsRangeVNAOfUw hτ hfaith huw)
    ⟨fun _ _ h ↦ gnsStarAlgHom_injective hfaith (congrArg Subtype.val h),
     fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩

/-- Finite direct sum of matrix subalgebras inside `M` with positive trace on diagonal units. -/
structure MatrixSumStage (M : VonNeumannAlgebra H) (τ : M →ₚ[ℂ] ℂ) where
  /-- Number of matrix blocks. -/ L : ℕ
  /-- Size of each matrix block. -/ k : Fin L → ℕ
  /-- Matrix units in `M`. -/ e : (l : Fin L) → Fin (k l) → Fin (k l) → M
  hk : ∀ l, 0 < k l
  he_star : ∀ l r s, star (e l r s) = e l s r
  he_mul : ∀ l r s t w, e l r s * e l t w = if s = t then e l r w else 0
  he_orth : ∀ l₁ l₂, l₁ ≠ l₂ → ∀ r s t w, e l₁ r s * e l₂ t w = 0
  he_sum : ∑ l : Fin L, ∑ r : Fin (k l), e l r r = 1
  hdiag_pos : ∀ l r, 0 < (τ (e l r r)).re

/-- Evaluation of matrix coefficients against a `MatrixSumStage`. -/
noncomputable def MatrixSumStage.eval {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ)
    (c : (l : Fin S.L) → Fin (S.k l) → Fin (S.k l) → ℂ) : M :=
  ∑ l : Fin S.L, ∑ r : Fin (S.k l), ∑ s : Fin (S.k l), c l r s • S.e l r s

theorem MatrixSumStage.eval_def {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ)
    (c : (l : Fin S.L) → Fin (S.k l) → Fin (S.k l) → ℂ) :
    S.eval c = ∑ l : Fin S.L, ∑ r : Fin (S.k l), ∑ s : Fin (S.k l), c l r s • S.e l r s := rfl

@[simp] lemma MatrixSumStage.eval_zero {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ) :
    S.eval (fun _ _ _ ↦ 0) = 0 := by
  simp [MatrixSumStage.eval]

lemma MatrixSumStage.eval_add {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ)
    (c d : (l : Fin S.L) → Fin (S.k l) → Fin (S.k l) → ℂ) :
    S.eval (fun l r s ↦ c l r s + d l r s) = S.eval c + S.eval d := by
  simp only [MatrixSumStage.eval, add_smul, Finset.sum_add_distrib]

lemma MatrixSumStage.eval_smul {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ)
    (α : ℂ) (c : (l : Fin S.L) → Fin (S.k l) → Fin (S.k l) → ℂ) :
    S.eval (fun l r s ↦ α * c l r s) = α • S.eval c := by
  simp only [MatrixSumStage.eval, mul_smul, Finset.smul_sum]

lemma MatrixSumStage.eval_one {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ) :
    S.eval (fun _ r s ↦ if r = s then 1 else 0) = 1 := by
  dsimp only [MatrixSumStage.eval]
  calc ∑ l : Fin S.L, ∑ r : Fin (S.k l), ∑ s : Fin (S.k l),
          (if r = s then (1 : ℂ) else 0) • S.e l r s
      = ∑ l : Fin S.L, ∑ r : Fin (S.k l), S.e l r r := by
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_eq_single r]
          · simp
          · intro s _ hsr; simp [Ne.symm hsr]
          · intro hr; exact absurd (Finset.mem_univ r) hr
    _ = 1 := S.he_sum

lemma MatrixSumStage.eval_star {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ)
    (c : (l : Fin S.L) → Fin (S.k l) → Fin (S.k l) → ℂ) :
    star (S.eval c) = S.eval (fun l r s ↦ star (c l s r)) := by
  dsimp only [MatrixSumStage.eval]
  simp only [star_sum, star_smul, S.he_star]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm

lemma MatrixSumStage.eval_mul {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ)
    (c d : (l : Fin S.L) → Fin (S.k l) → Fin (S.k l) → ℂ) :
    S.eval c * S.eval d =
      S.eval (fun l r w ↦ ∑ s : Fin (S.k l), c l r s * d l s w) := by
  dsimp only [MatrixSumStage.eval]
  rw [Finset.sum_mul]
  calc ∑ l₁ : Fin S.L, (∑ r : Fin (S.k l₁), ∑ s : Fin (S.k l₁), c l₁ r s • S.e l₁ r s) *
          ∑ l₂ : Fin S.L, ∑ t : Fin (S.k l₂), ∑ w : Fin (S.k l₂), d l₂ t w • S.e l₂ t w
      = ∑ l : Fin S.L,
          (∑ r : Fin (S.k l), ∑ s : Fin (S.k l), c l r s • S.e l r s) *
          (∑ t : Fin (S.k l), ∑ w : Fin (S.k l), d l t w • S.e l t w) := by
          refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_eq_single l₁]
          · intro l₂ _ hl
            simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
              S.he_orth l₁ l₂ hl.symm, smul_zero, Finset.sum_const_zero]
          · intro hl; exact absurd (Finset.mem_univ l₁) hl
    _ = ∑ l : Fin S.L, ∑ r : Fin (S.k l), ∑ w : Fin (S.k l),
          (∑ s : Fin (S.k l), c l r s * d l s w) • S.e l r w := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          calc (∑ r : Fin (S.k l), ∑ s : Fin (S.k l), c l r s • S.e l r s) *
                  ∑ t : Fin (S.k l), ∑ w : Fin (S.k l), d l t w • S.e l t w
              = ∑ r : Fin (S.k l), ∑ s : Fin (S.k l), ∑ t : Fin (S.k l), ∑ w : Fin (S.k l),
                  (c l r s * d l t w) • (S.e l r s * S.e l t w) := by
                  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
            _ = ∑ r : Fin (S.k l), ∑ s : Fin (S.k l), ∑ w : Fin (S.k l),
                  (c l r s * d l s w) • S.e l r w := by
                  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
                  rw [Finset.sum_eq_single s]
                  · refine Finset.sum_congr rfl fun w _ ↦ ?_
                    rw [S.he_mul l r s s w]; simp
                  · intro t _ hts
                    simp [S.he_mul l r s t _, hts.symm]
                  · intro hs; exact absurd (Finset.mem_univ s) hs
            _ = ∑ r : Fin (S.k l), ∑ w : Fin (S.k l),
                  (∑ s : Fin (S.k l), c l r s * d l s w) • S.e l r w := by
                  refine Finset.sum_congr rfl fun r _ ↦ ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun w _ ↦ ?_
                  rw [Finset.sum_smul]

/-- Finite-dimensional GNS image $*$-subalgebra generated by `S`. -/
noncomputable def MatrixSumStage.subalg {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ) :
    StarSubalgebra ℂ (τ.GNS →L[ℂ] τ.GNS) where
  carrier := { T | ∃ c, τ.gnsStarAlgHom (S.eval c) = T }
  mul_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨fun l r w ↦ ∑ s : Fin (S.k l), c l r s * d l s w,
      (congrArg τ.gnsStarAlgHom (S.eval_mul c d).symm).trans
        (map_mul τ.gnsStarAlgHom (S.eval c) (S.eval d))⟩
  one_mem' := ⟨fun _ r s ↦ if r = s then 1 else 0,
    (congrArg τ.gnsStarAlgHom S.eval_one).trans (map_one τ.gnsStarAlgHom)⟩
  add_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨fun l r s ↦ c l r s + d l r s,
      (congrArg τ.gnsStarAlgHom (S.eval_add c d)).trans
        (map_add τ.gnsStarAlgHom (S.eval c) (S.eval d))⟩
  zero_mem' := ⟨fun _ _ _ ↦ 0,
    (congrArg τ.gnsStarAlgHom S.eval_zero).trans (map_zero τ.gnsStarAlgHom)⟩
  algebraMap_mem' := fun α ↦ ⟨fun _ r s ↦ α * (if r = s then 1 else 0), by
    have h1 : S.eval (fun _ r s ↦ α * (if r = s then (1 : ℂ) else 0)) = α • (1 : M) :=
      (S.eval_smul α (fun _ r s ↦ if r = s then (1 : ℂ) else 0)).trans
        (congrArg (fun x : M ↦ α • x) S.eval_one)
    exact (congrArg τ.gnsStarAlgHom h1).trans
      ((map_smul τ.gnsStarAlgHom α (1 : M)).trans
        ((congrArg (fun T : τ.GNS →L[ℂ] τ.GNS ↦ α • T) (map_one τ.gnsStarAlgHom)).trans
          (Algebra.algebraMap_eq_smul_one α).symm))⟩
  star_mem' := by
    rintro _ ⟨c, rfl⟩
    exact ⟨fun l r s ↦ star (c l s r),
      (congrArg τ.gnsStarAlgHom (S.eval_star c).symm).trans
        (map_star τ.gnsStarAlgHom (S.eval c))⟩

private lemma finiteDimensional_range_matrixSum
    {A : Type*} [CStarAlgebra A]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K))
    (L : ℕ) (k : Fin L → ℕ) (e : (l : Fin L) → Fin (k l) → Fin (k l) → A)
    (subA : StarSubalgebra ℂ (K →L[ℂ] K))
    (hsub : ∀ T ∈ subA, ∃ c : (l : Fin L) → Fin (k l) → Fin (k l) → ℂ,
      π (∑ l : Fin L, ∑ r : Fin (k l), ∑ s : Fin (k l), c l r s • e l r s) = T) :
    FiniteDimensional ℂ subA := by
  let I := Σ l : Fin L, Fin (k l) × Fin (k l)
  let G : Set (K →L[ℂ] K) := Set.range (fun p : I ↦ π (e p.1 p.2.1 p.2.2))
  have _ : FiniteDimensional ℂ (Submodule.span ℂ G) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine Submodule.finiteDimensional_of_le
    (show subA.toSubalgebra.toSubmodule ≤ Submodule.span ℂ G from ?_)
  intro T hT
  obtain ⟨c, rfl⟩ := hsub T hT
  simp only [map_sum, map_smul]
  refine Submodule.sum_mem _ fun l _ ↦ Submodule.sum_mem _ fun r _ ↦
    Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨⟨l, r, s⟩, rfl⟩

lemma finiteDimensional_stage_subalg {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ) :
    FiniteDimensional ℂ S.subalg :=
  finiteDimensional_range_matrixSum τ.gnsStarAlgHom S.L S.k S.e S.subalg
    (fun _ ⟨c, hc⟩ ↦ ⟨c, hc⟩)

private lemma MatrixSumStage.blockProj_isProj {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ)
    (l : Fin S.L) : IsStarProjection (∑ r : Fin (S.k l), S.e l r r) :=
  isStarProjection_finset_sum Finset.univ (fun r ↦ S.e l r r)
    (fun r _ ↦ ⟨by rw [IsIdempotentElem, S.he_mul]; simp, S.he_star l r r⟩)
    (fun r _ s _ hrs ↦ by rw [S.he_mul]; simp [hrs])

private lemma MatrixSumStage.blockProj_pos {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ)
    (l : Fin S.L) : 0 < (τ (∑ r : Fin (S.k l), S.e l r r)).re := by
  rw [map_sum, Complex.re_sum]
  exact Finset.sum_pos (fun r _ ↦ S.hdiag_pos l r) ⟨⟨0, S.hk l⟩, Finset.mem_univ _⟩

private lemma MatrixSumStage.blockProj_mul_e {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ)
    (l : Fin S.L) (r s : Fin (S.k l)) :
    (∑ t : Fin (S.k l), S.e l t t) * S.e l r s = S.e l r s ∧
    S.e l r s * (∑ t : Fin (S.k l), S.e l t t) = S.e l r s := by
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_mul, Finset.sum_eq_single r]
    · rw [S.he_mul]; simp
    · intro t _ htr; rw [S.he_mul]; simp [htr]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  · rw [Finset.mul_sum, Finset.sum_eq_single s]
    · rw [S.he_mul]; simp
    · intro t _ hts; rw [S.he_mul]; simp [hts.symm]
    · intro hs; exact absurd (Finset.mem_univ s) hs

private noncomputable def MatrixSumStage.condExp {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ)
    (_hτ : τ.IsTracialState) (a : M) : M :=
  S.eval (fun l r s ↦
    ((τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩)).re : ℂ)⁻¹ * τ (S.e l s r * a))

private lemma MatrixSumStage.diag_trace_eq {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ)
    (hτ : τ.IsTracialState) (l : Fin S.L) (r : Fin (S.k l)) :
    τ (S.e l r r) = τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩) := by
  calc τ (S.e l r r)
      = τ (S.e l r ⟨0, S.hk l⟩ * S.e l ⟨0, S.hk l⟩ r) := by rw [S.he_mul]; simp
    _ = τ (S.e l ⟨0, S.hk l⟩ r * S.e l r ⟨0, S.hk l⟩) := hτ.map_mul_comm _ _
    _ = τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩) := by rw [S.he_mul]; simp

private lemma corner_condExp_norm_le {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {k : ℕ} (hk : 0 < k) (e : Fin k → Fin k → M)
    (he_star : ∀ r s, star (e r s) = e s r)
    (he_mul : ∀ r s t w, e r s * e t w = if s = t then e r w else 0)
    (hdiag_pos : ∀ r, 0 < (τ (e r r)).re)
    (z : M) (hz_proj : IsStarProjection z) (hz_def : z = ∑ r : Fin k, e r r)
    (hm_left : ∀ r s, z * e r s = e r s) (hm_right : ∀ r s, e r s * z = e r s)
    (hdiag_eq : ∀ r, τ (e r r) = τ (e ⟨0, hk⟩ ⟨0, hk⟩))
    (a : M) :
    ‖∑ r : Fin k, ∑ s : Fin k,
      (((τ (e ⟨0, hk⟩ ⟨0, hk⟩)).re : ℂ)⁻¹ * τ (e s r * a)) • e r s‖ ≤ ‖a‖ := by
  have hz' : IsStarProjection z.1 := isStarProjection_coe hz_proj
  have hz_pos : 0 < (τ z).re := by
    rw [hz_def, map_sum, Complex.re_sum]
    exact Finset.sum_pos (fun r _ ↦ hdiag_pos r) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let fl : Fin k → Fin k → cornerVonNeumannAlgebra M z.2 hz' := fun r s ↦
    ⟨compressOp z.1 (e r s).1, compressOp_mem_cornerVonNeumannAlgebra z.2 hz' (e r s).2⟩
  have hι_fl : ∀ r s, cornerEmbed M z.2 hz' (fl r s) = e r s := fun r s ↦ Subtype.ext <| by
    change liftCornerOp z.1 (compressOp z.1 (e r s).1) = (e r s).1
    have h1 : z.1 * (e r s).1 = (e r s).1 := congrArg Subtype.val (hm_left r s)
    have h2 : (e r s).1 * z.1 = (e r s).1 := congrArg Subtype.val (hm_right r s)
    rw [liftCornerOp_compressOp hz', h1, h2]
  have hfl_star : ∀ r s, star (fl r s) = fl s r := fun r s ↦ by
    apply cornerEmbed_injective M z.2 hz'
    rw [map_star (cornerEmbed M z.2 hz'), hι_fl, hι_fl, he_star]
  have hfl_mul : ∀ r s t w, fl r s * fl t w = if s = t then fl r w else 0 := fun r s t w ↦ by
    apply cornerEmbed_injective M z.2 hz'
    rw [map_mul (cornerEmbed M z.2 hz'), hι_fl, hι_fl, he_mul]
    split_ifs with hst
    · exact (hι_fl r w).symm
    · exact (map_zero (cornerEmbed M z.2 hz')).symm
  have hfl_sum : ∑ r : Fin k, fl r r = 1 := by
    apply cornerEmbed_injective M z.2 hz'
    have hsum_e : ∑ r : Fin k, cornerEmbed M z.2 hz' (fl r r) = z := by
      rw [Finset.sum_congr rfl fun r _ ↦ hι_fl r r, hz_def]
    exact (map_sum (cornerEmbed M z.2 hz') (fun r ↦ fl r r) Finset.univ).trans
      (hsum_e.trans (cornerEmbed_one_eq z.2 hz').symm)
  let al : cornerVonNeumannAlgebra M z.2 hz' :=
    ⟨compressOp z.1 a.1, compressOp_mem_cornerVonNeumannAlgebra z.2 hz' a.2⟩
  have hal_norm : ‖al‖ ≤ ‖a‖ := by
    change ‖compressOp z.1 a.1‖ ≤ ‖a.1‖
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a.1) fun ξ ↦ ?_
    change ‖(cornerSubspace z.1).starProjection (a.1 ξ.1)‖ ≤ ‖a.1‖ * ‖ξ‖
    rw [starProjection_cornerSubspace_eq hz']
    have hz1 : ‖z.1‖ ≤ 1 := norm_le_one_of_isStarProjection hz'
    calc ‖z.1 (a.1 ξ.1)‖
        ≤ ‖z.1‖ * ‖a.1 ξ.1‖ := z.1.le_opNorm _
      _ ≤ 1 * (‖a.1‖ * ‖ξ.1‖) := mul_le_mul hz1 (a.1.le_opNorm ξ.1) (norm_nonneg _) zero_le_one
      _ = ‖a.1‖ * ‖ξ‖ := by rw [one_mul]; rfl
  let τl := scaledPullbackState τ (cornerEmbed M z.2 hz') (inv_nonneg.mpr hz_pos.le)
  have hτl : τl.IsTracialState := isTracialState_scaledPullback_corner hτ hz_proj hz_pos
  have hce_norm := (norm_condExpMatrix_le hk hτl hfl_star hfl_mul hfl_sum al).trans hal_norm
  have h0_real : τ (e ⟨0, hk⟩ ⟨0, hk⟩) = ((τ (e ⟨0, hk⟩ ⟨0, hk⟩)).re : ℂ) :=
    Complex.ext rfl (positiveLinearMap_map_proj_nonneg_im_zero τ
      ⟨by rw [IsIdempotentElem, he_mul]; simp, he_star _ _⟩).2
  have hk_inv : ((k : ℕ) : ℂ) * ((τ z).re⁻¹ : ℂ) = ((τ (e ⟨0, hk⟩ ⟨0, hk⟩)).re : ℂ)⁻¹ := by
    have hdiag_τl : ∀ r' : Fin k, τl (fl r' r') = τl (fl ⟨0, hk⟩ ⟨0, hk⟩) := fun r' ↦ by
      change (((τ z).re⁻¹ : ℝ) : ℂ) * τ (cornerEmbed M z.2 hz' (fl r' r')) =
        (((τ z).re⁻¹ : ℝ) : ℂ) * τ (cornerEmbed M z.2 hz' (fl ⟨0, hk⟩ ⟨0, hk⟩))
      rw [hι_fl, hι_fl, hdiag_eq r']
    have hsum_d : ((k : ℕ) : ℂ) * τl (fl ⟨0, hk⟩ ⟨0, hk⟩) = 1 := by
      calc ((k : ℕ) : ℂ) * τl (fl ⟨0, hk⟩ ⟨0, hk⟩)
          = ∑ _r' : Fin k, τl (fl ⟨0, hk⟩ ⟨0, hk⟩) := by
              simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ r' : Fin k, τl (fl r' r') :=
              Finset.sum_congr rfl fun r' _ ↦ (hdiag_τl r').symm
        _ = τl (∑ r' : Fin k, fl r' r') := (map_sum τl (fun r' ↦ fl r' r') Finset.univ).symm
        _ = τl 1 := by rw [hfl_sum]
        _ = 1 := hτl.map_one
    have h1 : τl (fl ⟨0, hk⟩ ⟨0, hk⟩) =
        ((τ z).re⁻¹ : ℂ) * ((τ (e ⟨0, hk⟩ ⟨0, hk⟩)).re : ℂ) := by
      calc τl (fl ⟨0, hk⟩ ⟨0, hk⟩)
          = (((τ z).re⁻¹ : ℝ) : ℂ) * τ (cornerEmbed M z.2 hz' (fl ⟨0, hk⟩ ⟨0, hk⟩)) := rfl
        _ = (((τ z).re⁻¹ : ℝ) : ℂ) * τ (e ⟨0, hk⟩ ⟨0, hk⟩) := by rw [hι_fl]
        _ = ((τ z).re⁻¹ : ℂ) * ((τ (e ⟨0, hk⟩ ⟨0, hk⟩)).re : ℂ) := by
            rw [Complex.ofReal_inv, ← h0_real]
    rw [h1, ← mul_assoc] at hsum_d
    exact eq_inv_of_mul_eq_one_left hsum_d
  have hιal : cornerEmbed M z.2 hz' al = z * a * z := Subtype.ext <| by
    change liftCornerOp z.1 (compressOp z.1 a.1) = z.1 * a.1 * z.1
    exact liftCornerOp_compressOp hz' a.1
  have hτl_apply : ∀ r s, τl (fl s r * al) = ((τ z).re⁻¹ : ℂ) * τ (e s r * a) := fun r s ↦ by
    have hmul_ι : cornerEmbed M z.2 hz' (fl s r * al) = e s r * cornerEmbed M z.2 hz' al := by
      rw [map_mul (cornerEmbed M z.2 hz') (fl s r) al, hι_fl]
    have hmul : e s r * cornerEmbed M z.2 hz' al = (e s r * a) * z := by
      rw [hιal, ← mul_assoc, ← mul_assoc, hm_right s r]
    have hτ_eq : τ (e s r * cornerEmbed M z.2 hz' al) = τ (e s r * a) := by
      calc τ (e s r * cornerEmbed M z.2 hz' al) = τ ((e s r * a) * z) := by rw [hmul]
        _ = τ (z * (e s r * a)) := hτ.map_mul_comm _ _
        _ = τ ((z * e s r) * a) := by rw [mul_assoc]
        _ = τ (e s r * a) := by rw [hm_left s r]
    calc τl (fl s r * al)
        = (((τ z).re⁻¹ : ℝ) : ℂ) * τ (cornerEmbed M z.2 hz' (fl s r * al)) := rfl
      _ = (((τ z).re⁻¹ : ℝ) : ℂ) * τ (e s r * a) := by rw [hmul_ι, hτ_eq]
      _ = ((τ z).re⁻¹ : ℂ) * τ (e s r * a) := by rw [Complex.ofReal_inv]
  have hι_smul : ∀ (α : ℂ) (x : cornerVonNeumannAlgebra M z.2 hz'),
      cornerEmbed M z.2 hz' (α • x) = α • cornerEmbed M z.2 hz' x := fun α x ↦
    Subtype.ext <| ContinuousLinearMap.ext fun ξ ↦ by
      change liftCornerOp z.1 (α • x.1) ξ = (α • liftCornerOp z.1 x.1) ξ
      simp [liftCornerOp_apply]
  have hι_ce : cornerEmbed M z.2 hz' (condExpMatrix fl τl al) =
      ∑ r : Fin k, ∑ s : Fin k,
        (((τ (e ⟨0, hk⟩ ⟨0, hk⟩)).re : ℂ)⁻¹ * τ (e s r * a)) • e r s := by
    change cornerEmbed M z.2 hz' (∑ r : Fin k, ∑ s : Fin k,
      ((k : ℂ) * τl (fl s r * al)) • fl r s) = _
    rw [map_sum (cornerEmbed M z.2 hz')]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_sum (cornerEmbed M z.2 hz')]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hι_smul, hι_fl]
    congr 1
    rw [hτl_apply r s, ← mul_assoc, hk_inv]
  have hι_norm_le : ∀ x : cornerVonNeumannAlgebra M z.2 hz',
      ‖cornerEmbed M z.2 hz' x‖ ≤ ‖x‖ := fun x ↦ by
    change ‖liftCornerOp z.1 x.1‖ ≤ ‖x.1‖
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x.1) fun ξ ↦ ?_
    rw [liftCornerOp_apply]
    have hproj_le : ‖(cornerSubspace z.1).orthogonalProjectionOnto ξ‖ ≤ ‖ξ‖ := by
      change ‖(cornerSubspace z.1).starProjection ξ‖ ≤ ‖ξ‖
      rw [starProjection_cornerSubspace_eq hz']
      calc ‖z.1 ξ‖ ≤ ‖z.1‖ * ‖ξ‖ := z.1.le_opNorm ξ
        _ ≤ 1 * ‖ξ‖ := mul_le_mul_of_nonneg_right (norm_le_one_of_isStarProjection hz')
            (norm_nonneg ξ)
        _ = ‖ξ‖ := one_mul _
    calc ‖(x.1 ((cornerSubspace z.1).orthogonalProjectionOnto ξ) : H)‖
        = ‖x.1 ((cornerSubspace z.1).orthogonalProjectionOnto ξ)‖ := rfl
      _ ≤ ‖x.1‖ * ‖(cornerSubspace z.1).orthogonalProjectionOnto ξ‖ := x.1.le_opNorm _
      _ ≤ ‖x.1‖ * ‖ξ‖ := mul_le_mul_of_nonneg_left hproj_le (norm_nonneg x.1)
  rw [← hι_ce]
  exact (hι_norm_le _).trans hce_norm

private lemma MatrixSumStage.block_condExp_norm_le {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ)
    (hτ : τ.IsTracialState) (a : M) (l : Fin S.L) :
    ‖∑ r : Fin (S.k l), ∑ s : Fin (S.k l),
      (((τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩)).re : ℂ)⁻¹ * τ (S.e l s r * a)) • S.e l r s‖ ≤
      ‖a‖ :=
  corner_condExp_norm_le hτ (S.hk l) (S.e l) (S.he_star l) (S.he_mul l) (S.hdiag_pos l)
    (∑ r : Fin (S.k l), S.e l r r) (S.blockProj_isProj l) rfl
    (fun r s ↦ (S.blockProj_mul_e l r s).1) (fun r s ↦ (S.blockProj_mul_e l r s).2)
    (S.diag_trace_eq hτ l) a

private lemma coe_finset_sum_vna {ι : Type*} (M : VonNeumannAlgebra H) (s : Finset ι)
    (f : ι → M) : ((∑ i ∈ s, f i : M) : H →L[ℂ] H) = ∑ i ∈ s, (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact congrArg (_ + ·) ih

private lemma MatrixSumStage.norm_condExp_le {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ)
    (hτ : τ.IsTracialState) (a : M) :
    ‖S.condExp hτ a‖ ≤ ‖a‖ := by
  let z : Fin S.L → M := fun l ↦ ∑ r : Fin (S.k l), S.e l r r
  have hz_proj : ∀ l, IsStarProjection (z l) := fun l ↦ S.blockProj_isProj l
  have hz_orth : ∀ l₁ l₂, l₁ ≠ l₂ → (z l₁).1 * (z l₂).1 = 0 := fun l₁ l₂ hne ↦ by
    change (z l₁ * z l₂).1 = 0
    rw [show z l₁ * z l₂ = 0 from by
      dsimp only [z]
      simp_rw [Finset.sum_mul, Finset.mul_sum, S.he_orth l₁ l₂ hne, Finset.sum_const_zero]]
    rfl
  have hz_sum : ∑ l : Fin S.L, (z l).1 = 1 := by
    change ∑ l : Fin S.L, (z l).1 = (1 : M).1
    rw [← coe_finset_sum_vna M Finset.univ z]
    exact congrArg Subtype.val S.he_sum
  let B : Fin S.L → M := fun l ↦
    ∑ r : Fin (S.k l), ∑ s : Fin (S.k l),
      (((τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩)).re : ℂ)⁻¹ * τ (S.e l s r * a)) • S.e l r s
  have hblock_norm : ∀ l : Fin S.L, ‖B l‖ ≤ ‖a‖ := fun l ↦ S.block_condExp_norm_le hτ a l
  have hB_z : ∀ l, z l * B l * z l = B l := fun l ↦ by
    have hzB : z l * B l = B l := by
      dsimp only [B, z]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_smul_comm, (S.blockProj_mul_e l r s).1]
    rw [hzB]
    dsimp only [B, z]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [smul_mul_assoc, (S.blockProj_mul_e l r s).2]
  have hz_ξ_orth : ∀ l₁ ∈ (Finset.univ : Finset (Fin S.L)),
      ∀ l₂ ∈ (Finset.univ : Finset (Fin S.L)), l₁ ≠ l₂ →
      ∀ ξ : H, ⟪(z l₁).1 ξ, (z l₂).1 ξ⟫_ℂ = 0 := fun l₁ _ l₂ _ hne ξ ↦ by
    have h1 : ⟪(z l₁).1 ξ, (z l₂).1 ξ⟫_ℂ = ⟪ξ, ((z l₁).1 * (z l₂).1) ξ⟫_ℂ := by
      have hsa : star (z l₁).1 = (z l₁).1 :=
        (isStarProjection_coe (hz_proj l₁)).isSelfAdjoint.star_eq
      rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, hsa]
    rw [h1, hz_orth l₁ l₂ hne, zero_apply, inner_zero_right]
  have hB_ξ_orth : ∀ l₁ ∈ (Finset.univ : Finset (Fin S.L)),
      ∀ l₂ ∈ (Finset.univ : Finset (Fin S.L)), l₁ ≠ l₂ →
      ∀ ξ : H, ⟪(B l₁).1 ξ, (B l₂).1 ξ⟫_ℂ = 0 := fun l₁ _ l₂ _ hne ξ ↦ by
    have hBl : ∀ l, (B l).1 ξ = (z l).1 ((B l).1 ((z l).1 ξ)) := fun l ↦ by
      have h := congrArg (fun x : M ↦ x.1 ξ) (hB_z l)
      simpa [mul_apply_eq_comp] using h.symm
    rw [hBl l₁, hBl l₂]
    have hsa : star (z l₁).1 = (z l₁).1 :=
      (isStarProjection_coe (hz_proj l₁)).isSelfAdjoint.star_eq
    calc ⟪(z l₁).1 ((B l₁).1 ((z l₁).1 ξ)), (z l₂).1 ((B l₂).1 ((z l₂).1 ξ))⟫_ℂ
        = ⟪(B l₁).1 ((z l₁).1 ξ), ((z l₁).1 * (z l₂).1) ((B l₂).1 ((z l₂).1 ξ))⟫_ℂ := by
            rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
              ← ContinuousLinearMap.star_eq_adjoint, hsa]
      _ = 0 := by rw [hz_orth l₁ l₂ hne, zero_apply, inner_zero_right]
  change ‖(∑ l : Fin S.L, B l : M).1‖ ≤ ‖a‖
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun ξ ↦ ?_
  have hcoe_sum : (∑ l : Fin S.L, B l : M).1 ξ = ∑ l : Fin S.L, (B l).1 ξ := by
    have h1 : (∑ l : Fin S.L, B l : M).1 = ∑ l : Fin S.L, (B l).1 :=
      coe_finset_sum_vna M Finset.univ B
    rw [h1, sum_apply]
  have hsum_z_ξ : ∑ l : Fin S.L, (z l).1 ξ = ξ := by
    calc ∑ l : Fin S.L, (z l).1 ξ = (∑ l : Fin S.L, (z l).1) ξ :=
          (sum_apply _ _ _).symm
      _ = (1 : H →L[ℂ] H) ξ := by rw [hz_sum]
      _ = ξ := rfl
  have hnorm_z_sq : ∑ l : Fin S.L, ‖(z l).1 ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [← norm_sum_sq_of_orth Finset.univ (fun l ↦ (z l).1 ξ) (fun l₁ h1 l₂ h2 hne ↦
      hz_ξ_orth l₁ h1 l₂ h2 hne ξ), hsum_z_ξ]
  have hterm_le : ∀ l : Fin S.L, ‖(B l).1 ξ‖ ^ 2 ≤ (‖a‖ * ‖(z l).1 ξ‖) ^ 2 := fun l ↦ by
    have h1 : (B l).1 ξ = (z l).1 ((B l).1 ((z l).1 ξ)) := by
      have h := congrArg (fun x : M ↦ x.1 ξ) (hB_z l)
      simpa [mul_apply_eq_comp] using h.symm
    have h2 : ‖(B l).1 ξ‖ ≤ ‖a‖ * ‖(z l).1 ξ‖ := by
      rw [h1]
      calc ‖(z l).1 ((B l).1 ((z l).1 ξ))‖
          ≤ ‖(z l).1‖ * ‖(B l).1 ((z l).1 ξ)‖ := (z l).1.le_opNorm _
        _ ≤ 1 * (‖B l‖ * ‖(z l).1 ξ‖) := mul_le_mul
            (norm_le_one_of_isStarProjection (isStarProjection_coe (hz_proj l)))
            ((B l).1.le_opNorm _) (norm_nonneg _) zero_le_one
        _ ≤ 1 * (‖a‖ * ‖(z l).1 ξ‖) := by gcongr; exact hblock_norm l
        _ = ‖a‖ * ‖(z l).1 ξ‖ := one_mul _
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hsq : ‖(∑ l : Fin S.L, B l : M).1 ξ‖ ^ 2 ≤ (‖a‖ * ‖ξ‖) ^ 2 := by
    rw [hcoe_sum, norm_sum_sq_of_orth Finset.univ (fun l ↦ (B l).1 ξ)
      (fun l₁ h1 l₂ h2 hne ↦ hB_ξ_orth l₁ h1 l₂ h2 hne ξ)]
    calc ∑ l : Fin S.L, ‖(B l).1 ξ‖ ^ 2
        ≤ ∑ l : Fin S.L, (‖a‖ * ‖(z l).1 ξ‖) ^ 2 :=
          Finset.sum_le_sum fun l _ ↦ hterm_le l
      _ = ‖a‖ ^ 2 * ∑ l : Fin S.L, ‖(z l).1 ξ‖ ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
      _ = (‖a‖ * ‖ξ‖) ^ 2 := by rw [hnorm_z_sq, mul_pow]
  have haξ : 0 ≤ ‖a‖ * ‖ξ‖ := mul_nonneg (norm_nonneg a) (norm_nonneg ξ)
  nlinarith [norm_nonneg ((∑ l : Fin S.L, B l : M).1 ξ), haξ]

private lemma MatrixSumStage.trace_offDiag_eq_zero {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ)
    (hτ : τ.IsTracialState) (l : Fin S.L) {r s : Fin (S.k l)} (hrs : r ≠ s) :
    τ (S.e l r s) = 0 := by
  calc τ (S.e l r s)
      = τ (S.e l r s * S.e l s s) := by rw [S.he_mul]; simp
    _ = τ (S.e l s s * S.e l r s) := hτ.map_mul_comm _ _
    _ = τ 0 := by rw [S.he_mul]; simp [hrs.symm]
    _ = 0 := map_zero τ

private lemma MatrixSumStage.inner_unit_condExp {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ)
    (hτ : τ.IsTracialState) (a : M) (l : Fin S.L) (r s : Fin (S.k l)) :
    ⟪τ.toGNS (S.e l r s), τ.toGNS (S.condExp hτ a)⟫_ℂ =
      ⟪τ.toGNS (S.e l r s), τ.toGNS a⟫_ℂ := by
  rw [inner_toGNS, inner_toGNS, S.he_star]
  dsimp only [MatrixSumStage.condExp, MatrixSumStage.eval]
  rw [Finset.mul_sum]
  calc τ (∑ l' : Fin S.L, S.e l s r * ∑ r' : Fin (S.k l'), ∑ s' : Fin (S.k l'),
          (((τ (S.e l' ⟨0, S.hk l'⟩ ⟨0, S.hk l'⟩)).re : ℂ)⁻¹ * τ (S.e l' s' r' * a)) •
            S.e l' r' s')
      = τ (S.e l s r * ∑ r' : Fin (S.k l), ∑ s' : Fin (S.k l),
          (((τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩)).re : ℂ)⁻¹ * τ (S.e l s' r' * a)) •
            S.e l r' s') := by
          congr 1
          rw [Finset.sum_eq_single l]
          · intro l' _ hll'
            simp only [Finset.mul_sum, mul_smul_comm, S.he_orth l l' hll'.symm, smul_zero,
              Finset.sum_const_zero]
          · intro hl; exact absurd (Finset.mem_univ l) hl
    _ = τ (∑ s' : Fin (S.k l),
          (((τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩)).re : ℂ)⁻¹ * τ (S.e l s' r * a)) •
            S.e l s s') := by
          congr 1
          rw [Finset.mul_sum, Finset.sum_eq_single r]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s' _ ↦ ?_
            rw [mul_smul_comm, S.he_mul]; simp
          · intro r' _ hrr'
            rw [Finset.mul_sum]
            exact Finset.sum_eq_zero fun s' _ ↦ by
              rw [mul_smul_comm, S.he_mul]; simp [hrr'.symm]
          · intro hr; exact absurd (Finset.mem_univ r) hr
    _ = ∑ s' : Fin (S.k l),
          (((τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩)).re : ℂ)⁻¹ * τ (S.e l s' r * a)) *
            τ (S.e l s s') := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [map_smul, smul_eq_mul]
    _ = (((τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩)).re : ℂ)⁻¹ * τ (S.e l s r * a)) *
          τ (S.e l s s) := by
          rw [Finset.sum_eq_single s]
          · intro s' _ hss'
            rw [S.trace_offDiag_eq_zero hτ l hss'.symm, mul_zero]
          · intro hs; exact absurd (Finset.mem_univ s) hs
    _ = τ (S.e l s r * a) := by
          have h0_real : τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩) =
              ((τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩)).re : ℂ) :=
            Complex.ext rfl (positiveLinearMap_map_proj_nonneg_im_zero τ
              ⟨by rw [IsIdempotentElem, S.he_mul]; simp, S.he_star l _ _⟩).2
          have h0_ne : ((τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩)).re : ℂ) ≠ 0 := by
            exact_mod_cast (S.hdiag_pos l ⟨0, S.hk l⟩).ne'
          have hs_eq : τ (S.e l s s) = ((τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩)).re : ℂ) :=
            (S.diag_trace_eq hτ l s).trans h0_real
          rw [hs_eq, mul_right_comm, inv_mul_cancel₀ h0_ne, one_mul]

private lemma MatrixSumStage.inner_eval_condExp_sub {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ)
    (hτ : τ.IsTracialState) (a : M)
    (c : (l : Fin S.L) → Fin (S.k l) → Fin (S.k l) → ℂ) :
    ⟪τ.toGNS (S.eval c), τ.toGNS (a - S.condExp hτ a)⟫_ℂ = 0 := by
  dsimp only [MatrixSumStage.eval]
  rw [map_sum τ.toGNS, sum_inner]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [map_sum τ.toGNS, sum_inner]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [map_sum τ.toGNS, sum_inner]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [map_smul τ.toGNS, inner_smul_left, map_sub τ.toGNS, inner_sub_right,
    S.inner_unit_condExp hτ a l r s, sub_self, mul_zero]

private lemma pythagorean_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) (horth : ⟪y, x⟫_ℂ = 0) : ‖x‖ ≤ ‖x + y‖ := by
  have h0 : ⟪x, y⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have h1 := norm_add_sq (𝕜 := ℂ) x y
  rw [RCLike.re_eq_complex_re, h0, Complex.zero_re] at h1
  have hsq : ‖x‖ ^ 2 ≤ ‖x + y‖ ^ 2 := by linarith [sq_nonneg ‖y‖]
  nlinarith [norm_nonneg x, norm_nonneg (x + y)]

private lemma MatrixSumStage.condExp_best_approx {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ)
    (hτ : τ.IsTracialState) (a : M)
    (c : (l : Fin S.L) → Fin (S.k l) → Fin (S.k l) → ℂ) :
    ‖τ.toGNS (a - S.condExp hτ a)‖ ≤ ‖τ.toGNS (a - S.eval c)‖ := by
  have hdiff : τ.toGNS (a - S.eval c) =
      τ.toGNS (a - S.condExp hτ a) + τ.toGNS (S.condExp hτ a - S.eval c) := by
    rw [← map_add]; congr 1; abel
  rw [hdiff]
  refine pythagorean_norm_le _ _ ?_
  have heq : S.condExp hτ a - S.eval c = S.eval (fun l r s ↦
      ((τ (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩)).re : ℂ)⁻¹ * τ (S.e l s r * a) - c l r s) := by
    dsimp only [MatrixSumStage.condExp, MatrixSumStage.eval]
    simp only [sub_smul, Finset.sum_sub_distrib]
  rw [heq]
  exact S.inner_eval_condExp_sub hτ a _

private lemma commutant_union_eq_commutant_rep_abstract
    {A : Type*} [CStarAlgebra A]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (ι : A →L[ℂ] K)
    (hπ_norm : ∀ a : A, ‖π a‖ ≤ ‖a‖)
    (hπ_apply : ∀ a b : A, π a (ι b) = ι (a * b))
    (hmr : ∀ a b : A, ‖ι (a * b)‖ ≤ ‖ι a‖ * ‖b‖)
    (hdense_ι : DenseRange ι)
    (subA : ℕ → StarSubalgebra ℂ A)
    (subK : ℕ → StarSubalgebra ℂ (K →L[ℂ] K))
    (hsub_map : ∀ n x, x ∈ subA n → π x ∈ subK n)
    (hsub_lift : ∀ n T, T ∈ subK n → ∃ x ∈ subA n, π x = T)
    (hce : ∀ (n : ℕ) (a : A), ∃ x ∈ subA n,
      ‖x‖ ≤ ‖a‖ ∧ ∀ y ∈ subA n, ‖ι (a - x)‖ ≤ ‖ι (a - y)‖)
    (hdense_sub : Dense (⋃ n : ℕ, ι '' (subA n : Set A))) :
    (⋃ n : ℕ, (subK n : Set (K →L[ℂ] K))).centralizer =
      (π.range : Set (K →L[ℂ] K)).centralizer := by
  let S_all : Set (K →L[ℂ] K) := ⋃ n : ℕ, (subK n : Set (K →L[ℂ] K))
  refine Set.Subset.antisymm ?_ (Set.centralizer_subset ?_)
  · intro T hT
    rw [Set.mem_centralizer_iff]
    rintro _ ⟨a, rfl⟩
    apply ContinuousLinearMap.ext
    have heq : ((π a * T : K →L[ℂ] K) : K → K) = ((T * π a : K →L[ℂ] K) : K → K) := by
      refine hdense_ι.equalizer (ContinuousLinearMap.continuous _)
        (ContinuousLinearMap.continuous _) (funext fun b ↦ ?_)
      change π a (T (ι b)) = T (π a (ι b))
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      apply le_antisymm _ (norm_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      set δ' : ℝ := ε / (3 * (2 * ‖a‖ + 1))
      have hδ'_pos : 0 < δ' := div_pos hε (by positivity)
      obtain ⟨c, hc⟩ := Metric.denseRange_iff.mp hdense_ι (T (ι b)) δ' hδ'_pos
      have hc' : ‖T (ι b) - ι c‖ < δ' := by rwa [dist_eq_norm] at hc
      set δ : ℝ := ε / (3 * (‖T‖ * ‖b‖ + ‖c‖ + 1))
      have hδ_pos : 0 < δ := div_pos hε (by positivity)
      obtain ⟨_, hY_ball, hY_mem⟩ := Metric.dense_iff.mp hdense_sub (ι a) δ hδ_pos
      obtain ⟨_, ⟨n, rfl⟩, y, hyA, rfl⟩ := hY_mem
      have hY_norm : ‖ι (a - y)‖ < δ := by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev, ← map_sub] at hY_ball
        exact hY_ball
      obtain ⟨a_n, ha_n_mem, ha_n_norm, ha_n_min⟩ := hce n a
      have ha_n_ap : ‖ι (a - a_n)‖ < δ := (ha_n_min y hyA).trans_lt hY_norm
      have hT_comm : π a_n (T (ι b)) = T (π a_n (ι b)) := by
        have hmem : π a_n ∈ S_all := Set.mem_iUnion.mpr ⟨n, hsub_map n a_n ha_n_mem⟩
        have hcomm := Set.mem_centralizer_iff.mp hT (π a_n) hmem
        exact congrArg (fun L : K →L[ℂ] K ↦ L (ι b)) hcomm
      have hsplit : π a (T (ι b)) - T (π a (ι b)) =
          π (a - a_n) (T (ι b) - ι c) + π (a - a_n) (ι c) - T (π (a - a_n) (ι b)) := by
        simp only [map_sub, sub_apply, hT_comm]
        abel
      rw [hsplit]
      have ht1 : ‖π (a - a_n) (T (ι b) - ι c)‖ ≤ ε / 3 := by
        have hna : ‖π (a - a_n)‖ ≤ 2 * ‖a‖ :=
          (hπ_norm (a - a_n)).trans ((norm_sub_le a a_n).trans (by linarith))
        calc ‖π (a - a_n) (T (ι b) - ι c)‖
            ≤ ‖π (a - a_n)‖ * ‖T (ι b) - ι c‖ := (π (a - a_n)).le_opNorm _
          _ ≤ (2 * ‖a‖) * δ' := mul_le_mul hna hc'.le (norm_nonneg _) (by positivity)
          _ ≤ (2 * ‖a‖ + 1) * δ' := mul_le_mul_of_nonneg_right (by linarith) hδ'_pos.le
          _ = ε / 3 := by dsimp only [δ']; field_simp
      have ht2 : ‖π (a - a_n) (ι c)‖ ≤ ε / 3 := by
        rw [hπ_apply]
        calc ‖ι ((a - a_n) * c)‖
            ≤ ‖ι (a - a_n)‖ * ‖c‖ := hmr (a - a_n) c
          _ ≤ δ * ‖c‖ := mul_le_mul_of_nonneg_right ha_n_ap.le (norm_nonneg _)
          _ ≤ δ * (‖T‖ * ‖b‖ + ‖c‖ + 1) :=
              mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg T, norm_nonneg b]) hδ_pos.le
          _ = ε / 3 := by dsimp only [δ]; field_simp
      have ht3 : ‖T (π (a - a_n) (ι b))‖ ≤ ε / 3 := by
        rw [hπ_apply]
        calc ‖T (ι ((a - a_n) * b))‖
            ≤ ‖T‖ * ‖ι ((a - a_n) * b)‖ := T.le_opNorm _
          _ ≤ ‖T‖ * (‖ι (a - a_n)‖ * ‖b‖) :=
              mul_le_mul_of_nonneg_left (hmr (a - a_n) b) (norm_nonneg _)
          _ = ‖ι (a - a_n)‖ * (‖T‖ * ‖b‖) := by ring
          _ ≤ δ * (‖T‖ * ‖b‖) := mul_le_mul_of_nonneg_right ha_n_ap.le (by positivity)
          _ ≤ δ * (‖T‖ * ‖b‖ + ‖c‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith [norm_nonneg c]) hδ_pos.le
          _ = ε / 3 := by dsimp only [δ]; field_simp
      have htri1 := norm_sub_le
        (π (a - a_n) (T (ι b) - ι c) + π (a - a_n) (ι c))
        (T (π (a - a_n) (ι b)))
      have htri2 := norm_add_le
        (π (a - a_n) (T (ι b) - ι c))
        (π (a - a_n) (ι c))
      linarith
    exact congrFun heq
  · intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    obtain ⟨a, -, rfl⟩ := hsub_lift n x hn
    exact ⟨a, rfl⟩

/-- The unital `*`-subalgebra of `M` generated by the image of a `MatrixSumStage`. -/
noncomputable def MatrixSumStage.subalgM {τ : M →ₚ[ℂ] ℂ} (S : MatrixSumStage M τ) :
    StarSubalgebra ℂ M where
  carrier := { a | ∃ c, S.eval c = a }
  mul_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨fun l r w ↦ ∑ s : Fin (S.k l), c l r s * d l s w, (S.eval_mul c d).symm⟩
  one_mem' := ⟨fun _ r s ↦ if r = s then 1 else 0, S.eval_one⟩
  add_mem' := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact ⟨fun l r s ↦ c l r s + d l r s, S.eval_add c d⟩
  zero_mem' := ⟨fun _ _ _ ↦ 0, S.eval_zero⟩
  algebraMap_mem' := fun α ↦ ⟨fun _ r s ↦ α * (if r = s then 1 else 0), by
    rw [S.eval_smul, S.eval_one, Algebra.algebraMap_eq_smul_one]⟩
  star_mem' := by
    rintro _ ⟨c, rfl⟩
    exact ⟨fun l r s ↦ star (c l s r), (S.eval_star c).symm⟩

lemma commutant_matrixSum_eq_commutant_rep {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (S : ℕ → MatrixSumStage M τ)
    (hdense_S : Dense (⋃ n : ℕ, τ.toGNS '' ((S n).subalgM : Set M))) :
    (⋃ n : ℕ, ((S n).subalg : Set (τ.GNS →L[ℂ] τ.GNS))).centralizer =
      (τ.gnsStarAlgHom.range : Set (τ.GNS →L[ℂ] τ.GNS)).centralizer :=
  commutant_union_eq_commutant_rep_abstract τ.gnsStarAlgHom τ.toGNS
    (fun a ↦ (norm_gnsStarAlgHom hfaith a).le) (gnsStarAlgHom_apply_toGNS τ)
    (norm_toGNS_mul_right_vn hτ) τ.denseRange_toGNS
    (fun n ↦ (S n).subalgM) (fun n ↦ (S n).subalg)
    (fun _ _ ⟨c, hc⟩ ↦ ⟨c, congrArg τ.gnsStarAlgHom hc⟩)
    (fun n _ ⟨c, hc⟩ ↦ ⟨(S n).eval c, ⟨c, rfl⟩, hc⟩)
    (fun n a ↦ ⟨(S n).condExp hτ a, ⟨_, rfl⟩, (S n).norm_condExp_le hτ a,
      fun _ ⟨c, hc⟩ ↦ hc ▸ (S n).condExp_best_approx hτ a c⟩)
    hdense_S

lemma norm_toGNS_sub_proj_sandwich_le {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {P : M} (hP : IsStarProjection P) (y : M) :
    ‖τ.toGNS (y - P * y * P)‖ ≤ 2 * ‖y‖ * ‖τ.toGNS (1 - P)‖ := by
  have hsplit : y - P * y * P = (1 - P) * y + P * y * (1 - P) := by
    rw [sub_mul, one_mul, mul_sub, mul_one]; abel
  have hmap : τ.toGNS (y - P * y * P) = τ.toGNS ((1 - P) * y) + τ.toGNS (P * y * (1 - P)) := by
    rw [hsplit, map_add]
  have ht1 : ‖τ.toGNS ((1 - P) * y)‖ ≤ ‖τ.toGNS (1 - P)‖ * ‖y‖ :=
    norm_toGNS_mul_right_vn hτ (1 - P) y
  have ht2 : ‖τ.toGNS (P * y * (1 - P))‖ ≤ ‖τ.toGNS (1 - P)‖ * ‖y‖ := by
    rw [← norm_toGNS_star_vn hτ, star_mul, star_mul, hP.one_sub.isSelfAdjoint.star_eq,
      hP.isSelfAdjoint.star_eq]
    have hP1 : ‖P‖ ≤ 1 := norm_le_one_of_isStarProjection hP
    have h1 := norm_toGNS_mul_right_vn hτ (1 - P) (star y * P)
    have h2 : ‖star y * P‖ ≤ ‖y‖ := by
      have hm := norm_mul_le (star y) P
      rw [norm_star] at hm
      exact hm.trans (by simpa [mul_one] using mul_le_mul_of_nonneg_left hP1 (norm_nonneg y))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg (τ.toGNS (1 - P))))
  rw [hmap]
  exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))

lemma norm_toGNS_partialIso_sandwich_eq {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {g₀ w₁ w₂ y : M} (hg₀ : IsStarProjection g₀)
    (hw₁ : star w₁ * w₁ = g₀) (hw₂ : star w₂ * w₂ = g₀)
    (hg₀y : g₀ * y = y) (hyg₀ : y * g₀ = y) :
    ‖τ.toGNS (w₁ * y * star w₂)‖ = ‖τ.toGNS y‖ := by
  have hsq : ‖τ.toGNS (w₁ * y * star w₂)‖ ^ 2 = ‖τ.toGNS y‖ ^ 2 := by
    rw [norm_toGNS_sq_eq_re, norm_toGNS_sq_eq_re]
    have hmul : star (w₁ * y * star w₂) * (w₁ * y * star w₂) = w₂ * (star y * y) * star w₂ := by
      rw [star_mul, star_mul, star_star]
      calc (w₂ * (star y * star w₁)) * (w₁ * y * star w₂)
          = w₂ * (star y * ((star w₁ * w₁) * y)) * star w₂ := by simp only [mul_assoc]
        _ = w₂ * (star y * (g₀ * y)) * star w₂ := by rw [hw₁]
        _ = w₂ * (star y * y) * star w₂ := by rw [hg₀y]
    have hmid : star w₂ * (w₂ * (star y * y)) = star y * y := by
      calc star w₂ * (w₂ * (star y * y))
          = (star w₂ * w₂) * (star y * y) := by rw [mul_assoc]
        _ = (g₀ * star y) * y := by rw [hw₂, mul_assoc]
        _ = star (y * g₀) * y := by rw [star_mul, hg₀.isSelfAdjoint.star_eq]
        _ = star y * y := by rw [hyg₀]
    rw [hmul, hτ.map_mul_comm _ (star w₂), hmid]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma MatrixSumStage.exists_central_slice_carving
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ) (S : MatrixSumStage M τ) (_hSL : 0 < S.L)
    {K : ℕ} (hK_gt : ∑ l : Fin S.L, S.k l < K) :
    ∃ (w : (Fin S.L → Fin K) → M)
      (F_nz : Finset (Fin S.L → Fin K))
      (g₀ : F_nz → M)
      (p v : (f : F_nz) → (l : Fin S.L) → Fin (f.1 l).1 → M),
      (∀ f, StarProjection.IsCentralStarProjection (w f)) ∧
      (∀ f g, f ≠ g → w f * w g = 0) ∧
      (∑ f ∈ F_nz, w f = 1) ∧
      (F_nz.Nonempty) ∧
      (∀ f : F_nz, w f.1 ≠ 0 ∧ 0 < (τ (w f.1)).re) ∧
      (∀ f : F_nz, IsStarProjection (g₀ f) ∧ w f.1 * g₀ f = g₀ f ∧
        0 < (τ (g₀ f)).re) ∧
      (∀ f : F_nz, ∃ l : Fin S.L, 0 < (f.1 l).1) ∧
      (∀ f l t, IsStarProjection (p f l t) ∧
        StarProjection.ProjLe (p f l t) (w f.1 * S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩)) ∧
      (∀ f l t₁ t₂, t₁ ≠ t₂ → p f l t₁ * p f l t₂ = 0) ∧
      (∀ f l t, star (v f l t) * v f l t = g₀ f ∧ v f l t * star (v f l t) = p f l t ∧
        v f l t * g₀ f = v f l t ∧ p f l t * v f l t = v f l t) ∧
      (∑ f : F_nz, ∑ l : Fin S.L, (S.k l : ℝ) *
        (τ (w f.1 * S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩ - ∑ t, p f l t)).re ≤
        (∑ l : Fin S.L, S.k l : ℝ) / K) := by
  have hK_pos : 0 < K := lt_of_le_of_lt (Nat.zero_le _) hK_gt
  have hK_real : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  let E := centerTrace hτ hfaith hτ_ul
  let e0 : Fin S.L → M := fun l ↦ S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩
  have he0_proj : ∀ l, IsStarProjection (e0 l) := fun l ↦
    ⟨by rw [IsIdempotentElem]; dsimp only [e0]; rw [S.he_mul]; simp, S.he_star l _ _⟩
  let z : Fin S.L → M := fun l ↦ E (e0 l)
  have hz_nn : ∀ l, 0 ≤ z l := fun l ↦ E.map_nonneg (he0_proj l).nonneg
  have hz_cent : ∀ l, IsCentral (z l) := fun l ↦ centerTrace_central hτ hfaith hτ_ul (e0 l)
  have hz_le1 : ∀ l, z l ≤ 1 := fun l ↦ sub_nonneg.mp <| by
    rw [← centerTrace_one hτ hfaith hτ_ul, ← map_sub]
    exact E.map_nonneg (he0_proj l).one_sub.nonneg
  choose q hqc hqo hqs hq_lb hq_ub using fun l ↦
    spectral_center_interval_partition (hz_nn l) (hz_cent l) (hz_le1 l) hK_pos
  obtain ⟨w, hw_cent, hw_orth, hw_sum, hw_q⟩ :=
    exists_central_product_partition q hqc hqo hqs
  let F_nz : Finset (Fin S.L → Fin K) :=
    @Finset.filter (Fin S.L → Fin K) (fun f ↦ w f ≠ 0) (Classical.decPred _) Finset.univ
  have hmem_F_nz : ∀ f, f ∈ F_nz ↔ w f ≠ 0 := fun f ↦ by simp [F_nz]
  have hsum_F_nz : ∑ f ∈ F_nz, w f = 1 := by
    have hsplit : ∑ f ∈ F_nz, w f = ∑ f : Fin S.L → Fin K, w f :=
      Finset.sum_subset (Finset.subset_univ F_nz) fun f _ hf ↦ by
        simp only [F_nz, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hf
        exact hf
    rw [hsplit, hw_sum]
  have h1_ne : (1 : M) ≠ 0 := by
    intro h0
    have hre := congrArg (fun x : M ↦ (τ x).re) h0
    rw [hτ.map_one, map_zero, Complex.one_re, Complex.zero_re] at hre
    exact one_ne_zero hre
  have hF_ne : F_nz.Nonempty := by
    by_contra hmt
    rw [Finset.not_nonempty_iff_eq_empty] at hmt
    rw [hmt, Finset.sum_empty] at hsum_F_nz
    exact h1_ne hsum_F_nz.symm
  have hw_pos : ∀ f : F_nz, w f.1 ≠ 0 ∧ 0 < (τ (w f.1)).re := fun f ↦ by
    have hne : w f.1 ≠ 0 := (hmem_F_nz f.1).mp f.2
    have hp := (hw_cent f.1).isStarProjection
    have hre_nn : 0 ≤ (τ (w f.1)).re := (positiveLinearMap_map_proj_nonneg_im_zero τ hp).1
    have him : (τ (w f.1)).im = 0 := (positiveLinearMap_map_proj_nonneg_im_zero τ hp).2
    have hne0 : (τ (w f.1)).re ≠ 0 := fun h0 ↦ hne <| hfaith (w f.1) <| by
      rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
      exact Complex.ext h0 him
    exact ⟨hne, lt_of_le_of_ne hre_nn hne0.symm⟩
  have hz_sum_one : ∑ l : Fin S.L, S.k l • z l = 1 := by
    have he_ct : ∀ l r, E (S.e l r r) = z l := fun l r ↦ by
      dsimp only [z, e0]
      calc E (S.e l r r) = E (S.e l r ⟨0, S.hk l⟩ * S.e l ⟨0, S.hk l⟩ r) := by
            rw [S.he_mul]; simp
        _ = E (S.e l ⟨0, S.hk l⟩ r * S.e l r ⟨0, S.hk l⟩) :=
            centerTrace_mul_comm hτ hfaith hτ_ul _ _
        _ = E (S.e l ⟨0, S.hk l⟩ ⟨0, S.hk l⟩) := by rw [S.he_mul]; simp
    calc ∑ l : Fin S.L, S.k l • z l
        = ∑ l : Fin S.L, ∑ _r : Fin (S.k l), z l := by simp [Finset.sum_const]
      _ = ∑ l : Fin S.L, ∑ r : Fin (S.k l), E (S.e l r r) :=
          Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ (he_ct l r).symm
      _ = E (∑ l : Fin S.L, ∑ r : Fin (S.k l), S.e l r r) := by simp only [← map_sum]
      _ = E 1 := by rw [S.he_sum]
      _ = 1 := centerTrace_one hτ hfaith hτ_ul
  have hf_pos_coord : ∀ f : F_nz, ∃ l : Fin S.L, 0 < (f.1 l).1 := fun f ↦ by
    by_contra hall; push Not at hall
    have hall0 : ∀ l : Fin S.L, (f.1 l).1 = 0 := fun l ↦ Nat.eq_zero_of_le_zero (hall l)
    have hle_l : ∀ l : Fin S.L, w f.1 * z l ≤ ((1 / (K : ℝ) : ℝ) : ℂ) • w f.1 := fun l ↦ by
      have hub := mul_le_mul_of_isCentralStarProjection (hw_cent f.1) (hq_ub l (f.1 l))
      have hlhs : w f.1 * (q l (f.1 l) * z l) = w f.1 * z l := by
        rw [← mul_assoc, hw_q f.1 l]
      have hrhs : w f.1 * ((((((f.1 l).1 + 1 : ℕ) : ℝ) / (K : ℝ) : ℝ) : ℂ) • q l (f.1 l)) =
          ((1 / (K : ℝ) : ℝ) : ℂ) • w f.1 := by
        rw [mul_smul_comm, hw_q f.1 l, hall0 l]; simp
      rwa [hlhs, hrhs] at hub
    have hsum_le : w f.1 ≤
        ((((∑ l : Fin S.L, S.k l : ℕ) : ℝ) / (K : ℝ) : ℝ) : ℂ) • w f.1 := by
      have h1 : w f.1 = ∑ l : Fin S.L, S.k l • (w f.1 * z l) := by
        calc w f.1 = w f.1 * 1 := (mul_one _).symm
          _ = w f.1 * ∑ l : Fin S.L, S.k l • z l := by rw [hz_sum_one]
          _ = ∑ l : Fin S.L, S.k l • (w f.1 * z l) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ ↦ by
                simp only [← Nat.cast_smul_eq_nsmul ℂ, mul_smul_comm]
      have h2 : ∑ l : Fin S.L, S.k l • (w f.1 * z l) ≤
          ∑ l : Fin S.L, S.k l • (((1 / (K : ℝ) : ℝ) : ℂ) • w f.1) :=
        Finset.sum_le_sum fun l _ ↦ nsmul_le_nsmul_right (hle_l l) (S.k l)
      have h3 : ∑ l : Fin S.L, S.k l • (((1 / (K : ℝ) : ℝ) : ℂ) • w f.1) =
          ((((∑ l : Fin S.L, S.k l : ℕ) : ℝ) / (K : ℝ) : ℝ) : ℂ) • w f.1 := by
        simp_rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← Finset.sum_smul]
        congr 1; push_cast; rw [← Finset.sum_mul, mul_one_div]
      exact h1.trans_le (h2.trans_eq h3)
    have hτ_le := (Complex.le_def.mp (τ.map_nonneg (sub_nonneg.mpr hsum_le))).1
    rw [map_sub, map_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul,
      Complex.zero_re, sub_nonneg] at hτ_le
    have hktot : ((∑ l : Fin S.L, S.k l : ℕ) : ℝ) / (K : ℝ) < 1 :=
      (div_lt_one hK_real).mpr (Nat.cast_lt.mpr hK_gt)
    nlinarith [(hw_pos f).2]
  have heq_part : ∀ f : F_nz, ∃ g : M,
      IsStarProjection g ∧ w f.1 * g = g ∧ 0 < (τ g).re ∧
      E g = ((1 / (K : ℝ) : ℝ) : ℂ) • w f.1 := fun f ↦ by
    obtain ⟨qf, hqf_p, hqf_o, hqf_e, hqf_s⟩ := exists_equal_partition_of_no_abelian
      hno_ab hτ hfaith hτ_ul hK_pos (hw_cent f.1).isStarProjection
    let g := qf ⟨0, hK_pos⟩
    have hwg : w f.1 * g = g := by
      rw [← hqf_s, Finset.sum_mul, Finset.sum_eq_single ⟨0, hK_pos⟩]
      · exact (hqf_p ⟨0, hK_pos⟩).isIdempotentElem.eq
      · intro i _ hi; exact hqf_o i ⟨0, hK_pos⟩ hi
      · intro h; exact absurd (Finset.mem_univ _) h
    have hE_eq : ∀ i : Fin K, E (qf i) = E g := fun i ↦ by
      obtain ⟨u, hu1, hu2⟩ := hqf_e i ⟨0, hK_pos⟩
      calc E (qf i) = E (star u * u) := by rw [hu1]
        _ = E (u * star u) := centerTrace_mul_comm hτ hfaith hτ_ul (star u) u
        _ = E g := by rw [hu2]
    have hEg : E g = ((1 / (K : ℝ) : ℝ) : ℂ) • w f.1 := by
      have hsum_E : (K : ℂ) • E g = w f.1 := by
        calc (K : ℂ) • E g = ∑ _i : Fin K, E g := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
          _ = ∑ i : Fin K, E (qf i) := Finset.sum_congr rfl fun i _ ↦ (hE_eq i).symm
          _ = E (∑ i : Fin K, qf i) := (map_sum E qf Finset.univ).symm
          _ = E (w f.1) := by rw [hqf_s]
          _ = w f.1 := by
              simpa [mul_one, centerTrace_one] using
                centerTrace_mul_left_of_isCentralProj hτ hfaith hτ_ul (hw_cent f.1) 1
      have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
      have hmul := congrArg (fun x : M ↦ ((1 / (K : ℝ) : ℝ) : ℂ) • x) hsum_E
      rw [smul_smul] at hmul
      have h1 : ((1 / (K : ℝ) : ℝ) : ℂ) * (K : ℂ) = 1 := by
        push_cast; exact one_div_mul_cancel hK_ne
      rwa [h1, one_smul] at hmul
    have hg_pos : 0 < (τ g).re := by
      have htr : τ g = τ (((1 / (K : ℝ) : ℝ) : ℂ) • w f.1) := by
        rw [← trace_centerTrace hτ hfaith hτ_ul g, hEg]
      rw [htr, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
      exact mul_pos (one_div_pos.mpr hK_real) (hw_pos f).2
    exact ⟨g, hqf_p _, hwg, hg_pos, hEg⟩
  choose g₀ hg₀_p hwg₀ hg₀_pos hg₀_ct using heq_part
  have hcarve : ∀ f : F_nz, ∀ l : Fin S.L, ∃ (pf vf : Fin (f.1 l).1 → M),
      (∀ t, IsStarProjection (pf t)) ∧
      (∀ t, StarProjection.ProjLe (pf t) (w f.1 * e0 l)) ∧
      (∀ t₁ t₂, t₁ ≠ t₂ → pf t₁ * pf t₂ = 0) ∧
      (∀ t, star (vf t) * vf t = g₀ f ∧ vf t * star (vf t) = pf t ∧
        vf t * g₀ f = vf t ∧ pf t * vf t = vf t) ∧
      E (w f.1 * e0 l - ∑ t, pf t) = E (w f.1 * e0 l) -
        ((((f.1 l).1 : ℝ) / (K : ℝ) : ℝ) : ℂ) • w f.1 := fun f l ↦ by
    have hwe_p : IsStarProjection (w f.1 * e0 l) := by
      refine ⟨?_, ?_⟩
      · rw [IsIdempotentElem]
        calc (w f.1 * e0 l) * (w f.1 * e0 l)
            = w f.1 * ((e0 l * w f.1) * e0 l) := by simp only [mul_assoc]
          _ = w f.1 * ((w f.1 * e0 l) * e0 l) := by rw [(hw_cent f.1).mul_comm (e0 l)]
          _ = (w f.1 * w f.1) * (e0 l * e0 l) := by simp only [mul_assoc]
          _ = w f.1 * e0 l := by
              rw [(hw_cent f.1).isStarProjection.isIdempotentElem.eq,
                (he0_proj l).isIdempotentElem.eq]
      · rw [IsSelfAdjoint, star_mul, (hw_cent f.1).isStarProjection.isSelfAdjoint.star_eq,
          (he0_proj l).isSelfAdjoint.star_eq, (hw_cent f.1).mul_comm]
    have hwe_eq : w f.1 * (w f.1 * e0 l) = w f.1 * e0 l := by
      rw [← mul_assoc, (hw_cent f.1).isStarProjection.isIdempotentElem.eq]
    have hct_ge : ((((f.1 l).1 : ℝ) / (K : ℝ) : ℝ) : ℂ) • w f.1 ≤ E (w f.1 * e0 l) := by
      have hlb := mul_le_mul_of_isCentralStarProjection (hw_cent f.1) (hq_lb l (f.1 l))
      have hlhs : w f.1 * (((((f.1 l).1 : ℝ) / (K : ℝ) : ℝ) : ℂ) • q l (f.1 l)) =
          ((((f.1 l).1 : ℝ) / (K : ℝ) : ℝ) : ℂ) • w f.1 := by
        rw [mul_smul_comm, hw_q f.1 l]
      have hrhs : w f.1 * (q l (f.1 l) * z l) = E (w f.1 * e0 l) := by
        rw [← mul_assoc, hw_q f.1 l,
          centerTrace_mul_left_of_isCentralProj hτ hfaith hτ_ul (hw_cent f.1)]
      rwa [hlhs, hrhs] at hlb
    exact carve_equiv_subprojs_of_centerTrace_ge hτ hfaith hτ_ul (hw_cent f.1)
      (hg₀_p f) (hwg₀ f) hwe_p hwe_eq hK_pos (hg₀_ct f) (f.1 l).1 hct_ge
  choose p v hp_p hp_le hp_o hv hct_rem using fun (f : F_nz) (l : Fin S.L) ↦ hcarve f l
  have hrem_bd : ∑ f : F_nz, ∑ l : Fin S.L, (S.k l : ℝ) *
      (τ (w f.1 * e0 l - ∑ t, p f l t)).re ≤ (∑ l : Fin S.L, S.k l : ℝ) / K := by
    have hterm : ∀ f : F_nz, ∀ l : Fin S.L,
        (τ (w f.1 * e0 l - ∑ t, p f l t)).re ≤ (1 / (K : ℝ)) * (τ (w f.1)).re := fun f l ↦ by
      have hub := mul_le_mul_of_isCentralStarProjection (hw_cent f.1) (hq_ub l (f.1 l))
      have hlhs : w f.1 * (q l (f.1 l) * z l) = E (w f.1 * e0 l) := by
        rw [← mul_assoc, hw_q f.1 l,
          centerTrace_mul_left_of_isCentralProj hτ hfaith hτ_ul (hw_cent f.1)]
      have hrhs : w f.1 * ((((((f.1 l).1 + 1 : ℕ) : ℝ) / (K : ℝ) : ℝ) : ℂ) • q l (f.1 l)) =
          (((((f.1 l).1 + 1 : ℕ) : ℝ) / (K : ℝ) : ℝ) : ℂ) • w f.1 := by
        rw [mul_smul_comm, hw_q f.1 l]
      rw [hlhs, hrhs] at hub
      have hdiff_le : E (w f.1 * e0 l - ∑ t, p f l t) ≤ ((1 / (K : ℝ) : ℝ) : ℂ) • w f.1 := by
        rw [hct_rem f l]
        have h1 : (((((f.1 l).1 + 1 : ℕ) : ℝ) / (K : ℝ) : ℝ) : ℂ) • w f.1 -
            ((((f.1 l).1 : ℝ) / (K : ℝ) : ℝ) : ℂ) • w f.1 = ((1 / (K : ℝ) : ℝ) : ℂ) • w f.1 := by
          rw [← sub_smul]; congr 1; push_cast; ring
        rw [← h1]
        exact sub_le_sub_right hub _
      have hτ_le := (Complex.le_def.mp (τ.map_nonneg (sub_nonneg.mpr hdiff_le))).1
      rw [map_sub, trace_centerTrace, map_smul, smul_eq_mul, Complex.sub_re,
        Complex.re_ofReal_mul, Complex.zero_re] at hτ_le
      linarith
    calc ∑ f : F_nz, ∑ l : Fin S.L, (S.k l : ℝ) * (τ (w f.1 * e0 l - ∑ t, p f l t)).re
        ≤ ∑ f : F_nz, ∑ l : Fin S.L, (S.k l : ℝ) * ((1 / (K : ℝ)) * (τ (w f.1)).re) :=
          Finset.sum_le_sum fun f _ ↦ Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_left (hterm f l) (Nat.cast_nonneg _)
      _ = ((∑ l : Fin S.L, (S.k l : ℝ)) / K) * ∑ f : F_nz, (τ (w f.1)).re := by
          rw [Finset.sum_comm]
          have h1 : ∀ l : Fin S.L,
              ∑ f : F_nz, (S.k l : ℝ) * ((1 / (K : ℝ)) * (τ (w f.1)).re) =
                ((S.k l : ℝ) / K) * ∑ f : F_nz, (τ (w f.1)).re := fun l ↦ by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun f _ ↦ by ring
          simp_rw [h1, ← Finset.sum_mul, Finset.sum_div]
      _ = (∑ l : Fin S.L, S.k l : ℝ) / K := by
          have hsum_τ : ∑ f : F_nz, (τ (w f.1)).re = 1 := by
            have h1 : (∑ f ∈ F_nz, w f) = 1 := hsum_F_nz
            have h2 := congrArg (fun x : M ↦ (τ x).re) h1
            rw [map_sum, Complex.re_sum, hτ.map_one, Complex.one_re] at h2
            rw [Finset.sum_coe_sort F_nz (fun x ↦ (τ (w x)).re)]
            exact h2
          rw [hsum_τ, mul_one]
  exact ⟨w, F_nz, g₀, p, v, hw_cent, hw_orth, hsum_F_nz, hF_ne, hw_pos,
    fun f ↦ ⟨hg₀_p f, hwg₀ f, hg₀_pos f⟩, hf_pos_coord,
    fun f l t ↦ ⟨hp_p f l t, hp_le f l t⟩, hp_o, hv, hrem_bd⟩

end MatrixSumStages

end VonNeumannAlgebra
