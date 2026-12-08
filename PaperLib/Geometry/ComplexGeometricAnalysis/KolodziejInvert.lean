/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejPoisson
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejSpace
public import Mathlib.Analysis.Normed.Operator.Banach

import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejBridge
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejChart
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejMeasure
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Holder.Bilinear
import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Scaled
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# Global Linear Schauder Isomorphism for the Kähler Laplacian

This module constructs the bounded linear Kähler Laplacian
`kahlerLaplacianCLM : ManifoldC2Alpha A α →L[ℝ] ManifoldC0Alpha A α`, proves the global
Schauder a priori estimate and zero-mean estimate on a compact connected Kähler manifold,
establishes surjectivity onto `hτ`-zero-mean `C^{0,α}` functions via smooth mollification and
`existsUnique_smooth_kahlerLaplacian_eq`, and concludes the global Banach isomorphism
`exists_kahlerLaplacian_add_const_equiv`.
-/

noncomputable section

open Bundle Filter Matrix MeasureTheory Metric Set
open scoped ComplexOrder ContDiff ENNReal Manifold NNReal Topology BoundedContinuousFunction
open scoped TauCeti.ComplexManifold

namespace TauCeti

open TauCeti.YauCalc

/-! ### Part 1: Real `2n × 2n` representation of the Kähler Laplacian in a holomorphic chart -/

section RealChartRepresentation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Split a sum over `Fin (2 * n)` into `[0, n)` and `[n, 2n)`. -/
private lemma sum_fin_two_mul {n : ℕ} {β : Type*} [AddCommMonoid β] (f : Fin (2 * n) → β) :
    ∑ p : Fin (2 * n), f p =
      (∑ j : Fin n, f ⟨j.1, by omega⟩) + ∑ j : Fin n, f ⟨n + j.1, by omega⟩ := by
  have h1 : ∑ p : Fin (2 * n), f p = ∑ p : Fin (n + n), f (finCongr (two_mul n).symm p) :=
    Fintype.sum_equiv (finCongr (two_mul n)) _ _ (fun p ↦ by simp)
  rw [h1, Fin.sum_univ_add]
  congr 1

/-- Real continuous linear equivalence `EuclideanSpace ℝ (Fin (2 * n)) ≃L[ℝ] E` sending the first
`n` standard basis vectors to `e (eVec j)` and the last `n` to `I • e (eVec j)`. -/
private def realSplitEquiv {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E) :
    EuclideanSpace ℝ (Fin (2 * n)) ≃L[ℝ] E :=
  { toFun := fun ξ ↦
      e (fun j ↦ (ξ ⟨j.1, by omega⟩ : ℂ) + Complex.I * (ξ ⟨n + j.1, by omega⟩ : ℂ))
    map_add' := fun ξ η ↦ by
      rw [← map_add]; congr 1; ext j; simp only [PiLp.add_apply, Pi.add_apply]; push_cast; ring
    map_smul' := fun r ξ ↦ by
      change e _ = r • e _; rw [← Complex.coe_smul, ← map_smul]; congr 1; ext j
      simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    invFun := fun v ↦ WithLp.toLp 2 (fun p : Fin (2 * n) ↦
      if h : p.1 < n then (e.symm v ⟨p.1, h⟩).re else (e.symm v ⟨p.1 - n, by omega⟩).im)
    left_inv := fun ξ ↦ by
      ext p; have hp_lt := p.2; simp only [ContinuousLinearEquiv.symm_apply_apply]
      split_ifs with h
      · simp
      · have heq : (⟨n + (p.1 - n), by omega⟩ : Fin (2 * n)) = p := Fin.ext (by dsimp; omega)
        simp [heq]
    right_inv := fun v ↦ by
      conv_rhs => rw [← e.apply_symm_apply v]
      refine congrArg e (funext fun j ↦ ?_)
      have h1 : (⟨j.1, by omega⟩ : Fin (2 * n)).1 < n := j.2
      have h2 : ¬ ((⟨n + j.1, by omega⟩ : Fin (2 * n)).1 < n) := by simp
      have hsub : (⟨n + j.1 - n, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
      simp only [h1, h2, ↓reduceDIte, hsub]; rw [mul_comm Complex.I _]
      exact Complex.re_add_im (e.symm v j)
    continuous_toFun := e.continuous.comp <| continuous_pi fun j ↦
      (Complex.continuous_ofReal.comp
          (EuclideanSpace.proj (⟨j.1, by omega⟩ : Fin (2 * n))).continuous).add
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (EuclideanSpace.proj (⟨n + j.1, by omega⟩ : Fin (2 * n))).continuous))
    continuous_invFun := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun p ↦ by
      split_ifs with h
      · exact Complex.continuous_re.comp ((continuous_apply _).comp e.symm.continuous)
      · exact Complex.continuous_im.comp ((continuous_apply _).comp e.symm.continuous) }

private lemma realSplitEquiv_single_left {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E) (j : Fin n) :
    realSplitEquiv e (EuclideanSpace.single ⟨j.1, by omega⟩ (1 : ℝ)) = e (eVec j) := by
  change e _ = _; congr 1; ext k
  have hne : (⟨n + k.1, by omega⟩ : Fin (2 * n)) ≠ ⟨j.1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  by_cases hkj : k = j
  · subst hkj; simp [EuclideanSpace.single, hne]
  · have hne1 : (⟨k.1, by omega⟩ : Fin (2 * n)) ≠ ⟨j.1, by omega⟩ := fun h ↦
      hkj (Fin.ext (by simpa using congrArg Fin.val h))
    simp [EuclideanSpace.single, hkj, hne, hne1]

private lemma realSplitEquiv_single_right {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E) (j : Fin n) :
    realSplitEquiv e (EuclideanSpace.single ⟨n + j.1, by omega⟩ (1 : ℝ)) =
      Complex.I • e (eVec j) := by
  rw [← map_smul e Complex.I (eVec j)]; change e _ = _; congr 1; ext k
  have hne1 : (⟨k.1, by omega⟩ : Fin (2 * n)) ≠ ⟨n + j.1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  by_cases hkj : k = j
  · subst hkj; simp [EuclideanSpace.single, eVec_def, hne1]
  · have hne2 : (⟨n + k.1, by omega⟩ : Fin (2 * n)) ≠ ⟨n + j.1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; exact hkj (Fin.ext (by omega))
    simp [EuclideanSpace.single, hkj, hne1, hne2]

/-- Real `2n × 2n` block matrix `[[Re G, -Im G], [Im G, Re G]] / 2`. -/
private def hermToRealMat {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  fun p q ↦
    if hp : p.1 < n then
      if hq : q.1 < n then (1 / 2 : ℝ) * (G ⟨p.1, hp⟩ ⟨q.1, hq⟩).re
      else -(1 / 2 : ℝ) * (G ⟨p.1, hp⟩ ⟨q.1 - n, by omega⟩).im
    else
      if hq : q.1 < n then (1 / 2 : ℝ) * (G ⟨p.1 - n, by omega⟩ ⟨q.1, hq⟩).im
      else (1 / 2 : ℝ) * (G ⟨p.1 - n, by omega⟩ ⟨q.1 - n, by omega⟩).re

private lemma isHermitian_re_im {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian)
    (i j : Fin n) : (G j i).re = (G i j).re ∧ (G j i).im = -(G i j).im := by
  have h : star (G j i) = G i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hG i) j
  have hre := congrArg Complex.re h; have him := congrArg Complex.im h
  simp only [RCLike.star_def, Complex.conj_re, Complex.conj_im] at hre him
  exact ⟨hre, by linarith⟩

private lemma hermToRealMat_isSymm {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.IsHermitian) :
    (hermToRealMat G).IsSymm := by
  ext p q; simp only [Matrix.transpose_apply, hermToRealMat]
  split_ifs
  · exact congrArg ((1 / 2 : ℝ) * ·) (isHermitian_re_im hG _ _).1
  · rw [(isHermitian_re_im hG _ _).2]; ring
  · rw [(isHermitian_re_im hG _ _).2]; ring
  · exact congrArg ((1 / 2 : ℝ) * ·) (isHermitian_re_im hG _ _).1

private lemma hermToRealMat_quad {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (ξ : Fin (2 * n) → ℝ) :
    dotProduct ξ (hermToRealMat G *ᵥ ξ) =
      (1 / 2 : ℝ) * (star (fun j : Fin n ↦
        (ξ ⟨j.1, by omega⟩ : ℂ) + Complex.I * (ξ ⟨n + j.1, by omega⟩ : ℂ)) ⬝ᵥ
        (G *ᵥ (fun j : Fin n ↦
          (ξ ⟨j.1, by omega⟩ : ℂ) + Complex.I * (ξ ⟨n + j.1, by omega⟩ : ℂ)))).re := by
  set w : Fin n → ℂ := fun j ↦ (ξ ⟨j.1, by omega⟩ : ℂ) + Complex.I * (ξ ⟨n + j.1, by omega⟩ : ℂ)
  simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum]
  rw [sum_fin_two_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_fin_two_mul, sum_fin_two_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hj : (⟨j.1, by omega⟩ : Fin (2 * n)).1 < n := j.2
  have hk : (⟨k.1, by omega⟩ : Fin (2 * n)).1 < n := k.2
  have hj' : ¬ ((⟨n + j.1, by omega⟩ : Fin (2 * n)).1 < n) := by simp
  have hk' : ¬ ((⟨n + k.1, by omega⟩ : Fin (2 * n)).1 < n) := by simp
  have hsubj : (⟨n + j.1 - n, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
  have hsubk : (⟨n + k.1 - n, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
  simp only [hermToRealMat, hj, hk, hj', hk', ↓reduceDIte, hsubj, hsubk, Pi.star_apply, w,
    RCLike.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring

private lemma hermToRealMat_posDef {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef) :
    (hermToRealMat G).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hermToRealMat_isSymm hG.isHermitian, fun ξ hξ ↦ ?_⟩
  rw [show star ξ ⬝ᵥ (hermToRealMat G *ᵥ ξ) = dotProduct ξ (hermToRealMat G *ᵥ ξ) from rfl,
    hermToRealMat_quad]
  set w : Fin n → ℂ := fun j ↦ (ξ ⟨j.1, by omega⟩ : ℂ) + Complex.I * (ξ ⟨n + j.1, by omega⟩ : ℂ)
  have hw : w ≠ 0 := by
    intro hw0; apply hξ; ext p; have hp_lt := p.2
    by_cases hp : p.1 < n
    · simpa [w] using congrArg Complex.re (congrFun hw0 ⟨p.1, hp⟩)
    · have heq : (⟨n + (p.1 - n), by omega⟩ : Fin (2 * n)) = p := Fin.ext (by dsimp; omega)
      simpa [w, heq] using congrArg Complex.im (congrFun hw0 ⟨p.1 - n, by omega⟩)
  linarith [(Complex.pos_iff.mp (hG.dotProduct_mulVec_pos hw)).1]

/-- Smoothness of `Matrix.det` on a set `s`. -/
private lemma contDiffOn_det {n : ℕ} {M : E → Matrix (Fin n) (Fin n) ℂ} {s : Set E}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun z ↦ M z i j) s) : ContDiffOn ℝ ∞ (fun z ↦ (M z).det) s := by
  simp only [Matrix.det_apply]; refine ContDiffOn.sum fun σ _ ↦ ?_
  have hprod : ∀ (t : Finset (Fin n)), ContDiffOn ℝ ∞ (fun z ↦ ∏ i ∈ t, M z (σ i) i) s := by
    intro t; classical induction t using Finset.induction_on with
    | empty => simpa using contDiffOn_const
    | insert a t ha ih => simp_rw [Finset.prod_insert ha]; exact (hM (σ a) a).mul ih
  exact (contDiffOn_const (c := ((Equiv.Perm.sign σ : ℤ) : ℂ)).mul (hprod Finset.univ)).congr
    fun z _ ↦ by simp [Units.smul_def, zsmul_eq_mul]

/-- Smoothness of `Matrix.inv` entrywise where `det ≠ 0`. -/
private lemma contDiffOn_matrix_inv {n : ℕ} {M : E → Matrix (Fin n) (Fin n) ℂ} {s : Set E}
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun z ↦ M z i j) s) (hdet : ∀ z ∈ s, (M z).det ≠ 0)
    (i j : Fin n) : ContDiffOn ℝ ∞ (fun z ↦ (M z)⁻¹ i j) s := by
  rw [show (fun z ↦ (M z)⁻¹ i j) = fun z ↦ (M z).det⁻¹ * (M z).adjugate i j from
    funext fun z ↦ by simp [Matrix.inv_def, smul_eq_mul]]
  refine ((contDiffOn_det hM).inv hdet).mul ?_
  simpa only [Matrix.adjugate_apply] using contDiffOn_det fun r c ↦ by
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact contDiffOn_const
    · simp only [Matrix.updateRow_ne hr]; exact hM r c

private lemma extChartAt_target_eq_chart_target (A : HolomorphicAtlas E M) (i : Fin A.nCharts) :
    (extChartAt 𝓘(ℂ, E) (A.center i)).target = (A.chart i).target := by simp [extChartAt]

private lemma chartEval_of_mem {A : HolomorphicAtlas E M} {i : Fin A.nCharts} {f : M → ℝ}
    {z : E} (hz : z ∈ (A.chart i).target) : chartEval A i f z = f ((A.chart i).symm z) := by
  classical change (if z ∈ (A.chart i).target then f ((A.chart i).symm z) else 0) = _; simp [hz]

variable [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Real `2n × 2n` coefficient matrix of `kahlerLaplacian hτ` in chart `extChartAt 𝓘(ℂ, E) x₀`. -/
private def kahlerRealCoeff {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    (τ : SmoothTwoForm 𝓘(ℝ, E) M) (x₀ : M) (z : E) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  hermToRealMat (kahlerHermMat e (RoughForm.inChartAt τ.1 x₀ z))⁻¹

private lemma contDiffOn_kahlerRealCoeff [FiniteDimensional ℂ E]
    {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    (x₀ : M) (p q : Fin (2 * n)) :
    ContDiffOn ℝ ∞ (fun z ↦ kahlerRealCoeff e τ x₀ z p q) (extChartAt 𝓘(ℂ, E) x₀).target := by
  have : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hchart : ContDiffOn ℝ ∞ (RoughForm.inChartAt τ.1 x₀) (extChartAt 𝓘(ℂ, E) x₀).target := by
    have h := τ.isSmoothForm.contDiffOn_inChartAt_interior_target x₀
    rwa [(isOpen_extChartAt_target x₀).interior_eq] at h
  have hH_cd (i j : Fin n) : ContDiffOn ℝ ∞
      (fun z ↦ kahlerHermMat e (RoughForm.inChartAt τ.1 x₀ z) i j)
      (extChartAt 𝓘(ℂ, E) x₀).target := by
    have hev (v w : E) : ContDiffOn ℝ ∞
        (fun z ↦ (RoughForm.inChartAt τ.1 x₀ z ![v, w] : ℂ)) (extChartAt 𝓘(ℂ, E) x₀).target :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((ContinuousAlternatingMap.apply ℝ E ℝ ![v, w]).contDiff.comp_contDiffOn hchart)
    change ContDiffOn ℝ ∞ (fun z ↦ (2 : ℂ)⁻¹ *
      ((RoughForm.inChartAt τ.1 x₀ z ![e (eVec i), Complex.I • e (eVec j)] : ℂ) +
        Complex.I * (RoughForm.inChartAt τ.1 x₀ z ![e (eVec i), e (eVec j)] : ℂ))) _
    exact contDiffOn_const.mul ((hev _ _).add (contDiffOn_const.mul (hev _ _)))
  have hdet (z : E) (hz : z ∈ (extChartAt 𝓘(ℂ, E) x₀).target) :
      (kahlerHermMat e (RoughForm.inChartAt τ.1 x₀ z)).det ≠ 0 := fun h0 ↦ by
    have hpos := Complex.pos_iff.mp (kahlerHermMat_inChartAt_posDef e hτ x₀ hz).det_pos
    rw [h0, Complex.zero_re] at hpos; exact hpos.1.false
  have hinv_cd := contDiffOn_matrix_inv hH_cd hdet
  dsimp only [kahlerRealCoeff, hermToRealMat]
  by_cases hp : p.1 < n <;> by_cases hq : q.1 < n <;> simp only [hp, hq, ↓reduceDIte]
  · exact contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn (hinv_cd _ _))
  · exact contDiffOn_const.mul (Complex.imCLM.contDiff.comp_contDiffOn (hinv_cd _ _))
  · exact contDiffOn_const.mul (Complex.imCLM.contDiff.comp_contDiffOn (hinv_cd _ _))
  · exact contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn (hinv_cd _ _))

private lemma kahlerRealCoeff_posDef [FiniteDimensional ℂ E]
    {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) x₀).target) :
    (kahlerRealCoeff e τ x₀ z).PosDef :=
  hermToRealMat_posDef (kahlerHermMat_inChartAt_posDef e hτ x₀ hz).inv

/-- Exact pure second-order representation of `kahlerLaplacian` in chart `extChartAt 𝓘(ℂ, E) x₀`
using the real frame `realSplitEquiv e (EuclideanSpace.single p 1)`. -/
private lemma kahlerLaplacian_eq_sum_kahlerRealCoeff [FiniteDimensional ℂ E]
    {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 u) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) x₀).target) :
    kahlerLaplacian hτ u ((extChartAt 𝓘(ℂ, E) x₀).symm z) =
      ∑ p : Fin (2 * n), ∑ q : Fin (2 * n),
        kahlerRealCoeff e τ x₀ z p q *
          fderiv ℝ (fderiv ℝ (u ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)) z
            (realSplitEquiv e (EuclideanSpace.single p 1))
            (realSplitEquiv e (EuclideanSpace.single q 1)) := by
  set y : Fin n → ℂ := e.symm z
  have hy : e y ∈ (extChartAt 𝓘(ℂ, E) x₀).target := by simpa [y] using hz
  have hlap := kahlerLaplacian_eq_two_mul_trace_leviMat e hτ hu x₀ hy
  rw [show e y = z from e.apply_symm_apply z] at hlap; rw [hlap]
  set G : Matrix (Fin n) (Fin n) ℂ := (kahlerHermMat e (RoughForm.inChartAt τ.1 x₀ z))⁻¹
  have hG_herm : G.IsHermitian := (kahlerHermMat_inChartAt_posDef e hτ x₀ hz).inv.isHermitian
  have hu_c2 : ContDiffAt ℝ 2 (u ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z :=
    (contMDiffOn_iff_contDiffOn.mp
      (hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz)
  have hlevi_eq (j k : Fin n) :
      leviMat (fun w ↦ u ((extChartAt 𝓘(ℂ, E) x₀).symm (e w))) y j k =
        leviForm (u ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z (e (eVec j)) (e (eVec k)) := by
    rw [leviMat_def]
    have hch := leviForm_comp_apply (f := u ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)
      (g := e.toContinuousLinearMap) (b := y)
      (by simpa [y, e.apply_symm_apply z] using hu_c2)
      (e.toContinuousLinearMap.contDiff (n := 2)).contDiffAt (eVec j) (eVec k)
    have hfd : fderiv ℂ (e : (Fin n → ℂ) → E) y = e.toContinuousLinearMap :=
      e.toContinuousLinearMap.fderiv
    simpa [y, Function.comp_def, hfd] using hch
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum, Complex.mul_re,
    Finset.mul_sum]
  rw [Finset.sum_comm, sum_fin_two_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_fin_two_mul, sum_fin_two_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hj : (⟨j.1, by omega⟩ : Fin (2 * n)).1 < n := j.2
  have hk : (⟨k.1, by omega⟩ : Fin (2 * n)).1 < n := k.2
  have hj' : ¬ ((⟨n + j.1, by omega⟩ : Fin (2 * n)).1 < n) := by simp
  have hk' : ¬ ((⟨n + k.1, by omega⟩ : Fin (2 * n)).1 < n) := by simp
  have hsubj : (⟨n + j.1 - n, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
  have hsubk : (⟨n + k.1 - n, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
  rw [hlevi_eq j k, re_leviForm_apply, im_leviForm_apply, (isHermitian_re_im hG_herm j k).1,
    (isHermitian_re_im hG_herm j k).2, realSplitEquiv_single_left, realSplitEquiv_single_left,
    realSplitEquiv_single_right, realSplitEquiv_single_right]
  simp only [kahlerRealCoeff, hermToRealMat, hj, hk, hj', hk', ↓reduceDIte, hsubj, hsubk, G]; ring

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Second Fréchet derivative chain rule for precomposition by a continuous linear equivalence. -/
private lemma fderiv_fderiv_comp_cle {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Φ : F ≃L[ℝ] E) {g : E → ℝ} {w : F} (hg : ContDiffAt ℝ 2 g (Φ w)) (u v : F) :
    fderiv ℝ (fderiv ℝ (g ∘ Φ)) w u v = fderiv ℝ (fderiv ℝ g) (Φ w) (Φ u) (Φ v) := by
  have h1 : fderiv ℝ (g ∘ Φ) =ᶠ[𝓝 w] fun y ↦ (fderiv ℝ g (Φ y)).comp Φ.toContinuousLinearMap := by
    filter_upwards [Φ.continuous.continuousAt.eventually (hg.eventually (by norm_num))] with y hy
    exact (((hy.differentiableAt (by norm_num)).hasFDerivAt).comp y
      Φ.toContinuousLinearMap.hasFDerivAt).fderiv
  have h2 : HasFDerivAt (fun y ↦ fderiv ℝ g (Φ y))
      ((fderiv ℝ (fderiv ℝ g) (Φ w)).comp Φ.toContinuousLinearMap) w :=
    (((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).comp w
      Φ.toContinuousLinearMap.hasFDerivAt
  have hpost : HasFDerivAt (fun y ↦ (fderiv ℝ g (Φ y)).comp Φ.toContinuousLinearMap)
      (((ContinuousLinearMap.compL ℝ F E ℝ).flip Φ.toContinuousLinearMap).comp
        ((fderiv ℝ (fderiv ℝ g) (Φ w)).comp Φ.toContinuousLinearMap)) w :=
    ((ContinuousLinearMap.compL ℝ F E ℝ).flip Φ.toContinuousLinearMap).hasFDerivAt.comp w h2
  rw [h1.fderiv_eq, hpost.fderiv]; rfl

/-- Exact Euclidean-space PDE form of `kahlerLaplacian` matching `TauCeti.PDE` Schauder input. -/
private lemma kahlerLaplacian_eq_sum_euclidean [FiniteDimensional ℂ E]
    {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 u) (x₀ : M)
    {w : EuclideanSpace ℝ (Fin (2 * n))}
    (hw : realSplitEquiv e w ∈ (extChartAt 𝓘(ℂ, E) x₀).target) :
    kahlerLaplacian hτ u ((extChartAt 𝓘(ℂ, E) x₀).symm (realSplitEquiv e w)) =
      ∑ p : Fin (2 * n), ∑ q : Fin (2 * n),
        kahlerRealCoeff e τ x₀ (realSplitEquiv e w) p q •
          fderiv ℝ (fderiv ℝ (u ∘ (extChartAt 𝓘(ℂ, E) x₀).symm ∘ realSplitEquiv e)) w
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
  rw [kahlerLaplacian_eq_sum_kahlerRealCoeff e hτ hu x₀ hw]
  have hu_c2 : ContDiffAt ℝ 2 (u ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) (realSplitEquiv e w) :=
    (contMDiffOn_iff_contDiffOn.mp
      (hu.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))).contDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hw)
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
    rw [smul_eq_mul, ← Function.comp_assoc, fderiv_fderiv_comp_cle (realSplitEquiv e) hu_c2]

end RealChartRepresentation

/-! ### Part 2: Bounded linear Kähler Laplacian `kahlerLaplacianCLM` -/

section KahlerLaplacianCLMSec

/-- Evaluate the second Fréchet derivative of a `C^{2,α}` function on two fixed directions. -/
private def evalSecondFDerivCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0}
    (v w : F) : C2HolderSpace α F ℝ →L[ℝ] HolderSpace α F ℝ :=
  let _ : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  (HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ ℝ w)).comp
    ((HolderSpace.compLeftL (ContinuousLinearMap.apply ℝ (F →L[ℝ] ℝ) v)).comp
      C2HolderSpace.secondFDerivL)

private lemma evalSecondFDerivCLM_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} (v w : F) (u : C2HolderSpace α F ℝ) (z : F) :
    evalSecondFDerivCLM v w u z = u.secondFDeriv z v w := by
  let _ : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  simp [evalSecondFDerivCLM]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Smooth compactly supported product `A.ρChart i * kahlerRealCoeff` extended by `0`. -/
private lemma kahlerCoeffCutoff_props {n : ℕ} (e : (Fin n → ℂ) ≃L[ℂ] E)
    (A : HolomorphicAtlas E M) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    (i : Fin A.nCharts) (p q : Fin (2 * n)) :
    let g : E → ℝ := fun z ↦ by
      classical exact if z ∈ (A.chart i).target then
        A.ρChart i z * kahlerRealCoeff e τ (A.center i) z p q else 0
    ContDiff ℝ ∞ g ∧ HasCompactSupport g := by
  intro g
  refine ⟨contDiff_iff_contDiffAt.2 fun z ↦ ?_,
    HasCompactSupport.of_support_subset_isCompact (A.hasCompactSupport_ρChart i) fun z hz ↦ by
      by_contra hnot; exact hz (by classical simp [g, image_eq_zero_of_notMem_tsupport hnot])⟩
  by_cases hzt : z ∈ (A.chart i).target
  · have hnhds := (A.chart i).open_target.mem_nhds hzt
    have hcd := contDiffOn_kahlerRealCoeff e hτ (A.center i) p q
    rw [extChartAt_target_eq_chart_target A i] at hcd
    refine ((A.contDiff_ρChart i).contDiffAt.mul (hcd.contDiffAt hnhds)).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with y hy; classical simp [g, hy]
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hzt
      (A.ball₁_subset_target i (A.tsupport_ρChart_subset i h))] with y hy; classical simp [g, hy]

variable [T2Space M]

/-- Chart-level continuous linear component of `kahlerLaplacianCLM` in chart `i`. -/
private def kahlerLaplacianChartCLM (A : HolomorphicAtlas E M) {τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hτ : τ.IsKahlerForm E) {α : ℝ≥0} (hα : α ≤ 1) (i : Fin A.nCharts) :
    ManifoldC2Alpha A α →L[ℝ] HolderSpace α E ℝ :=
  let e := (Module.finBasis ℂ E).equivFunL.symm
  let L_i := ManifoldC2Alpha.localizeCLM A hα i (A.bump_spec i).1 (A.bump_spec i).2.1
    ((A.bump_spec i).2.2.1.trans (A.ball₂_subset_target i))
  ∑ p : Fin (2 * Module.finrank ℂ E), ∑ q : Fin (2 * Module.finrank ℂ E),
    let hp := kahlerCoeffCutoff_props e A hτ i p q
    ((ContinuousLinearMap.mul ℝ ℝ).compHolder₂ (contDiffCompactToHolder hα hp.1 hp.2)).comp
      ((evalSecondFDerivCLM (realSplitEquiv e (EuclideanSpace.single p 1))
        (realSplitEquiv e (EuclideanSpace.single q 1))).comp L_i)

private lemma kahlerLaplacianChartCLM_apply (A : HolomorphicAtlas E M)
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E) {α : ℝ≥0} (hα : α ≤ 1)
    (i : Fin A.nCharts) (u : ManifoldC2Alpha A α) (z : E) :
    kahlerLaplacianChartCLM A hτ hα i u z =
      A.ρChart i z * chartEval A i (kahlerLaplacian hτ (u : M → ℝ)) z := by
  let e := (Module.finBasis ℂ E).equivFunL.symm
  let L_i := ManifoldC2Alpha.localizeCLM A hα i (A.bump_spec i).1 (A.bump_spec i).2.1
    ((A.bump_spec i).2.2.1.trans (A.ball₂_subset_target i))
  simp only [kahlerLaplacianChartCLM, FunLike.coe_sum, Finset.sum_apply, HolderSpace.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compHolder₂_apply,
    evalSecondFDerivCLM_apply, ContinuousLinearMap.mul_apply', contDiffCompactToHolder_apply]
  by_cases hzb : z ∈ A.ball₁ i
  · have hzt : z ∈ (A.chart i).target := A.ball₁_subset_target i hzb
    have hzt' : z ∈ (extChartAt 𝓘(ℂ, E) (A.center i)).target := by
      rwa [extChartAt_target_eq_chart_target A i]
    have hL_ev : (L_i u : E → ℝ) =ᶠ[𝓝 z] (u : M → ℝ) ∘ (A.chart i).symm := by
      filter_upwards [isOpen_ball.mem_nhds hzb] with y hy
      rw [ManifoldC2Alpha.localizeCLM_apply, (A.bump_spec i).2.2.2.1 y (ball_subset_closedBall hy),
        one_mul, chartEval_of_mem (A.ball₁_subset_target i hy)]; rfl
    have hD2 : (L_i u).secondFDeriv z = fderiv ℝ (fderiv ℝ ((u : M → ℝ) ∘ (A.chart i).symm)) z := by
      rw [← (L_i u).fderiv_fderiv_eq z, ← (L_i u).fderiv_eq_fderiv, hL_ev.fderiv.fderiv_eq]
    have hlap : kahlerLaplacian hτ (u : M → ℝ) ((A.chart i).symm z) =
        ∑ p : Fin (2 * Module.finrank ℂ E), ∑ q : Fin (2 * Module.finrank ℂ E),
          kahlerRealCoeff e τ (A.center i) z p q *
            fderiv ℝ (fderiv ℝ ((u : M → ℝ) ∘ (A.chart i).symm)) z
              (realSplitEquiv e (EuclideanSpace.single p 1))
              (realSplitEquiv e (EuclideanSpace.single q 1)) :=
      kahlerLaplacian_eq_sum_kahlerRealCoeff e hτ (ManifoldC2Alpha.contMDiff_two u)
        (A.center i) (z := z) hzt'
    rw [chartEval_of_mem hzt, hlap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [L_i, e] at hD2 ⊢; classical simp only [hzt, ↓reduceIte, hD2]; ring
  · have hρ0 : A.ρChart i z = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hzb (A.tsupport_ρChart_subset i h)
    rw [hρ0, zero_mul]; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      classical simp

public section

/-- The Kähler Laplacian as a bounded linear operator `ManifoldC2Alpha A α →L[ℝ]
ManifoldC0Alpha A α`. -/
def kahlerLaplacianCLM (A : HolomorphicAtlas E M) {τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hτ : τ.IsKahlerForm E) {α : ℝ≥0} (hα : α ≤ 1) :
    ManifoldC2Alpha A α →L[ℝ] ManifoldC0Alpha A α :=
  (ContinuousLinearMap.pi fun i ↦ kahlerLaplacianChartCLM A hτ hα i).codRestrict
    (c0AlphaSubmodule A α) fun u ↦
      ⟨kahlerLaplacian hτ (u : M → ℝ), fun i z ↦ kahlerLaplacianChartCLM_apply A hτ hα i u z⟩

/-- Pointwise evaluation formula for `kahlerLaplacianCLM`. -/
theorem kahlerLaplacianCLM_apply (A : HolomorphicAtlas E M) {τ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hτ : τ.IsKahlerForm E) {α : ℝ≥0} (hα : α ≤ 1) (u : ManifoldC2Alpha A α) (x : M) :
    kahlerLaplacianCLM A hτ hα u x = kahlerLaplacian hτ (u : M → ℝ) x := by
  have hmem (i : Fin A.nCharts) (z : E) : (kahlerLaplacianCLM A hτ hα u).1 i z =
      A.ρChart i z * chartEval A i (kahlerLaplacian hτ (u : M → ℝ)) z :=
    kahlerLaplacianChartCLM_apply A hτ hα i u z
  have heq : kahlerLaplacianCLM A hτ hα u =
      ManifoldC0Alpha.ofComponents (kahlerLaplacianCLM A hτ hα u).1
        (kahlerLaplacian hτ (u : M → ℝ)) hmem := by
    apply Subtype.ext; ext i z; rw [hmem i z, ManifoldC0Alpha.val_eq]; congr 1; classical
    by_cases hzt : z ∈ (A.chart i).target
    · rw [chartEval_of_mem hzt, chartEval_of_mem hzt, ManifoldC0Alpha.ofComponents_apply]
    · change (if z ∈ (A.chart i).target then _ else 0) = (if z ∈ (A.chart i).target then _ else 0)
      simp [hzt]
  rw [heq, ManifoldC0Alpha.ofComponents_apply]

end

end KahlerLaplacianCLMSec

/-! ### Part 3: Global Schauder a priori estimate and zero-mean estimate -/

section GlobalSchauder

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

private lemma holderOnWith_mono_const {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C₁ C₂ α : ℝ≥0} {f : X → Y} {s : Set X} (hC : C₁ ≤ C₂) (h : HolderOnWith C₁ α f s) :
    HolderOnWith C₂ α f s :=
  HolderOnWith.of_dist_le fun _ hx _ hy ↦ (h.dist_le hx hy).trans
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hC) (Real.rpow_nonneg dist_nonneg _))

/-- Uniform convergence on a compact measure space implies convergence of integrals. -/
private lemma tendsto_integral_of_tendstoUniformly {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℕ → X → ℝ} {g : X → ℝ} (hf : ∀ k, Continuous (f k)) (hg : Continuous g)
    (hunif : TendstoUniformly f g atTop) :
    Tendsto (fun k ↦ ∫ x, f k x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hunif
    (ε / (μ.real Set.univ + 1)) (div_pos hε (by positivity)))
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub
    ((hf k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  calc |∫ x, (f k x - g x) ∂μ| ≤ ∫ x, |f k x - g x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _x, (ε / (μ.real Set.univ + 1)) ∂μ := integral_mono_of_nonneg
        (ae_of_all _ fun _ ↦ abs_nonneg _) (integrable_const _) (ae_of_all _ fun x ↦ by
          have h := hN k hk x; rw [Real.dist_eq, abs_sub_comm] at h; exact h.le)
    _ = (ε / (μ.real Set.univ + 1)) * μ.real Set.univ := by rw [integral_const, smul_eq_mul]; ring
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [ENNReal.toReal_nonneg (a := μ Set.univ)]

/-- Compactness lemma: a continuous family of symmetric positive-definite matrices on a compact
set `K ⊆ EuclideanSpace ℝ (Fin d)` is uniformly elliptic on `K`. -/
private lemma exists_uniformlyEllipticOn_of_continuousOn_posDef {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (ha_ij : ∀ i j, ContinuousOn (fun z ↦ a z i j) K) (hpd : ∀ z ∈ K, (a z).PosDef) :
    ∃ lam Lam : ℝ, TauCeti.PDE.UniformlyEllipticOn K a lam Lam := by
  by_cases hKne : K.Nonempty
  · by_cases hd : d = 0
    · refine ⟨1, 1, TauCeti.PDE.uniformlyEllipticOn_iff.mpr
        ⟨one_pos, le_rfl, fun _ _ ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩⟩ <;>
      · rw [show ξ = 0 by ext i; exact Fin.elim0 (hd ▸ i)]; simp
    · let S : Set (EuclideanSpace ℝ (Fin d)) := sphere 0 1
      have hSne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1, by simp [S]⟩
      let Q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
        fun q ↦ ∑ i, ∑ j, q.2 i * (a q.1 i j * q.2 j)
      have hQ_eq (z ξ : EuclideanSpace ℝ (Fin d)) : (a z).toQuadraticForm' ξ = Q (z, ξ) := by
        simp only [Q, Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
      have hsum_cont : ∀ (s : Finset (Fin d)) {t : Set (EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d))} (F : Fin d → EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) → ℝ),
          (∀ i ∈ s, ContinuousOn (F i) t) → ContinuousOn (fun x ↦ ∑ i ∈ s, F i x) t := by
        intro s t F hF; classical induction s using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | insert x s hx ih =>
          exact ((hF x (Finset.mem_insert_self x s)).add
            (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))).congr
            fun q _ ↦ by simp [Finset.sum_insert hx]
      have hcont_q : ContinuousOn Q (K ×ˢ S) :=
        hsum_cont Finset.univ _ fun i _ ↦ hsum_cont Finset.univ _ fun j _ ↦
          (((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn).mul
            (((ha_ij i j).comp continuousOn_fst
              (fun (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
                (hq : q ∈ K ×ˢ S) ↦ hq.1)).mul
              (((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn))
      obtain ⟨⟨z₀, ξ₀⟩, ⟨hz₀, hξ₀⟩, hmin⟩ :=
        (hK.prod (isCompact_sphere 0 1)).exists_isMinOn (hKne.prod hSne) hcont_q
      let lam : ℝ := Q (z₀, ξ₀)
      have hlam : 0 < lam := by
        have hne : (ξ₀ : Fin d → ℝ) ≠ 0 := fun h0 ↦ by
          have hξ0' : ξ₀ = 0 := by ext i; exact congrFun h0 i
          rw [mem_sphere_zero_iff_norm, hξ0', norm_zero] at hξ₀; norm_num at hξ₀
        dsimp only [lam]; rw [← hQ_eq z₀ ξ₀, Matrix.toQuadraticForm'_apply]
        simpa using (hpd z₀ hz₀).dotProduct_mulVec_pos hne
      choose M hM using fun i j ↦ hK.exists_bound_of_continuousOn (ha_ij i j)
      let Lam : ℝ := max lam (∑ i, ∑ j, max (M i j) 0)
      refine ⟨lam, Lam, TauCeti.PDE.uniformlyEllipticOn_iff.mpr
        ⟨hlam, le_max_left _ _, fun z hz ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩⟩
      · by_cases hξ0 : ξ = 0
        · simp [hξ0, Matrix.toQuadraticForm'_apply]
        · have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
          let u : EuclideanSpace ℝ (Fin d) := ‖ξ‖⁻¹ • ξ
          have huS : u ∈ S := by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
              inv_mul_cancel₀ hn.ne']
          have hle : lam ≤ Q (z, u) := hmin ⟨hz, huS⟩
          have hscale : (a z).toQuadraticForm' ξ = ‖ξ‖ ^ 2 * Q (z, u) := by
            rw [← hQ_eq z u]
            simp only [Matrix.toQuadraticForm'_apply, u, WithLp.ofLp_smul, Matrix.mulVec_smul,
              dotProduct_smul, smul_dotProduct, smul_eq_mul]; field_simp [hn.ne']
          rw [hscale]; nlinarith [sq_nonneg ‖ξ‖]
      · calc |(η : Fin d → ℝ) ⬝ᵥ (a z *ᵥ (ξ : Fin d → ℝ))|
            = |∑ i, ∑ j, η i * (a z i j * ξ j)| := by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          _ ≤ ∑ i, ∑ j, |η i * (a z i j * ξ j)| := (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ i, ∑ j, ‖η‖ * (max (M i j) 0 * ‖ξ‖) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul, abs_mul]
                have hηi : |η i| ≤ ‖η‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le η i
                have hξj : |ξ j| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
                have haij : |a z i j| ≤ max (M i j) 0 :=
                  (show |a z i j| ≤ M i j by simpa [Real.norm_eq_abs] using hM i j z hz).trans
                    (le_max_left _ _)
                gcongr
          _ = (∑ i, ∑ j, max (M i j) 0) * ‖η‖ * ‖ξ‖ := by
              simp only [← Finset.mul_sum, ← Finset.sum_mul]; ring
          _ ≤ Lam * ‖η‖ * ‖ξ‖ := by gcongr; exact le_max_right _ _
  · rw [not_nonempty_iff_eq_empty] at hKne
    exact ⟨1, 1, TauCeti.PDE.uniformlyEllipticOn_iff.mpr
      ⟨one_pos, le_rfl, fun _ hx ↦ (hKne ▸ hx).elim⟩⟩

omit [FiniteDimensional ℂ E] in
/-- Pullback of a `HolderOnWith` bound on `iteratedFDeriv ℝ 2 (g ∘ Φ)` along `Φ : F ≃L[ℝ] E`. -/
private lemma holderOnWith_iteratedFDeriv_two_of_comp_cle {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Φ : F ≃L[ℝ] E) {α : ℝ≥0} {C : ℝ≥0} {s : Set E} {g : E → ℝ}
    (hg : ∀ z ∈ s, ContDiffAt ℝ 2 g z)
    (hH : HolderOnWith C α (iteratedFDeriv ℝ 2 (g ∘ Φ)) (Φ.symm '' s)) :
    HolderOnWith (C * (‖Φ.symm.toContinuousLinearMap‖₊ ^ 2 *
        ‖Φ.symm.toContinuousLinearMap‖₊ ^ (α : ℝ))) α (iteratedFDeriv ℝ 2 g) s := by
  rw [← holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two]
  have hH' := (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two (g ∘ Φ)).2 hH
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm]
  have hbound : ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y‖ ≤
      ‖Φ.symm.toContinuousLinearMap‖ ^ 2 *
        ‖fderiv ℝ (fderiv ℝ (g ∘ Φ)) (Φ.symm x) - fderiv ℝ (fderiv ℝ (g ∘ Φ)) (Φ.symm y)‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have heq : (fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y) u v =
        (fderiv ℝ (fderiv ℝ (g ∘ Φ)) (Φ.symm x) - fderiv ℝ (fderiv ℝ (g ∘ Φ)) (Φ.symm y))
          (Φ.symm u) (Φ.symm v) := by
      simp only [sub_apply]; rw [fderiv_fderiv_comp_cle Φ (by simpa using hg x hx),
        fderiv_fderiv_comp_cle Φ (by simpa using hg y hy)]; simp
    rw [heq]
    calc ‖(fderiv ℝ (fderiv ℝ (g ∘ Φ)) (Φ.symm x) - fderiv ℝ (fderiv ℝ (g ∘ Φ)) (Φ.symm y))
            (Φ.symm u) (Φ.symm v)‖
        ≤ ‖fderiv ℝ (fderiv ℝ (g ∘ Φ)) (Φ.symm x) - fderiv ℝ (fderiv ℝ (g ∘ Φ)) (Φ.symm y)‖ *
            (‖Φ.symm.toContinuousLinearMap‖ * ‖u‖) * (‖Φ.symm.toContinuousLinearMap‖ * ‖v‖) := by
          refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
          gcongr <;> exact Φ.symm.toContinuousLinearMap.le_opNorm _
      _ = ‖Φ.symm.toContinuousLinearMap‖ ^ 2 *
            ‖fderiv ℝ (fderiv ℝ (g ∘ Φ)) (Φ.symm x) - fderiv ℝ (fderiv ℝ (g ∘ Φ)) (Φ.symm y)‖ *
            ‖u‖ * ‖v‖ := by ring
  have hstep := hH'.dist_le ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; rw [dist_eq_norm] at hstep
  have hrpow : dist (Φ.symm x) (Φ.symm y) ^ (α : ℝ) ≤
      ‖Φ.symm.toContinuousLinearMap‖ ^ (α : ℝ) * dist x y ^ (α : ℝ) := by
    rw [← Real.mul_rpow (norm_nonneg _) dist_nonneg]
    refine Real.rpow_le_rpow dist_nonneg ?_ α.coe_nonneg
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact Φ.symm.toContinuousLinearMap.le_opNorm _
  calc ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y‖
      ≤ ‖Φ.symm.toContinuousLinearMap‖ ^ 2 * ((C : ℝ) * dist (Φ.symm x) (Φ.symm y) ^ (α : ℝ)) :=
        hbound.trans (mul_le_mul_of_nonneg_left hstep (sq_nonneg _))
    _ ≤ ‖Φ.symm.toContinuousLinearMap‖ ^ 2 *
          ((C : ℝ) * (‖Φ.symm.toContinuousLinearMap‖ ^ (α : ℝ) * dist x y ^ (α : ℝ))) := by gcongr
    _ = ((C * (‖Φ.symm.toContinuousLinearMap‖₊ ^ 2 *
          ‖Φ.symm.toContinuousLinearMap‖₊ ^ (α : ℝ)) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
        simp [NNReal.coe_mul, NNReal.coe_rpow]; ring

/-- Chart-level Schauder estimate on `A.ball₁ i` when `Module.finrank ℂ E = m + 1`. -/
private lemma exists_chart_schauder_bounds_pos {m : ℕ} (hm : Module.finrank ℂ E = m + 1)
    (A : HolomorphicAtlas E M) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (i : Fin A.nCharts) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ManifoldC2Alpha A α) (M₀ : ℝ), 0 ≤ M₀ → (∀ x : M, |u x| ≤ M₀) →
      (∀ z ∈ A.ball₁ i,
        ‖fderiv ℝ ((u : M → ℝ) ∘ (A.chart i).symm) z‖ ≤
          C * (‖kahlerLaplacianCLM A hτ hα1.le u‖ + M₀) ∧
        ‖fderiv ℝ (fderiv ℝ ((u : M → ℝ) ∘ (A.chart i).symm)) z‖ ≤
          C * (‖kahlerLaplacianCLM A hτ hα1.le u‖ + M₀)) ∧
      HolderOnWith (C * (‖kahlerLaplacianCLM A hτ hα1.le u‖ + M₀)).toNNReal α
        (fderiv ℝ (fderiv ℝ ((u : M → ℝ) ∘ (A.chart i).symm))) (A.ball₁ i) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let e : (Fin (m + 1) → ℂ) ≃L[ℂ] E :=
    ((Module.finBasis ℂ E).reindex (finCongr hm)).equivFunL.symm
  let Φ : EuclideanSpace ℝ (Fin (2 * (m + 1))) ≃L[ℝ] E := realSplitEquiv e
  set c_i : E := A.chart i (A.center i); set r_i : ℝ := A.r i; have hr_pos : 0 < r_i := A.r_pos i
  set K_i : Set E := closedBall c_i (3 / 2 * r_i)
  have hK_sub : K_i ⊆ A.ball₂ i := closedBall_subset_ball (by linarith)
  set K' := Φ.symm '' K_i; set W' := Φ ⁻¹' A.ball₂ i
  have hK'_comp : IsCompact K' := (isCompact_closedBall c_i _).image Φ.symm.continuous
  have hW'_open : IsOpen W' := isOpen_ball.preimage Φ.continuous
  have hKW' : K' ⊆ W' := by
    rintro _ ⟨z, hz, rfl⟩; change Φ (Φ.symm z) ∈ A.ball₂ i; rw [Φ.apply_symm_apply]; exact hK_sub hz
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hK'_comp.exists_thickening_subset_open hW'_open hKW'
  set δ : ℝ := δ₀ / 3; have hδ_pos : 0 < δ := by positivity
  set T' := cthickening (2 * δ) K'
  have hT'_sub_W' : T' ⊆ W' :=
    (cthickening_subset_thickening' hδ₀_pos (by dsimp [δ]; linarith) K').trans hδ₀_sub
  have hT'_comp : IsCompact T' := by
    obtain ⟨R, hR⟩ := hK'_comp.isBounded.subset_closedBall 0
    refine (isCompact_closedBall 0 (R + δ₀)).of_isClosed_subset isClosed_cthickening fun w hw ↦ ?_
    obtain ⟨w₀, hw₀, hww₀⟩ := mem_thickening_iff.mp
      (cthickening_subset_thickening' hδ₀_pos (by dsimp [δ]; linarith) K' hw)
    rw [mem_closedBall]; linarith [dist_triangle w w₀ 0, mem_closedBall.mp (hR hw₀)]
  let a (w : EuclideanSpace ℝ (Fin (2 * (m + 1)))) := kahlerRealCoeff e τ (A.center i) (Φ w)
  have hΦW'_sub : ∀ w ∈ W', Φ w ∈ (extChartAt 𝓘(ℂ, E) (A.center i)).target := fun w hw ↦ by
    rw [extChartAt_target_eq_chart_target A i]; exact A.ball₂_subset_target i hw
  have ha_cd (p q : Fin (2 * (m + 1))) : ContDiffOn ℝ ∞ (fun w ↦ a w p q) W' :=
    (contDiffOn_kahlerRealCoeff e hτ (A.center i) p q).comp
      Φ.toContinuousLinearMap.contDiff.contDiffOn hΦW'_sub
  obtain ⟨lam, Lam, hUE⟩ := exists_uniformlyEllipticOn_of_continuousOn_posDef hT'_comp
    (fun p q ↦ (ha_cd p q).continuousOn.mono hT'_sub_W')
    (fun w hw ↦ kahlerRealCoeff_posDef e hτ (A.center i) (hΦW'_sub w (hT'_sub_W' hw)))
  choose Ka_ij hKa_ij using fun p q : Fin (2 * (m + 1)) ↦
    (isCkAlphaLoc_of_contDiffOn_infty (k := 0) hα1.le hW'_open
      (ha_cd p q)).holderOnWith_compact_zero hW'_open hT'_comp hT'_sub_W'
  let Ka : ℝ≥0 := ∑ p : Fin (2 * (m + 1)), ∑ q : Fin (2 * (m + 1)), Ka_ij p q
  have hKa (p q : Fin (2 * (m + 1))) : HolderOnWith Ka α (fun w ↦ a w p q) T' :=
    holderOnWith_mono_const
      ((Finset.single_le_sum (f := fun q' ↦ Ka_ij p q') (fun _ _ ↦ bot_le)
          (Finset.mem_univ q)).trans
        (Finset.single_le_sum (f := fun p' ↦ ∑ q', Ka_ij p' q') (fun _ _ ↦ bot_le)
          (Finset.mem_univ p))) (hKa_ij p q)
  obtain ⟨η, hη_sm, hη_supp, hη_sub, hη_one, _, _⟩ :=
    exists_smooth_cutoff_on_open (hT'_comp.image Φ.continuous) isOpen_ball
      (by rintro _ ⟨w, hw, rfl⟩; exact hT'_sub_W' hw)
  let locF := ManifoldC0Alpha.localizeCLM A hα1.le i hη_sm hη_supp
    (hη_sub.trans (A.ball₂_subset_target i))
  obtain ⟨C_sc, hC_sc_nn, hSchauder⟩ := open TauCeti.PDE in
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le
      (n := 2 * m + 1) hα0 hα1 lam Lam (Ka * δ ^ (α : ℝ)).toNNReal
  let L_loc : ℝ := ‖locF‖ * ‖Φ.toContinuousLinearMap‖ ^ (α : ℝ)
  let C_eucl : ℝ := C_sc * max (δ ^ (-(2 + (α : ℝ)))) L_loc
  let fac_pull : ℝ :=
    ‖Φ.symm.toContinuousLinearMap‖ ^ 2 * ‖Φ.symm.toContinuousLinearMap‖ ^ (α : ℝ)
  let δ' : ℝ := δ / (‖Φ.symm.toContinuousLinearMap‖ + 1)
  have hδ'_pos : 0 < δ' := div_pos hδ_pos (by positivity)
  let fac_patch : ℝ := 2 * (3 / 2 * r_i) / δ' + 1
  have hfac_patch_nn : 0 ≤ fac_patch := by positivity
  let C_H2 : ℝ := C_eucl * fac_pull * fac_patch
  obtain ⟨K_int, hK_int_nn, hInt⟩ :=
    exists_norm_fderiv_and_secondFDeriv_le_of_c0_holder (E := E) (r := r_i / 4) (by positivity) α
  let C_tot : ℝ := max (K_int * (1 + C_H2)) C_H2
  refine ⟨C_tot, le_trans (by positivity) (le_max_right _ _), fun u M₀ hM₀ hM₀_bd ↦ ?_⟩
  set S : ℝ := ‖kahlerLaplacianCLM A hτ hα1.le u‖ + M₀
  have hS_nn : 0 ≤ S := add_nonneg (norm_nonneg _) hM₀
  have hM0_le_S : M₀ ≤ S := le_add_of_nonneg_left (norm_nonneg _)
  set g : E → ℝ := (u : M → ℝ) ∘ (A.chart i).symm
  have hg_loc : IsCkAlphaLoc 2 α g (A.chart i).target := by
    have h := ManifoldC2Alpha.isCkAlphaLoc_extChartAt A hα1.le u (A.center i)
    rwa [extChartAt_target_eq_chart_target A i] at h
  have hgΦ_loc : IsCkAlphaLoc 2 α (g ∘ Φ) W' :=
    (hg_loc.mono isOpen_ball (A.ball₂_subset_target i)).comp_cle_right Φ
  have hloc_eucl (w : EuclideanSpace ℝ (Fin (2 * (m + 1)))) (hw : w ∈ K') :
      HolderOnWith (C_eucl * S).toNNReal α (iteratedFDeriv ℝ 2 (g ∘ Φ)) (closedBall w δ) := by
    have hsubT : ball w (2 * δ) ⊆ T' := fun y hy ↦
      mem_cthickening_of_dist_le y w (2 * δ) K' hw (mem_ball.mp hy).le
    have hsubW : ball w (2 * δ) ⊆ W' := hsubT.trans hT'_sub_W'
    have hK_rhs : HolderOnWith (L_loc * ‖kahlerLaplacianCLM A hτ hα1.le u‖).toNNReal α
        (fun y ↦ ∑ p, ∑ q, a y p q • fderiv ℝ (fderiv ℝ (g ∘ Φ)) y
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) (ball w (2 * δ)) := by
      refine HolderOnWith.of_dist_le fun y₁ hy₁ y₂ hy₂ ↦ ?_
      have heq_y (y : EuclideanSpace ℝ (Fin (2 * (m + 1)))) (hy : y ∈ ball w (2 * δ)) :
          (∑ p, ∑ q, a y p q • fderiv ℝ (fderiv ℝ (g ∘ Φ)) y
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) =
            locF (kahlerLaplacianCLM A hτ hα1.le u) (Φ y) := by
        have hyT := hsubT hy
        have hΦy_ext := hΦW'_sub y (hT'_sub_W' hyT)
        have hΦy_tgt : Φ y ∈ (A.chart i).target := by
          rwa [extChartAt_target_eq_chart_target A i] at hΦy_ext
        have hlap := kahlerLaplacian_eq_sum_euclidean e hτ (ManifoldC2Alpha.contMDiff_two u)
          (A.center i) hΦy_ext
        rw [show (∑ p, ∑ q, a y p q • fderiv ℝ (fderiv ℝ (g ∘ Φ)) y
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) =
            kahlerLaplacian hτ (u : M → ℝ) ((A.chart i).symm (Φ y)) from hlap.symm,
          ManifoldC0Alpha.localizeCLM_apply, hη_one (Φ y) ⟨y, hyT, rfl⟩, one_mul,
          chartEval_of_mem hΦy_tgt, kahlerLaplacianCLM_apply]
      rw [heq_y y₁ hy₁, heq_y y₂ hy₂, Real.coe_toNNReal _ (by positivity)]
      let hF := locF (kahlerLaplacianCLM A hτ hα1.le u)
      have h1 : dist (hF (Φ y₁)) (hF (Φ y₂)) ≤ ‖hF‖ * dist (Φ y₁) (Φ y₂) ^ (α : ℝ) := by
        have hle : (nnHolderNorm α (hF : E → ℝ) : ℝ) ≤ ‖hF‖ := by
          rw [HolderSpace.norm_def, HolderSpace.coe_toBoundedContinuousFunction]
          linarith [norm_nonneg hF.toBoundedContinuousFunction]
        exact (hF.holderWith.dist_le (Φ y₁) (Φ y₂)).trans
          (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg dist_nonneg _))
      have h3 : dist (Φ y₁) (Φ y₂) ^ (α : ℝ) ≤
          ‖Φ.toContinuousLinearMap‖ ^ (α : ℝ) * dist y₁ y₂ ^ (α : ℝ) := by
        rw [← Real.mul_rpow (norm_nonneg _) dist_nonneg]
        refine Real.rpow_le_rpow dist_nonneg ?_ α.coe_nonneg
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact Φ.toContinuousLinearMap.le_opNorm _
      calc dist (hF (Φ y₁)) (hF (Φ y₂))
          ≤ (‖locF‖ * ‖kahlerLaplacianCLM A hτ hα1.le u‖) *
              (‖Φ.toContinuousLinearMap‖ ^ (α : ℝ) * dist y₁ y₂ ^ (α : ℝ)) :=
            h1.trans (mul_le_mul (locF.le_opNorm _) h3 (Real.rpow_nonneg dist_nonneg _)
              (by positivity))
        _ = L_loc * ‖kahlerLaplacianCLM A hτ hα1.le u‖ * dist y₁ y₂ ^ (α : ℝ) := by
            dsimp [L_loc]; ring
    obtain ⟨hUE1, hUE2, hUE3⟩ := TauCeti.PDE.uniformlyEllipticOn_iff.mp hUE
    have hraw := hSchauder (a := a) (x₀ := w) (r := δ) (Ka := Ka) (Mu := M₀.toNNReal)
      (K := (L_loc * ‖kahlerLaplacianCLM A hτ hα1.le u‖).toNNReal) (u := g ∘ Φ) hδ_pos
      (TauCeti.PDE.uniformlyEllipticOn_iff.mpr ⟨hUE1, hUE2, fun y hy ↦ hUE3 (hsubT hy)⟩)
      (fun p q ↦ (hKa p q).mono hsubT) (by rw [Real.coe_toNNReal _ (by positivity)])
      (hgΦ_loc.1.mono hsubW) (fun y _ ↦ by rw [Real.coe_toNNReal _ hM₀]; exact hM₀_bd _)
      (fun ρ hρ ↦ hgΦ_loc.holderOnWith_compact hW'_open (isCompact_closedBall w ρ)
        ((closedBall_subset_ball hρ).trans hsubW)) hK_rhs
    refine holderOnWith_mono_const ?_ hraw
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal (C_eucl * S) (by positivity), Real.coe_toNNReal M₀ hM₀,
      Real.coe_toNNReal (L_loc * ‖kahlerLaplacianCLM A hτ hα1.le u‖) (by positivity)]
    have hsum_le : δ ^ (-(2 + (α : ℝ))) * M₀ + L_loc * ‖kahlerLaplacianCLM A hτ hα1.le u‖ ≤
        max (δ ^ (-(2 + (α : ℝ)))) L_loc * S := by
      have h1 := le_max_left (δ ^ (-(2 + (α : ℝ)))) L_loc
      have h2 := le_max_right (δ ^ (-(2 + (α : ℝ)))) L_loc
      have hn := norm_nonneg (kahlerLaplacianCLM A hτ hα1.le u); nlinarith
    calc C_sc * (δ ^ (-(2 + (α : ℝ))) * M₀ + L_loc * ‖kahlerLaplacianCLM A hτ hα1.le u‖)
        ≤ C_sc * (max (δ ^ (-(2 + (α : ℝ)))) L_loc * S) :=
          mul_le_mul_of_nonneg_left hsum_le hC_sc_nn
      _ = C_eucl * S := by dsimp [C_eucl]; ring
  have hloc_E (z : E) (hz : z ∈ K_i) :
      HolderOnWith ((C_eucl * S).toNNReal * (‖Φ.symm.toContinuousLinearMap‖₊ ^ 2 *
        ‖Φ.symm.toContinuousLinearMap‖₊ ^ (α : ℝ))) α
        (iteratedFDeriv ℝ 2 g) (closedBall z δ' ∩ K_i) := by
    have himg : Φ.symm '' (closedBall z δ' ∩ K_i) ⊆ closedBall (Φ.symm z) δ := by
      rintro _ ⟨y, hy, rfl⟩; rw [mem_closedBall, dist_eq_norm, ← map_sub]
      have hyz : ‖y - z‖ ≤ δ' := by simpa [mem_closedBall, dist_eq_norm] using hy.1
      calc ‖Φ.symm (y - z)‖ ≤ ‖Φ.symm.toContinuousLinearMap‖ * ‖y - z‖ :=
            Φ.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ (‖Φ.symm.toContinuousLinearMap‖ + 1) * δ' := by
            nlinarith [norm_nonneg Φ.symm.toContinuousLinearMap]
        _ = δ := mul_div_cancel₀ δ (by positivity)
    exact holderOnWith_iteratedFDeriv_two_of_comp_cle Φ
      (fun y hy ↦ hg_loc.1.contDiffAt ((A.chart i).open_target.mem_nhds
        (A.ball₂_subset_target i (hK_sub hy.2))))
      ((hloc_eucl (Φ.symm z) ⟨z, hz, rfl⟩).mono himg)
  have hK_holder : HolderOnWith (C_H2 * S).toNNReal α (iteratedFDeriv ℝ 2 g) K_i := by
    refine holderOnWith_mono_const ?_
      (holderOnWith_closedBall_of_local_delta (by positivity : 0 < 3 / 2 * r_i) hδ'_pos hloc_E)
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_rpow, coe_nnNorm,
      Real.coe_toNNReal _ hfac_patch_nn, Real.coe_toNNReal (C_eucl * S) (by positivity),
      C_H2, fac_pull, fac_patch]; exact le_of_eq (by ring)
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · have hsubK : ball z (2 * (r_i / 4)) ⊆ K_i := fun y hy ↦ by
      rw [mem_closedBall]; linarith [dist_triangle y z c_i, mem_ball.mp hy, mem_ball.mp hz]
    have hder := hInt z g M₀ (C_H2 * S) hM₀ (by positivity)
      (hg_loc.1.mono (hsubK.trans (hK_sub.trans (A.ball₂_subset_target i))))
      (fun y _ ↦ hM₀_bd _) (hK_holder.mono hsubK) z (mem_ball_self (by positivity))
    have hbound_S : K_int * (M₀ + C_H2 * S) ≤ C_tot * S :=
      calc K_int * (M₀ + C_H2 * S) ≤ K_int * (S + C_H2 * S) := by gcongr
        _ = K_int * (1 + C_H2) * S := by ring
        _ ≤ C_tot * S := mul_le_mul_of_nonneg_right (le_max_left _ _) hS_nn
    exact ⟨hder.1.trans hbound_S, hder.2.trans hbound_S⟩
  · rw [holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two]
    refine holderOnWith_mono_const ?_ (hK_holder.mono
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))))
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hS_nn

/-- Global Schauder a priori estimate: `‖u‖_{C^{2,α}} ≤ C (‖Δ_τ u‖_{C^{0,α}} + sup |u|)`. -/
private theorem exists_manifoldC2Alpha_norm_le_laplacian_add_c0
    (A : HolomorphicAtlas E M) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : ManifoldC2Alpha A α) (M₀ : ℝ), 0 ≤ M₀ → (∀ x : M, |u x| ≤ M₀) →
      ‖u‖ ≤ C * (‖kahlerLaplacianCLM A hτ hα1.le u‖ + M₀) := by
  obtain ⟨C_loc, hC_loc_nn, hloc_bd⟩ := ManifoldC2Alpha.norm_le_of_local_bounds A hα1.le
  by_cases hdim : Module.finrank ℂ E = 0
  · have hsubE : Subsingleton E := (Module.finrank_zero_iff (R := ℂ) (M := E)).mp hdim
    refine ⟨C_loc + 1, by positivity, fun u M₀ hM₀ hM₀_bd ↦ ?_⟩
    have hbd := hloc_bd u M₀.toNNReal 0 0 0 fun i ↦ by
      have hf0 (z : E) : fderiv ℝ ((u : M → ℝ) ∘ (A.chart i).symm) z = 0 := by
        ext v; rw [Subsingleton.elim v 0]; simp
      have hs0 (z : E) : fderiv ℝ (fderiv ℝ ((u : M → ℝ) ∘ (A.chart i).symm)) z = 0 := by
        ext v w; rw [Subsingleton.elim v 0]; simp
      refine ⟨fun z _ ↦ ⟨by rw [Real.coe_toNNReal _ hM₀]; exact hM₀_bd _, by simp [hf0],
        by simp [hs0]⟩, HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp [hs0]⟩
    simp only [NNReal.coe_zero, add_zero, Real.coe_toNNReal _ hM₀] at hbd
    have hn := norm_nonneg (kahlerLaplacianCLM A hτ hα1.le u)
    calc ‖u‖ ≤ C_loc * M₀ := hbd
      _ ≤ (C_loc + 1) * (‖kahlerLaplacianCLM A hτ hα1.le u‖ + M₀) := by nlinarith
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hdim
    choose Ci hCi_nn hCi using fun i : Fin A.nCharts ↦
      exists_chart_schauder_bounds_pos hm A hτ hα0 hα1 i
    let K : ℝ := ∑ i : Fin A.nCharts, Ci i
    have hK_nn : 0 ≤ K := Finset.sum_nonneg fun i _ ↦ hCi_nn i
    refine ⟨C_loc * (1 + 3 * K) + 1, by positivity, fun u M₀ hM₀ hM₀_bd ↦ ?_⟩
    set S : ℝ := ‖kahlerLaplacianCLM A hτ hα1.le u‖ + M₀
    have hS_nn : 0 ≤ S := add_nonneg (norm_nonneg _) hM₀
    have hM0_le : M₀ ≤ S := le_add_of_nonneg_left (norm_nonneg _)
    have hKS_nn : 0 ≤ K * S := mul_nonneg hK_nn hS_nn
    have hbd := hloc_bd u M₀.toNNReal (K * S).toNNReal (K * S).toNNReal (K * S).toNNReal fun i ↦ by
      have hKi : Ci i ≤ K := Finset.single_le_sum (fun j _ ↦ hCi_nn j) (Finset.mem_univ i)
      have hci := hCi i u M₀ hM₀ hM₀_bd
      refine ⟨fun z hz ↦ ⟨by rw [Real.coe_toNNReal _ hM₀]; exact hM₀_bd _,
        by rw [Real.coe_toNNReal _ hKS_nn]; exact (hci.1 z hz).1.trans (by gcongr),
        by rw [Real.coe_toNNReal _ hKS_nn]; exact (hci.1 z hz).2.trans (by gcongr)⟩,
        holderOnWith_mono_const (by rw [← NNReal.coe_le_coe,
          Real.coe_toNNReal _ (mul_nonneg (hCi_nn i) hS_nn), Real.coe_toNNReal _ hKS_nn]; gcongr)
          hci.2⟩
    rw [Real.coe_toNNReal _ hM₀, Real.coe_toNNReal _ hKS_nn] at hbd
    calc ‖u‖ ≤ C_loc * (M₀ + K * S + K * S + K * S) := hbd
      _ ≤ C_loc * (S + K * S + K * S + K * S) := by gcongr
      _ = C_loc * (1 + 3 * K) * S := by ring
      _ ≤ (C_loc * (1 + 3 * K) + 1) * S := by nlinarith

omit [T2Space M] in
/-- Pointwise convergence of `kahlerLaplacian` from pointwise convergence of second derivatives in
every preferred chart `extChartAt 𝓘(ℂ, E) x₀`. -/
private lemma tendsto_kahlerLaplacian_of_tendsto_secondFDeriv
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E) {u : ℕ → M → ℝ} {v : M → ℝ}
    (hu : ∀ k, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (u k)) (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 v) (x₀ : M)
    (hlim : Tendsto (fun k ↦ fderiv ℝ (fderiv ℝ (u k ∘ (extChartAt 𝓘(ℂ, E) x₀).symm))
        (extChartAt 𝓘(ℂ, E) x₀ x₀)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ (v ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)) (extChartAt 𝓘(ℂ, E) x₀ x₀)))) :
    Tendsto (fun k ↦ kahlerLaplacian hτ (u k) x₀) atTop (𝓝 (kahlerLaplacian hτ v x₀)) := by
  let e := (Module.finBasis ℂ E).equivFunL.symm
  have hrewrite (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 f) : kahlerLaplacian hτ f x₀ =
      ∑ p : Fin (2 * Module.finrank ℂ E), ∑ q : Fin (2 * Module.finrank ℂ E),
        kahlerRealCoeff e τ x₀ (extChartAt 𝓘(ℂ, E) x₀ x₀) p q *
          fderiv ℝ (fderiv ℝ (f ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)) (extChartAt 𝓘(ℂ, E) x₀ x₀)
            (realSplitEquiv e (EuclideanSpace.single p 1))
            (realSplitEquiv e (EuclideanSpace.single q 1)) := by
    have h := kahlerLaplacian_eq_sum_kahlerRealCoeff e hτ hf x₀ (mem_extChartAt_target x₀)
    rwa [extChartAt_to_inv] at h
  simp_rw [hrewrite _ (hu _), hrewrite v hv]
  refine tendsto_finsetSum Finset.univ fun p _ ↦ tendsto_finsetSum Finset.univ fun q _ ↦
    tendsto_const_nhds.mul ((((ContinuousLinearMap.apply ℝ ℝ _).continuous.comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) _).continuous).tendsto _).comp hlim)

/-- Zero-mean global Schauder estimate: on a compact connected Kähler manifold,
`‖u‖_{C^{2,α}} ≤ C ‖Δ_τ u‖_{C^{0,α}}` for all `u ∈ ManifoldC2AlphaZero A hτ α`. -/
private theorem exists_manifoldC2AlphaZero_norm_le_laplacian [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] (A : HolomorphicAtlas E M)
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ManifoldC2AlphaZero A hτ α,
      ‖(u : ManifoldC2Alpha A α)‖ ≤
        C * ‖kahlerLaplacianCLM A hτ hα1.le (u : ManifoldC2Alpha A α)‖ := by
  let μ := hτ.kahlerVolMeasure; have : IsFiniteMeasure μ := hτ.isFiniteMeasure_kahlerVolMeasure
  obtain ⟨C_ap, hC_ap_pos, hAp⟩ := exists_manifoldC2Alpha_norm_le_laplacian_add_c0 A hτ hα0 hα1
  by_contra hno; push Not at hno
  have hbad (k : ℕ) : ∃ u : ManifoldC2AlphaZero A hτ α, ‖(u : ManifoldC2Alpha A α)‖ = 1 ∧
      ‖kahlerLaplacianCLM A hτ hα1.le (u : ManifoldC2Alpha A α)‖ < ((k : ℝ) + 1)⁻¹ := by
    obtain ⟨w, hw⟩ := hno ((k : ℝ) + 1) (by positivity)
    have hwn_pos : 0 < ‖(w : ManifoldC2Alpha A α)‖ := lt_of_le_of_lt (by positivity) hw
    refine ⟨‖(w : ManifoldC2Alpha A α)‖⁻¹ • w, ?_, ?_⟩
    · change ‖‖(w : ManifoldC2Alpha A α)‖⁻¹ • (w : ManifoldC2Alpha A α)‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn_pos.le), inv_mul_cancel₀ hwn_pos.ne']
    · change ‖kahlerLaplacianCLM A hτ hα1.le
          (‖(w : ManifoldC2Alpha A α)‖⁻¹ • (w : ManifoldC2Alpha A α))‖ < _
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn_pos.le),
        inv_mul_lt_iff₀ hwn_pos, ← div_eq_mul_inv,
        lt_div_iff₀' (by positivity : (0 : ℝ) < (k : ℝ) + 1)]; exact hw
  choose v hv_norm hv_lap using hbad
  obtain ⟨φ, w, hφ_mono, _, hφ_lim⟩ :=
    ManifoldC2Alpha.exists_subseq_c2_tendsto A hα0 (u := fun k ↦ (v k : ManifoldC2Alpha A α))
      (R := 1) (fun k ↦ (hv_norm k).le)
  obtain ⟨hw_unif, hw_d2⟩ := ManifoldC2Alpha.tendsto_eval_and_secondFDeriv_extChartAt A hφ_lim
  have hw_lap_zero (x₀ : M) : kahlerLaplacian hτ (w : M → ℝ) x₀ = 0 := by
    have h1 := tendsto_kahlerLaplacian_of_tendsto_secondFDeriv hτ
      (fun k ↦ ManifoldC2Alpha.contMDiff_two (v (φ k) : ManifoldC2Alpha A α))
      (ManifoldC2Alpha.contMDiff_two w) x₀ (hw_d2 x₀)
    have h2 : Tendsto (fun k ↦ kahlerLaplacian hτ (v (φ k) : ManifoldC2Alpha A α) x₀)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k ↦ (A.nCharts : ℝ) * ((φ k : ℝ) + 1)⁻¹) (fun k ↦ ?_) ?_
      · rw [Real.norm_eq_abs, ← kahlerLaplacianCLM_apply A hτ hα1.le]
        exact (ManifoldC0Alpha.abs_apply_le _ x₀).trans
          (mul_le_mul_of_nonneg_left (hv_lap (φ k)).le (Nat.cast_nonneg _))
      · simpa using (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))).const_mul (A.nCharts : ℝ)
    exact tendsto_nhds_unique h1 h2
  have hw_int : ∫ x, w x ∂μ = 0 := by
    have hlim_int := tendsto_integral_of_tendstoUniformly (μ := μ)
      (fun k ↦ ManifoldC2Alpha.continuous (v (φ k) : ManifoldC2Alpha A α))
      (ManifoldC2Alpha.continuous w) hw_unif
    rw [show (fun k ↦ ∫ x, (v (φ k) : ManifoldC2Alpha A α) x ∂μ) = fun _ ↦ 0 from funext fun k ↦
      (ManifoldC2AlphaZero.mem_iff A hτ α _).mp (v (φ k)).2] at hlim_int
    exact tendsto_nhds_unique hlim_int tendsto_const_nhds
  have hw_zero (x : M) : w x = 0 := by
    have hmul : w x * μ.real Set.univ = 0 := by
      calc w x * μ.real Set.univ = ∫ _y, w x ∂μ := by rw [integral_const, smul_eq_mul]; ring
        _ = ∫ y, w y ∂μ := integral_congr_ae (ae_of_all _ fun y ↦
            (apply_eq_of_kahlerLaplacian_eq_zero hτ (ManifoldC2Alpha.contMDiff_two w)
              hw_lap_zero y x).symm)
        _ = 0 := hw_int
    exact (mul_eq_zero.mp hmul).resolve_right (ENNReal.toReal_pos
      hτ.kahlerVolMeasure_univ_pos.ne' (measure_ne_top μ Set.univ)).ne'
  set ε : ℝ := 1 / (4 * C_ap); have hε_pos : 0 < ε := by positivity
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hw_unif ε hε_pos)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))).eventually (gt_mem_nhds hε_pos))
  let k := max N₁ N₂
  have hc0 (x : M) : |(v (φ k) : ManifoldC2Alpha A α) x| ≤ ε := by
    have h := hN₁ k (le_max_left _ _) x
    rw [Real.dist_eq, hw_zero x, zero_sub, abs_neg] at h; exact h.le
  have hlap_k := (hv_lap (φ k)).trans (hN₂ k (le_max_right _ _))
  have h1 := hAp (v (φ k) : ManifoldC2Alpha A α) ε hε_pos.le hc0; rw [hv_norm (φ k)] at h1
  have hcontr : (1 : ℝ) ≤ C_ap * (ε + ε) := h1.trans (by gcongr)
  have hhalf : C_ap * (ε + ε) = 1 / 2 := by dsimp [ε]; field_simp [hC_ap_pos.ne']; ring
  linarith

end GlobalSchauder

/-! ### Part 4: Surjectivity onto `hτ`-zero-mean `ManifoldC0Alpha` functions -/

section Surjectivity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Every `hτ`-zero-mean function `f ∈ ManifoldC0Alpha A α` (`0 < α < 1`) lies in the range of
`kahlerLaplacianCLM A hτ hα1.le`. -/
private theorem exists_kahlerLaplacianCLM_eq_of_integral_zero (A : HolomorphicAtlas E M)
    {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (f : ManifoldC0Alpha A α) (hf : ∫ x, f x ∂hτ.kahlerVolMeasure = 0) :
    ∃ u : ManifoldC2Alpha A α, kahlerLaplacianCLM A hτ hα1.le u = f := by
  let μ := hτ.kahlerVolMeasure; have : IsFiniteMeasure μ := hτ.isFiniteMeasure_kahlerVolMeasure
  have hvol_pos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos hτ.kahlerVolMeasure_univ_pos.ne' (measure_ne_top μ Set.univ)
  obtain ⟨C_mol, hC_mol_nn, fSeq, hfSeq_norm, hfSeq_unif⟩ :=
    ManifoldC0Alpha.exists_smooth_approx A hα1.le f
  let oneSmooth : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun _ ↦ 1, contMDiff_const⟩
  let c (k : ℕ) : ℝ := (∫ x, fSeq k x ∂μ) / μ.real Set.univ
  let gSeq (k : ℕ) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ fSeq k x - c k, (fSeq k).contMDiff.sub contMDiff_const⟩
  have hg_int (k : ℕ) : ∫ x, gSeq k x ∂μ = 0 := by
    change ∫ x, (fSeq k x - c k) ∂μ = 0
    rw [integral_sub ((fSeq k).contMDiff.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _), integral_const, smul_eq_mul]
    dsimp [c]; field_simp [hvol_pos.ne']; ring
  have hc_tendsto : Tendsto c atTop (𝓝 0) := by
    have hint := tendsto_integral_of_tendstoUniformly (μ := μ)
      (fun k ↦ (fSeq k).contMDiff.continuous) (ManifoldC0Alpha.continuous f) hfSeq_unif
    rw [hf] at hint; simpa [c] using hint.div_const (μ.real Set.univ)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc_tendsto 1 one_pos
  let M_c : ℝ := max 1 (∑ k ∈ Finset.range N, |c k|)
  have hMc (k : ℕ) : |c k| ≤ M_c := by
    by_cases hk : k < N
    · exact (Finset.single_le_sum (f := fun j ↦ |c j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
    · have h := hN k (not_lt.mp hk); rw [Real.dist_eq, sub_zero] at h
      exact h.le.trans (le_max_left _ _)
  have hg_norm (k : ℕ) : ‖ManifoldC0Alpha.ofSmooth A hα1.le (gSeq k)‖ ≤
      C_mol * ‖f‖ + M_c * ‖ManifoldC0Alpha.ofSmooth A hα1.le oneSmooth‖ := by
    have heq : ManifoldC0Alpha.ofSmooth A hα1.le (gSeq k) =
        ManifoldC0Alpha.ofSmooth A hα1.le (fSeq k) -
          c k • ManifoldC0Alpha.ofSmooth A hα1.le oneSmooth := by
      apply ManifoldC0Alpha.ext; intro x
      rw [ManifoldC0Alpha.ofSmooth_apply, ManifoldC0Alpha.sub_apply,
        ManifoldC0Alpha.ofSmooth_apply, ManifoldC0Alpha.smul_apply, ManifoldC0Alpha.ofSmooth_apply]
      change fSeq k x - c k = fSeq k x - c k * 1; ring
    rw [heq]
    calc ‖ManifoldC0Alpha.ofSmooth A hα1.le (fSeq k) -
            c k • ManifoldC0Alpha.ofSmooth A hα1.le oneSmooth‖
        ≤ ‖ManifoldC0Alpha.ofSmooth A hα1.le (fSeq k)‖ +
            |c k| * ‖ManifoldC0Alpha.ofSmooth A hα1.le oneSmooth‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le
            (ManifoldC0Alpha.ofSmooth A hα1.le (fSeq k))
            (c k • ManifoldC0Alpha.ofSmooth A hα1.le oneSmooth)
      _ ≤ C_mol * ‖f‖ + M_c * ‖ManifoldC0Alpha.ofSmooth A hα1.le oneSmooth‖ := by
          gcongr; exacts [hfSeq_norm k, hMc k]
  choose uSeq huSeq_int huSeq_lap using fun k : ℕ ↦
    (existsUnique_smooth_kahlerLaplacian_eq hτ (gSeq k) (hg_int k)).exists
  let wSeq (k : ℕ) : ManifoldC2AlphaZero A hτ α :=
    ⟨ManifoldC2Alpha.ofSmooth A hα1.le (uSeq k), by
      rw [ManifoldC2AlphaZero.mem_iff]; simp_rw [ManifoldC2Alpha.ofSmooth_apply]; exact huSeq_int k⟩
  obtain ⟨C_zm, hC_zm_pos, hZm⟩ := exists_manifoldC2AlphaZero_norm_le_laplacian A hτ hα0 hα1
  let R : ℝ := C_zm * (C_mol * ‖f‖ + M_c * ‖ManifoldC0Alpha.ofSmooth A hα1.le oneSmooth‖)
  have hw_lap_eq (k : ℕ) (x : M) :
      kahlerLaplacian hτ (wSeq k : ManifoldC2Alpha A α) x = gSeq k x := by
    rw [show ((wSeq k : ManifoldC2Alpha A α) : M → ℝ) = uSeq k from
      funext fun y ↦ ManifoldC2Alpha.ofSmooth_apply A hα1.le (uSeq k) y]
    exact huSeq_lap k x
  have hw_bdd (k : ℕ) : ‖(wSeq k : ManifoldC2Alpha A α)‖ ≤ R := by
    have hlap_eq : kahlerLaplacianCLM A hτ hα1.le (wSeq k : ManifoldC2Alpha A α) =
        ManifoldC0Alpha.ofSmooth A hα1.le (gSeq k) := ManifoldC0Alpha.ext fun x ↦ by
      rw [kahlerLaplacianCLM_apply, ManifoldC0Alpha.ofSmooth_apply]; exact hw_lap_eq k x
    refine (hZm (wSeq k)).trans ?_; rw [hlap_eq]
    exact mul_le_mul_of_nonneg_left (hg_norm k) hC_zm_pos.le
  obtain ⟨φ, u, hφ_mono, _, hφ_lim⟩ :=
    ManifoldC2Alpha.exists_subseq_c2_tendsto A hα0 (u := fun k ↦ (wSeq k : ManifoldC2Alpha A α))
      hw_bdd
  obtain ⟨_, hu_d2⟩ := ManifoldC2Alpha.tendsto_eval_and_secondFDeriv_extChartAt A hφ_lim
  refine ⟨u, ManifoldC0Alpha.ext fun x₀ ↦ ?_⟩
  rw [kahlerLaplacianCLM_apply]
  have hlim1 := tendsto_kahlerLaplacian_of_tendsto_secondFDeriv hτ
    (fun k ↦ ManifoldC2Alpha.contMDiff_two (wSeq (φ k) : ManifoldC2Alpha A α))
    (ManifoldC2Alpha.contMDiff_two u) x₀ (hu_d2 x₀)
  simp_rw [hw_lap_eq] at hlim1
  exact tendsto_nhds_unique hlim1 (by
    simpa [gSeq] using ((hfSeq_unif.tendsto_at x₀).comp hφ_mono.tendsto_atTop).sub
      (hc_tendsto.comp hφ_mono.tendsto_atTop))

end Surjectivity

/-- Banach open mapping helper avoiding `Submodule` vs `NormedAddCommGroup` algebraic diamonds. -/
private lemma continuous_inv_of_bijective {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {f : X → Y} {inv : Y → X} (hadd : ∀ x₁ x₂, f (x₁ + x₂) = f x₁ + f x₂)
    (hsmul : ∀ (r : ℝ) x, f (r • x) = r • f x) (hcont : Continuous f)
    (hbij : Function.Bijective f) (hright : ∀ y, f (inv y) = y) : Continuous inv := by
  let g : X →L[ℝ] Y := ⟨⟨⟨f, hadd⟩, hsmul⟩, hcont⟩
  let L := ContinuousLinearEquiv.ofBijective g (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2)
  have heq : inv = ⇑L.symm := funext fun y ↦ hbij.1 <| by
    change f (inv y) = L (L.symm y); rw [hright y, L.apply_symm_apply]
  rw [heq]; exact L.continuous_invFun

/-! ### Part 5: Main global Banach isomorphism `exists_kahlerLaplacian_add_const_equiv` -/

@[expose] public section MainTheorem

/-- **Global linear Schauder isomorphism for the Kähler Laplacian.**
On a compact connected Hausdorff Kähler manifold `(M, σ)` with another Kähler metric `τ` and
Hölder exponent `0 < α < 1`, the map `(v, b) ↦ (1 / 2) Δ_τ v - b` is a continuous linear
equivalence `(ManifoldC2AlphaZero A hσ α × ℝ) ≃L[ℝ] ManifoldC0Alpha A α`. -/
theorem exists_kahlerLaplacian_add_const_equiv
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (A : HolomorphicAtlas E M)
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ L : (ManifoldC2AlphaZero A hσ α × ℝ) ≃L[ℝ] ManifoldC0Alpha A α,
      ∀ (v : ManifoldC2AlphaZero A hσ α) (b : ℝ) (x : M),
        L (v, b) x =
          (1 / 2 : ℝ) * kahlerLaplacian hτ ((v : ManifoldC2Alpha A α) : M → ℝ) x - b := by
  let μσ := hσ.kahlerVolMeasure; let μτ := hτ.kahlerVolMeasure
  have : IsFiniteMeasure μσ := hσ.isFiniteMeasure_kahlerVolMeasure
  have : IsFiniteMeasure μτ := hτ.isFiniteMeasure_kahlerVolMeasure
  have hvolσ_pos : 0 < μσ.real Set.univ :=
    ENNReal.toReal_pos hσ.kahlerVolMeasure_univ_pos.ne' (measure_ne_top μσ Set.univ)
  have hvolτ_pos : 0 < μτ.real Set.univ :=
    ENNReal.toReal_pos hτ.kahlerVolMeasure_univ_pos.ne' (measure_ne_top μτ Set.univ)
  let oneSmooth : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun _ ↦ 1, contMDiff_const⟩
  let constC0 : ℝ →L[ℝ] ManifoldC0Alpha A α :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (ManifoldC0Alpha.ofSmooth A hα1.le oneSmooth)
  have hconstC0 (b : ℝ) (x : M) : constC0 b x = b := by
    simp only [constC0, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      ManifoldC0Alpha.smul_apply]
    rw [ManifoldC0Alpha.ofSmooth_apply]; change b * 1 = b; ring
  let T : (ManifoldC2AlphaZero A hσ α × ℝ) →L[ℝ] ManifoldC0Alpha A α :=
    ((1 / 2 : ℝ) • ((kahlerLaplacianCLM A hτ hα1.le).comp
      (Submodule.subtypeL (ManifoldC2AlphaZero A hσ α)))).coprod ((-1 : ℝ) • constC0)
  have hT_apply (v : ManifoldC2AlphaZero A hσ α) (b : ℝ) (x : M) :
      T (v, b) x = (1 / 2 : ℝ) * kahlerLaplacian hτ ((v : ManifoldC2Alpha A α) : M → ℝ) x - b := by
    simp only [T, ContinuousLinearMap.coprod_apply, ManifoldC0Alpha.add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      ManifoldC0Alpha.smul_apply, kahlerLaplacianCLM_apply, hconstC0]; ring
  have hinj : Function.Injective T := by
    rintro ⟨v₁, b₁⟩ ⟨v₂, b₂⟩ h12
    let v : ManifoldC2AlphaZero A hσ α := v₁ - v₂; let b : ℝ := b₁ - b₂
    have hpt (x : M) :
        (1 / 2 : ℝ) * kahlerLaplacian hτ ((v : ManifoldC2Alpha A α) : M → ℝ) x = b := by
      have h12x := congrArg (fun h : ManifoldC0Alpha A α ↦ h x) h12
      rw [hT_apply, hT_apply] at h12x
      have hv_add : ((v₁ : ManifoldC2Alpha A α) : M → ℝ) =
          ((v : ManifoldC2Alpha A α) : M → ℝ) + ((v₂ : ManifoldC2Alpha A α) : M → ℝ) := by
        funext y
        change (v₁ : ManifoldC2Alpha A α) y = (v₁.1 - v₂.1) y + (v₂ : ManifoldC2Alpha A α) y
        rw [ManifoldC2Alpha.sub_apply]; ring
      rw [hv_add, kahlerLaplacian_add hτ (ManifoldC2Alpha.contMDiff_two _)
        (ManifoldC2Alpha.contMDiff_two _)] at h12x
      dsimp [b]; linarith
    have hb : b = 0 := by
      have hint : ∫ x, ((1 / 2 : ℝ) * kahlerLaplacian hτ ((v : ManifoldC2Alpha A α) : M → ℝ) x)
          ∂μτ = ∫ _x, b ∂μτ := integral_congr_ae (ae_of_all _ hpt)
      rw [integral_const_mul,
        integral_kahlerLaplacian_eq_zero hτ (ManifoldC2Alpha.contMDiff_two _), mul_zero,
        integral_const, smul_eq_mul] at hint
      exact (mul_eq_zero.mp hint.symm).resolve_left hvolτ_pos.ne'
    have hv_zero : v = 0 := by
      apply Subtype.ext; apply ManifoldC2Alpha.ext; intro x
      have hmul : (v : ManifoldC2Alpha A α) x * μσ.real Set.univ = 0 := by
        calc (v : ManifoldC2Alpha A α) x * μσ.real Set.univ
            = ∫ _y, (v : ManifoldC2Alpha A α) x ∂μσ := by rw [integral_const, smul_eq_mul]; ring
          _ = ∫ y, (v : ManifoldC2Alpha A α) y ∂μσ := integral_congr_ae (ae_of_all _ fun y ↦
              (apply_eq_of_kahlerLaplacian_eq_zero hτ (ManifoldC2Alpha.contMDiff_two _)
                (fun z ↦ by linarith [hpt z]) y x).symm)
          _ = 0 := (ManifoldC2AlphaZero.mem_iff A hσ α _).mp v.2
      rw [Submodule.coe_zero, ManifoldC2Alpha.zero_apply]
      exact (mul_eq_zero.mp hmul).resolve_right hvolσ_pos.ne'
    exact Prod.ext (sub_eq_zero.mp hv_zero) (sub_eq_zero.mp hb)
  have hsurj : Function.Surjective T := by
    intro f
    let b : ℝ := -(∫ x, f x ∂μτ) / μτ.real Set.univ
    let g : ManifoldC0Alpha A α := (2 : ℝ) • (f + constC0 b)
    have hg_int : ∫ x, g x ∂μτ = 0 := by
      simp_rw [g, ManifoldC0Alpha.smul_apply, ManifoldC0Alpha.add_apply, hconstC0]
      rw [integral_const_mul, integral_add
        ((ManifoldC0Alpha.continuous f).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (integrable_const _), integral_const, smul_eq_mul]
      dsimp [b]; field_simp [hvolτ_pos.ne']; ring
    obtain ⟨u, hu⟩ := exists_kahlerLaplacianCLM_eq_of_integral_zero A hτ hα0 hα1 g hg_int
    let v : ManifoldC2AlphaZero A hσ α := ManifoldC2AlphaZero.subMean A hσ hα1.le u
    refine ⟨(v, b), ManifoldC0Alpha.ext fun x ↦ ?_⟩
    rw [hT_apply]
    have hv_eq : ((v : ManifoldC2Alpha A α) : M → ℝ) =
        (u : M → ℝ) + (fun _ ↦ -((∫ y, u y ∂μσ) / μσ.real Set.univ)) := by
      funext y; rw [ManifoldC2AlphaZero.subMean_apply]; simp [μσ, sub_eq_add_neg]
    have hlap_v : kahlerLaplacian hτ ((v : ManifoldC2Alpha A α) : M → ℝ) x =
        kahlerLaplacian hτ (u : M → ℝ) x := by
      rw [hv_eq, kahlerLaplacian_add hτ (ManifoldC2Alpha.contMDiff_two u) contMDiff_const,
        kahlerLaplacian_const, add_zero]
    have hlap_u : kahlerLaplacian hτ (u : M → ℝ) x = 2 * (f x + b) := by
      have h := congrArg (fun h : ManifoldC0Alpha A α ↦ h x) hu
      rw [kahlerLaplacianCLM_apply] at h
      simp only [g, ManifoldC0Alpha.smul_apply, ManifoldC0Alpha.add_apply, hconstC0] at h; linarith
    rw [hlap_v, hlap_u]; ring
  have hbij : Function.Bijective T := ⟨hinj, hsurj⟩
  let eL : (ManifoldC2AlphaZero A hσ α × ℝ) ≃ₗ[ℝ] ManifoldC0Alpha A α :=
    LinearEquiv.ofBijective T.toLinearMap hbij
  exact ⟨{ toLinearEquiv := eL
           continuous_toFun := T.continuous
           continuous_invFun := continuous_inv_of_bijective
             (fun x y ↦ T.map_add x y) (fun r x ↦ T.map_smul r x) T.continuous hbij
             (fun y ↦ eL.apply_symm_apply y) }, fun v b x ↦ hT_apply v b x⟩

end MainTheorem

end TauCeti

end
