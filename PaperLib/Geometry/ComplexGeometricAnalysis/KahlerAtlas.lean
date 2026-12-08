/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerLaplacian
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import TauCeti.Analysis.Calculus.SecondDerivative
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff

/-!
# Realification and Finite Holomorphic Atlases

This file sets up the real-coordinate and finite holomorphic atlas infrastructure on a compact
complex manifold `M` modeled on a finite-dimensional complex normed space `E` of complex dimension
`m + 1`:

1. **Realification**: identifies `E ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * m + 2))` via a complex basis
   `b`, turns Hermitian `(m + 1) × (m + 1)` matrices into real symmetric `(2m + 2) × (2m + 2)`
   matrices preserving uniform ellipticity, and expresses the Kähler Laplacian `hτ.kahlerLaplacian`
   as the non-divergence-form second-order operator `∑ p q, (realifyHerm (H_τ⁻¹)) p q • ∂_p ∂_q u`.
2. **Finite holomorphic atlas with partition of unity**: `FiniteHolomorphicAtlas b M` packages a
   finite covering by holomorphic coordinate balls with a subordinated smooth partition of unity
   `ρ_k` supported in half-radius balls.

## Main declarations

- `TauCeti.SmoothTwoForm.IsKahler.realCoordEquiv`, `TauCeti.SmoothTwoForm.IsKahler.realifyHerm`
- `TauCeti.SmoothTwoForm.IsKahler.uniformlyEllipticOn_realifyHerm`
- `TauCeti.SmoothTwoForm.IsKahler.kahlerLaplacian_eq_realifyHerm_sum`
- `TauCeti.SmoothTwoForm.IsKahler.FiniteHolomorphicAtlas`
- `TauCeti.SmoothTwoForm.IsKahler.exists_finiteHolomorphicAtlas`
-/

public section
noncomputable section

open ContinuousLinearMap Filter Manifold Metric Module Set TauCeti TauCeti.Manifold TauCeti.PDE
  TopologicalSpace
open scoped ComplexOrder ContDiff Manifold Matrix NNReal TauCeti.ComplexManifold Topology

namespace TauCeti
namespace SmoothTwoForm.IsKahler

/-! ### Part 1: Realification of `E` and Hermitian matrices -/

section Realification

/-- Real coordinate space `ℝ^{2(m + 1)}` formatted as `Fin ((2 * m + 1) + 1)` to match
`TauCeti.PDE` whole-space Schauder theorems. -/
abbrev RealModel (m : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (2 * m + 1 + 1))

/-- Canonical equivalence indexing `(α, i) ∈ Fin (m + 1) × Fin 2` in `Fin (2 * m + 1 + 1)`. -/
def pairEquiv (m : ℕ) : Fin (m + 1) × Fin 2 ≃ Fin (2 * m + 1 + 1) :=
  finProdFinEquiv.trans (finCongr (by omega))

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Real continuous linear equivalence sending `b α ↦ e_{(α,0)}` and `I • b α ↦ e_{(α,1)}`. -/
def realCoordEquiv (b : Basis (Fin (m + 1)) ℂ E) : E ≃L[ℝ] RealModel m :=
  let _ : FiniteDimensional ℂ E := Module.Finite.of_basis b
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  (((realBasisOfComplex b).reindex (pairEquiv m)).equiv
    (EuclideanSpace.basisFun (Fin (2 * m + 1 + 1)) ℝ).toBasis (Equiv.refl _))
      |>.toContinuousLinearEquiv

@[simp] theorem realCoordEquiv_apply_basis (b : Basis (Fin (m + 1)) ℂ E) (α : Fin (m + 1)) :
    realCoordEquiv b (b α) = EuclideanSpace.single (pairEquiv m (α, 0)) 1 := by
  have h1 : b α = ((realBasisOfComplex b).reindex (pairEquiv m)) (pairEquiv m (α, 0)) := by
    simp [Basis.reindex_apply, realBasisOfComplex_apply_zero]
  rw [h1]
  change (((realBasisOfComplex b).reindex (pairEquiv m)).equiv
    (EuclideanSpace.basisFun (Fin (2 * m + 1 + 1)) ℝ).toBasis (Equiv.refl _))
    (((realBasisOfComplex b).reindex (pairEquiv m)) (pairEquiv m (α, 0))) = _
  rw [Basis.equiv_apply]
  simp [EuclideanSpace.basisFun_apply]

@[simp] theorem realCoordEquiv_apply_I_basis (b : Basis (Fin (m + 1)) ℂ E) (α : Fin (m + 1)) :
    realCoordEquiv b (Complex.I • b α) = EuclideanSpace.single (pairEquiv m (α, 1)) 1 := by
  have h1 : Complex.I • b α =
      ((realBasisOfComplex b).reindex (pairEquiv m)) (pairEquiv m (α, 1)) := by
    simp [Basis.reindex_apply, realBasisOfComplex_apply_one]
  rw [h1]
  change (((realBasisOfComplex b).reindex (pairEquiv m)).equiv
    (EuclideanSpace.basisFun (Fin (2 * m + 1 + 1)) ℝ).toBasis (Equiv.refl _))
    (((realBasisOfComplex b).reindex (pairEquiv m)) (pairEquiv m (α, 1))) = _
  rw [Basis.equiv_apply]
  simp [EuclideanSpace.basisFun_apply]

@[simp] theorem realCoordEquiv_symm_single_zero (b : Basis (Fin (m + 1)) ℂ E) (α : Fin (m + 1)) :
    (realCoordEquiv b).symm (EuclideanSpace.single (pairEquiv m (α, 0)) 1) = b α := by
  have h := congrArg (realCoordEquiv b).symm (realCoordEquiv_apply_basis b α).symm
  rwa [(realCoordEquiv b).symm_apply_apply] at h

@[simp] theorem realCoordEquiv_symm_single_one (b : Basis (Fin (m + 1)) ℂ E) (α : Fin (m + 1)) :
    (realCoordEquiv b).symm (EuclideanSpace.single (pairEquiv m (α, 1)) 1) = Complex.I • b α := by
  have h := congrArg (realCoordEquiv b).symm (realCoordEquiv_apply_I_basis b α).symm
  rwa [(realCoordEquiv b).symm_apply_apply] at h

/-- Realification of a complex `(m + 1) × (m + 1)` matrix `G` so that when `G` is Hermitian,
`realifyHerm G` is real symmetric and satisfies
`∑ p q, (realifyHerm G) p q • ∂_p ∂_q u = 4 ∑ α β, (G β α * ∂_α ∂_{β̄} u).re`. -/
def realifyHerm (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    Matrix (Fin (2 * m + 1 + 1)) (Fin (2 * m + 1 + 1)) ℝ :=
  fun p q ↦
    let a := (pairEquiv m).symm p
    let c := (pairEquiv m).symm q
    match a.2, c.2 with
    | 0, 0 => (G c.1 a.1).re
    | 1, 1 => (G c.1 a.1).re
    | 0, 1 => -(G c.1 a.1).im
    | 1, 0 => (G c.1 a.1).im

theorem realifyHerm_apply_pair (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (α β : Fin (m + 1)) (i j : Fin 2) :
    realifyHerm G (pairEquiv m (α, i)) (pairEquiv m (β, j)) =
      match i, j with
      | 0, 0 => (G β α).re
      | 1, 1 => (G β α).re
      | 0, 1 => -(G β α).im
      | 1, 0 => (G β α).im := by
  fin_cases i <;> fin_cases j <;> simp [realifyHerm]

theorem realifyHerm_isSymm {G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} (hG : G.IsHermitian) :
    (realifyHerm G).IsSymm := by
  ext p q
  obtain ⟨⟨α, i⟩, rfl⟩ := (pairEquiv m).surjective p
  obtain ⟨⟨β, j⟩, rfl⟩ := (pairEquiv m).surjective q
  have hconj : G α β = star (G β α) := by
    have := congrFun (congrFun hG α) β
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hre : (G α β).re = (G β α).re := by rw [hconj]; simp
  have him : (G α β).im = -(G β α).im := by rw [hconj]; simp
  fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply, realifyHerm_apply_pair, hre, him]

/-- Quadratic-form identity for `realifyHerm G`: for any real vector `ξ ∈ RealModel m`,
`(realifyHerm G).toQuadraticForm' ξ = (star v ⬝ᵥ G *ᵥ v).re` where `v α = ξ(α,0) - i ξ(α,1)`. -/
theorem realifyHerm_toQuadraticForm' (G : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (ξ : RealModel m) :
    let v : Fin (m + 1) → ℂ :=
      fun α ↦ ⟨ξ.ofLp (pairEquiv m (α, 0)), -ξ.ofLp (pairEquiv m (α, 1))⟩
    (realifyHerm G).toQuadraticForm' ξ.ofLp = (star v ⬝ᵥ G *ᵥ v).re ∧
      ∑ α : Fin (m + 1), ‖v α‖ ^ 2 = ‖ξ‖ ^ 2 := by
  intro v
  constructor
  · rw [Matrix.toQuadraticForm'_apply, dotProduct, ← Equiv.sum_comp (pairEquiv m),
      Fintype.sum_prod_type]
    simp_rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (pairEquiv m),
      Fintype.sum_prod_type, Fin.sum_univ_two, realifyHerm_apply_pair, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    rw [Complex.re_sum]
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [v, Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, neg_neg]
    ring
  · rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp (pairEquiv m),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
    simp only [v, Real.norm_eq_abs, sq_abs]
    ring

/-- Realification preserves uniform ellipticity: if a family of Hermitian matrices `G` satisfies
`lam ∑ ‖v α‖² ≤ (star v ⬝ᵥ G ξ *ᵥ v).re ≤ Lam ∑ ‖v α‖²` on `Ω`, then `realifyHerm ∘ G` is
uniformly elliptic on `Ω` with constants `lam, Lam`. -/
theorem uniformlyEllipticOn_realifyHerm {X : Type*} {Ω : Set X}
    {G : X → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ} {lam Lam : ℝ}
    (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hH : ∀ ξ ∈ Ω, (G ξ).IsHermitian)
    (hlow : ∀ ξ ∈ Ω, ∀ v : Fin (m + 1) → ℂ,
      lam * ∑ α, ‖v α‖ ^ 2 ≤ (star v ⬝ᵥ G ξ *ᵥ v).re)
    (hup : ∀ ξ ∈ Ω, ∀ v : Fin (m + 1) → ℂ,
      (star v ⬝ᵥ G ξ *ᵥ v).re ≤ Lam * ∑ α, ‖v α‖ ^ 2) :
    UniformlyEllipticOn Ω (fun ξ ↦ realifyHerm (G ξ)) lam Lam := by
  refine uniformlyEllipticOn_iff.mpr ⟨hlam, hlamLam, fun ξ hξ ↦ ?_⟩
  have hQ_low : ∀ w : RealModel m, lam * ‖w‖ ^ 2 ≤ (realifyHerm (G ξ)).toQuadraticForm' w.ofLp := by
    intro w
    obtain ⟨hq, hnorm⟩ := realifyHerm_toQuadraticForm' (G ξ) w
    rw [hq, ← hnorm]
    exact hlow ξ hξ _
  have hQ_up : ∀ w : RealModel m, (realifyHerm (G ξ)).toQuadraticForm' w.ofLp ≤ Lam * ‖w‖ ^ 2 := by
    intro w
    obtain ⟨hq, hnorm⟩ := realifyHerm_toQuadraticForm' (G ξ) w
    rw [hq, ← hnorm]
    exact hup ξ hξ _
  refine ⟨hQ_low, fun η ζ ↦ ?_⟩
  set M := realifyHerm (G ξ)
  have hsymm : M.IsSymm := realifyHerm_isSymm (hH ξ hξ)
  have hQ_nonneg (w : RealModel m) : 0 ≤ M.toQuadraticForm' w.ofLp :=
    (mul_nonneg hlam.le (sq_nonneg _)).trans (hQ_low w)
  have hB_symm : ζ.ofLp ⬝ᵥ M *ᵥ η.ofLp = η.ofLp ⬝ᵥ M *ᵥ ζ.ofLp := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij := congrFun (congrFun hsymm.eq j) i
    simp only [Matrix.transpose_apply] at hij
    rw [hij]
    ring
  have hcs : (η.ofLp ⬝ᵥ M *ᵥ ζ.ofLp) ^ 2 ≤
      M.toQuadraticForm' η.ofLp * M.toQuadraticForm' ζ.ofLp := by
    by_cases hζ0 : M.toQuadraticForm' ζ.ofLp = 0
    · have hzero : η.ofLp ⬝ᵥ M *ᵥ ζ.ofLp = 0 := by
        by_contra hne
        let t : ℝ := -(M.toQuadraticForm' η.ofLp + 1) / (2 * (η.ofLp ⬝ᵥ M *ᵥ ζ.ofLp))
        have hpos := hQ_nonneg (η + t • ζ)
        have hexp : M.toQuadraticForm' (η + t • ζ).ofLp =
            M.toQuadraticForm' η.ofLp + 2 * t * (η.ofLp ⬝ᵥ M *ᵥ ζ.ofLp) +
              t ^ 2 * M.toQuadraticForm' ζ.ofLp := by
          simp only [Matrix.toQuadraticForm'_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
            Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
            dotProduct_smul, smul_dotProduct, smul_eq_mul, hB_symm]
          ring
        rw [hexp, hζ0, mul_zero, add_zero] at hpos
        have h2 : 2 * t * (η.ofLp ⬝ᵥ M *ᵥ ζ.ofLp) = -(M.toQuadraticForm' η.ofLp + 1) := by
          dsimp only [t]; field_simp [hne]
        linarith
      rw [hzero, sq, zero_mul, hζ0, mul_zero]
    · have hζ_pos : 0 < M.toQuadraticForm' ζ.ofLp := lt_of_le_of_ne (hQ_nonneg ζ) (Ne.symm hζ0)
      let t : ℝ := -(η.ofLp ⬝ᵥ M *ᵥ ζ.ofLp) / M.toQuadraticForm' ζ.ofLp
      have hpos := hQ_nonneg (η + t • ζ)
      have hexp : M.toQuadraticForm' (η + t • ζ).ofLp =
          M.toQuadraticForm' η.ofLp + 2 * t * (η.ofLp ⬝ᵥ M *ᵥ ζ.ofLp) +
            t ^ 2 * M.toQuadraticForm' ζ.ofLp := by
        simp only [Matrix.toQuadraticForm'_apply, WithLp.ofLp_add, WithLp.ofLp_smul,
          Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, hB_symm]
        ring
      rw [hexp] at hpos
      have hmul := mul_nonneg hpos hζ_pos.le
      have halg : (M.toQuadraticForm' η.ofLp + 2 * t * (η.ofLp ⬝ᵥ M *ᵥ ζ.ofLp) +
          t ^ 2 * M.toQuadraticForm' ζ.ofLp) * M.toQuadraticForm' ζ.ofLp =
          M.toQuadraticForm' η.ofLp * M.toQuadraticForm' ζ.ofLp -
            (η.ofLp ⬝ᵥ M *ᵥ ζ.ofLp) ^ 2 := by
        dsimp only [t]; field_simp [hζ_pos.ne']; ring
      linarith
  have hsq : (η.ofLp ⬝ᵥ M *ᵥ ζ.ofLp) ^ 2 ≤ (Lam * ‖η‖ * ‖ζ‖) ^ 2 := by
    calc (η.ofLp ⬝ᵥ M *ᵥ ζ.ofLp) ^ 2
        ≤ M.toQuadraticForm' η.ofLp * M.toQuadraticForm' ζ.ofLp := hcs
      _ ≤ (Lam * ‖η‖ ^ 2) * (Lam * ‖ζ‖ ^ 2) :=
          mul_le_mul (hQ_up η) (hQ_up ζ) (hQ_nonneg ζ)
            (mul_nonneg (hlam.le.trans hlamLam) (sq_nonneg _))
      _ = (Lam * ‖η‖ * ‖ζ‖) ^ 2 := by ring
  have hrhs : 0 ≤ Lam * ‖η‖ * ‖ζ‖ :=
    mul_nonneg (mul_nonneg (hlam.le.trans hlamLam) (norm_nonneg _)) (norm_nonneg _)
  exact abs_le_of_sq_le_sq hsq hrhs

/-- Expresses `4 * ∂_α ∂_{β̄} (u ∘ realCoordEquiv b)` in terms of second partial derivatives of
`u : RealModel m → ℝ` along standard coordinate basis vectors. -/
private lemma four_mul_wirtingerDel_wirtingerDelBar_comp_realCoordEquiv
    (b : Basis (Fin (m + 1)) ℂ E) {u : RealModel m → ℝ} {z : E}
    (hu : ContDiffAt ℝ 2 u (realCoordEquiv b z)) (α β : Fin (m + 1)) :
    let L := realCoordEquiv b
    let ξ := L z
    let d2 (p q : Fin (2 * m + 1 + 1)) : ℝ :=
      fderiv ℝ (fderiv ℝ u) ξ (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
    4 * wirtingerDel b α (wirtingerDelBar b β (fun w ↦ (u (L w) : ℂ))) z =
      ((d2 (pairEquiv m (α, 0)) (pairEquiv m (β, 0)) +
          d2 (pairEquiv m (α, 1)) (pairEquiv m (β, 1))) : ℂ) +
        Complex.I * ((d2 (pairEquiv m (α, 0)) (pairEquiv m (β, 1)) -
          d2 (pairEquiv m (α, 1)) (pairEquiv m (β, 0))) : ℂ) := by
  intro L ξ d2
  have hfc : ContDiffAt ℝ 2 (fun w ↦ u (L w)) z := hu.comp z L.contDiff.contDiffAt
  have hfd_ofReal (w : E) (hw : DifferentiableAt ℝ (fun y ↦ u (L y)) w) (v : E) :
      fderiv ℝ (fun y ↦ (u (L y) : ℂ)) w v = (fderiv ℝ (fun y ↦ u (L y)) w v : ℂ) := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp w hw.hasFDerivAt).fderiv
    exact congrArg (fun T : E →L[ℝ] ℂ ↦ T v) h
  have h1 : wirtingerDelBar b β (fun w ↦ (u (L w) : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ (2 : ℂ)⁻¹ * ((fderiv ℝ (fun y ↦ u (L y)) w (b β) : ℂ) +
        Complex.I * (fderiv ℝ (fun y ↦ u (L y)) w (Complex.I • b β) : ℂ)) := by
    filter_upwards [(hfc.of_le (m := 1) (by norm_num)).eventually (by simp)] with w hw
    have hd := hw.differentiableAt one_ne_zero
    rw [wirtingerDelBar_def, hfd_ofReal w hd (b β), hfd_ofReal w hd (Complex.I • b β)]
  have hd_dir (v : E) :
      HasFDerivAt (fun w ↦ (fderiv ℝ (fun y ↦ u (L y)) w v : ℂ))
        (Complex.ofRealCLM.comp (((fderiv ℝ (fderiv ℝ u) ξ).flip (L v)).comp
          L.toContinuousLinearMap)) z := by
    have hev_fn : (fun y' ↦ fderiv ℝ (fun y'' ↦ u (L y'')) y' v) =ᶠ[𝓝 z]
        fun y' ↦ fderiv ℝ u (L y') (L v) := by
      have hu1 := (hu.of_le (m := 1) (by norm_num)).eventually (by simp)
      filter_upwards [L.continuous.continuousAt.preimage_mem_nhds hu1] with y' hy'
      have hy1 : ContDiffAt ℝ 1 u (L y') := hy'
      have hd : DifferentiableAt ℝ u (L y') := hy1.differentiableAt one_ne_zero
      have hfd := (hd.hasFDerivAt.comp y' L.hasFDerivAt).fderiv
      exact congrArg (fun T : E →L[ℝ] ℝ ↦ T v) hfd
    have hstep1 : HasFDerivAt (fun y' ↦ fderiv ℝ u (L y') (L v))
        (((fderiv ℝ (fderiv ℝ u) ξ).flip (L v)).comp L.toContinuousLinearMap) z :=
      (hu.hasFDerivAt_fderiv_apply le_rfl (L v)).comp z L.hasFDerivAt
    exact Complex.ofRealCLM.hasFDerivAt.comp z (hstep1.congr_of_eventuallyEq hev_fn)
  have hbar_fd :
      HasFDerivAt (fun w ↦ (2 : ℂ)⁻¹ * ((fderiv ℝ (fun y ↦ u (L y)) w (b β) : ℂ) +
          Complex.I * (fderiv ℝ (fun y ↦ u (L y)) w (Complex.I • b β) : ℂ)))
        ((2 : ℂ)⁻¹ • (Complex.ofRealCLM.comp
          (((fderiv ℝ (fderiv ℝ u) ξ).flip (L (b β))).comp L.toContinuousLinearMap) +
          Complex.I • Complex.ofRealCLM.comp
          (((fderiv ℝ (fderiv ℝ u) ξ).flip (L (Complex.I • b β))).comp
            L.toContinuousLinearMap))) z :=
    ((hd_dir (b β)).add ((hd_dir (Complex.I • b β)).const_mul Complex.I)).const_mul (2 : ℂ)⁻¹
  rw [wirtingerDel_def, h1.fderiv_eq, hbar_fd.fderiv]
  simp only [smul_apply, add_apply, comp_apply, Complex.ofRealCLM_apply, flip_apply,
    ContinuousLinearEquiv.coe_coe, smul_eq_mul, L, realCoordEquiv_apply_basis,
    realCoordEquiv_apply_I_basis]
  dsimp only [d2]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (d2 (pairEquiv m (α, 1)) (pairEquiv m (β, 1))) * (-hI2)

/-- **Real-coordinate Kähler Laplacian formula**: in `realCoordEquiv b` holomorphic coordinates,
the Kähler Laplacian of any `C²` function `f` equals the second-order operator with realified
inverse Hermitian metric matrix `realifyHerm (chartHerm b τ x₀ z)⁻¹`. -/
theorem kahlerLaplacian_eq_realifyHerm_sum [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (b : Basis (Fin (m + 1)) ℂ E) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    (x₀ : M) {y : M} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source)
    {f : M → ℝ} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f y) :
    let L := realCoordEquiv b
    let z := extChartAt 𝓘(ℝ, E) x₀ y
    let u : RealModel m → ℝ := fun η ↦ f ((extChartAt 𝓘(ℝ, E) x₀).symm (L.symm η))
    hτ.kahlerLaplacian f y =
      ∑ p : Fin (2 * m + 1 + 1), ∑ q : Fin (2 * m + 1 + 1),
        realifyHerm (chartHerm b τ x₀ z)⁻¹ p q •
          fderiv ℝ (fderiv ℝ u) (L z) (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
  intro L z u
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := (extChartAt 𝓘(ℝ, E) x₀).map_source hy
  have hz_nhds : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hu : ContDiffAt ℝ 2 u (L z) := by
    have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) x₀).symm z :=
      (contMDiffOn_extChartAt_symm (n := (2 : ℕ∞)) x₀).contMDiffAt hz_nhds
    have hfy : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f ((extChartAt 𝓘(ℝ, E) x₀).symm z) := by
      rwa [(extChartAt 𝓘(ℝ, E) x₀).left_inv hy]
    have hfc : ContDiffAt ℝ 2 (f ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (L.symm (L z)) := by
      simpa only [L.symm_apply_apply] using contMDiffAt_iff_contDiffAt.mp (hfy.comp z hsymm)
    exact hfc.comp (L z) L.symm.contDiff.contDiffAt
  have hcomp_eq : (f ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) = fun w ↦ u (L w) := by
    funext w; simp [u]
  rw [kahlerLaplacian_inChart b hτ x₀ hy hf, hcomp_eq]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← Equiv.sum_comp (pairEquiv m)]
  simp_rw [← Equiv.sum_comp (pairEquiv m), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have h4 := four_mul_wirtingerDel_wirtingerDelBar_comp_realCoordEquiv b hu α β
  have hmul : 4 * ((chartHerm b τ x₀ z)⁻¹ β α *
      wirtingerDel b α (wirtingerDelBar b β (fun w ↦ (u (L w) : ℂ))) z).re =
      ((chartHerm b τ x₀ z)⁻¹ β α *
        (4 * wirtingerDel b α (wirtingerDelBar b β (fun w ↦ (u (L w) : ℂ))) z)).re := by
    rw [← mul_assoc, mul_comm ((chartHerm b τ x₀ z)⁻¹ β α) 4, mul_assoc]
    simp [Complex.mul_re]
  rw [hmul, h4]
  simp only [Fin.sum_univ_two, realifyHerm_apply_pair, smul_eq_mul, L,
    Complex.mul_re, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.I_mul_im]
  ring

end Realification

/-! ### Part 2: Finite holomorphic atlas with smooth partition of unity -/

section ChartPreimage

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Preimage of the open coordinate ball `ball (L (extChartAt p p)) r` inside the chart domain
of `extChartAt 𝓘(ℝ, E) p`. -/
def chartPreimage (b : Basis (Fin (m + 1)) ℂ E) (p : M) (r : ℝ) : Set M :=
  (extChartAt 𝓘(ℝ, E) p).source ∩
    (extChartAt 𝓘(ℝ, E) p) ⁻¹'
      ((realCoordEquiv b).symm '' ball (realCoordEquiv b (extChartAt 𝓘(ℝ, E) p p)) r)

theorem isOpen_chartPreimage (b : Basis (Fin (m + 1)) ℂ E) (p : M) (r : ℝ) :
    IsOpen (chartPreimage b p r) :=
  isOpen_extChartAt_preimage' p ((realCoordEquiv b).symm.toHomeomorph.isOpenMap _ isOpen_ball)

theorem mem_chartPreimage_self (b : Basis (Fin (m + 1)) ℂ E) (p : M) {r : ℝ} (hr : 0 < r) :
    p ∈ chartPreimage b p r :=
  ⟨mem_extChartAt_source p,
    ⟨realCoordEquiv b (extChartAt 𝓘(ℝ, E) p p), mem_ball_self hr,
      (realCoordEquiv b).symm_apply_apply _⟩⟩

end ChartPreimage

/-- A finite holomorphic coordinate atlas on `M` with a subordinated smooth partition of unity
supported in half-radius balls. -/
structure FiniteHolomorphicAtlas {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (b : Basis (Fin (m + 1)) ℂ E) (M : Type*)
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] where
  /-- Number of coordinate charts in the atlas. -/
  N : ℕ
  /-- Basepoint of each chart. -/
  pt : Fin N → M
  /-- Coordinate radius of each chart ball in `RealModel m`. -/
  rad : Fin N → ℝ
  /-- Every chart radius is strictly positive. -/
  rad_pos : ∀ k, 0 < rad k
  /-- The closed coordinate ball of radius `rad k` lies inside the chart target. -/
  closedBall_subset : ∀ k,
    closedBall (realCoordEquiv b (extChartAt 𝓘(ℝ, E) (pt k) (pt k))) (rad k) ⊆
      (realCoordEquiv b).symm ⁻¹' (extChartAt 𝓘(ℝ, E) (pt k)).target
  /-- Quarter-radius chart preimages cover `M`. -/
  cover_quarter : ∀ x : M, ∃ k, x ∈ chartPreimage b (pt k) (rad k / 4)
  /-- Smooth partition of unity subordinated to the half-radius chart balls. -/
  partUnity : Fin N → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯
  /-- Partition of unity functions are nonnegative. -/
  partUnity_nonneg : ∀ k x, 0 ≤ partUnity k x
  /-- Partition of unity sums to `1` everywhere on `M`. -/
  sum_partUnity : ∀ x, ∑ k, partUnity k x = 1
  /-- Topological support of `partUnity k` lies inside the half-radius chart preimage. -/
  tsupport_partUnity_subset : ∀ k, tsupport (partUnity k) ⊆ chartPreimage b (pt k) (rad k / 2)

section Atlas

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

namespace FiniteHolomorphicAtlas

variable {b : Basis (Fin (m + 1)) ℂ E} (𝒜 : FiniteHolomorphicAtlas b M)

/-- Center of the `k`-th chart ball in `RealModel m`. -/
def center (k : Fin 𝒜.N) : RealModel m :=
  realCoordEquiv b (extChartAt 𝓘(ℝ, E) (𝒜.pt k) (𝒜.pt k))

theorem center_def (k : Fin 𝒜.N) :
    𝒜.center k = realCoordEquiv b (extChartAt 𝓘(ℝ, E) (𝒜.pt k) (𝒜.pt k)) := by
  simp only [center]

/-- Forward chart map `M → RealModel m` of the `k`-th chart. -/
def chartMap (k : Fin 𝒜.N) (x : M) : RealModel m :=
  realCoordEquiv b (extChartAt 𝓘(ℝ, E) (𝒜.pt k) x)

theorem chartMap_def (k : Fin 𝒜.N) (x : M) :
    𝒜.chartMap k x = realCoordEquiv b (extChartAt 𝓘(ℝ, E) (𝒜.pt k) x) := by
  simp only [chartMap]

/-- Inverse chart map `RealModel m → M` of the `k`-th chart. -/
def chartInv (k : Fin 𝒜.N) (ξ : RealModel m) : M :=
  (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm ((realCoordEquiv b).symm ξ)

theorem chartInv_def (k : Fin 𝒜.N) (ξ : RealModel m) :
    𝒜.chartInv k ξ = (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm ((realCoordEquiv b).symm ξ) := by
  simp only [chartInv]

theorem symm_mem_target (k : Fin 𝒜.N) {ξ : RealModel m}
    (hξ : ξ ∈ closedBall (𝒜.center k) (𝒜.rad k)) :
    (realCoordEquiv b).symm ξ ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).target :=
  𝒜.closedBall_subset k hξ

theorem chartInv_mem_source (k : Fin 𝒜.N) {ξ : RealModel m}
    (hξ : ξ ∈ closedBall (𝒜.center k) (𝒜.rad k)) :
    𝒜.chartInv k ξ ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source :=
  (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).map_target (𝒜.closedBall_subset k hξ)

theorem chartMap_chartInv (k : Fin 𝒜.N) {ξ : RealModel m}
    (hξ : ξ ∈ closedBall (𝒜.center k) (𝒜.rad k)) :
    𝒜.chartMap k (𝒜.chartInv k ξ) = ξ := by
  simp only [chartMap, chartInv]
  rw [(extChartAt 𝓘(ℝ, E) (𝒜.pt k)).right_inv (𝒜.closedBall_subset k hξ),
    (realCoordEquiv b).apply_symm_apply]

theorem chartInv_chartMap (k : Fin 𝒜.N) {x : M}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source) :
    𝒜.chartInv k (𝒜.chartMap k x) = x := by
  simp only [chartMap, chartInv, (realCoordEquiv b).symm_apply_apply]
  exact (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).left_inv hx

theorem mem_source_of_mem_chartPreimage (k : Fin 𝒜.N) {r : ℝ} {x : M}
    (hx : x ∈ chartPreimage b (𝒜.pt k) r) :
    x ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source :=
  hx.1

theorem chartMap_mem_ball_of_mem_chartPreimage (k : Fin 𝒜.N) {r : ℝ} {x : M}
    (hx : x ∈ chartPreimage b (𝒜.pt k) r) :
    𝒜.chartMap k x ∈ ball (𝒜.center k) r := by
  obtain ⟨ξ, hξ, hEq⟩ := hx.2
  have : 𝒜.chartMap k x = ξ := by
    simp only [chartMap, ← hEq, (realCoordEquiv b).apply_symm_apply]
  rwa [this]

theorem chartInv_mem_chartPreimage (k : Fin 𝒜.N) {r : ℝ} (hr : r ≤ 𝒜.rad k) {ξ : RealModel m}
    (hξ : ξ ∈ ball (𝒜.center k) r) :
    𝒜.chartInv k ξ ∈ chartPreimage b (𝒜.pt k) r := by
  have hcl : ξ ∈ closedBall (𝒜.center k) (𝒜.rad k) :=
    closedBall_subset_closedBall hr (ball_subset_closedBall hξ)
  refine ⟨𝒜.chartInv_mem_source k hcl, ?_⟩
  rw [mem_preimage]
  refine ⟨ξ, hξ, ?_⟩
  have h := 𝒜.chartMap_chartInv k hcl
  simpa [chartMap] using congrArg (realCoordEquiv b).symm h.symm

theorem contMDiffOn_chartMap (k : Fin 𝒜.N) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, RealModel m) ∞ (𝒜.chartMap k)
      (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source := by
  have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) (𝒜.pt k))
      (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source := by
    simpa only [extChartAt_source] using contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := 𝒜.pt k)
  exact (realCoordEquiv b).contDiff.contMDiff.comp_contMDiffOn h1

theorem contMDiffOn_chartInv (k : Fin 𝒜.N) :
    ContMDiffOn 𝓘(ℝ, RealModel m) 𝓘(ℝ, E) ∞ (𝒜.chartInv k) (closedBall (𝒜.center k) (𝒜.rad k)) :=
  (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (𝒜.pt k)).comp
    (realCoordEquiv b).symm.contDiff.contMDiff.contMDiffOn (𝒜.closedBall_subset k)

theorem partUnity_le_one (k : Fin 𝒜.N) (x : M) : 𝒜.partUnity k x ≤ 1 := by
  rw [← 𝒜.sum_partUnity x]
  exact Finset.single_le_sum (fun j _ ↦ 𝒜.partUnity_nonneg j x) (Finset.mem_univ k)

/-- Smooth chart representation of the `k`-th partition-of-unity weight `ρ_k`, extended by zero
outside the chart ball. -/
def partWeight (k : Fin 𝒜.N) : RealModel m → ℝ :=
  (ball (𝒜.center k) (𝒜.rad k)).indicator fun ξ ↦ 𝒜.partUnity k (𝒜.chartInv k ξ)

theorem tsupport_partWeight_subset (k : Fin 𝒜.N) :
    tsupport (𝒜.partWeight k) ⊆ closedBall (𝒜.center k) (𝒜.rad k / 2) := by
  refine closure_minimal (fun ξ hξ ↦ ?_) isClosed_closedBall
  by_contra hnot
  apply hξ
  by_cases hball : ξ ∈ ball (𝒜.center k) (𝒜.rad k)
  · rw [partWeight, indicator_of_mem hball]
    have hnot_pre : 𝒜.chartInv k ξ ∉ chartPreimage b (𝒜.pt k) (𝒜.rad k / 2) := by
      intro hmem
      have hb := 𝒜.chartMap_mem_ball_of_mem_chartPreimage k hmem
      rw [𝒜.chartMap_chartInv k (ball_subset_closedBall hball)] at hb
      exact hnot (ball_subset_closedBall hb)
    exact image_eq_zero_of_notMem_tsupport fun h ↦ hnot_pre (𝒜.tsupport_partUnity_subset k h)
  · exact indicator_of_notMem hball _

theorem contDiff_partWeight (k : Fin 𝒜.N) : ContDiff ℝ ∞ (𝒜.partWeight k) := by
  have hcd_ball : ContDiffOn ℝ ∞ (fun ξ ↦ 𝒜.partUnity k (𝒜.chartInv k ξ))
      (ball (𝒜.center k) (𝒜.rad k)) :=
    contMDiffOn_iff_contDiffOn.1
      ((𝒜.partUnity k).contMDiff.comp_contMDiffOn
        ((𝒜.contMDiffOn_chartInv k).mono ball_subset_closedBall))
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ ∈ ball (𝒜.center k) (𝒜.rad k)
  · have hev : 𝒜.partWeight k =ᶠ[𝓝 ξ] fun η ↦ 𝒜.partUnity k (𝒜.chartInv k η) := by
      filter_upwards [isOpen_ball.mem_nhds hξ] with η hη
      exact indicator_of_mem hη _
    exact (hcd_ball.contDiffAt (isOpen_ball.mem_nhds hξ)).congr_of_eventuallyEq hev
  · have hnot_cl : ξ ∉ closedBall (𝒜.center k) (𝒜.rad k / 2) := by
      intro hcl
      have h1 : dist ξ (𝒜.center k) ≤ 𝒜.rad k / 2 := mem_closedBall.mp hcl
      have h2 : dist ξ (𝒜.center k) < 𝒜.rad k := by linarith [𝒜.rad_pos k]
      exact hξ (mem_ball.mpr h2)
    have hnot_ts : ξ ∉ tsupport (𝒜.partWeight k) :=
      fun h ↦ hnot_cl (𝒜.tsupport_partWeight_subset k h)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hnot_ts)

/-- Localization of a function `u : M → ℝ` to the `k`-th chart via `ρ_k • u`, extended by zero
outside the chart ball. -/
def loc (k : Fin 𝒜.N) (u : M → ℝ) : RealModel m → ℝ :=
  (ball (𝒜.center k) (𝒜.rad k)).indicator fun ξ ↦
    𝒜.partUnity k (𝒜.chartInv k ξ) * u (𝒜.chartInv k ξ)

theorem loc_eq_partWeight_mul (k : Fin 𝒜.N) (u : M → ℝ) (ξ : RealModel m) :
    𝒜.loc k u ξ = 𝒜.partWeight k ξ * u (𝒜.chartInv k ξ) := by
  by_cases h : ξ ∈ ball (𝒜.center k) (𝒜.rad k)
  · simp [loc, partWeight, indicator_of_mem h]
  · simp [loc, partWeight, indicator_of_notMem h]

@[simp] theorem loc_zero (k : Fin 𝒜.N) (ξ : RealModel m) : 𝒜.loc k 0 ξ = 0 := by
  rw [loc_eq_partWeight_mul, Pi.zero_apply, mul_zero]

theorem loc_add (k : Fin 𝒜.N) (u v : M → ℝ) (ξ : RealModel m) :
    𝒜.loc k (fun x ↦ u x + v x) ξ = 𝒜.loc k u ξ + 𝒜.loc k v ξ := by
  simp only [loc_eq_partWeight_mul, mul_add]

theorem loc_smul (k : Fin 𝒜.N) (c : ℝ) (u : M → ℝ) (ξ : RealModel m) :
    𝒜.loc k (fun x ↦ c * u x) ξ = c * 𝒜.loc k u ξ := by
  simp only [loc_eq_partWeight_mul]; ring

theorem tsupport_loc_subset (k : Fin 𝒜.N) (u : M → ℝ) :
    tsupport (𝒜.loc k u) ⊆ closedBall (𝒜.center k) (𝒜.rad k / 2) := by
  have h : 𝒜.loc k u = fun ξ ↦ 𝒜.partWeight k ξ * u (𝒜.chartInv k ξ) :=
    funext (𝒜.loc_eq_partWeight_mul k u)
  rw [h]
  exact Subset.trans (tsupport_mul_subset_left (f := 𝒜.partWeight k)
    (g := fun ξ ↦ u (𝒜.chartInv k ξ))) (𝒜.tsupport_partWeight_subset k)

/-- Global reconstruction of a function on `M` from its chart localizations. -/
def reconstruct (v : Fin 𝒜.N → RealModel m → ℝ) (x : M) : ℝ :=
  ∑ k : Fin 𝒜.N,
    (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source.indicator (fun y ↦ v k (𝒜.chartMap k y)) x

theorem reconstruct_apply (v : Fin 𝒜.N → RealModel m → ℝ) (x : M) :
    𝒜.reconstruct v x =
      ∑ k : Fin 𝒜.N,
        (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source.indicator (fun y ↦ v k (𝒜.chartMap k y)) x := by
  unfold reconstruct; rfl

theorem reconstruct_congr {v w : Fin 𝒜.N → RealModel m → ℝ}
    (h : ∀ k ξ, v k ξ = w k ξ) (x : M) :
    𝒜.reconstruct v x = 𝒜.reconstruct w x := by
  dsimp only [reconstruct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hx : x ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source
  · rw [indicator_of_mem hx, indicator_of_mem hx, h]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

@[simp] theorem reconstruct_zero (x : M) : 𝒜.reconstruct (fun _ _ ↦ 0) x = 0 := by
  simp [reconstruct]

theorem reconstruct_add (v w : Fin 𝒜.N → RealModel m → ℝ) (x : M) :
    𝒜.reconstruct (fun k ξ ↦ v k ξ + w k ξ) x = 𝒜.reconstruct v x + 𝒜.reconstruct w x := by
  dsimp only [reconstruct]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : x ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source
  · rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h, indicator_of_notMem h, add_zero]

theorem reconstruct_sub (v w : Fin 𝒜.N → RealModel m → ℝ) (x : M) :
    𝒜.reconstruct (fun k ξ ↦ v k ξ - w k ξ) x = 𝒜.reconstruct v x - 𝒜.reconstruct w x := by
  dsimp only [reconstruct]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : x ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source
  · rw [indicator_of_mem h, indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h, indicator_of_notMem h, sub_zero]

theorem reconstruct_neg (v : Fin 𝒜.N → RealModel m → ℝ) (x : M) :
    𝒜.reconstruct (fun k ξ ↦ -v k ξ) x = -(𝒜.reconstruct v x) := by
  dsimp only [reconstruct]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : x ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h, neg_zero]

theorem reconstruct_smul (c : ℝ) (v : Fin 𝒜.N → RealModel m → ℝ) (x : M) :
    𝒜.reconstruct (fun k ξ ↦ c * v k ξ) x = c * 𝒜.reconstruct v x := by
  dsimp only [reconstruct]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : x ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source
  · rw [indicator_of_mem h, indicator_of_mem h]
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

@[simp] theorem reconstruct_loc (u : M → ℝ) (x : M) :
    𝒜.reconstruct (fun k ↦ 𝒜.loc k u) x = u x := by
  have hterm (k : Fin 𝒜.N) :
      (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source.indicator (fun y ↦ 𝒜.loc k u (𝒜.chartMap k y)) x =
        𝒜.partUnity k x * u x := by
    by_cases hts : x ∈ tsupport (𝒜.partUnity k)
    · have hpre := 𝒜.tsupport_partUnity_subset k hts
      have hsrc : x ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source := hpre.1
      have hball : 𝒜.chartMap k x ∈ ball (𝒜.center k) (𝒜.rad k) :=
        ball_subset_ball (by linarith [𝒜.rad_pos k])
          (𝒜.chartMap_mem_ball_of_mem_chartPreimage k hpre)
      rw [indicator_of_mem hsrc, loc, indicator_of_mem hball, 𝒜.chartInv_chartMap k hsrc]
    · have h0 : 𝒜.partUnity k x = 0 := image_eq_zero_of_notMem_tsupport hts
      rw [h0, zero_mul]
      by_cases hsrc : x ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source
      · rw [indicator_of_mem hsrc, loc_eq_partWeight_mul, 𝒜.chartInv_chartMap k hsrc]
        by_cases hball : 𝒜.chartMap k x ∈ ball (𝒜.center k) (𝒜.rad k)
        · rw [partWeight, indicator_of_mem hball, 𝒜.chartInv_chartMap k hsrc, h0, zero_mul]
        · rw [partWeight, indicator_of_notMem hball, zero_mul]
      · exact indicator_of_notMem hsrc _
  simp_rw [reconstruct, hterm, ← Finset.sum_mul, 𝒜.sum_partUnity, one_mul]

/-- Pullback of a localized chart function `g` from chart `j` into chart `k`, extended by zero
outside the overlap. -/
def pullLoc (j k : Fin 𝒜.N) (g : RealModel m → ℝ) : RealModel m → ℝ :=
  (ball (𝒜.center k) (𝒜.rad k) ∩
    (𝒜.chartInv k) ⁻¹' (extChartAt 𝓘(ℝ, E) (𝒜.pt j)).source).indicator fun ξ ↦
      g (𝒜.chartMap j (𝒜.chartInv k ξ))

theorem pullLoc_of_mem (j k : Fin 𝒜.N) (g : RealModel m → ℝ) {ξ : RealModel m}
    (hξ : ξ ∈ ball (𝒜.center k) (𝒜.rad k) ∩
      (𝒜.chartInv k) ⁻¹' (extChartAt 𝓘(ℝ, E) (𝒜.pt j)).source) :
    𝒜.pullLoc j k g ξ = g (𝒜.chartMap j (𝒜.chartInv k ξ)) :=
  indicator_of_mem hξ _

theorem pullLoc_of_notMem (j k : Fin 𝒜.N) (g : RealModel m → ℝ) {ξ : RealModel m}
    (hξ : ξ ∉ ball (𝒜.center k) (𝒜.rad k) ∩
      (𝒜.chartInv k) ⁻¹' (extChartAt 𝓘(ℝ, E) (𝒜.pt j)).source) :
    𝒜.pullLoc j k g ξ = 0 :=
  indicator_of_notMem hξ _

theorem reconstruct_chartInv_eq_sum_pullLoc (v : Fin 𝒜.N → RealModel m → ℝ) (k : Fin 𝒜.N)
    {ξ : RealModel m} (hξ : ξ ∈ ball (𝒜.center k) (𝒜.rad k)) :
    𝒜.reconstruct v (𝒜.chartInv k ξ) = ∑ j : Fin 𝒜.N, 𝒜.pullLoc j k (v j) ξ := by
  dsimp only [reconstruct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hsrc : 𝒜.chartInv k ξ ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt j)).source
  · have hmem : ξ ∈ ball (𝒜.center k) (𝒜.rad k) ∩
        (𝒜.chartInv k) ⁻¹' (extChartAt 𝓘(ℝ, E) (𝒜.pt j)).source := ⟨hξ, hsrc⟩
    rw [indicator_of_mem hsrc, pullLoc, indicator_of_mem hmem]
  · have hnot : ξ ∉ ball (𝒜.center k) (𝒜.rad k) ∩
        (𝒜.chartInv k) ⁻¹' (extChartAt 𝓘(ℝ, E) (𝒜.pt j)).source := fun h ↦ hsrc h.2
    rw [indicator_of_notMem hsrc, pullLoc, indicator_of_notMem hnot]

end FiniteHolomorphicAtlas

/-- Every compact Hausdorff complex manifold modeled on `E` (of complex dimension `m + 1`) admits a
finite holomorphic coordinate atlas with a smooth subordinated partition of unity. -/
theorem exists_finiteHolomorphicAtlas [CompactSpace M] [T2Space M]
    (b : Basis (Fin (m + 1)) ℂ E) :
    Nonempty (FiniteHolomorphicAtlas b M) := by
  let _ : FiniteDimensional ℂ E := Module.Finite.of_basis b
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let L := realCoordEquiv b
  have hrad_ex : ∀ p : M, ∃ r : ℝ, 0 < r ∧
      closedBall (L (extChartAt 𝓘(ℝ, E) p p)) r ⊆ L.symm ⁻¹' (extChartAt 𝓘(ℝ, E) p).target := by
    intro p
    have hopen : IsOpen (L.symm ⁻¹' (extChartAt 𝓘(ℝ, E) p).target) :=
      (isOpen_extChartAt_target p).preimage L.symm.continuous
    have hmem : L (extChartAt 𝓘(ℝ, E) p p) ∈ L.symm ⁻¹' (extChartAt 𝓘(ℝ, E) p).target := by
      simp
    exact nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds hmem)
  choose rad0 hrad0_pos hrad0_sub using hrad_ex
  have hcover : (univ : Set M) ⊆ ⋃ p : M, chartPreimage b p (rad0 p / 4) := fun x _ ↦
    mem_iUnion.2 ⟨x, mem_chartPreimage_self b x (by linarith [hrad0_pos x])⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p : M ↦ chartPreimage b p (rad0 p / 4))
    (fun p ↦ isOpen_chartPreimage b p (rad0 p / 4)) hcover
  let eFin : Fin s.card ≃ s := s.equivFin.symm
  let pt : Fin s.card → M := fun k ↦ (eFin k).1
  let rad : Fin s.card → ℝ := fun k ↦ rad0 (pt k)
  have hrad_pos : ∀ k, 0 < rad k := fun k ↦ hrad0_pos (pt k)
  have hcl_sub : ∀ k, closedBall (L (extChartAt 𝓘(ℝ, E) (pt k) (pt k))) (rad k) ⊆
      L.symm ⁻¹' (extChartAt 𝓘(ℝ, E) (pt k)).target := fun k ↦ hrad0_sub (pt k)
  have hcov : ∀ x : M, ∃ k : Fin s.card, x ∈ chartPreimage b (pt k) (rad k / 4) := by
    intro x
    have hx := hs (mem_univ x)
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨p, hp, hxp⟩ := hx
    exact ⟨eFin.symm ⟨p, hp⟩, by simpa [pt, rad] using hxp⟩
  have hbump : ∀ k : Fin s.card, ∃ θ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x, 0 ≤ θ x) ∧ (∀ x ∈ chartPreimage b (pt k) (rad k / 4), θ x = 1) ∧
        tsupport θ ⊆ chartPreimage b (pt k) (rad k / 2) := by
    intro k
    let c := L (extChartAt 𝓘(ℝ, E) (pt k) (pt k))
    have hsub_ball : closedBall c (rad k / 4) ⊆ ball c (rad k / 2) :=
      closedBall_subset_ball (by linarith [hrad_pos k])
    obtain ⟨ψ, hψ_cd, hψ_rng, hψ_one, hψ_cpt, hψ_ts⟩ :=
      (isCompact_closedBall c (rad k / 4)).exists_contDiff_cutoff isOpen_ball hsub_ball
    let ψE : E → ℝ := fun y ↦ ψ (L y)
    have hψE_cd : ContDiff ℝ ∞ ψE := hψ_cd.comp L.contDiff
    have hψE_ts : tsupport ψE = L.symm '' tsupport ψ := by
      have hsupp : Function.support ψE = L.toHomeomorph ⁻¹' Function.support ψ := rfl
      rw [tsupport, hsupp, ← L.toHomeomorph.preimage_closure]
      ext y; constructor
      · intro hy; exact ⟨L y, hy, L.symm_apply_apply y⟩
      · rintro ⟨ξ, hξ, rfl⟩; simpa [tsupport] using hξ
    have hψE_cpt : HasCompactSupport ψE := by
      rw [HasCompactSupport, hψE_ts]
      exact hψ_cpt.isCompact.image L.symm.continuous
    have hψE_sub : tsupport ψE ⊆ (extChartAt 𝓘(ℝ, E) (pt k)).target := by
      rw [hψE_ts]
      rintro _ ⟨ξ, hξ, rfl⟩
      exact hcl_sub k (ball_subset_closedBall
        (ball_subset_ball (by linarith [hrad_pos k]) (hψ_ts hξ)))
    obtain ⟨θfun, hθ_cd, -, hθ_supp, hθ_eq⟩ :=
      Manifold.exists_contMDiff_comp_extChartAt_symm_eq hψE_cd hψE_cpt hψE_sub
    let θ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨θfun, hθ_cd⟩
    refine ⟨θ, fun x ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · by_cases hxsrc : x ∈ (extChartAt 𝓘(ℝ, E) (pt k)).source
      · have ht := (extChartAt 𝓘(ℝ, E) (pt k)).map_source hxsrc
        have heq := hθ_eq _ ht
        rw [(extChartAt 𝓘(ℝ, E) (pt k)).left_inv hxsrc] at heq
        change 0 ≤ θfun x
        rw [heq]
        exact (hψ_rng (mem_range_self _)).1
      · have hnot_ts : x ∉ tsupport θfun := by
          intro hts
          obtain ⟨y, hy, rfl⟩ := hθ_supp hts
          exact hxsrc ((extChartAt 𝓘(ℝ, E) (pt k)).map_target (hψE_sub hy))
        change 0 ≤ θfun x
        rw [image_eq_zero_of_notMem_tsupport hnot_ts]
    · have ht := (extChartAt 𝓘(ℝ, E) (pt k)).map_source hx.1
      have heq := hθ_eq _ ht
      rw [(extChartAt 𝓘(ℝ, E) (pt k)).left_inv hx.1] at heq
      change θfun x = 1
      rw [heq]
      obtain ⟨ξ, hξ, hEq⟩ := hx.2
      have hLx : L (extChartAt 𝓘(ℝ, E) (pt k) x) = ξ := by
        rw [← hEq, L.apply_symm_apply]
      dsimp only [ψE]
      rw [hLx]
      exact interior_subset (hψ_one (ball_subset_closedBall hξ))
    · refine hθ_supp.trans ?_
      rw [hψE_ts]
      rintro _ ⟨y, ⟨ξ, hξ, rfl⟩, rfl⟩
      have ht : L.symm ξ ∈ (extChartAt 𝓘(ℝ, E) (pt k)).target :=
        hcl_sub k (ball_subset_closedBall (ball_subset_ball (by linarith [hrad_pos k]) (hψ_ts hξ)))
      refine ⟨(extChartAt 𝓘(ℝ, E) (pt k)).map_target ht, ?_⟩
      rw [mem_preimage, (extChartAt 𝓘(ℝ, E) (pt k)).right_inv ht]
      exact ⟨ξ, hψ_ts hξ, rfl⟩
  choose θ hθ_nn hθ_one hθ_ts using hbump
  let S : M → ℝ := fun x ↦ ∑ j : Fin s.card, θ j x
  have hS_pos (x : M) : 0 < S x := by
    obtain ⟨k, hk⟩ := hcov x
    have hle : θ k x ≤ S x :=
      Finset.single_le_sum (fun j _ ↦ hθ_nn j x) (Finset.mem_univ k)
    linarith [hθ_one k x hk]
  have hS_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ S :=
    ContMDiff.sum fun j _ ↦ (θ j).contMDiff
  have hS_inv_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x ↦ (S x)⁻¹) := fun x ↦
    (contDiffAt_inv ℝ (hS_pos x).ne').contMDiffAt.comp x (hS_cd x)
  let ρ : Fin s.card → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := fun k ↦
    ⟨fun x ↦ θ k x / S x, by
      have hmul : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x ↦ θ k x * (S x)⁻¹) :=
        (θ k).contMDiff.mul hS_inv_cd
      simpa only [div_eq_mul_inv] using hmul⟩
  refine ⟨⟨s.card, pt, rad, hrad_pos, hcl_sub, hcov, ρ, fun k x ↦ ?_, fun x ↦ ?_, fun k ↦ ?_⟩⟩
  · exact div_nonneg (hθ_nn k x) (hS_pos x).le
  · change (∑ k, θ k x / S x) = 1
    rw [← Finset.sum_div, div_self (hS_pos x).ne']
  · refine (closure_minimal (fun x hx ↦ ?_) isClosed_closure).trans (hθ_ts k)
    apply subset_closure
    intro h0
    apply hx
    change θ k x / S x = 0
    rw [h0, zero_div]

end Atlas

end SmoothTwoForm.IsKahler
end TauCeti

