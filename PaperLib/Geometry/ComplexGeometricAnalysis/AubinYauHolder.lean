/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerLinearPde
import PaperLib.Geometry.ComplexGeometricAnalysis.AubinYauLaplacian
import PaperLib.Geometry.ComplexGeometricAnalysis.AubinYauWirt
import PaperLib.Geometry.ComplexGeometricAnalysis.HermitianFrame

/-!
# Directional Subsolution Estimate for Complex Monge–Ampère

Under standard Lean axioms, this file proves the uniform directional subsolution inequality needed
for the Evans–Krylov `C^{2,α}` a priori estimate on smooth solutions of the complex Monge–Ampère
equation `log (mongeAmpereRatio hσ hτ x) = φ x + g x` (`τ = σ.perturbedForm φ`) on a compact
complex manifold `M` with Kähler form `σ`.

## Main results

- `PaperLib.Geometry.ComplexGeometricAnalysis.norm_wirtingerDel_wirtingerDelBar_le`:
  operator-norm bound on mixed Wirtinger second derivatives `∂_α ∂̄_β f`.
- `PaperLib.Geometry.ComplexGeometricAnalysis.wirtinger_fourth_mixed_comm`:
  fourth-order Wirtinger commutation `∂̄_γ ∂_γ (∂_α ∂̄_β u) = ∂_α ∂̄_β (∂_γ ∂̄_γ u)`.
- `PaperLib.Geometry.ComplexGeometricAnalysis.chartInv_laplacian_eq_wirtinger_basis`:
  basis-independent chart Laplacian identity expressing `∑ p q, a^{pq} ∂_p ∂_q w` as a
  Wirtinger trace in any complex basis.
- `PaperLib.Geometry.ComplexGeometricAnalysis.trace_inv_conjTranspose_mul_inv_mul_re_nonneg`:
  nonnegativity of `Re tr(H⁻¹ Bᴴ H⁻¹ B)` for positive-definite Hermitian `H`.
- `PaperLib.Geometry.ComplexGeometricAnalysis.exists_uniform_directional_subsolution_bound`:
  for any chart sub-ball radii `r k ≤ 𝒜.rad k`, `C²` bound `M_g ≥ 0`, and lower Hermitian
  ellipticity bound `lam₀ > 0`, the directional metric entry `w_v(ξ) = (vᴴ H_τ(ξ) v).re` satisfies
  `L_τ w_v ≥ -C_sub` on `ball (𝒜.center k) (r k)` with `C_sub` independent of `(g, φ, τ, k, v)`.

## References

- L. C. Evans, *Classical solutions of fully nonlinear, convex, second-order elliptic equations*,
  Comm. Pure Appl. Math. **35** (1982), 333–363, doi:10.1002/cpa.3160350303.
- L. Caffarelli, J. J. Kohn, L. Nirenberg, and J. Spruck, *The Dirichlet problem for nonlinear
  second-order elliptic equations. II. Complex Monge–Ampère, and uniformly elliptic, equations*,
  Comm. Pure Appl. Math. **38** (1985), 209–252, doi:10.1002/cpa.3160380206.
- S.-T. Yau, *On the Ricci curvature of a compact Kähler manifold and the complex Monge–Ampère
  equation, I*, Comm. Pure Appl. Math. **31** (1978), 339–411, doi:10.1002/cpa.3160310304.
- L. A. Caffarelli and X. Cabré, *Fully Nonlinear Elliptic Equations*, AMS Colloquium Publications
  **43**, 1995, doi:10.1090/coll/043.
- G. Tian, *Canonical Metrics in Kähler Geometry*, Birkhäuser, Basel, 2000,
  doi:10.1007/978-3-0348-8389-4.
-/

noncomputable section

open Filter Manifold Metric Module Set TauCeti TauCeti.PDE
  TauCeti.SmoothTwoForm.IsKahler Topology
open scoped ComplexOrder ContDiff Matrix NNReal TauCeti.ComplexManifold

namespace PaperLib.Geometry.ComplexGeometricAnalysis

/-! ### Section 1: Wirtinger and Hermitian Trace Helpers -/

section WirtingerHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Operator-norm bound on mixed Wirtinger second derivatives `∂_α ∂̄_β g`. -/
public lemma norm_wirtingerDel_wirtingerDelBar_le {ι : Type*} (b' : Basis ι ℂ E) (α β : ι)
    {g : E → ℂ} {z : E} (hg : ContDiffAt ℝ 2 g z) :
    ‖wirtingerDel b' α (wirtingerDelBar b' β g) z‖ ≤
      ‖fderiv ℝ (fderiv ℝ g) z‖ * ‖b' α‖ * ‖b' β‖ := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun w ↦ fderiv ℝ g w (b' β))
      ((ContinuousLinearMap.apply ℝ ℂ (b' β)).comp (fderiv ℝ (fderiv ℝ g) z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ (b' β)).hasFDerivAt.comp z hfd_diff.hasFDerivAt
  have h2 : HasFDerivAt (fun w ↦ fderiv ℝ g w (Complex.I • b' β))
      ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • b' β)).comp (fderiv ℝ (fderiv ℝ g) z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ (Complex.I • b' β)).hasFDerivAt.comp z hfd_diff.hasFDerivAt
  have h3 : HasFDerivAt (wirtingerDelBar b' β g)
      ((2 : ℂ)⁻¹ • (((ContinuousLinearMap.apply ℝ ℂ (b' β)).comp (fderiv ℝ (fderiv ℝ g) z)) +
        Complex.I • ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • b' β)).comp
          (fderiv ℝ (fderiv ℝ g) z)))) z := by
    have heq : wirtingerDelBar b' β g = fun w ↦
        (2 : ℂ)⁻¹ • (fderiv ℝ g w (b' β) + Complex.I • fderiv ℝ g w (Complex.I • b' β)) :=
      funext fun w ↦ by simp [wirtingerDelBar_def]
    rw [heq]
    exact (h1.add (h2.const_smul Complex.I)).const_smul (2 : ℂ)⁻¹
  have hfd_del (v : E) :
      ‖fderiv ℝ (wirtingerDelBar b' β g) z v‖ ≤ ‖fderiv ℝ (fderiv ℝ g) z‖ * ‖v‖ * ‖b' β‖ := by
    rw [h3.fderiv]
    simp only [smul_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
    rw [norm_mul, show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by simp]
    have ha : ‖fderiv ℝ (fderiv ℝ g) z v (b' β)‖ ≤ ‖fderiv ℝ (fderiv ℝ g) z‖ * ‖v‖ * ‖b' β‖ :=
      ((fderiv ℝ (fderiv ℝ g) z v).le_opNorm (b' β)).trans
        (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ g) z).le_opNorm v) (norm_nonneg _))
    have hb : ‖Complex.I * fderiv ℝ (fderiv ℝ g) z v (Complex.I • b' β)‖ ≤
        ‖fderiv ℝ (fderiv ℝ g) z‖ * ‖v‖ * ‖b' β‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
      calc ‖fderiv ℝ (fderiv ℝ g) z v (Complex.I • b' β)‖
          ≤ ‖fderiv ℝ (fderiv ℝ g) z v‖ * ‖Complex.I • b' β‖ :=
            (fderiv ℝ (fderiv ℝ g) z v).le_opNorm _
        _ = ‖fderiv ℝ (fderiv ℝ g) z v‖ * ‖b' β‖ := by rw [norm_smul, Complex.norm_I, one_mul]
        _ ≤ ‖fderiv ℝ (fderiv ℝ g) z‖ * ‖v‖ * ‖b' β‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ g) z).le_opNorm v) (norm_nonneg _)
    calc (2 : ℝ)⁻¹ * ‖fderiv ℝ (fderiv ℝ g) z v (b' β) +
            Complex.I * fderiv ℝ (fderiv ℝ g) z v (Complex.I • b' β)‖
        ≤ (2 : ℝ)⁻¹ * (‖fderiv ℝ (fderiv ℝ g) z v (b' β)‖ +
            ‖Complex.I * fderiv ℝ (fderiv ℝ g) z v (Complex.I • b' β)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ (2 : ℝ)⁻¹ * (‖fderiv ℝ (fderiv ℝ g) z‖ * ‖v‖ * ‖b' β‖ +
            ‖fderiv ℝ (fderiv ℝ g) z‖ * ‖v‖ * ‖b' β‖) :=
          mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity)
      _ = ‖fderiv ℝ (fderiv ℝ g) z‖ * ‖v‖ * ‖b' β‖ := by ring
  rw [wirtingerDel_def, norm_mul, show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by simp]
  have hba := hfd_del (b' α)
  have hbi : ‖Complex.I * fderiv ℝ (wirtingerDelBar b' β g) z (Complex.I • b' α)‖ ≤
      ‖fderiv ℝ (fderiv ℝ g) z‖ * ‖b' α‖ * ‖b' β‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have := hfd_del (Complex.I • b' α)
    rwa [norm_smul, Complex.norm_I, one_mul] at this
  calc (2 : ℝ)⁻¹ * ‖fderiv ℝ (wirtingerDelBar b' β g) z (b' α) -
          Complex.I * fderiv ℝ (wirtingerDelBar b' β g) z (Complex.I • b' α)‖
      ≤ (2 : ℝ)⁻¹ * (‖fderiv ℝ (wirtingerDelBar b' β g) z (b' α)‖ +
          ‖Complex.I * fderiv ℝ (wirtingerDelBar b' β g) z (Complex.I • b' α)‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ (2 : ℝ)⁻¹ * (‖fderiv ℝ (fderiv ℝ g) z‖ * ‖b' α‖ * ‖b' β‖ +
          ‖fderiv ℝ (fderiv ℝ g) z‖ * ‖b' α‖ * ‖b' β‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hba hbi) (by positivity)
    _ = ‖fderiv ℝ (fderiv ℝ g) z‖ * ‖b' α‖ * ‖b' β‖ := by ring

/-- Fourth-order Wirtinger commutation `∂̄_γ ∂_γ (∂_α ∂̄_β u) = ∂_α ∂̄_β (∂_γ ∂̄_γ u)`. -/
public lemma wirtinger_fourth_mixed_comm {ι : Type*} (b' : Basis ι ℂ E) (γ α β : ι)
    {u : E → ℂ} {z : E} (hu : ContDiffAt ℝ 4 u z) :
    wirtingerDelBar b' γ (wirtingerDel b' γ (wirtingerDel b' α (wirtingerDelBar b' β u))) z =
      wirtingerDel b' α (wirtingerDelBar b' β (wirtingerDel b' γ (wirtingerDelBar b' γ u))) z := by
  have hev : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 4 u w :=
    hu.eventually (by simp : (4 : WithTop ℕ∞) ≠ ∞)
  have hcd_b (δ : ι) {w : E} (hw : ContDiffAt ℝ 4 u w) :
      ContDiffAt ℝ 3 (wirtingerDelBar b' δ u) w :=
    contDiffAt_wirtingerDelBar b' δ (n := 3) (by norm_num) hw
  have hcd_d (δ : ι) {w : E} (hw : ContDiffAt ℝ 4 u w) :
      ContDiffAt ℝ 3 (wirtingerDel b' δ u) w :=
    contDiffAt_wirtingerDel b' δ (n := 3) (by norm_num) hw
  have h1 : wirtingerDel b' γ (wirtingerDel b' α (wirtingerDelBar b' β u)) =ᶠ[𝓝 z]
      wirtingerDel b' α (wirtingerDel b' γ (wirtingerDelBar b' β u)) := by
    filter_upwards [hev] with w hw
    exact wirtingerDel_wirtingerDel_comm b' γ α ((hcd_b β hw).of_le (by norm_num))
  have h2 : wirtingerDel b' γ (wirtingerDelBar b' β u) =ᶠ[𝓝 z]
      wirtingerDelBar b' β (wirtingerDel b' γ u) := by
    filter_upwards [hev] with w hw
    exact wirtingerDel_wirtingerDelBar_comm b' γ β (hw.of_le (by norm_num))
  have h3 : wirtingerDelBar b' γ (wirtingerDelBar b' β (wirtingerDel b' γ u)) =ᶠ[𝓝 z]
      wirtingerDelBar b' β (wirtingerDelBar b' γ (wirtingerDel b' γ u)) := by
    filter_upwards [hev] with w hw
    exact wirtingerDelBar_wirtingerDelBar_comm b' γ β ((hcd_d γ hw).of_le (by norm_num))
  have h4 : wirtingerDelBar b' γ (wirtingerDel b' γ u) =ᶠ[𝓝 z]
      wirtingerDel b' γ (wirtingerDelBar b' γ u) := by
    filter_upwards [hev] with w hw
    exact (wirtingerDel_wirtingerDelBar_comm b' γ γ (hw.of_le (by norm_num))).symm
  have h5 : wirtingerDelBar b' β (wirtingerDelBar b' γ (wirtingerDel b' γ u)) =ᶠ[𝓝 z]
      wirtingerDelBar b' β (wirtingerDel b' γ (wirtingerDelBar b' γ u)) := by
    filter_upwards [h4.eventuallyEq_nhds] with w hw
    exact wirtingerDelBar_congr_of_eventuallyEq b' β hw
  have h6 : wirtingerDelBar b' γ (wirtingerDel b' γ (wirtingerDelBar b' β u)) =ᶠ[𝓝 z]
      wirtingerDelBar b' γ (wirtingerDelBar b' β (wirtingerDel b' γ u)) := by
    filter_upwards [h2.eventuallyEq_nhds] with w hw
    exact wirtingerDelBar_congr_of_eventuallyEq b' γ hw
  have h7 : wirtingerDelBar b' γ (wirtingerDel b' γ (wirtingerDelBar b' β u)) =ᶠ[𝓝 z]
      wirtingerDelBar b' β (wirtingerDel b' γ (wirtingerDelBar b' γ u)) := (h6.trans h3).trans h5
  calc wirtingerDelBar b' γ (wirtingerDel b' γ (wirtingerDel b' α (wirtingerDelBar b' β u))) z
      = wirtingerDelBar b' γ (wirtingerDel b' α (wirtingerDel b' γ (wirtingerDelBar b' β u))) z :=
        wirtingerDelBar_congr_of_eventuallyEq b' γ h1
    _ = wirtingerDel b' α (wirtingerDelBar b' γ (wirtingerDel b' γ (wirtingerDelBar b' β u))) z :=
        (wirtingerDel_wirtingerDelBar_comm b' α γ
          (contDiffAt_wirtingerDel b' γ (n := 2) (by norm_num) (hcd_b β hu))).symm
    _ = wirtingerDel b' α (wirtingerDelBar b' β (wirtingerDel b' γ (wirtingerDelBar b' γ u))) z :=
        wirtingerDel_congr_of_eventuallyEq b' α h7

end WirtingerHelpers

/-- Nonnegativity of `Re tr(H⁻¹ Bᴴ H⁻¹ B)` when `H` is positive definite Hermitian. -/
public lemma trace_inv_conjTranspose_mul_inv_mul_re_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H B : Matrix ι ι ℂ} (hH : H.PosDef) :
    0 ≤ ∑ α : ι, ∑ β : ι, ∑ p : ι, ∑ q : ι,
      (H⁻¹ β p * star (B q p) * H⁻¹ q α * B α β).re := by
  obtain ⟨P, -, hP, h1, -⟩ := exists_simultaneous_diag hH Matrix.isHermitian_one
  let Q : Matrix ι ι ℂ := P.map star
  have hP_det_u : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  have hQ_det : Q.det = star P.det := (RingHom.map_det (starRingEnd ℂ) P).symm
  have hQ_det_u : IsUnit Q.det :=
    isUnit_iff_ne_zero.2 (by rw [hQ_det]; exact star_ne_zero.2 hP_det_u.ne_zero)
  have hQH : Qᴴ = Pᵀ := by ext r s; simp [Q, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hH_inv : H⁻¹ = Q * Qᴴ := by
    have hQP : (Q * Pᵀ) * H = 1 := by
      have hQ_inv : Q⁻¹ = Pᵀ * H := by
        calc Q⁻¹ = (Pᵀ * H * Q) * Q⁻¹ := by rw [h1, Matrix.one_mul]
          _ = Pᵀ * H * (Q * Q⁻¹) := by rw [Matrix.mul_assoc]
          _ = Pᵀ * H := by rw [Matrix.mul_nonsing_inv Q hQ_det_u, Matrix.mul_one]
      rw [Matrix.mul_assoc, ← hQ_inv, Matrix.mul_nonsing_inv Q hQ_det_u]
    rw [hQH]
    exact Matrix.inv_eq_left_inv hQP
  let M : Matrix ι ι ℂ := Qᴴ * B * Q
  have htr : (∑ α : ι, ∑ β : ι, ∑ p : ι, ∑ q : ι,
      H⁻¹ β p * star (B q p) * H⁻¹ q α * B α β) = (Mᴴ * M).trace := by
    have hlhs : (∑ α : ι, ∑ β : ι, ∑ p : ι, ∑ q : ι,
        H⁻¹ β p * star (B q p) * H⁻¹ q α * B α β) = (H⁻¹ * Bᴴ * H⁻¹ * B).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]
    rw [hlhs, hH_inv]
    have hMH : Mᴴ = Qᴴ * Bᴴ * Q := by
      simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hMH]
    calc (Q * Qᴴ * Bᴴ * (Q * Qᴴ) * B).trace
        = (Q * (Qᴴ * Bᴴ * Q * Qᴴ * B)).trace := by simp only [Matrix.mul_assoc]
      _ = (Qᴴ * Bᴴ * Q * Qᴴ * B * Q).trace := Matrix.trace_mul_comm _ _
      _ = (Qᴴ * Bᴴ * Q * (Qᴴ * B * Q)).trace := by simp only [Matrix.mul_assoc]
  have hsum_re : ∑ α : ι, ∑ β : ι, ∑ p : ι, ∑ q : ι,
      (H⁻¹ β p * star (B q p) * H⁻¹ q α * B α β).re = ((Mᴴ * M).trace).re := by
    simp only [← Complex.re_sum, htr]
  rw [hsum_re]
  have hdiag : ((Mᴴ * M).trace).re = ∑ i : ι, ∑ j : ι, ‖M j i‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hdiag]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _

/-! ### Section 2: Directional Subsolution Inequality for `w_v = vᴴ H_τ v` -/

section DirectionalSubsolution

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {b : Basis (Fin (m + 1)) ℂ E}

/-- Basis-independent chart Laplacian identity: for any `C²` local function `w : RealModel m → ℝ`
near `ξ ∈ ball (𝒜.center k) (𝒜.rad k)` and any complex basis `b'` of `E`, the real-coordinate
operator `∑ p q, chartInvRealCoeff 𝒜 τ k ξ p q * ∂_p ∂_q w(ξ)` equals the Wirtinger trace
in `b'`. -/
public lemma chartInv_laplacian_eq_wirtinger_basis
    (𝒜 : FiniteHolomorphicAtlas b M) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E)
    (b' : Basis (Fin (m + 1)) ℂ E) (k : Fin 𝒜.N) {ξ : RealModel m}
    (hξ : ξ ∈ ball (𝒜.center k) (𝒜.rad k)) {w : RealModel m → ℝ}
    (hw : ContDiffAt ℝ 2 w ξ) :
    let L := realCoordEquiv b
    let z := L.symm ξ
    ∑ p, ∑ q, chartInvRealCoeff 𝒜 τ k ξ p q *
        fderiv ℝ (fderiv ℝ w) ξ (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
      4 * ∑ α : Fin (m + 1), ∑ β : Fin (m + 1),
        ((chartHerm b' τ (𝒜.pt k) z)⁻¹ β α *
          wirtingerDel b' α (wirtingerDelBar b' β (fun x' ↦ (w (L x') : ℂ))) z).re := by
  intro L z
  let x₀ := 𝒜.pt k
  let y := 𝒜.chartInv k ξ
  have hy_src : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source :=
    𝒜.chartInv_mem_source k (ball_subset_closedBall hξ)
  have hz_tgt : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
    𝒜.symm_mem_target k (ball_subset_closedBall hξ)
  have hz_eq : extChartAt 𝓘(ℝ, E) x₀ y = z := by
    simp only [y, z, L, FiniteHolomorphicAtlas.chartInv_def]
    exact (extChartAt 𝓘(ℝ, E) x₀).right_inv hz_tgt
  let wM : M → ℝ := fun x ↦ w (L (extChartAt 𝓘(ℝ, E) x₀ x))
  have hwM : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 wM y := by
    have hch_on : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) x₀)
        (extChartAt 𝓘(ℝ, E) x₀).source := by
      have hinf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) x₀)
          (extChartAt 𝓘(ℝ, E) x₀).source := by
        simpa only [extChartAt_source] using contMDiffOn_extChartAt (I := 𝓘(ℝ, E)) (x := x₀)
      exact hinf.of_le (by simp)
    have hch : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) x₀) y :=
      hch_on.contMDiffAt ((isOpen_extChartAt_source x₀).mem_nhds hy_src)
    have hL_cd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, RealModel m) 2 (L : E → RealModel m)
        (extChartAt 𝓘(ℝ, E) x₀ y) :=
      contMDiffAt_iff_contDiffAt.2 L.contDiff.contDiffAt
    have hw_md : ContMDiffAt 𝓘(ℝ, RealModel m) 𝓘(ℝ) 2 w (L (extChartAt 𝓘(ℝ, E) x₀ y)) := by
      rw [hz_eq, L.apply_symm_apply]
      exact contMDiffAt_iff_contDiffAt.2 hw
    exact hw_md.comp y (hL_cd.comp y hch)
  have h1 := kahlerLaplacian_eq_realifyHerm_sum b hτ x₀ hy_src hwM
  have h2 := kahlerLaplacian_inChart b' hτ x₀ hy_src hwM
  dsimp only at h1 h2
  rw [hz_eq] at h1 h2
  have hev_ξ : (fun η ↦ wM ((extChartAt 𝓘(ℝ, E) x₀).symm (L.symm η))) =ᶠ[𝓝 ξ] w := by
    filter_upwards [isOpen_ball.mem_nhds hξ] with η hη
    have hη_tgt : L.symm η ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
      𝒜.symm_mem_target k (ball_subset_closedBall hη)
    simp only [wM, (extChartAt 𝓘(ℝ, E) x₀).right_inv hη_tgt, L.apply_symm_apply]
  have hev_z : (fun x' ↦ ((wM ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) x' : ℂ)) =ᶠ[𝓝 z]
      fun x' ↦ (w (L x') : ℂ) := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz_tgt] with x' hx'
    simp only [Function.comp_apply, wM, (extChartAt 𝓘(ℝ, E) x₀).right_inv hx']
  have hfd2 : fderiv ℝ (fderiv ℝ (fun η ↦ wM ((extChartAt 𝓘(ℝ, E) x₀).symm (L.symm η)))) ξ =
      fderiv ℝ (fderiv ℝ w) ξ := by
    have hfd1 : fderiv ℝ (fun η ↦ wM ((extChartAt 𝓘(ℝ, E) x₀).symm (L.symm η))) =ᶠ[𝓝 ξ]
        fderiv ℝ w := hev_ξ.eventuallyEq_nhds.mono fun η hη ↦ hη.fderiv_eq
    exact hfd1.fderiv_eq
  have hwirt (α β : Fin (m + 1)) :
      wirtingerDel b' α (wirtingerDelBar b' β
        (fun x' ↦ ((wM ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) x' : ℂ))) z =
      wirtingerDel b' α (wirtingerDelBar b' β (fun x' ↦ (w (L x') : ℂ))) z := by
    refine wirtingerDel_congr_of_eventuallyEq b' α ?_
    filter_upwards [hev_z.eventuallyEq_nhds] with x' hx'
    exact wirtingerDelBar_congr_of_eventuallyEq b' β hx'
  rw [L.apply_symm_apply, hfd2] at h1
  simp_rw [hwirt] at h2
  have heq := h1.symm.trans h2
  simp_rw [chartInvRealCoeff_eq]
  simpa only [smul_eq_mul] using heq

/-- **Directional subsolution inequality** for complex Monge–Ampère equations: given an atlas
`𝒜`, a Kähler form `σ`, chart sub-ball radii `r k ≤ 𝒜.rad k`, a `C²` bound `M_g ≥ 0`, and a
lower Hermitian ellipticity bound `lam₀ > 0`, there exists `C_sub ≥ 0` (independent of `g`, `φ`,
`τ`, `k`, and `v`) such that for every `C²` function `g : M → ℝ` with chart `C²` norm at most
`M_g` on `ball (𝒜.center k) (r k)`, every smooth Kähler solution `τ = σ.perturbedForm φ` of
`log (mongeAmpereRatio hσ hτ x) = φ x + g x` satisfying `lam₀ I ≤ chartHerm b τ` on
`ball (𝒜.center k) (r k)`, every chart `k`, and every unit vector `v ∈ ℂ^{m+1}`, the
directional metric entry `w_v(ξ) = (vᴴ H_τ(ξ) v).re` is `C²` on `ball (𝒜.center k) (r k)` and
satisfies `-C_sub ≤ L_τ w_v(ξ)` on `ball (𝒜.center k) (r k)`. -/
public theorem exists_uniform_directional_subsolution_bound
    (𝒜 : FiniteHolomorphicAtlas b M) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {r : Fin 𝒜.N → ℝ} (hr : ∀ k, r k ≤ 𝒜.rad k)
    {M_g lam₀ : ℝ} (hM_g : 0 ≤ M_g) (hlam₀ : 0 < lam₀) :
    ∃ C_sub : ℝ, 0 ≤ C_sub ∧
      ∀ (g : M → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 g →
        (∀ k : Fin 𝒜.N, ∀ ξ ∈ ball (𝒜.center k) (r k),
          ‖fderiv ℝ (fderiv ℝ (fun w ↦ g ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm w)))
            ((realCoordEquiv b).symm ξ)‖ ≤ M_g) →
        ∀ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {τ : SmoothTwoForm 𝓘(ℝ, E) M} (hτ : τ.IsKahlerForm E),
          τ = σ.perturbedForm φ →
          (∀ x : M, Real.log (mongeAmpereRatio hσ hτ x) = φ x + g x) →
          (∀ k : Fin 𝒜.N, ∀ ξ ∈ ball (𝒜.center k) (r k),
            ∀ v : Fin (m + 1) → ℂ,
              lam₀ * ∑ j, ‖v j‖ ^ 2 ≤
                (star v ⬝ᵥ chartHerm b τ (𝒜.pt k) ((realCoordEquiv b).symm ξ) *ᵥ v).re) →
          ∀ (k : Fin 𝒜.N) (v : Fin (m + 1) → ℂ), (∑ j, ‖v j‖ ^ 2 = 1) →
            let w_v : RealModel m → ℝ := fun ξ ↦
              (star v ⬝ᵥ chartHerm b τ (𝒜.pt k) ((realCoordEquiv b).symm ξ) *ᵥ v).re
            ContDiffOn ℝ 2 w_v (ball (𝒜.center k) (r k)) ∧
            ∀ ξ ∈ ball (𝒜.center k) (r k),
              -C_sub ≤ ∑ p, ∑ q, chartInvRealCoeff 𝒜 τ k ξ p q *
                fderiv ℝ (fderiv ℝ w_v) ξ
                  (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
  let n : ℕ := m + 1
  let L := realCoordEquiv b
  let C_b : ℝ := ∑ j : Fin n, ‖b j‖
  have hC_b_nn : 0 ≤ C_b := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  -- Collect uniform compact bounds on `σ`, `log det H_σ`, and `D² H_σ` across all charts.
  have hchart_bds (k : Fin 𝒜.N) :
      ∃ (M_σ M_log M_G2 : ℝ),
        0 ≤ M_σ ∧ 0 ≤ M_log ∧ 0 ≤ M_G2 ∧
        ∀ ξ ∈ closedBall (𝒜.center k) (r k),
          let z := L.symm ξ
          (∀ i j : Fin n, ‖chartHerm b σ (𝒜.pt k) z i j‖ ≤ M_σ) ∧
          ‖fderiv ℝ (fderiv ℝ (fun w ↦
            (Real.log (chartHerm b σ (𝒜.pt k) w).det.re : ℂ))) z‖ ≤ M_log ∧
          (∀ i j : Fin n, ‖fderiv ℝ (fderiv ℝ (fun w ↦ chartHerm b σ (𝒜.pt k) w i j)) z‖ ≤
            M_G2) := by
    let x₀ := 𝒜.pt k
    let S := closedBall (𝒜.center k) (r k)
    have hS_cpt : IsCompact S := isCompact_closedBall _ _
    have hS_tgt : ∀ ξ ∈ S, L.symm ξ ∈ (extChartAt 𝓘(ℝ, E) x₀).target := fun ξ hξ ↦
      𝒜.symm_mem_target k (closedBall_subset_closedBall (hr k) hξ)
    have hG_cd (i j : Fin n) :
        ContDiffOn ℝ ∞ (fun w ↦ chartHerm b σ x₀ w i j) (extChartAt 𝓘(ℝ, E) x₀).target :=
      contDiffOn_chartHerm_entry b σ x₀ i j
    have hG_entry_bd (i j : Fin n) :
        ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ ∈ S, ‖chartHerm b σ x₀ (L.symm ξ) i j‖ ≤ C := by
      have hcont : ContinuousOn (fun ξ ↦ ‖chartHerm b σ x₀ (L.symm ξ) i j‖) S :=
        (((hG_cd i j).continuousOn.comp L.symm.continuous.continuousOn hS_tgt)).norm
      obtain ⟨C, hC⟩ := hS_cpt.exists_bound_of_continuousOn hcont
      refine ⟨max 0 C, le_max_left _ _, fun ξ hξ ↦ ?_⟩
      have := hC ξ hξ
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_right _ _)
    have hG2_bd (i j : Fin n) :
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ ξ ∈ S, ‖fderiv ℝ (fderiv ℝ (fun w ↦ chartHerm b σ x₀ w i j)) (L.symm ξ)‖ ≤ C := by
      have hcd2 : ContDiffOn ℝ 2 (fun w ↦ chartHerm b σ x₀ w i j)
          (extChartAt 𝓘(ℝ, E) x₀).target := (hG_cd i j).of_le (by simp)
      have hcont_fd : ContinuousOn
          (fun w ↦ ‖fderiv ℝ (fderiv ℝ (fun y ↦ chartHerm b σ x₀ y i j)) w‖)
          (extChartAt 𝓘(ℝ, E) x₀).target := by
        have h2 : ContDiffOn ℝ 1 (fderiv ℝ (fun y ↦ chartHerm b σ x₀ y i j))
            (extChartAt 𝓘(ℝ, E) x₀).target :=
          (hcd2.fderiv_of_isOpen (isOpen_extChartAt_target x₀) (m := 1) (by norm_num))
        have h3 := h2.continuousOn_fderivWithin (isOpen_extChartAt_target x₀).uniqueDiffOn le_rfl
        refine h3.norm.congr fun w hw ↦ ?_
        dsimp only; rw [fderivWithin_of_isOpen (isOpen_extChartAt_target x₀) hw]
      obtain ⟨C, hC⟩ := hS_cpt.exists_bound_of_continuousOn
        (hcont_fd.comp L.symm.continuous.continuousOn hS_tgt)
      refine ⟨max 0 C, le_max_left _ _, fun ξ hξ ↦ ?_⟩
      have := hC ξ hξ
      dsimp only [Function.comp_apply] at this
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_right _ _)
    have hlog_cd : ContDiffOn ℝ ∞ (fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ))
        (extChartAt 𝓘(ℝ, E) x₀).target := by
      have hdet : ContDiffOn ℝ ∞ (fun w ↦ (chartHerm b σ x₀ w).det)
          (extChartAt 𝓘(ℝ, E) x₀).target := by
        have heq : (fun w ↦ (chartHerm b σ x₀ w).det) =
            fun w ↦ ∑ π : Equiv.Perm (Fin n),
              (Equiv.Perm.sign π : ℂ) * ∏ a : Fin n, chartHerm b σ x₀ w (π a) a := by
          ext w; rw [Matrix.det_apply]
          exact Finset.sum_congr rfl fun π _ ↦ by
            simp only [Units.smul_def, zsmul_eq_mul]; rfl
        rw [heq]
        exact ContDiffOn.sum fun π _ ↦
          contDiffOn_const.mul (contDiffOn_prod fun a _ ↦ hG_cd (π a) a)
      have hre : ContDiffOn ℝ ∞ (fun w ↦ (chartHerm b σ x₀ w).det.re)
          (extChartAt 𝓘(ℝ, E) x₀).target := Complex.reCLM.contDiff.comp_contDiffOn hdet
      have hpos : ∀ w ∈ (extChartAt 𝓘(ℝ, E) x₀).target, (chartHerm b σ x₀ w).det.re ≠ 0 :=
        fun w hw ↦ (Complex.pos_iff.1 (chartHerm_posDef b hσ x₀ hw).det_pos).1.ne'
      exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hre.log hpos)
    have hlog_bd : ∃ C : ℝ, 0 ≤ C ∧
        ∀ ξ ∈ S, ‖fderiv ℝ (fderiv ℝ (fun w ↦
          (Real.log (chartHerm b σ x₀ w).det.re : ℂ))) (L.symm ξ)‖ ≤ C := by
      have hcd2 : ContDiffOn ℝ 2 (fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ))
          (extChartAt 𝓘(ℝ, E) x₀).target := hlog_cd.of_le (by simp)
      have h2 := hcd2.fderiv_of_isOpen (isOpen_extChartAt_target x₀) (m := 1) (by norm_num)
      have hcont_fd : ContinuousOn (fun w ↦
          ‖fderiv ℝ (fderiv ℝ (fun y ↦ (Real.log (chartHerm b σ x₀ y).det.re : ℂ))) w‖)
          (extChartAt 𝓘(ℝ, E) x₀).target :=
        (h2.continuousOn_fderivWithin (isOpen_extChartAt_target x₀).uniqueDiffOn le_rfl).norm.congr
          fun w hw ↦ by dsimp only; rw [fderivWithin_of_isOpen (isOpen_extChartAt_target x₀) hw]
      obtain ⟨C, hC⟩ := hS_cpt.exists_bound_of_continuousOn
        (hcont_fd.comp L.symm.continuous.continuousOn hS_tgt)
      refine ⟨max 0 C, le_max_left _ _, fun ξ hξ ↦ ?_⟩
      have := hC ξ hξ
      dsimp only [Function.comp_apply] at this
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_right _ _)
    choose cσ hcσ_nn hcσ using hG_entry_bd
    choose c2 hc2_nn hc2 using hG2_bd
    obtain ⟨M_log, hM_log_nn, hM_log⟩ := hlog_bd
    let M_σ : ℝ := ∑ i : Fin n, ∑ j : Fin n, cσ i j
    let M_G2 : ℝ := ∑ i : Fin n, ∑ j : Fin n, c2 i j
    refine ⟨M_σ, M_log, M_G2,
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hcσ_nn i j,
      hM_log_nn,
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hc2_nn i j,
      fun ξ hξ ↦ ⟨fun i j ↦ (hcσ i j ξ hξ).trans
        ((Finset.single_le_sum (fun b' _ ↦ hcσ_nn i b') (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hcσ_nn a' b')
            (Finset.mem_univ i))),
        hM_log ξ hξ, fun i j ↦ (hc2 i j ξ hξ).trans
        ((Finset.single_le_sum (fun b' _ ↦ hc2_nn i b') (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hc2_nn a' b')
            (Finset.mem_univ i)))⟩⟩
  choose Mσ_k Mlog_k MG2_k hMσ_nn hMlog_nn hMG2_nn hcb using hchart_bds
  let M_σ : ℝ := ∑ k : Fin 𝒜.N, Mσ_k k
  let M_log : ℝ := ∑ k : Fin 𝒜.N, Mlog_k k
  let M_G2 : ℝ := ∑ k : Fin 𝒜.N, MG2_k k
  have hMσ_tot : 0 ≤ M_σ := Finset.sum_nonneg fun k _ ↦ hMσ_nn k
  have hMlog_tot : 0 ≤ M_log := Finset.sum_nonneg fun k _ ↦ hMlog_nn k
  have hMG2_tot : 0 ≤ M_G2 := Finset.sum_nonneg fun k _ ↦ hMG2_nn k
  let C_sub : ℝ :=
    4 * (M_log * C_b ^ 2 + (n : ℝ) ^ 2 * M_σ / 2 + M_g * C_b ^ 2 +
      2 * (n : ℝ) ^ 4 * lam₀⁻¹ * M_G2 * C_b ^ 2)
  have hC_sub_nn : 0 ≤ C_sub := by positivity
  refine ⟨C_sub, hC_sub_nn, fun g hg hg_bd φ τ hτ hτ_eq hMA hτ_bd k v hv_norm ↦ ?_⟩
  intro w_v
  let x₀ := 𝒜.pt k
  have hball_tgt : ∀ ξ ∈ ball (𝒜.center k) (𝒜.rad k), L.symm ξ ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
    fun ξ hξ ↦ 𝒜.symm_mem_target k (ball_subset_closedBall hξ)
  have hw_cd_full : ContDiffOn ℝ ∞ w_v (ball (𝒜.center k) (𝒜.rad k)) := by
    have hcomp : w_v = fun ξ ↦ (∑ i : Fin n, ∑ j : Fin n,
        (star (v i) * v j) * chartHerm b τ x₀ (L.symm ξ) i j).re := by
      ext ξ
      simp only [w_v, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hcomp]
    refine Complex.reCLM.contDiff.comp_contDiffOn (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
      contDiffOn_const.mul ((contDiffOn_chartHerm_entry b τ x₀ i j).comp
        L.symm.contDiff.contDiffOn hball_tgt))
  have hball_sub : ball (𝒜.center k) (r k) ⊆ ball (𝒜.center k) (𝒜.rad k) :=
    ball_subset_ball (hr k)
  refine ⟨(hw_cd_full.mono hball_sub).of_le (by simp), fun ξ hξ ↦ ?_⟩
  have hξ_r : ξ ∈ ball (𝒜.center k) (𝒜.rad k) := hball_sub hξ
  have hξ_cl : ξ ∈ closedBall (𝒜.center k) (r k) := ball_subset_closedBall hξ
  let z := L.symm ξ
  have hz_tgt : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := hball_tgt ξ hξ_r
  have hz_nhds : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target x₀).mem_nhds hz_tgt
  -- Construct unitary `U` with column `0 = star v` and rotated complex basis `b'`.
  let u : Fin n → ℂ := fun j ↦ star (v j)
  have hu_norm : ∑ j : Fin n, ‖u j‖ ^ 2 = 1 := by simpa [u] using hv_norm
  obtain ⟨U, hU1, hU2, hU_unit, hU_col0, hU_bd⟩ := exists_unitary_firstCol u hu_norm
  let b' : Basis (Fin n) ℂ E := b.map (basisChangeEquiv b hU_unit)
  have hb'_norm (q : Fin n) : ‖b' q‖ ≤ C_b := by
    have hbq : b' q = ∑ j : Fin n, U j q • b j := by
      simp only [b', Basis.map_apply]; exact basisChangeEquiv_apply_basis b hU_unit q
    rw [hbq]
    calc ‖∑ j : Fin n, U j q • b j‖ ≤ ∑ j : Fin n, ‖U j q • b j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, ‖U j q‖ * ‖b j‖ := Finset.sum_congr rfl fun j _ ↦ norm_smul _ _
      _ ≤ ∑ j : Fin n, 1 * ‖b j‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hU_bd j q) (norm_nonneg _)
      _ = C_b := by simp [C_b]
  -- Relate the real-coordinate Laplacian of `w_v` to the Wirtinger trace in basis `b'`.
  have hlap := chartInv_laplacian_eq_wirtinger_basis 𝒜 hτ b' k hξ_r
    ((hw_cd_full.contDiffAt (isOpen_ball.mem_nhds hξ_r)).of_le (by simp))
  dsimp only at hlap
  rw [hlap]
  -- Abbreviations in chart `x₀` for basis `b'`.
  let G' : E → Matrix (Fin n) (Fin n) ℂ := chartHerm b' σ x₀
  let H' : E → Matrix (Fin n) (Fin n) ℂ := chartHerm b' τ x₀
  let φ_c : E → ℂ := fun w ↦ ((φ ((extChartAt 𝓘(ℝ, E) x₀).symm w) : ℝ) : ℂ)
  let g_r : E → ℝ := fun w ↦ g ((extChartAt 𝓘(ℝ, E) x₀).symm w)
  let g_c : E → ℂ := fun w ↦ (g_r w : ℂ)
  have hφ_cd : ContDiffAt ℝ 4 φ_c z :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1
      (φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)))).contDiffAt hz_nhds
      |>.of_le (by simp)
  have hg_r_cd : ContDiffAt ℝ 2 g_r z :=
    (contMDiffOn_iff_contDiffOn.1
      (hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))).contDiffAt hz_nhds
  have hg_cd : ContDiffAt ℝ 2 g_c z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hg_r_cd
  have hG'_cd (p q : Fin n) : ContDiffAt ℝ 2 (fun w ↦ G' w p q) z :=
    ((contDiffOn_chartHerm_entry b' σ x₀ p q).contDiffAt hz_nhds).of_le (by simp)
  have hH'_cd (p q : Fin n) : ContDiffAt ℝ 2 (fun w ↦ H' w p q) z :=
    ((contDiffOn_chartHerm_entry b' τ x₀ p q).contDiffAt hz_nhds).of_le (by simp)
  -- Identify `(w_v (L w) : ℂ) = H' w 0 0` near `z`.
  have hwv_eq : (fun w ↦ (w_v (L w) : ℂ)) =ᶠ[𝓝 z] fun w ↦ H' w 0 0 := by
    filter_upwards [hz_nhds] with w hw
    have hmap := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M 0 0)
      (chartHerm_map_basis b hU_unit hτ.invariant x₀ hw)
    have h00 : H' w 0 0 = star v ⬝ᵥ chartHerm b τ x₀ w *ᵥ v := by
      change chartHerm (b.map (basisChangeEquiv b hU_unit)) τ x₀ w 0 0 = _
      rw [hmap]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hU_col0 r, hU_col0 s]; simp only [u, star_star]; ring
    have him : (star v ⬝ᵥ chartHerm b τ x₀ w *ᵥ v).im = 0 :=
      star_dotProduct_mulVec_im_zero (chartHerm_isHermitian b hτ.invariant x₀ hw) v
    have hreal : ((star v ⬝ᵥ chartHerm b τ x₀ w *ᵥ v).re : ℂ) =
        star v ⬝ᵥ chartHerm b τ x₀ w *ᵥ v := Complex.ext rfl (by simpa using him.symm)
    simp only [w_v, L, ContinuousLinearEquiv.symm_apply_apply]
    exact hreal.trans h00.symm
  -- Identify `H' w α β = G' w α β + 2 * ∂'_α ∂̄'_β φ_c w` near `z`.
  have hH'_split (α β : Fin n) : (fun w ↦ H' w α β) =ᶠ[𝓝 z]
      fun w ↦ G' w α β + 2 * wirtingerDel b' α (wirtingerDelBar b' β φ_c) w := by
    filter_upwards [hz_nhds] with w hw
    have h1 : H' w = G' w + chartHerm b' (realIDelDelBar E φ) x₀ w := by
      simp only [H', G', hτ_eq, SmoothTwoForm.perturbedForm_def, chartHerm_add]
    rw [congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M α β) h1, Matrix.add_apply,
      chartHerm_realIDelDelBar b' φ x₀ hw α β]
  -- Commutation: `∂'_α ∂̄'_β (H' 0 0) - ∂̄'_0 ∂'_0 (H' α β) =`
  -- `∂'_α ∂̄'_β (G' 0 0) - ∂̄'_0 ∂'_0 (G' α β)`.
  have hcomm_H (α β : Fin n) :
      wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ (w_v (L w) : ℂ))) z =
      wirtingerDelBar b' 0 (wirtingerDel b' 0 (fun w ↦ H' w α β)) z +
      (wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ G' w 0 0)) z -
        wirtingerDelBar b' 0 (wirtingerDel b' 0 (fun w ↦ G' w α β)) z) := by
    have hL1 : wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ (w_v (L w) : ℂ))) z =
        wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ H' w 0 0)) z := by
      refine wirtingerDel_congr_of_eventuallyEq b' α ?_
      filter_upwards [hwv_eq.eventuallyEq_nhds] with w hw
      exact wirtingerDelBar_congr_of_eventuallyEq b' β hw
    have hphi_cd2 (p q : Fin n) :
        ContDiffAt ℝ 2 (wirtingerDel b' p (wirtingerDelBar b' q φ_c)) z :=
      contDiffAt_wirtingerDel b' p (n := 2) (by norm_num)
        (contDiffAt_wirtingerDelBar b' q (n := 3) (by norm_num) hφ_cd)
    have hL2 : wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ H' w 0 0)) z =
        wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ G' w 0 0)) z +
        2 * wirtingerDel b' α (wirtingerDelBar b' β
          (wirtingerDel b' 0 (wirtingerDelBar b' 0 φ_c))) z := by
      have hev1 : wirtingerDelBar b' β (fun w ↦ H' w 0 0) =ᶠ[𝓝 z]
          fun w ↦ wirtingerDelBar b' β (fun y ↦ G' y 0 0) w +
            2 * wirtingerDelBar b' β (wirtingerDel b' 0 (wirtingerDelBar b' 0 φ_c)) w := by
        filter_upwards [(hH'_split 0 0).eventuallyEq_nhds,
          (hG'_cd 0 0).eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞),
          (hphi_cd2 0 0).eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with w hw hGw hpw
        rw [wirtingerDelBar_congr_of_eventuallyEq b' β hw,
          wirtingerDelBar_add b' β (hGw.differentiableAt (by simp))
            ((hpw.differentiableAt (by simp)).const_mul _),
          wirtingerDelBar_const_mul b' β 2 (hpw.differentiableAt (by simp))]
      rw [wirtingerDel_congr_of_eventuallyEq b' α hev1,
        wirtingerDel_add b' α
          ((contDiffAt_wirtingerDelBar b' β (n := 1) (by norm_num) (hG'_cd 0 0)).differentiableAt
            one_ne_zero)
          (((contDiffAt_wirtingerDelBar b' β (n := 1) (by norm_num)
            (hphi_cd2 0 0)).differentiableAt one_ne_zero).const_mul _),
        wirtingerDel_const_mul b' α 2
          ((contDiffAt_wirtingerDelBar b' β (n := 1) (by norm_num)
            (hphi_cd2 0 0)).differentiableAt one_ne_zero)]
    have hR2 : wirtingerDelBar b' 0 (wirtingerDel b' 0 (fun w ↦ H' w α β)) z =
        wirtingerDelBar b' 0 (wirtingerDel b' 0 (fun w ↦ G' w α β)) z +
        2 * wirtingerDelBar b' 0 (wirtingerDel b' 0
          (wirtingerDel b' α (wirtingerDelBar b' β φ_c))) z := by
      have hev1 : wirtingerDel b' 0 (fun w ↦ H' w α β) =ᶠ[𝓝 z]
          fun w ↦ wirtingerDel b' 0 (fun y ↦ G' y α β) w +
            2 * wirtingerDel b' 0 (wirtingerDel b' α (wirtingerDelBar b' β φ_c)) w := by
        filter_upwards [(hH'_split α β).eventuallyEq_nhds,
          (hG'_cd α β).eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞),
          (hphi_cd2 α β).eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with w hw hGw hpw
        rw [wirtingerDel_congr_of_eventuallyEq b' 0 hw,
          wirtingerDel_add b' 0 (hGw.differentiableAt (by simp))
            ((hpw.differentiableAt (by simp)).const_mul _),
          wirtingerDel_const_mul b' 0 2 (hpw.differentiableAt (by simp))]
      rw [wirtingerDelBar_congr_of_eventuallyEq b' 0 hev1,
        wirtingerDelBar_add b' 0
          ((contDiffAt_wirtingerDel b' 0 (n := 1) (by norm_num) (hG'_cd α β)).differentiableAt
            one_ne_zero)
          (((contDiffAt_wirtingerDel b' 0 (n := 1) (by norm_num)
            (hphi_cd2 α β)).differentiableAt one_ne_zero).const_mul _),
        wirtingerDelBar_const_mul b' 0 2
          ((contDiffAt_wirtingerDel b' 0 (n := 1) (by norm_num)
            (hphi_cd2 α β)).differentiableAt one_ne_zero)]
    rw [hL1, hL2, hR2, wirtinger_fourth_mixed_comm b' 0 α β hφ_cd]
    ring
  -- Second derivative of `log det H'` via `wirtingerDelBar_wirtingerDel_log_det_re`.
  have hH'_inv_cd (p q : Fin n) : ContDiffAt ℝ 1 (fun w ↦ (H' w)⁻¹ p q) z := by
    have hdet_ne : ∀ w ∈ (extChartAt 𝓘(ℝ, E) x₀).target, (H' w).det ≠ 0 := fun w hw ↦
      fun h0 ↦ by
        have hpos := (Complex.pos_iff.1 (chartHerm_posDef b' hτ x₀ hw).det_pos).1
        rw [h0, Complex.zero_re] at hpos; exact lt_irrefl _ hpos
    have hcd_all : ContDiffOn ℝ ∞ (fun w ↦ (H' w)⁻¹ p q) (extChartAt 𝓘(ℝ, E) x₀).target := by
      have hadj : ContDiffOn ℝ ∞ (fun w ↦ (H' w).adjugate p q) (extChartAt 𝓘(ℝ, E) x₀).target := by
        have heq : (fun w ↦ (H' w).adjugate p q) =
            fun w ↦ ((H' w).updateRow q (Pi.single p (1 : ℂ))).det := by
          ext w; exact Matrix.adjugate_apply (H' w) p q
        rw [heq]
        have hdet_upd : (fun w ↦ ((H' w).updateRow q (Pi.single p (1 : ℂ))).det) =
            fun w ↦ ∑ π : Equiv.Perm (Fin n), (Equiv.Perm.sign π : ℂ) *
              ∏ a : Fin n, ((H' w).updateRow q (Pi.single p (1 : ℂ))) (π a) a := by
          ext w; rw [Matrix.det_apply]
          exact Finset.sum_congr rfl fun π _ ↦ by
            simp only [Units.smul_def, zsmul_eq_mul]
        rw [hdet_upd]
        refine ContDiffOn.sum fun π _ ↦ contDiffOn_const.mul (contDiffOn_prod fun a _ ↦ ?_)
        by_cases hr : π a = q
        · have hrow : (fun w ↦ ((H' w).updateRow q (Pi.single p (1 : ℂ))) (π a) a) =
              fun _ ↦ (Pi.single p (1 : ℂ) : Fin n → ℂ) a := by
            ext w; rw [hr, Matrix.updateRow_self]
          rw [hrow]; exact contDiffOn_const
        · have hrow : (fun w ↦ ((H' w).updateRow q (Pi.single p (1 : ℂ))) (π a) a) =
              fun w ↦ H' w (π a) a := by
            ext w; rw [Matrix.updateRow_ne hr]
          rw [hrow]; exact contDiffOn_chartHerm_entry b' τ x₀ (π a) a
      have hdet_cd : ContDiffOn ℝ ∞ (fun w ↦ (H' w).det) (extChartAt 𝓘(ℝ, E) x₀).target := by
        have heq : (fun w ↦ (H' w).det) =
            fun w ↦ ∑ π : Equiv.Perm (Fin n),
              (Equiv.Perm.sign π : ℂ) * ∏ a : Fin n, H' w (π a) a := by
          ext w; rw [Matrix.det_apply]
          exact Finset.sum_congr rfl fun π _ ↦ by
            simp only [Units.smul_def, zsmul_eq_mul]
        rw [heq]
        exact ContDiffOn.sum fun π _ ↦ contDiffOn_const.mul
          (contDiffOn_prod fun a _ ↦ contDiffOn_chartHerm_entry b' τ x₀ (π a) a)
      refine ((hdet_cd.inv hdet_ne).mul hadj).congr fun w hw ↦ ?_
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
      congr 1; simp [Ring.inverse_eq_inv']
    exact (hcd_all.contDiffAt hz_nhds).of_le (by simp)
  have hlogH := wirtingerDelBar_wirtingerDel_log_det_re b' 0 hH'_cd hH'_inv_cd
    (Filter.eventually_of_mem hz_nhds fun w hw ↦
      (Complex.pos_iff.1 (chartHerm_posDef b' hτ x₀ hw).det_pos).2.symm)
    (Complex.pos_iff.1 (chartHerm_posDef b' hτ x₀ hz_tgt).det_pos).1
  -- Drop the nonpositive quadratic term `-tr(H'⁻¹ Bᴴ H'⁻¹ B) ≤ 0`.
  have hquad_nn : 0 ≤ ∑ α : Fin n, ∑ β : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      ((H' z)⁻¹ β p * wirtingerDelBar b' 0 (fun w ↦ H' w p q) z *
        (H' z)⁻¹ q α * wirtingerDel b' 0 (fun w ↦ H' w α β) z).re := by
    let B : Matrix (Fin n) (Fin n) ℂ := fun α β ↦ wirtingerDel b' 0 (fun w ↦ H' w α β) z
    have hbar (p q : Fin n) : wirtingerDelBar b' 0 (fun w ↦ H' w p q) z = star (B q p) := by
      have hev : (fun w ↦ H' w p q) =ᶠ[𝓝 z] fun w ↦ star (H' w q p) := by
        filter_upwards [hz_nhds] with w hw
        have hh := chartHerm_isHermitian b' hτ.invariant x₀ hw
        have := congrFun (congrFun hh p) q
        simpa [Matrix.conjTranspose_apply] using this.symm
      rw [wirtingerDelBar_congr_of_eventuallyEq b' 0 hev,
        ← star_wirtingerDel b' 0 ((hH'_cd q p).differentiableAt (by simp))]
    simp_rw [hbar]
    exact trace_inv_conjTranspose_mul_inv_mul_re_nonneg (chartHerm_posDef b' hτ x₀ hz_tgt)
  have htrace_ge : (wirtingerDelBar b' 0 (wirtingerDel b' 0
        (fun w ↦ (Real.log (H' w).det.re : ℂ))) z).re ≤
      ∑ α : Fin n, ∑ β : Fin n,
        ((H' z)⁻¹ β α * wirtingerDelBar b' 0 (wirtingerDel b' 0 (fun w ↦ H' w α β)) z).re := by
    have hre := congrArg Complex.re hlogH
    simp only [Complex.sub_re, Complex.re_sum] at hre
    linarith
  -- Use the Monge–Ampère PDE `log det H' = log det G + φ_c + g_c` near `z`.
  have hlog_pde : (fun w ↦ (Real.log (H' w).det.re : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ) + φ_c w + g_c w := by
    filter_upwards [hz_nhds] with w hw
    have hma_w := hMA ((extChartAt 𝓘(ℝ, E) x₀).symm w)
    have hrat := mongeAmpereRatio_inChart b' hσ hτ x₀ hw
    have hG'_det : (G' w).det = (chartHerm b σ x₀ w).det := by
      have hmap := chartHerm_map_basis b hU_unit hσ.invariant x₀ hw
      have hdetU : U.det * star U.det = 1 := by
        have h1 := congrArg Matrix.det hU2
        rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h1
        exact h1
      have hQdet : (U.map star).det = star U.det := (RingHom.map_det (starRingEnd ℂ) U).symm
      change (chartHerm b' σ x₀ w).det = _
      rw [hmap, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hQdet]
      calc U.det * (chartHerm b σ x₀ w).det * star U.det
          = (U.det * star U.det) * (chartHerm b σ x₀ w).det := by ring
        _ = (chartHerm b σ x₀ w).det := by rw [hdetU, one_mul]
    have hG_pos := Complex.pos_iff.1 (chartHerm_posDef b' hσ x₀ hw).det_pos
    have hH_pos := Complex.pos_iff.1 (chartHerm_posDef b' hτ x₀ hw).det_pos
    have hGc : (G' w).det = ((G' w).det.re : ℂ) := Complex.ext rfl (by simpa using hG_pos.2.symm)
    have hHc : (H' w).det = ((H' w).det.re : ℂ) := Complex.ext rfl (by simpa using hH_pos.2.symm)
    have hratio_eq : mongeAmpereRatio hσ hτ ((extChartAt 𝓘(ℝ, E) x₀).symm w) =
        (H' w).det.re / (G' w).det.re := by
      rw [hrat]
      change (((G' w)⁻¹ * H' w).det).re = _
      conv_lhs =>
        rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hGc, hHc,
          ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [div_eq_inv_mul]
    rw [hratio_eq, Real.log_div hH_pos.1.ne' hG_pos.1.ne', sub_eq_iff_eq_add] at hma_w
    have hreal : Real.log (H' w).det.re =
        Real.log (chartHerm b σ x₀ w).det.re + φ ((extChartAt 𝓘(ℝ, E) x₀).symm w) +
          g ((extChartAt 𝓘(ℝ, E) x₀).symm w) := by
      rw [← hG'_det]; linarith
    simp only [φ_c, g_c, g_r, hreal]; push_cast; ring
  have hlog_G_cd : ContDiffAt ℝ 2 (fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ)) z := by
    have hdet : ContDiffOn ℝ ∞ (fun w ↦ (chartHerm b σ x₀ w).det)
        (extChartAt 𝓘(ℝ, E) x₀).target := by
      have heq : (fun w ↦ (chartHerm b σ x₀ w).det) =
          fun w ↦ ∑ π : Equiv.Perm (Fin n),
            (Equiv.Perm.sign π : ℂ) * ∏ a : Fin n, chartHerm b σ x₀ w (π a) a := by
        ext w; rw [Matrix.det_apply]
        exact Finset.sum_congr rfl fun π _ ↦ by
          simp only [Units.smul_def, zsmul_eq_mul]; rfl
      rw [heq]
      exact ContDiffOn.sum fun π _ ↦ contDiffOn_const.mul
        (contDiffOn_prod fun a _ ↦ contDiffOn_chartHerm_entry b σ x₀ (π a) a)
    have hre := Complex.reCLM.contDiff.comp_contDiffOn hdet
    have hpos : ∀ w ∈ (extChartAt 𝓘(ℝ, E) x₀).target, (chartHerm b σ x₀ w).det.re ≠ 0 :=
      fun w hw ↦ (Complex.pos_iff.1 (chartHerm_posDef b hσ x₀ hw).det_pos).1.ne'
    exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hre.log hpos)).contDiffAt hz_nhds).of_le
      (by simp)
  have hlogH_eq : wirtingerDelBar b' 0 (wirtingerDel b' 0
        (fun w ↦ (Real.log (H' w).det.re : ℂ))) z =
      wirtingerDelBar b' 0 (wirtingerDel b' 0
        (fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ))) z +
      wirtingerDelBar b' 0 (wirtingerDel b' 0 φ_c) z +
      wirtingerDelBar b' 0 (wirtingerDel b' 0 g_c) z := by
    have hev1 : wirtingerDel b' 0 (fun w ↦ (Real.log (H' w).det.re : ℂ)) =ᶠ[𝓝 z]
        fun w ↦ wirtingerDel b' 0 (fun y ↦ (Real.log (chartHerm b σ x₀ y).det.re : ℂ)) w +
          wirtingerDel b' 0 φ_c w + wirtingerDel b' 0 g_c w := by
      filter_upwards [hlog_pde.eventuallyEq_nhds,
        hlog_G_cd.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞),
        hφ_cd.eventually (by simp : (4 : WithTop ℕ∞) ≠ ∞),
        hg_cd.eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)] with w hw hGw hpw hgw
      rw [wirtingerDel_congr_of_eventuallyEq b' 0 hw,
        wirtingerDel_add b' 0
          ((hGw.differentiableAt (by simp)).fun_add (hpw.differentiableAt (by simp)))
          (hgw.differentiableAt (by simp)),
        wirtingerDel_add b' 0 (hGw.differentiableAt (by simp)) (hpw.differentiableAt (by simp))]
    have hφ_cd2 : ContDiffAt ℝ 2 φ_c z := hφ_cd.of_le (by norm_num)
    rw [wirtingerDelBar_congr_of_eventuallyEq b' 0 hev1,
      wirtingerDelBar_add b' 0
        (((contDiffAt_wirtingerDel b' 0 (n := 1) (by norm_num) hlog_G_cd).differentiableAt
          one_ne_zero).fun_add
          ((contDiffAt_wirtingerDel b' 0 (n := 1) (by norm_num) hφ_cd2).differentiableAt
            one_ne_zero))
        ((contDiffAt_wirtingerDel b' 0 (n := 1) (by norm_num) hg_cd).differentiableAt one_ne_zero),
      wirtingerDelBar_add b' 0
        ((contDiffAt_wirtingerDel b' 0 (n := 1) (by norm_num) hlog_G_cd).differentiableAt
          one_ne_zero)
        ((contDiffAt_wirtingerDel b' 0 (n := 1) (by norm_num) hφ_cd2).differentiableAt
          one_ne_zero)]
  -- Bound each of the four terms uniformly!
  have hcb_k := hcb k ξ hξ_cl
  have hMσ_k_le : Mσ_k k ≤ M_σ := Finset.single_le_sum (fun j _ ↦ hMσ_nn j) (Finset.mem_univ k)
  have hMlog_k_le : Mlog_k k ≤ M_log :=
    Finset.single_le_sum (fun j _ ↦ hMlog_nn j) (Finset.mem_univ k)
  have hMG2_k_le : MG2_k k ≤ M_G2 :=
    Finset.single_le_sum (fun j _ ↦ hMG2_nn j) (Finset.mem_univ k)
  -- Term 1: `|(∂̄'_0 ∂'_0 log det H_σ).re| ≤ M_log * C_b ^ 2`.
  have hterm1 : -(M_log * C_b ^ 2) ≤ (wirtingerDelBar b' 0 (wirtingerDel b' 0
      (fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ))) z).re := by
    have h1 := (Complex.abs_re_le_norm _).trans
      (norm_wirtingerDelBar_wirtingerDel_le b' 0 hlog_G_cd)
    have h2 : ‖fderiv ℝ (fderiv ℝ (fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ))) z‖ *
        ‖b' 0‖ ^ 2 ≤ M_log * C_b ^ 2 :=
      mul_le_mul (hcb_k.2.1.trans hMlog_k_le)
        (pow_le_pow_left₀ (norm_nonneg _) (hb'_norm 0) 2) (sq_nonneg _) hMlog_tot
    linarith [(abs_le.1 (h1.trans h2)).1]
  -- Term 2: `(∂̄'_0 ∂'_0 φ_c).re = (H' 0 0 - G' 0 0).re / 2 ≥ -n^2 * M_σ / 2`.
  have hterm2 : -((n : ℝ) ^ 2 * M_σ / 2) ≤ (wirtingerDelBar b' 0 (wirtingerDel b' 0 φ_c) z).re := by
    have hphi_eq : wirtingerDelBar b' 0 (wirtingerDel b' 0 φ_c) z =
        (2 : ℂ)⁻¹ * (H' z 0 0 - G' z 0 0) := by
      have h1 := (hH'_split 0 0).self_of_nhds
      rw [← wirtingerDel_wirtingerDelBar_comm b' 0 0 (hφ_cd.of_le (by norm_num))]
      linear_combination -(2 : ℂ)⁻¹ * h1
    have hre_eq : (wirtingerDelBar b' 0 (wirtingerDel b' 0 φ_c) z).re =
        ((H' z 0 0).re - (G' z 0 0).re) / 2 := by
      rw [hphi_eq, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
        Complex.sub_re]
      ring
    have hH00_nn : 0 ≤ (H' z 0 0).re := by
      have h1 : (H' z 0 0).re = (star v ⬝ᵥ chartHerm b τ x₀ z *ᵥ v).re := by
        have := congrArg Complex.re hwv_eq.self_of_nhds
        simpa [w_v, z] using this.symm
      rw [h1]
      have hbd := hτ_bd k ξ hξ v
      rw [hv_norm, mul_one] at hbd
      linarith
    have hG00_bd : |(G' z 0 0).re| ≤ (n : ℝ) ^ 2 * M_σ := by
      have hmap := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M 0 0)
        (chartHerm_map_basis b hU_unit hσ.invariant x₀ hz_tgt)
      have hnorm : ‖G' z 0 0‖ ≤ (n : ℝ) ^ 2 * M_σ := by
        change ‖chartHerm b' σ x₀ z 0 0‖ ≤ _
        rw [hmap]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        calc ‖∑ j : Fin n, ∑ s : Fin n, U j 0 * chartHerm b σ x₀ z j s * star (U s 0)‖
            ≤ ∑ j : Fin n, ∑ s : Fin n, ‖U j 0 * chartHerm b σ x₀ z j s * star (U s 0)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _)
          _ ≤ ∑ _j : Fin n, ∑ _s : Fin n, M_σ := by
              refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
              rw [norm_mul, norm_mul, norm_star]
              have h1 := mul_le_mul (hU_bd j 0) ((hcb_k.1 j s).trans hMσ_k_le)
                (norm_nonneg _) zero_le_one
              rw [one_mul] at h1
              exact (mul_le_mul h1 (hU_bd s 0) (norm_nonneg _) hMσ_tot).trans (by rw [mul_one])
          _ = (n : ℝ) ^ 2 * M_σ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      exact (Complex.abs_re_le_norm _).trans hnorm
    rw [hre_eq]
    linarith [(abs_le.1 hG00_bd).2]
  -- Term 3: `|(∂̄'_0 ∂'_0 g_c).re| ≤ M_g * C_b ^ 2`.
  have hterm3 :
      -(M_g * C_b ^ 2) ≤ (wirtingerDelBar b' 0 (wirtingerDel b' 0 g_c) z).re := by
    have hg_hess : ‖fderiv ℝ (fderiv ℝ g_c) z‖ ≤ M_g := by
      have hg_eq : g_c = fun w ↦ Complex.ofRealCLM (g_r w) := rfl
      have hfd1 : fderiv ℝ g_c =ᶠ[𝓝 z] fun w ↦ Complex.ofRealCLM.comp (fderiv ℝ g_r w) := by
        have hcd_on : ContDiffOn ℝ 2 g_r (extChartAt 𝓘(ℝ, E) x₀).target :=
          contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
        filter_upwards [hz_nhds] with w hw
        have hdiff_w : DifferentiableAt ℝ g_r w :=
          (hcd_on.contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hw)).differentiableAt
            (by norm_num)
        exact (Complex.ofRealCLM.hasFDerivAt.comp w hdiff_w.hasFDerivAt).fderiv
      have hfd2 : fderiv ℝ (fderiv ℝ g_c) z =
          (ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM).comp
            (fderiv ℝ (fderiv ℝ g_r) z) := by
        rw [hfd1.fderiv_eq]
        have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ g_r) z :=
          (hg_r_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
        have heq_comp : (fun w ↦ Complex.ofRealCLM.comp (fderiv ℝ g_r w)) =
            fun w ↦ ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM (fderiv ℝ g_r w) := rfl
        rw [heq_comp]
        exact ((ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM).hasFDerivAt.comp z
          hdiff_fd.hasFDerivAt).fderiv
      rw [hfd2]
      calc ‖(ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM).comp
              (fderiv ℝ (fderiv ℝ g_r) z)‖
          ≤ ‖ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM‖ *
              ‖fderiv ℝ (fderiv ℝ g_r) z‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ‖fderiv ℝ (fderiv ℝ g_r) z‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
            rw [one_mul]
            refine (ContinuousLinearMap.opNorm_comp_le Complex.ofRealCLM T).trans ?_
            have hof : ‖Complex.ofRealCLM‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
            exact (mul_le_mul_of_nonneg_right hof (norm_nonneg T)).trans (by rw [one_mul])
        _ = ‖fderiv ℝ (fderiv ℝ g_r) z‖ := one_mul _
        _ ≤ M_g := hg_bd k ξ hξ
    have h1 := (Complex.abs_re_le_norm _).trans (norm_wirtingerDelBar_wirtingerDel_le b' 0 hg_cd)
    have h2 : ‖fderiv ℝ (fderiv ℝ g_c) z‖ * ‖b' 0‖ ^ 2 ≤ M_g * C_b ^ 2 :=
      mul_le_mul hg_hess (pow_le_pow_left₀ (norm_nonneg _) (hb'_norm 0) 2) (sq_nonneg _) hM_g
    linarith [(abs_le.1 (h1.trans h2)).1]
  -- Term 4: `‖(H' z)⁻¹ β α‖ ≤ lam₀⁻¹` and `‖∂'_α ∂̄'_β G' p q‖ ≤ n^2 * M_G2 * C_b^2`.
  have hH'_inv_bd (β α : Fin n) : ‖(H' z)⁻¹ β α‖ ≤ lam₀⁻¹ := by
    let Lam_pt : ℝ := ∑ j : Fin n, ∑ s : Fin n, ‖chartHerm b τ x₀ z j s‖
    have hH'_quad (w' : Fin n → ℂ) :
        lam₀ * ∑ j, ‖w' j‖ ^ 2 ≤ (star w' ⬝ᵥ H' z *ᵥ w').re ∧
        (star w' ⬝ᵥ H' z *ᵥ w').re ≤ Lam_pt * ∑ j, ‖w' j‖ ^ 2 := by
      let y' : Fin n → ℂ := (U.map star) *ᵥ w'
      have hquad_eq : star w' ⬝ᵥ H' z *ᵥ w' = star y' ⬝ᵥ chartHerm b τ x₀ z *ᵥ y' := by
        have hmap := chartHerm_map_basis b hU_unit hτ.invariant x₀ hz_tgt
        have hstar : star y' = star w' ᵥ* Uᵀ := by
          ext j
          simp only [y', Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct,
            Matrix.map_apply, Matrix.transpose_apply, star_sum, star_mul', star_star]
          exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
        calc star w' ⬝ᵥ H' z *ᵥ w'
            = star w' ⬝ᵥ (Uᵀ * chartHerm b τ x₀ z * U.map star) *ᵥ w' := by
                change star w' ⬝ᵥ chartHerm b' τ x₀ z *ᵥ w' = _; rw [hmap]
          _ = (star w' ᵥ* Uᵀ) ⬝ᵥ chartHerm b τ x₀ z *ᵥ ((U.map star) *ᵥ w') := by
                simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
                  Matrix.vecMul_vecMul]
          _ = star y' ⬝ᵥ chartHerm b τ x₀ z *ᵥ y' := by rw [← hstar]
      have hnorm_eq : ∑ j : Fin n, ‖y' j‖ ^ 2 = ∑ j : Fin n, ‖w' j‖ ^ 2 := by
        have hdot : star y' ⬝ᵥ y' = star w' ⬝ᵥ w' := by
          have hQ1 : (U.map star)ᴴ * (U.map star) = 1 := by
            ext p q
            have := congrArg star (congrFun (congrFun hU1 p) q)
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
              Matrix.one_apply, star_sum, star_mul', star_star, apply_ite star, star_one,
              star_zero] at this ⊢
            exact this
          calc star y' ⬝ᵥ y' = star w' ⬝ᵥ ((U.map star)ᴴ * U.map star) *ᵥ w' := by
                simp only [y', Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.vecMul_vecMul]
            _ = star w' ⬝ᵥ w' := by rw [hQ1, Matrix.one_mulVec]
        have hre := congrArg Complex.re hdot
        simp only [dotProduct, Pi.star_apply, Complex.re_sum] at hre
        have hsq (x : Fin n → ℂ) (j : Fin n) : (star (x j) * x j).re = ‖x j‖ ^ 2 := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_re]
        simpa only [hsq] using hre
      rw [hquad_eq, ← hnorm_eq]
      refine ⟨hτ_bd k ξ hξ y', ?_⟩
      refine (le_abs_self _).trans ?_
      have hre_abs : |(star y' ⬝ᵥ chartHerm b τ x₀ z *ᵥ y').re| ≤
          ‖star y' ⬝ᵥ chartHerm b τ x₀ z *ᵥ y'‖ := Complex.abs_re_le_norm _
      refine hre_abs.trans ?_
      have hsum_le : ‖star y' ⬝ᵥ chartHerm b τ x₀ z *ᵥ y'‖ ≤
          ∑ j : Fin n, ∑ s : Fin n, ‖chartHerm b τ x₀ z j s‖ * (‖y' j‖ * ‖y' s‖) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        rw [norm_mul, norm_mul, norm_star]
        exact le_of_eq (by ring)
      refine hsum_le.trans ?_
      calc ∑ j : Fin n, ∑ s : Fin n, ‖chartHerm b τ x₀ z j s‖ * (‖y' j‖ * ‖y' s‖)
          ≤ ∑ j : Fin n, ∑ s : Fin n,
              ‖chartHerm b τ x₀ z j s‖ * (∑ r : Fin n, ‖y' r‖ ^ 2) := by
            refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have h1 : ‖y' j‖ * ‖y' s‖ ≤ (‖y' j‖ ^ 2 + ‖y' s‖ ^ 2) / 2 := by
              nlinarith [sq_nonneg (‖y' j‖ - ‖y' s‖)]
            have hj : ‖y' j‖ ^ 2 ≤ ∑ r : Fin n, ‖y' r‖ ^ 2 :=
              Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖y' r‖) (Finset.mem_univ j)
            have hs : ‖y' s‖ ^ 2 ≤ ∑ r : Fin n, ‖y' r‖ ^ 2 :=
              Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖y' r‖) (Finset.mem_univ s)
            linarith
        _ = Lam_pt * ∑ r : Fin n, ‖y' r‖ ^ 2 := by
            simp only [Lam_pt, Finset.sum_mul]
    have hinv_quad := herm_inv_quad_bounds (chartHerm_isHermitian b' hτ.invariant x₀ hz_tgt)
      hlam₀ hH'_quad
    have hLam_pt_pos : 0 < Lam_pt := by
      have h := hH'_quad (Pi.single 0 1)
      have hsum : ∑ j : Fin n, ‖(Pi.single 0 (1 : ℂ) : Fin n → ℂ) j‖ ^ 2 = 1 := by
        have h1 : ∀ j : Fin n, ‖(Pi.single 0 (1 : ℂ) : Fin n → ℂ) j‖ ^ 2 =
            if j = 0 then (1 : ℝ) else 0 := fun j ↦ by by_cases hj : j = 0 <;> simp [hj]
        simp [h1]
      rw [hsum, mul_one, mul_one] at h
      linarith
    exact norm_entry_le_of_herm_quad_bounds (chartHerm_posDef b' hτ x₀ hz_tgt).inv.isHermitian
      (fun w' ↦ ⟨(by positivity : (0 : ℝ) ≤ Lam_pt⁻¹ * ∑ j, ‖w' j‖ ^ 2).trans (hinv_quad w').1,
        (hinv_quad w').2⟩) β α
  have hG'_map_ev (p q : Fin n) : (fun w ↦ G' w p q) =ᶠ[𝓝 z]
      fun w ↦ ∑ j : Fin n, ∑ s : Fin n,
        (U j p * star (U s q)) * chartHerm b σ x₀ w j s := by
    filter_upwards [hz_nhds] with w hw
    have hm := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M p q)
      (chartHerm_map_basis b hU_unit hσ.invariant x₀ hw)
    change chartHerm b' σ x₀ w p q = _
    rw [hm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hG_cd_at (j s : Fin n) : ContDiffAt ℝ 2 (fun w ↦ chartHerm b σ x₀ w j s) z :=
    ((contDiffOn_chartHerm_entry b σ x₀ j s).contDiffAt hz_nhds).of_le (by simp)
  have hG'_d2_del_delBar (α β p q : Fin n) :
      ‖wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ G' w p q)) z‖ ≤
        (n : ℝ) ^ 2 * M_G2 * C_b ^ 2 := by
    have hev1 : wirtingerDelBar b' β (fun w ↦ G' w p q) =ᶠ[𝓝 z]
        fun w ↦ ∑ j : Fin n, ∑ s : Fin n, (U j p * star (U s q)) *
          wirtingerDelBar b' β (fun y ↦ chartHerm b σ x₀ y j s) w := by
      have hall : ∀ᶠ w in 𝓝 z, ∀ j s : Fin n,
          DifferentiableAt ℝ (fun y ↦ chartHerm b σ x₀ y j s) w :=
        Filter.eventually_all.2 fun j ↦ Filter.eventually_all.2 fun s ↦
          ((hG_cd_at j s).eventually (by simp : (2 : WithTop ℕ∞) ≠ ∞)).mono fun w hw ↦
            hw.differentiableAt (by simp)
      filter_upwards [(hG'_map_ev p q).eventuallyEq_nhds, hall] with w hw hd
      rw [wirtingerDelBar_congr_of_eventuallyEq b' β hw,
        wirtingerDelBar_sum b' β _ fun j _ ↦
          DifferentiableAt.fun_sum fun s _ ↦ (hd j s).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [wirtingerDelBar_sum b' β _ fun s _ ↦ (hd j s).const_mul _]
      exact Finset.sum_congr rfl fun s _ ↦
        wirtingerDelBar_const_mul b' β (U j p * star (U s q)) (hd j s)
    rw [wirtingerDel_congr_of_eventuallyEq b' α hev1,
      wirtingerDel_sum b' α _ fun j _ ↦ DifferentiableAt.fun_sum fun s _ ↦
        ((contDiffAt_wirtingerDelBar b' β (n := 1) (by norm_num) (hG_cd_at j s)).differentiableAt
          one_ne_zero).const_mul _]
    have hinner (j : Fin n) :
        wirtingerDel b' α (fun w ↦ ∑ s : Fin n, (U j p * star (U s q)) *
          wirtingerDelBar b' β (fun y ↦ chartHerm b σ x₀ y j s) w) z =
        ∑ s : Fin n, (U j p * star (U s q)) *
          wirtingerDel b' α (wirtingerDelBar b' β (fun y ↦ chartHerm b σ x₀ y j s)) z := by
      rw [wirtingerDel_sum b' α _ fun s _ ↦
        ((contDiffAt_wirtingerDelBar b' β (n := 1) (by norm_num) (hG_cd_at j s)).differentiableAt
          one_ne_zero).const_mul _]
      exact Finset.sum_congr rfl fun s _ ↦ wirtingerDel_const_mul b' α (U j p * star (U s q))
        ((contDiffAt_wirtingerDelBar b' β (n := 1) (by norm_num) (hG_cd_at j s)).differentiableAt
          one_ne_zero)
    simp_rw [hinner]
    calc ‖∑ j : Fin n, ∑ s : Fin n, (U j p * star (U s q)) *
            wirtingerDel b' α (wirtingerDelBar b' β (fun y ↦ chartHerm b σ x₀ y j s)) z‖
        ≤ ∑ j : Fin n, ∑ s : Fin n, ‖(U j p * star (U s q)) *
            wirtingerDel b' α (wirtingerDelBar b' β (fun y ↦ chartHerm b σ x₀ y j s)) z‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _)
      _ ≤ ∑ _j : Fin n, ∑ _s : Fin n, M_G2 * C_b ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
          rw [norm_mul, norm_mul, norm_star]
          have hU12 : ‖U j p‖ * ‖U s q‖ ≤ 1 :=
            (mul_le_mul (hU_bd j p) (hU_bd s q) (norm_nonneg _) zero_le_one).trans (by norm_num)
          have hd2 : ‖wirtingerDel b' α (wirtingerDelBar b' β
              (fun y ↦ chartHerm b σ x₀ y j s)) z‖ ≤ M_G2 * C_b ^ 2 := by
            refine (norm_wirtingerDel_wirtingerDelBar_le b' α β (hG_cd_at j s)).trans ?_
            have ha := mul_le_mul ((hcb_k.2.2 j s).trans hMG2_k_le) (hb'_norm α)
              (norm_nonneg _) hMG2_tot
            exact (mul_le_mul ha (hb'_norm β) (norm_nonneg _)
              (mul_nonneg hMG2_tot hC_b_nn)).trans_eq (by ring)
          exact (mul_le_mul hU12 hd2 (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
      _ = (n : ℝ) ^ 2 * M_G2 * C_b ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hG'_d2_delBar_del (p q : Fin n) :
      ‖wirtingerDelBar b' 0 (wirtingerDel b' 0 (fun w ↦ G' w p q)) z‖ ≤
        (n : ℝ) ^ 2 * M_G2 * C_b ^ 2 := by
    rw [← wirtingerDel_wirtingerDelBar_comm b' 0 0 (hG'_cd p q)]
    exact hG'_d2_del_delBar 0 0 p q
  have hterm4 : -(2 * (n : ℝ) ^ 4 * lam₀⁻¹ * M_G2 * C_b ^ 2) ≤
      ∑ α : Fin n, ∑ β : Fin n,
        ((H' z)⁻¹ β α * (wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ G' w 0 0)) z -
          wirtingerDelBar b' 0 (wirtingerDel b' 0 (fun w ↦ G' w α β)) z)).re := by
    have habs : |∑ α : Fin n, ∑ β : Fin n,
        ((H' z)⁻¹ β α * (wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ G' w 0 0)) z -
          wirtingerDelBar b' 0 (wirtingerDel b' 0 (fun w ↦ G' w α β)) z)).re| ≤
        2 * (n : ℝ) ^ 4 * lam₀⁻¹ * M_G2 * C_b ^ 2 := by
      calc _ ≤ ∑ α : Fin n, ∑ β : Fin n,
            |((H' z)⁻¹ β α * (wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ G' w 0 0)) z -
              wirtingerDelBar b' 0 (wirtingerDel b' 0 (fun w ↦ G' w α β)) z)).re| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun α _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _α : Fin n, ∑ _β : Fin n, lam₀⁻¹ * (2 * (n : ℝ) ^ 2 * M_G2 * C_b ^ 2) := by
            refine Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ ?_
            refine (Complex.abs_re_le_norm _).trans ?_
            rw [norm_mul]
            have hdiff : ‖wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ G' w 0 0)) z -
                wirtingerDelBar b' 0 (wirtingerDel b' 0 (fun w ↦ G' w α β)) z‖ ≤
                2 * (n : ℝ) ^ 2 * M_G2 * C_b ^ 2 :=
              (norm_sub_le _ _).trans (by
                linarith [hG'_d2_del_delBar α β 0 0, hG'_d2_delBar_del α β])
            exact mul_le_mul (hH'_inv_bd β α) hdiff (norm_nonneg _) (by positivity)
        _ = 2 * (n : ℝ) ^ 4 * lam₀⁻¹ * M_G2 * C_b ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    linarith [(abs_le.1 habs).1]
  -- Combine all four lower bounds!
  have hsum_split : ∑ α : Fin n, ∑ β : Fin n,
      ((H' z)⁻¹ β α * wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ (w_v (L w) : ℂ))) z).re =
      (∑ α : Fin n, ∑ β : Fin n,
        ((H' z)⁻¹ β α * wirtingerDelBar b' 0 (wirtingerDel b' 0 (fun w ↦ H' w α β)) z).re) +
      ∑ α : Fin n, ∑ β : Fin n,
        ((H' z)⁻¹ β α * (wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ G' w 0 0)) z -
          wirtingerDelBar b' 0 (wirtingerDel b' 0 (fun w ↦ G' w α β)) z)).re := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [hcomm_H α β, mul_add, Complex.add_re]
  have hlogH_re : (wirtingerDelBar b' 0 (wirtingerDel b' 0
        (fun w ↦ (Real.log (H' w).det.re : ℂ))) z).re =
      (wirtingerDelBar b' 0 (wirtingerDel b' 0
        (fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ))) z).re +
      (wirtingerDelBar b' 0 (wirtingerDel b' 0 φ_c) z).re +
      (wirtingerDelBar b' 0 (wirtingerDel b' 0 g_c) z).re := by
    rw [hlogH_eq, Complex.add_re, Complex.add_re]
  change -C_sub ≤ 4 * ∑ α : Fin n, ∑ β : Fin n,
    ((H' z)⁻¹ β α * wirtingerDel b' α (wirtingerDelBar b' β (fun w ↦ (w_v (L w) : ℂ))) z).re
  rw [hsum_split]
  simp only [C_sub]
  linarith

end DirectionalSubsolution

end PaperLib.Geometry.ComplexGeometricAnalysis
