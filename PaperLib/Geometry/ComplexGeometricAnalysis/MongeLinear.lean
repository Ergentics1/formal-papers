/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeBridge
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Schrodinger

import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Leibniz
import TauCeti.Geometry.Manifold.Riemannian.Schrodinger
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Chart
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.LocalRepresentative

/-!
# Smooth Solvability of the Linearized Complex Monge–Ampère / Schrödinger Operator

This module proves smooth interior elliptic regularity for divergence-form Schrödinger equations
`-∂ᵢ(aⁱʲ ∂ⱼu) + c u = f` with smooth coefficients, pulls back the weak `H¹(M)` Schrödinger solution
(`TauCeti.Manifold.SobolevH1.existsUnique_dirichletForm_add_potentialForm_eq`) into coordinate
charts, glues smooth local representatives into a global smooth solution of
`(1/2) Δ_{g} ψ - lam * ψ = f` on a compact connected smooth Riemannian manifold, and specializes
via the Kähler Laplacian identity to the linearized complex Monge–Ampère operator
`L_φ ψ = Re tr_ℂ(M_{σ_φ}⁻¹ (2 L_ψ)) - lam * ψ`.

## Main declarations

* `TauCeti.MongeAmpere.finBasisToEuclidean`: canonical `ℝ`-linear equivalence sending
  `Module.finBasis ℝ E` to the standard orthonormal basis of `EuclideanSpace ℝ (Fin d)`.
* `TauCeti.MongeAmpere.existsUnique_smooth_schrodinger`: global smooth solvability of
  `-Δ_g ψ + c₀ * ψ = f` on a compact connected smooth Riemannian manifold.
* `TauCeti.MongeAmpere.existsUnique_smooth_linearized_mongeAmpere`: smooth solvability and
  uniqueness for `Re tr_ℂ(M_{σ_φ}⁻¹ (2 L_ψ)) - lam * ψ = f` at any smooth Kähler potential `φ`.
-/

public section
noncomputable section

open Bundle FiberBundle Filter Matrix MeasureTheory Metric Riemannian.Tensor Set
open TauCeti TauCeti.Manifold TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Manifold MatrixOrder NNReal
  RealInnerProductSpace TauCeti.ComplexManifold Topology

namespace TauCeti.MongeAmpere

/-! ### Section 1: Euclidean Smooth Interior Regularity with Smooth Potential -/

section EuclideanSchrodinger

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Interior smooth regularity for divergence-form Schrödinger equations**: if `a` is uniformly
elliptic and smooth on `Ω`, `c` and `f` are smooth on `Ω`, and `u ∈ H¹(Ω)` solves
`∫_Ω ⟨∇v, a ∇u⟩ = ∫_Ω (f - c u) v` for every `v ∈ H¹₀(Ω)`, then `u` agrees almost everywhere on `Ω`
with a function smooth on `Ω`. -/
private theorem exists_contDiffOn_ae_eq_of_schrodinger
    {Ω : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Ω : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ a x i j) Ω)
    {c f : EuclideanSpace ℝ ι → ℝ}
    (hc_smooth : ContDiffOn ℝ ∞ c Ω)
    (hf_smooth : ContDiffOn ℝ ∞ f Ω)
    {u : W1p volume Ω 2}
    (hu : ∀ v : W1p0 volume Ω 2,
      energyFormH1 a 0 0 u (v : W1p volume Ω 2) =
        ∫ x in Ω, (f x - c x * W1p.value u x) * W1p.value (v : W1p volume Ω 2) x) :
    ∃ g : EuclideanSpace ℝ ι → ℝ, ContDiffOn ℝ ∞ g Ω ∧
      (W1p.value u : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (Ω : Set _)] g := by
  refine exists_contDiffOn_ae_eq_of_locally fun x hx ↦ ?_
  obtain ⟨R, hR, hRΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx)
  have hstep : ∀ k : ℕ, ∀ ρ : ℝ, 0 < ρ → ρ < R →
      let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x ρ, isOpen_ball⟩
      ∃ U : Wkp volume B 2 (k + 1),
        (Wkp.value (k + 1) U : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (B : Set _)]
          W1p.value u := by
    intro k
    induction k with
    | zero =>
      intro ρ hρ hρR
      let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x ρ, isOpen_ball⟩
      have hBΩ : B ≤ Ω := fun y hy ↦
        hRΩ (closedBall_subset_closedBall hρR.le (ball_subset_closedBall hy))
      let u₁ : Wkp volume B 2 1 := W1p.restrictL hBΩ u
      refine ⟨u₁, ?_⟩
      change (Wkp.value 1 u₁ : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (B : Set _)] W1p.value u
      rw [Wkp.value_one]
      exact W1p.value_restrictL_ae hBΩ u
    | succ k ih =>
      intro ρ hρ hρR
      let ρ' : ℝ := (ρ + R) / 2
      have hρ'_pos : 0 < ρ' := by dsimp [ρ']; linarith
      have hρ_lt : ρ < ρ' := by dsimp [ρ']; linarith
      have hρ'_lt : ρ' < R := by dsimp [ρ']; linarith
      let B : Opens (EuclideanSpace ℝ ι) := ⟨ball x ρ, isOpen_ball⟩
      let W : Opens (EuclideanSpace ℝ ι) := ⟨ball x ρ', isOpen_ball⟩
      have hWΩ : W ≤ Ω := fun y hy ↦
        hRΩ (closedBall_subset_closedBall hρ'_lt.le (ball_subset_closedBall hy))
      have hWΩ' : (W : Set (EuclideanSpace ℝ ι)) ⊆ Ω := SetLike.coe_subset_coe.mpr hWΩ
      have hWc : closure (W : Set (EuclideanSpace ℝ ι)) ⊆ closedBall x ρ' :=
        closure_ball_subset_closedBall
      have hW_compact : IsCompact (closure (W : Set (EuclideanSpace ℝ ι))) :=
        (isCompact_closedBall x ρ').of_isClosed_subset isClosed_closure hWc
      have hWcl_Ω : closure (W : Set (EuclideanSpace ℝ ι)) ⊆ Ω :=
        hWc.trans ((closedBall_subset_closedBall hρ'_lt.le).trans hRΩ)
      have hBc : closure (B : Set (EuclideanSpace ℝ ι)) ⊆ closedBall x ρ :=
        closure_ball_subset_closedBall
      have hB_compact : IsCompact (closure (B : Set (EuclideanSpace ℝ ι))) :=
        (isCompact_closedBall x ρ).of_isClosed_subset isClosed_closure hBc
      have hBW_cl : closure (B : Set (EuclideanSpace ℝ ι)) ⊆ W :=
        hBc.trans (closedBall_subset_ball hρ_lt)
      have hBW : B ≤ W := subset_closure.trans hBW_cl
      obtain ⟨U_W, hU_W⟩ := ih ρ' hρ'_pos hρ'_lt
      obtain ⟨F_W, hF_W⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
        (mu := volume) (Omega := W) (p := 2) (k + 1) Ω.isOpen
        (hf_smooth.of_le (by simp)) hW_compact subset_closure hWcl_Ω
      obtain ⟨CU_W, hCU_W⟩ := Wkp.exists_value_ae_eq_mul_of_contDiffOn
        Ω.isOpen.uniqueDiffOn hW_compact hWcl_Ω (k + 1) hc_smooth U_W
      let RHS_W : Wkp volume W 2 (k + 1) := F_W - CU_W
      have hRHS_ae :
          (Wkp.value (k + 1) RHS_W : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (W : Set _)]
            fun y ↦ f y - c y * W1p.value u y := by
        have hval_sub : Wkp.value (k + 1) RHS_W =
            Wkp.value (k + 1) F_W - Wkp.value (k + 1) CU_W := by
          rw [← Wkp.valueL_apply, ← Wkp.valueL_apply, ← Wkp.valueL_apply]
          exact map_sub (Wkp.valueL (k + 1)) F_W CU_W
        rw [hval_sub]
        filter_upwards [Lp.coeFn_sub (Wkp.value (k + 1) F_W) (Wkp.value (k + 1) CU_W),
          hF_W, hCU_W, hU_W] with y hsub h1 h2 h3
        rw [hsub, Pi.sub_apply, h1, h2, h3]
      let RHS_k : Wkp volume W 2 k := Wkp.lowerOrder k RHS_W
      have huW : ∀ v : W1p0 volume W 2,
          energyFormH1 a 0 0 (W1p.restrictL hWΩ u) (v : W1p volume W 2) =
            ∫ y in W, Wkp.value k RHS_k y * W1p.value (v : W1p volume W 2) y := by
        intro v
        rw [energyFormH1_restrictL_eq_setIntegral hWΩ hu v]
        refine integral_congr_ae ?_
        filter_upwards [hRHS_ae] with y hy
        have hlo : Wkp.value k RHS_k = Wkp.value (k + 1) RHS_W := (Wkp.value_succ k RHS_W).symm
        rw [hlo, hy]
      obtain ⟨U_B, hU_B⟩ := (ha.mono_set hWΩ').exists_value_eq_value_restrictL_of_contDiffOn
        (fun i j ↦ (ha_smooth i j).mono hWΩ') (contDiffOn_const (c := 0))
        (contDiffOn_const (c := 0)) k huW hB_compact hBW_cl
      refine ⟨U_B, ?_⟩
      rw [hU_B]
      exact (W1p.value_restrictL_ae hBW (W1p.restrictL hWΩ u)).trans
        (ae_restrict_of_ae_restrict_of_subset hBW (W1p.value_restrictL_ae hWΩ u))
  let B₀ : Opens (EuclideanSpace ℝ ι) := ⟨ball x (R / 2), isOpen_ball⟩
  have hm : ∀ m : ℕ, ∃ w : Wkp volume B₀ 2 m,
      (Wkp.value m w : EuclideanSpace ℝ ι → ℝ) =ᵐ[volume.restrict (B₀ : Set _)] W1p.value u := by
    intro m
    obtain ⟨U, hU⟩ := hstep m (R / 2) (half_pos hR) (half_lt_self hR)
    refine ⟨Wkp.lowerOrder m U, ?_⟩
    simpa only [← Wkp.value_succ] using hU
  obtain ⟨g, hg, hug⟩ := exists_contDiffOn_ae_eq_of_forall_wkp hm
  exact ⟨B₀, isOpen_ball.mem_nhds (mem_ball_self (half_pos hR)), g, hg, hug⟩

end EuclideanSchrodinger

/-! ### Section 2: Coordinate Pullback and Local Smoothness on a Smooth Riemannian Manifold -/

section ManifoldCoordBridge

/-- Canonical continuous `ℝ`-linear equivalence identifying `E` with
`EuclideanSpace ℝ (Fin (Module.finrank ℝ E))` via `Module.finBasis ℝ E`. -/
def finBasisToEuclidean (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm

@[simp] theorem finBasisToEuclidean_apply_finBasis (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : Fin (Module.finrank ℝ E)) :
    finBasisToEuclidean E (Module.finBasis ℝ E k) =
      EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k := by
  ext i
  simp [finBasisToEuclidean, EuclideanSpace.basisFun_apply, Module.Basis.equivFun_apply,
    Module.Basis.repr_self, Finsupp.single_apply, eq_comm]

theorem finBasisToEuclidean_symm_basisFun (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : Fin (Module.finrank ℝ E)) :
    (finBasisToEuclidean E).symm (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k) =
      Module.finBasis ℝ E k := by
  rw [← finBasisToEuclidean_apply_finBasis E k]
  exact (finBasisToEuclidean E).symm_apply_apply _

private theorem continuousOn_finset_sum_aux {X ι : Type*} [TopologicalSpace X]
    {s : Set X} (t : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using continuousOn_const
  | @insert a t ha ih =>
    have h1 : ContinuousOn (f a) s := hf a (Finset.mem_insert_self a t)
    have h2 : ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr fun x _ ↦ Finset.sum_insert ha

/-- The inverse of a real positive-definite matrix is positive definite. -/
private theorem posDef_inv_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) : G⁻¹.PosDef := by
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  have hsym : G.IsSymm := hG.isHermitian
  have hsym_inv : G⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsym.eq]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hsym_inv, fun v hv ↦ ?_⟩
  let w : ι → ℝ := G⁻¹ *ᵥ v
  have hw : w ≠ 0 := by
    intro h0
    apply hv
    calc v = (1 : Matrix ι ι ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (G * G⁻¹) *ᵥ v := by rw [Matrix.mul_nonsing_inv G hunit]
      _ = G *ᵥ w := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [h0, Matrix.mulVec_zero]
  have heq : star v ⬝ᵥ (G⁻¹ *ᵥ v) = star w ⬝ᵥ (G *ᵥ w) := by
    have hGw : G *ᵥ w = v := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hunit, Matrix.one_mulVec]
    rw [hGw, star_trivial, star_trivial, dotProduct_comm]
  rw [heq]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hG).2 hw

/-- A continuous family of real positive-definite matrices on a compact set `K` is uniformly
elliptic on any subset `s ⊆ K`. -/
private theorem exists_uniformlyEllipticOn_of_continuousOn_posDef
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s K : Set (EuclideanSpace ℝ ι)} (hsK : s ⊆ K) (hK : IsCompact K)
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (ha_cont : ContinuousOn a K)
    (ha_pos : ∀ y ∈ K, (a y).PosDef) :
    ∃ lam Lam : ℝ, UniformlyEllipticOn s a lam Lam := by
  by_cases hι : IsEmpty ι
  · refine ⟨1, 1, uniformlyEllipticOn_iff.2 ⟨by norm_num, le_rfl, fun y _ ↦ ⟨fun ξ ↦ ?_,
      fun η ξ ↦ ?_⟩⟩⟩
    · have hξ : ξ = 0 := Subsingleton.elim ξ 0
      subst hξ; simp
    · have hξ : ξ = 0 := Subsingleton.elim ξ 0
      subst hξ; simp
  · rw [not_isEmpty_iff] at hι
    by_cases hKne : K.Nonempty
    · obtain ⟨i₀⟩ := hι
      let S : Set (EuclideanSpace ℝ ι) := sphere 0 1
      have hS_comp : IsCompact S := isCompact_sphere 0 1
      have hS_ne : S.Nonempty := ⟨EuclideanSpace.basisFun ι ℝ i₀, by simp [S]⟩
      have hq_cont : ContinuousOn
          (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (a p.1).toQuadraticForm' p.2)
          (K ×ˢ S) := by
        have hcomp : ContinuousOn
            (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
              ∑ i : ι, p.2 i * ∑ j : ι, a p.1 i j * p.2 j) (K ×ˢ S) := by
          refine continuousOn_finset_sum_aux _ fun i _ ↦ ?_
          refine ContinuousOn.mul ?_ (continuousOn_finset_sum_aux _ fun j _ ↦ ?_)
          · exact ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn
          · refine ContinuousOn.mul ?_
              ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn
            exact (((continuous_apply j).comp (continuous_apply i)).comp_continuousOn
              (ha_cont.comp (continuous_fst.continuousOn (s := K ×ˢ S)) fun p hp ↦ hp.1))
        exact hcomp.congr fun p _ ↦ by
          simp [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec]
      obtain ⟨⟨y₀, ξ₀⟩, ⟨hy₀, hξ₀⟩, hmin⟩ :=
        (hK.prod hS_comp).exists_isMinOn (hKne.prod hS_ne) hq_cont
      set lam : ℝ := (a y₀).toQuadraticForm' ξ₀
      have hξ₀_ne : (ξ₀ : ι → ℝ) ≠ 0 := by
        intro h0
        have h1 : ‖ξ₀‖ = 1 := by simpa [S] using hξ₀
        have h2 : ξ₀ = 0 := by ext i; exact congrFun h0 i
        rw [h2, norm_zero] at h1
        norm_num at h1
      have hlam_pos : 0 < lam := by
        have hp := (Matrix.posDef_iff_dotProduct_mulVec.mp (ha_pos y₀ hy₀)).2 hξ₀_ne
        simpa [lam, Matrix.toQuadraticForm'_apply] using hp
      have hb_cont : ContinuousOn
          (fun p : EuclideanSpace ℝ ι × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
            |p.2.1 ⬝ᵥ (a p.1 *ᵥ p.2.2)|) (K ×ˢ (S ×ˢ S)) := by
        have hcomp : ContinuousOn
            (fun p : EuclideanSpace ℝ ι × (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
              |∑ i : ι, p.2.1 i * ∑ j : ι, a p.1 i j * p.2.2 j|) (K ×ˢ (S ×ˢ S)) := by
          refine ContinuousOn.abs (continuousOn_finset_sum_aux _ fun i _ ↦ ?_)
          refine ContinuousOn.mul ?_ (continuousOn_finset_sum_aux _ fun j _ ↦ ?_)
          · exact ((EuclideanSpace.proj i).continuous.comp
              (continuous_fst.comp continuous_snd)).continuousOn
          · refine ContinuousOn.mul ?_
              ((EuclideanSpace.proj j).continuous.comp
                (continuous_snd.comp continuous_snd)).continuousOn
            exact (((continuous_apply j).comp (continuous_apply i)).comp_continuousOn
              (ha_cont.comp (continuous_fst.continuousOn (s := K ×ˢ (S ×ˢ S))) fun p hp ↦ hp.1))
        exact hcomp.congr fun p _ ↦ by simp [dotProduct, Matrix.mulVec]
      obtain ⟨⟨y₁, η₁, ξ₁⟩, -, hmax⟩ :=
        (hK.prod (hS_comp.prod hS_comp)).exists_isMaxOn (hKne.prod (hS_ne.prod hS_ne)) hb_cont
      set Lam : ℝ := max lam |η₁ ⬝ᵥ (a y₁ *ᵥ ξ₁)|
      refine ⟨lam, Lam, uniformlyEllipticOn_iff.2 ⟨hlam_pos, le_max_left _ _,
        fun y hy ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩⟩
      · by_cases hξ0 : ξ = 0
        · subst hξ0; simp
        · have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
          let u : EuclideanSpace ℝ ι := ‖ξ‖⁻¹ • ξ
          have huS : u ∈ S := by
            simp [S, u, norm_smul, inv_mul_cancel₀ hn.ne']
          have hle : lam ≤ (a y).toQuadraticForm' u :=
            hmin (a := (y, u)) (Set.mk_mem_prod (hsK hy) huS)
          have hscale : (a y).toQuadraticForm' ξ = ‖ξ‖ ^ 2 * (a y).toQuadraticForm' u := by
            simp only [Matrix.toQuadraticForm'_apply, u, dotProduct, Matrix.mulVec,
              PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            have hinv : ‖ξ‖ * ‖ξ‖⁻¹ = 1 := mul_inv_cancel₀ hn.ne'
            calc ξ i * (a y i j * ξ j)
                = (‖ξ‖ * ‖ξ‖⁻¹) * (‖ξ‖ * ‖ξ‖⁻¹) * (ξ i * (a y i j * ξ j)) := by
                    rw [hinv, one_mul, one_mul]
              _ = ‖ξ‖ ^ 2 * (‖ξ‖⁻¹ * ξ i * (a y i j * (‖ξ‖⁻¹ * ξ j))) := by ring
          rw [hscale]
          nlinarith [sq_nonneg ‖ξ‖]
      · by_cases hη0 : η = 0
        · subst hη0; simp
        · by_cases hξ0 : ξ = 0
          · subst hξ0; simp
          · have hnη : 0 < ‖η‖ := norm_pos_iff.mpr hη0
            have hnξ : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
            let u : EuclideanSpace ℝ ι := ‖η‖⁻¹ • η
            let v : EuclideanSpace ℝ ι := ‖ξ‖⁻¹ • ξ
            have huS : u ∈ S := by
              simp [S, u, norm_smul, inv_mul_cancel₀ hnη.ne']
            have hvS : v ∈ S := by
              simp [S, v, norm_smul, inv_mul_cancel₀ hnξ.ne']
            have hle : |u ⬝ᵥ (a y *ᵥ v)| ≤ Lam :=
              (hmax (a := (y, (u, v)))
                (Set.mk_mem_prod (hsK hy) (Set.mk_mem_prod huS hvS))).trans (le_max_right _ _)
            have hscale : |η ⬝ᵥ (a y *ᵥ ξ)| = ‖η‖ * ‖ξ‖ * |u ⬝ᵥ (a y *ᵥ v)| := by
              have hinner : η ⬝ᵥ (a y *ᵥ ξ) = (‖η‖ * ‖ξ‖) * (u ⬝ᵥ (a y *ᵥ v)) := by
                simp only [u, v, dotProduct, Matrix.mulVec, PiLp.smul_apply, smul_eq_mul,
                  Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                have h1 : ‖η‖ * ‖η‖⁻¹ = 1 := mul_inv_cancel₀ hnη.ne'
                have h2 : ‖ξ‖ * ‖ξ‖⁻¹ = 1 := mul_inv_cancel₀ hnξ.ne'
                calc η i * (a y i j * ξ j)
                    = (‖η‖ * ‖η‖⁻¹) * (‖ξ‖ * ‖ξ‖⁻¹) * (η i * (a y i j * ξ j)) := by
                        rw [h1, h2, one_mul, one_mul]
                  _ = ‖η‖ * ‖ξ‖ * (‖η‖⁻¹ * η i * (a y i j * (‖ξ‖⁻¹ * ξ j))) := by ring
              rw [hinner, abs_mul, abs_of_pos (mul_pos hnη hnξ)]
            rw [hscale]
            have hprod := mul_le_mul_of_nonneg_left hle (mul_pos hnη hnξ).le
            linarith
    · refine ⟨1, 1, uniformlyEllipticOn_iff.2 ⟨by norm_num, le_rfl,
        fun y hy ↦ False.elim (hKne ⟨y, hsK hy⟩)⟩⟩

/-- Change-of-variables constant `c > 0` relating `(Module.finBasis ℝ E).addHaar` pushed forward
by `finBasisToEuclidean E` to Lebesgue measure `volume` on `EuclideanSpace ℝ (Fin d)`. -/
private theorem exists_haar_map_finBasisToEuclidean {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    let _ : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    ∃ c : ℝ≥0, 0 < c ∧
      ((Module.finBasis ℝ E).addHaar).map (finBasisToEuclidean E) =
        (c : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : (((Module.finBasis ℝ E).addHaar).map (finBasisToEuclidean E)).IsAddHaarMeasure :=
    (finBasisToEuclidean E).isAddHaarMeasure_map (Module.finBasis ℝ E).addHaar
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0,
      ((Module.finBasis ℝ E).addHaar).map (finBasisToEuclidean E) =
        c • (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hc_coe : ((Module.finBasis ℝ E).addHaar).map (finBasisToEuclidean E) =
      (c : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
    ext s _
    rw [hc]
    rfl
  refine ⟨c, ?_, hc_coe⟩
  by_contra hc0
  have hc_eq : c = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hc0)
  have hpos : (((Module.finBasis ℝ E).addHaar).map (finBasisToEuclidean E)) univ ≠ 0 :=
    isOpen_univ.measure_ne_zero _ ⟨0, mem_univ 0⟩
  simp [hc_coe, hc_eq] at hpos

section PushTest

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- Underlying function of the pushforward of a Euclidean test function to `M`. -/
private def pushTestFunFun (p : M)
    {B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (φ : 𝓓(B, ℝ)) (x : M) : ℝ :=
  @ite _ (x ∈ (extChartAt 𝓘(ℝ, E) p).source) (Classical.propDecidable _)
    (φ ((finBasisToEuclidean E) (extChartAt 𝓘(ℝ, E) p x))) 0

private theorem contMDiff_pushTestFunFun (p : M)
    {B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hB : MapsTo (finBasisToEuclidean E).symm B (extChartAt 𝓘(ℝ, E) p).target)
    (φ : 𝓓(B, ℝ)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (pushTestFunFun p φ) := by
  intro x
  let L := finBasisToEuclidean E
  let Kφ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := tsupport (φ : _ → ℝ)
  have hKφ_comp : IsCompact Kφ := φ.hasCompactSupport
  have hKφ_B : Kφ ⊆ (B : Set _) := φ.tsupport_subset
  have hKφ_tgt : MapsTo L.symm Kφ (extChartAt 𝓘(ℝ, E) p).target := hB.mono_left hKφ_B
  let KM : Set M := ((extChartAt 𝓘(ℝ, E) p).symm ∘ L.symm) '' Kφ
  have hKM_comp : IsCompact KM :=
    hKφ_comp.image_of_continuousOn
      ((continuousOn_extChartAt_symm p).comp L.symm.continuous.continuousOn hKφ_tgt)
  have hKM_closed : IsClosed KM := hKM_comp.isClosed
  by_cases hx : x ∈ (extChartAt 𝓘(ℝ, E) p).source
  · have hopen : (extChartAt 𝓘(ℝ, E) p).source ∈ 𝓝 x :=
      (isOpen_extChartAt_source p).mem_nhds hx
    have hsm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun z ↦ φ (L (extChartAt 𝓘(ℝ, E) p z))) x := by
      have hx_chart : x ∈ (chartAt E p).source := by
        rwa [← extChartAt_source (I := 𝓘(ℝ, E))]
      have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) p) x :=
        contMDiffAt_extChartAt' hx_chart
      have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞
          (fun z ↦ L (extChartAt 𝓘(ℝ, E) p z)) x :=
        L.contDiff.contMDiff.contMDiffAt.comp x h1
      exact φ.contDiff.contMDiff.contMDiffAt.comp x h2
    refine hsm.congr_of_eventuallyEq ?_
    filter_upwards [hopen] with z hz
    simp only [pushTestFunFun, hz, ↓reduceIte, L]
  · have hx_notKM : x ∉ KM := by
      rintro ⟨y, hy, rfl⟩
      exact hx ((extChartAt 𝓘(ℝ, E) p).map_target (hKφ_tgt hy))
    have hopen : KMᶜ ∈ 𝓝 x := hKM_closed.isOpen_compl.mem_nhds hx_notKM
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen] with z hz
    simp only [pushTestFunFun]
    split_ifs with hz_src
    · by_contra hne
      have hmem : L (extChartAt 𝓘(ℝ, E) p z) ∈ Kφ := subset_tsupport _ hne
      apply hz
      refine ⟨L (extChartAt 𝓘(ℝ, E) p z), hmem, ?_⟩
      simp only [Function.comp_apply, L.symm_apply_apply]
      exact (extChartAt 𝓘(ℝ, E) p).left_inv hz_src
    · rfl

/-- Pushforward of a Euclidean test function `φ ∈ 𝓓(B, ℝ)` to a smooth function on `M` via the
extended chart at `p` and `finBasisToEuclidean E`. -/
private def pushTestFun (p : M)
    {B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hB : MapsTo (finBasisToEuclidean E).symm B (extChartAt 𝓘(ℝ, E) p).target)
    (φ : 𝓓(B, ℝ)) : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
  ⟨pushTestFunFun p φ, contMDiff_pushTestFunFun p hB φ⟩

private theorem pushTestFun_apply_symm (p : M)
    {B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hB : MapsTo (finBasisToEuclidean E).symm B (extChartAt 𝓘(ℝ, E) p).target)
    (φ : 𝓓(B, ℝ)) {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : (finBasisToEuclidean E).symm y ∈ (extChartAt 𝓘(ℝ, E) p).target) :
    pushTestFun p hB φ ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y)) = φ y := by
  have hsrc : (extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y) ∈
      (extChartAt 𝓘(ℝ, E) p).source := (extChartAt 𝓘(ℝ, E) p).map_target hy
  change pushTestFunFun p φ _ = _
  simp only [pushTestFunFun, hsrc, ↓reduceIte, (extChartAt 𝓘(ℝ, E) p).right_inv hy,
    (finBasisToEuclidean E).apply_symm_apply]

private theorem support_pushTestFun_subset (p : M)
    {B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hB : MapsTo (finBasisToEuclidean E).symm B (extChartAt 𝓘(ℝ, E) p).target)
    (φ : 𝓓(B, ℝ)) :
    Function.support (pushTestFun p hB φ : M → ℝ) ⊆
      (extChartAt 𝓘(ℝ, E) p).source ∩
        extChartAt 𝓘(ℝ, E) p ⁻¹' ((finBasisToEuclidean E).symm '' (B : Set _)) := by
  intro x hx
  change pushTestFunFun p φ x ≠ 0 at hx
  simp only [pushTestFunFun] at hx
  by_cases hsrc : x ∈ (extChartAt 𝓘(ℝ, E) p).source
  · simp only [hsrc, ↓reduceIte] at hx
    have hyB : (finBasisToEuclidean E) (extChartAt 𝓘(ℝ, E) p x) ∈ (B : Set _) :=
      φ.tsupport_subset (subset_tsupport _ hx)
    refine ⟨hsrc, (finBasisToEuclidean E) (extChartAt 𝓘(ℝ, E) p x), hyB, ?_⟩
    exact (finBasisToEuclidean E).symm_apply_apply _
  · simp only [hsrc, ↓reduceIte] at hx
    exact (hx rfl).elim

end PushTest

section RiemannianLocal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

omit [T2Space M] in
/-- Pointwise coordinate formula for `⟪mgradient u x, mgradient v x⟫_ℝ` in the chart at `p`
pushed through `finBasisToEuclidean E`. -/
private theorem inner_mgradient_eq_matrixBilinearForm
    (p : M) {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : (finBasisToEuclidean E).symm y ∈ (extChartAt 𝓘(ℝ, E) p).target)
    (u v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    let L := finBasisToEuclidean E
    let x := (extChartAt 𝓘(ℝ, E) p).symm (L.symm y)
    let U := fun z ↦ u ((extChartAt 𝓘(ℝ, E) p).symm (L.symm z))
    let V := fun z ↦ v ((extChartAt 𝓘(ℝ, E) p).symm (L.symm z))
    inner ℝ (mgradient 𝓘(ℝ, E) u x) (mgradient 𝓘(ℝ, E) v x) =
      matrixBilinearForm (chartInvGramMatrix (I := 𝓘(ℝ, E)) p x) (∇ V y) (∇ U y) := by
  intro L x U V
  have hx_src : x ∈ (chartAt E p).source := by
    have h := (extChartAt 𝓘(ℝ, E) p).map_target hy
    simpa only [extChartAt_source] using h
  have hxy : extChartAt 𝓘(ℝ, E) p x = L.symm y := (extChartAt 𝓘(ℝ, E) p).right_inv hy
  have hdual_inner (i j : Fin (Module.finrank ℝ E)) :
      inner ℝ (chartDualFrame (I := 𝓘(ℝ, E)) p i x) (chartDualFrame (I := 𝓘(ℝ, E)) p j x) =
        chartInvGramMatrix (I := 𝓘(ℝ, E)) p x j i := by
    rw [chartDualFrame_apply (I := 𝓘(ℝ, E)) p j x, inner_sum]
    simp_rw [real_inner_smul_right, inner_chartDualFrame (I := 𝓘(ℝ, E)) p hx_src]
    simp [Finset.sum_ite_eq, Finset.mem_univ]
  have hgrad_coord (w : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (k : Fin (Module.finrank ℝ E)) :
      inner ℝ (chartLocalFrame (I := 𝓘(ℝ, E)) p k x) (mgradient 𝓘(ℝ, E) w x) =
        (∇ (fun z ↦ w ((extChartAt 𝓘(ℝ, E) p).symm (L.symm z))) y) k := by
    rw [real_inner_comm, inner_mgradient,
      mvfderiv_chartLocalFrame (I := 𝓘(ℝ, E)) p hx_src
        (w.contMDiff.mdifferentiable (by simp) x) k, hxy]
    have hcomp : (fun z ↦ w ((extChartAt 𝓘(ℝ, E) p).symm (L.symm z))) =
        (w ∘ (extChartAt 𝓘(ℝ, E) p).symm) ∘ L.symm := rfl
    have hgrad_k : (∇ (fun z ↦ w ((extChartAt 𝓘(ℝ, E) p).symm (L.symm z))) y) k =
        fderiv ℝ (fun z ↦ w ((extChartAt 𝓘(ℝ, E) p).symm (L.symm z))) y
          (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k) := by
      rw [← inner_gradient_left, EuclideanSpace.inner_basisFun_real]
    rw [hgrad_k, hcomp, L.symm.comp_right_fderiv]
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      finBasisToEuclidean_symm_basisFun]
  have hexp_u := (sum_inner_chartDualFrame_smul (I := 𝓘(ℝ, E)) p hx_src
    (mgradient 𝓘(ℝ, E) u x)).2
  have hexp_v := (sum_inner_chartDualFrame_smul (I := 𝓘(ℝ, E)) p hx_src
    (mgradient 𝓘(ℝ, E) v x)).2
  conv_lhs => rw [← hexp_u, ← hexp_v]
  rw [sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, hdual_inner,
    hgrad_coord u, hgrad_coord v]
  rw [matrixBilinearForm_apply, dotProduct]
  simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem support_mgradient_pushTestFun_subset (p : M)
    {B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hB : MapsTo (finBasisToEuclidean E).symm B (extChartAt 𝓘(ℝ, E) p).target)
    (φ : 𝓓(B, ℝ)) {x : M}
    (hx : mgradient 𝓘(ℝ, E) (pushTestFun p hB φ : M → ℝ) x ≠ 0) :
    x ∈ (extChartAt 𝓘(ℝ, E) p).source ∩
        extChartAt 𝓘(ℝ, E) p ⁻¹' ((finBasisToEuclidean E).symm '' (B : Set _)) := by
  classical
  let L := finBasisToEuclidean E
  let S : Set M := (extChartAt 𝓘(ℝ, E) p).source ∩ extChartAt 𝓘(ℝ, E) p ⁻¹' (L.symm '' (B : Set _))
  let Kφ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := tsupport (φ : _ → ℝ)
  have hKφ_B : Kφ ⊆ (B : Set _) := φ.tsupport_subset
  have hKφ_tgt : MapsTo L.symm Kφ (extChartAt 𝓘(ℝ, E) p).target := hB.mono_left hKφ_B
  let KM : Set M := ((extChartAt 𝓘(ℝ, E) p).symm ∘ L.symm) '' Kφ
  have hKM_closed : IsClosed KM :=
    (φ.hasCompactSupport.image_of_continuousOn
      ((continuousOn_extChartAt_symm p).comp L.symm.continuous.continuousOn hKφ_tgt)).isClosed
  have hKM_S : KM ⊆ S := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨(extChartAt 𝓘(ℝ, E) p).map_target (hKφ_tgt hy), ?_⟩
    rw [mem_preimage, Function.comp_apply, (extChartAt 𝓘(ℝ, E) p).right_inv (hKφ_tgt hy)]
    exact ⟨y, hKφ_B hy, rfl⟩
  by_contra hxS
  have hx_notKM : x ∉ KM := fun h ↦ hxS (hKM_S h)
  have hzero : (pushTestFun p hB φ : M → ℝ) =ᶠ[𝓝 x] (0 : M → ℝ) := by
    filter_upwards [hKM_closed.isOpen_compl.mem_nhds hx_notKM] with z hz
    change pushTestFunFun p φ z = 0
    simp only [pushTestFunFun]
    split_ifs with hz_src
    · by_contra hne
      apply hz
      refine ⟨L (extChartAt 𝓘(ℝ, E) p z), subset_tsupport _ hne, ?_⟩
      simp only [Function.comp_apply, L.symm_apply_apply]
      exact (extChartAt 𝓘(ℝ, E) p).left_inv hz_src
    · rfl
  have hm0 : mgradient 𝓘(ℝ, E) (pushTestFun p hB φ : M → ℝ) x = 0 := by
    rw [mgradient_eq_zero_iff, hzero.mvfderiv_eq, mvfderiv_zero]
  exact hx hm0

end RiemannianLocal

section SmoothRiemannian

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

omit [T2Space M] in
/-- Integral over `M` of a function supported inside the chart preimage of `B` reduces to a
coordinate integral over `B` weighted by `c * chartVolumeDensity`. -/
private theorem integral_riemannianVolume_eq_coord_integral
    (p : M) {B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hB : MapsTo (finBasisToEuclidean E).symm B (extChartAt 𝓘(ℝ, E) p).target)
    {c : ℝ≥0}
    (hc : let _ : MeasurableSpace E := borel E
      have : BorelSpace E := ⟨rfl⟩
      ((Module.finBasis ℝ E).addHaar).map (finBasisToEuclidean E) =
        (c : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))))
    {g : M → ℝ}
    (hg : Function.support g ⊆ (extChartAt 𝓘(ℝ, E) p).source ∩
      extChartAt 𝓘(ℝ, E) p ⁻¹' ((finBasisToEuclidean E).symm '' (B : Set _))) :
    ∫ x, g x ∂riemannianVolume 𝓘(ℝ, E) M =
      (c : ℝ) * ∫ y in B,
        chartVolumeDensity (I := 𝓘(ℝ, E)) p
            ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y)) *
          g ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y)) := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let L := finBasisToEuclidean E
  let s : Set M :=
    (extChartAt 𝓘(ℝ, E) p).source ∩ extChartAt 𝓘(ℝ, E) p ⁻¹' (L.symm '' (B : Set _))
  have hs_open : IsOpen s := by
    have hLB : IsOpen (L.symm '' (B : Set _)) := L.symm.toHomeomorph.isOpenMap _ B.isOpen
    exact isOpen_extChartAt_preimage' p hLB
  have hs_sub : s ⊆ (chartAt E p).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, E))]
    exact inter_subset_left
  have himg : extChartAt 𝓘(ℝ, E) p '' s = L.symm '' (B : Set _) := by
    rw [PartialEquiv.image_source_inter_eq', PartialEquiv.target_inter_inv_preimage_preimage,
      inter_eq_right.2]
    rintro _ ⟨y, hy, rfl⟩
    exact hB hy
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s) fun x hx ↦ by
      by_contra hne; exact hx (hg hne),
    setIntegral_riemannianVolume_of_subset hs_sub hs_open.measurableSet g, himg]
  have hme : MeasurableEmbedding (L : E → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    L.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hpre : L ⁻¹' (B : Set _) = L.symm '' (B : Set _) := by
    ext z
    constructor
    · intro hz; exact ⟨L z, hz, L.symm_apply_apply z⟩
    · rintro ⟨y, hy, rfl⟩; simpa using hy
  let F : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun y ↦
    chartVolumeDensity (I := 𝓘(ℝ, E)) p ((extChartAt 𝓘(ℝ, E) p).symm (L.symm y)) *
      g ((extChartAt 𝓘(ℝ, E) p).symm (L.symm y))
  have hF_eq : ∀ z, chartVolumeDensity (I := 𝓘(ℝ, E)) p ((extChartAt 𝓘(ℝ, E) p).symm z) •
      g ((extChartAt 𝓘(ℝ, E) p).symm z) = F (L z) := fun z ↦ by
    simp only [F, smul_eq_mul, L.symm_apply_apply]
  simp_rw [hF_eq]
  rw [← hpre, ← hme.setIntegral_map F (B : Set _), hc, Measure.restrict_smul,
    integral_smul_measure]
  simp only [ENNReal.coe_toReal, smul_eq_mul, F, L]

/-- Pullback of `SobolevH1.dirichletForm` against a chart-pushed test function equals a scaled
Euclidean `energyFormH1` with coefficient matrix `a_chart = ρ_chart • G⁻¹`. -/
private theorem dirichletForm_pushTestFun_eq_energyFormH1
    (p : M) {Ω B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hBΩ : B ≤ Ω)
    (hΩ_tgt : MapsTo (finBasisToEuclidean E).symm Ω (extChartAt 𝓘(ℝ, E) p).target)
    {T : SobolevH1 𝓘(ℝ, E) M →L[ℝ] W1p volume Ω 2}
    (hT_sm : ∀ u : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      (W1p.value (T (SobolevH1.ofSmooth u)) : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        (fun y ↦ u ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y))) ∧
      W1p.gradient (T (SobolevH1.ofSmooth u)) =ᵐ[volume.restrict (Ω : Set _)]
        ∇ (fun y ↦ u ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y))))
    {c : ℝ≥0}
    (hc_map : let _ : MeasurableSpace E := borel E
      have : BorelSpace E := ⟨rfl⟩
      ((Module.finBasis ℝ E).addHaar).map (finBasisToEuclidean E) =
        (c : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))))
    (hcoeff : MemLp
      (fun y ↦ energyIntegrand
        (chartVolumeDensity (I := 𝓘(ℝ, E)) p
            ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y)) •
          chartInvGramMatrix (I := 𝓘(ℝ, E)) p
            ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y))) 0 0)
      ⊤ (volume.restrict (B : Set _)))
    (φ : 𝓓(B, ℝ)) (z : SobolevH1 𝓘(ℝ, E) M) :
    SobolevH1.dirichletForm z (SobolevH1.ofSmooth (pushTestFun p (hΩ_tgt.mono_left hBΩ) φ)) =
      (c : ℝ) * energyFormH1
        (fun y ↦ chartVolumeDensity (I := 𝓘(ℝ, E)) p
            ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y)) •
          chartInvGramMatrix (I := 𝓘(ℝ, E)) p
            ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y)))
        0 0 (W1p.restrictL hBΩ (T z)) (W1p.ofTestFunctionₗ volume B 2 φ) := by
  let L := finBasisToEuclidean E
  let hB_tgt : MapsTo L.symm B (extChartAt 𝓘(ℝ, E) p).target := hΩ_tgt.mono_left hBΩ
  let invMap : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → M :=
    fun y ↦ (extChartAt 𝓘(ℝ, E) p).symm (L.symm y)
  let a_chart : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ := fun y ↦
    chartVolumeDensity (I := 𝓘(ℝ, E)) p (invMap y) •
      chartInvGramMatrix (I := 𝓘(ℝ, E)) p (invMap y)
  have hclosed : IsClosed {z : SobolevH1 𝓘(ℝ, E) M |
      SobolevH1.dirichletForm z (SobolevH1.ofSmooth (pushTestFun p hB_tgt φ)) =
        (c : ℝ) * energyFormH1 a_chart 0 0 (W1p.restrictL hBΩ (T z))
          (W1p.ofTestFunctionₗ volume B 2 φ)} := by
    have h1 : Continuous fun z : SobolevH1 𝓘(ℝ, E) M ↦
        SobolevH1.dirichletForm z (SobolevH1.ofSmooth (pushTestFun p hB_tgt φ)) :=
      (SobolevH1.dirichletForm.flip (SobolevH1.ofSmooth (pushTestFun p hB_tgt φ))).continuous
    have h2 : Continuous fun z : SobolevH1 𝓘(ℝ, E) M ↦
        (c : ℝ) * energyFormH1 a_chart 0 0 (W1p.restrictL hBΩ (T z))
          (W1p.ofTestFunctionₗ volume B 2 φ) := by
      have heq : (fun z : SobolevH1 𝓘(ℝ, E) M ↦
          (c : ℝ) * energyFormH1 a_chart 0 0 (W1p.restrictL hBΩ (T z))
            (W1p.ofTestFunctionₗ volume B 2 φ)) =
          fun z ↦ (c : ℝ) * ((energyFormH1L hcoeff).flip
            (W1p.ofTestFunctionₗ volume B 2 φ)) (W1p.restrictL hBΩ (T z)) := by
        funext z
        simp only [ContinuousLinearMap.flip_apply, energyFormH1L_apply]
        rfl
      rw [heq]
      exact continuous_const.mul
        (((energyFormH1L hcoeff).flip (W1p.ofTestFunctionₗ volume B 2 φ)).continuous.comp
          ((W1p.restrictL hBΩ).continuous.comp T.continuous))
    exact isClosed_eq h1 h2
  refine SobolevH1.induction_on z hclosed fun u ↦ ?_
  rw [SobolevH1.dirichletForm_ofSmooth]
  have hsupp : Function.support
      (fun x ↦ inner ℝ (mgradient 𝓘(ℝ, E) u x)
        (mgradient 𝓘(ℝ, E) (pushTestFun p hB_tgt φ) x)) ⊆
      (extChartAt 𝓘(ℝ, E) p).source ∩
        extChartAt 𝓘(ℝ, E) p ⁻¹' ((finBasisToEuclidean E).symm '' (B : Set _)) := by
    intro x hx
    refine support_mgradient_pushTestFun_subset p hB_tgt φ ?_
    intro h0
    exact hx (by dsimp only; rw [h0, inner_zero_right])
  have h_int := integral_riemannianVolume_eq_coord_integral p hB_tgt hc_map hsupp
  refine h_int.trans ?_
  rw [energyFormH1_zero_zero_eq_setIntegral]
  congr 1
  refine setIntegral_congr_ae B.isOpen.measurableSet ?_
  have hgrad_u :
      W1p.gradient (W1p.restrictL hBΩ (T (SobolevH1.ofSmooth u))) =ᵐ[volume.restrict (B : Set _)]
        ∇ (fun y ↦ u (invMap y)) :=
    (W1p.gradient_restrictL_ae hBΩ (T (SobolevH1.ofSmooth u))).trans
      (ae_restrict_of_ae_restrict_of_subset hBΩ (hT_sm u).2)
  have hgrad_φ :
      W1p.gradient (W1p.ofTestFunctionₗ volume B 2 φ) =ᵐ[volume.restrict (B : Set _)]
        ∇ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]
    exact gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
  filter_upwards [ae_restrict_iff' B.isOpen.measurableSet |>.mp hgrad_u,
    ae_restrict_iff' B.isOpen.measurableSet |>.mp hgrad_φ] with y hu_g hφ_g hyB
  have hφ_comp_grad :
      ∇ (fun z ↦ pushTestFun p hB_tgt φ (invMap z)) y =
        ∇ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) y := by
    have hev : (fun z ↦ pushTestFun p hB_tgt φ (invMap z)) =ᶠ[𝓝 y] (φ : _ → ℝ) := by
      filter_upwards [B.isOpen.mem_nhds hyB] with z hz
      exact pushTestFun_apply_symm p hB_tgt φ (hB_tgt hz)
    have hfd : fderiv ℝ (fun z ↦ pushTestFun p hB_tgt φ (invMap z)) y =
        fderiv ℝ (φ : _ → ℝ) y := hev.fderiv_eq
    simp only [gradient, hfd]
  rw [hu_g hyB, hφ_g hyB, inner_mgradient_eq_matrixBilinearForm p (hB_tgt hyB) u _,
    hφ_comp_grad]
  simp only [invMap, L, matrixBilinearForm_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

omit [T2Space M] in
/-- Pullback of a coordinate a.e. equality on `B` back to an a.e. equality on the open chart
preimage `U ⊆ M` with respect to `riemannianVolume`. -/
private theorem ae_eq_pullback_of_coord_ae_eq
    (p : M) {B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hB_tgt : MapsTo (finBasisToEuclidean E).symm B (extChartAt 𝓘(ℝ, E) p).target)
    {c : ℝ≥0}
    (hc_map : let _ : MeasurableSpace E := borel E
      have : BorelSpace E := ⟨rfl⟩
      ((Module.finBasis ℝ E).addHaar).map (finBasisToEuclidean E) =
        (c : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))))
    {w : SobolevH1 𝓘(ℝ, E) M} {g_p : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hg_cont : ContinuousOn g_p B)
    (hbad_ae : ∀ᵐ y ∂volume.restrict (B : Set _),
      SobolevH1.toLp w ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y)) = g_p y) :
    (SobolevH1.toLp w : M → ℝ) =ᵐ[(riemannianVolume 𝓘(ℝ, E) M).restrict
      ((extChartAt 𝓘(ℝ, E) p).source ∩
        extChartAt 𝓘(ℝ, E) p ⁻¹' ((finBasisToEuclidean E).symm '' (B : Set _)))]
      (fun x ↦ g_p (finBasisToEuclidean E (extChartAt 𝓘(ℝ, E) p x))) := by
  let L := finBasisToEuclidean E
  let invMap : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → M :=
    fun y ↦ (extChartAt 𝓘(ℝ, E) p).symm (L.symm y)
  let U : Set M :=
    (extChartAt 𝓘(ℝ, E) p).source ∩ extChartAt 𝓘(ℝ, E) p ⁻¹' (L.symm '' (B : Set _))
  let ψ : M → ℝ := fun x ↦ g_p (L (extChartAt 𝓘(ℝ, E) p x))
  have hU_open : IsOpen U :=
    isOpen_extChartAt_preimage' p (L.symm.toHomeomorph.isOpenMap _ B.isOpen)
  have hU_sub : U ⊆ (chartAt E p).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, E))]
    exact inter_subset_left
  have hψ_cont : ContinuousOn ψ U := by
    have h1 : ContinuousOn (fun x ↦ L (extChartAt 𝓘(ℝ, E) p x)) U :=
      L.continuous.comp_continuousOn ((continuousOn_extChartAt (I := 𝓘(ℝ, E)) p).mono
        inter_subset_left)
    have hmaps : MapsTo (fun x ↦ L (extChartAt 𝓘(ℝ, E) p x)) U (B : Set _) := by
      rintro x ⟨_, y, hyB, hy_eq⟩
      change L (extChartAt 𝓘(ℝ, E) p x) ∈ (B : Set _)
      rw [← hy_eq, L.apply_symm_apply]
      exact hyB
    exact hg_cont.comp h1 hmaps
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let err : M → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |SobolevH1.toLp w x - ψ x|
  have herr_ae_meas : AEMeasurable err ((riemannianVolume 𝓘(ℝ, E) M).restrict U) := by
    have hw_meas : AEStronglyMeasurable (SobolevH1.toLp w : M → ℝ)
        ((riemannianVolume 𝓘(ℝ, E) M).restrict U) :=
      (Lp.aestronglyMeasurable (SobolevH1.toLp w)).restrict
    have hψ_meas : AEStronglyMeasurable ψ ((riemannianVolume 𝓘(ℝ, E) M).restrict U) :=
      hψ_cont.aestronglyMeasurable hU_open.measurableSet
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (continuous_abs.measurable.comp_aemeasurable (hw_meas.sub hψ_meas).aemeasurable)
  have herr_zero : ∫⁻ x in U, err x ∂riemannianVolume 𝓘(ℝ, E) M = 0 := by
    rw [setLIntegral_riemannianVolume_of_subset hU_sub hU_open.measurableSet]
    have himg : extChartAt 𝓘(ℝ, E) p '' U = L.symm '' (B : Set _) := by
      rw [PartialEquiv.image_source_inter_eq', PartialEquiv.target_inter_inv_preimage_preimage,
        inter_eq_right.2]
      rintro _ ⟨y, hy, rfl⟩
      exact hB_tgt hy
    rw [himg]
    have hme : MeasurableEmbedding (L : E → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
      L.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have hpre : L ⁻¹' (B : Set _) = L.symm '' (B : Set _) := by
      ext z
      constructor
      · intro hz; exact ⟨L z, hz, L.symm_apply_apply z⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    let F : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ≥0∞ := fun y ↦
      ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, E)) p (invMap y)) * err (invMap y)
    have hFeq : ∀ z, ENNReal.ofReal (chartVolumeDensity (I := 𝓘(ℝ, E)) p
        ((extChartAt 𝓘(ℝ, E) p).symm z)) *
        err ((extChartAt 𝓘(ℝ, E) p).symm z) = F (L z) :=
      fun z ↦ by simp only [F, invMap, L.symm_apply_apply]
    simp_rw [hFeq]
    rw [← hpre, ← hme.lintegral_map F, ← Measure.restrict_map hme.measurable B.isOpen.measurableSet,
      hc_map, Measure.restrict_smul, lintegral_smul_measure]
    have hF0 : F =ᵐ[volume.restrict (B : Set _)] fun _ ↦ 0 := by
      filter_upwards [hbad_ae, ae_restrict_mem B.isOpen.measurableSet] with y hy hyB
      have hψ_inv : ψ (invMap y) = g_p y := by
        dsimp only [ψ, invMap]
        rw [(extChartAt 𝓘(ℝ, E) p).right_inv (hB_tgt hyB), L.apply_symm_apply]
      dsimp only [F, err]
      rw [hψ_inv]
      change ENNReal.ofReal _ *
        ENNReal.ofReal |SobolevH1.toLp w ((extChartAt 𝓘(ℝ, E) p).symm (L.symm y)) - g_p y| = 0
      rw [hy, sub_self, abs_zero, ENNReal.ofReal_zero, mul_zero]
    rw [lintegral_congr_ae hF0, lintegral_zero, smul_zero]
  have hae0 : err =ᵐ[(riemannianVolume 𝓘(ℝ, E) M).restrict U] 0 :=
    (lintegral_eq_zero_iff' herr_ae_meas).mp herr_zero
  filter_upwards [hae0] with x hx
  have hle0 : |SobolevH1.toLp w x - ψ x| ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- Coordinate weak Schrödinger identity on test functions `φ ∈ C_c^∞(B)`. -/
private theorem weak_coord_schrodinger_test
    {c₀ : ℝ} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {V : Lp ℝ ∞ (riemannianVolume 𝓘(ℝ, E) M)}
    (hV_ae : ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, E) M, V x = c₀)
    {w : SobolevH1 𝓘(ℝ, E) M}
    (hw : ∀ v : SobolevH1 𝓘(ℝ, E) M,
      SobolevH1.dirichletForm w v + SobolevH1.potentialForm V w v =
        ∫ x, f x * SobolevH1.toLp v x ∂riemannianVolume 𝓘(ℝ, E) M)
    (p : M) {B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hB_tgt : MapsTo (finBasisToEuclidean E).symm B (extChartAt 𝓘(ℝ, E) p).target)
    (hclB_comp : IsCompact (closure (B : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))))
    {c : ℝ≥0} (hc_pos : 0 < c)
    (hc_map : let _ : MeasurableSpace E := borel E
      have : BorelSpace E := ⟨rfl⟩
      ((Module.finBasis ℝ E).addHaar).map (finBasisToEuclidean E) =
        (c : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))))
    {a_chart : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    {u_B : W1p volume B 2}
    (huB_ae : (W1p.value u_B : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
      =ᵐ[volume.restrict (B : Set _)]
      fun y ↦ SobolevH1.toLp w ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y)))
    (hdir_eq : ∀ φ : 𝓓(B, ℝ),
      SobolevH1.dirichletForm w (SobolevH1.ofSmooth (pushTestFun p hB_tgt φ)) =
        (c : ℝ) * energyFormH1 a_chart 0 0 u_B (W1p.ofTestFunctionₗ volume B 2 φ))
    (hρ_cont : ContinuousOn
      (fun y ↦ chartVolumeDensity (I := 𝓘(ℝ, E)) p
        ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y)))
      (closure (B : Set _)))
    (hf_cont : ContinuousOn
      (fun y ↦ f ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y)))
      (closure (B : Set _)))
    (φ : 𝓓(B, ℝ)) :
    energyFormH1 a_chart 0 0 u_B (W1p.ofTestFunctionₗ volume B 2 φ) =
      ∫ y in B,
        (chartVolumeDensity (I := 𝓘(ℝ, E)) p
            ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y)) *
          f ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y)) -
        (c₀ * chartVolumeDensity (I := 𝓘(ℝ, E)) p
            ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y))) *
          W1p.value u_B y) * φ y := by
  let L := finBasisToEuclidean E
  let invMap : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → M :=
    fun y ↦ (extChartAt 𝓘(ℝ, E) p).symm (L.symm y)
  let ρ_chart : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun y ↦ chartVolumeDensity (I := 𝓘(ℝ, E)) p (invMap y)
  let f_chart : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun y ↦ ρ_chart y * f (invMap y)
  let c_chart : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun y ↦ c₀ * ρ_chart y
  have hf_chart_cont : ContinuousOn f_chart (closure (B : Set _)) := hρ_cont.mul hf_cont
  have hc_chart_cont : ContinuousOn c_chart (closure (B : Set _)) := continuousOn_const.mul hρ_cont
  have hfin : IsFiniteMeasure
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt (hclB_comp.measure_lt_top (μ := volume))⟩
  have hφ_eq := hw (SobolevH1.ofSmooth (pushTestFun p hB_tgt φ))
  have hpot := SobolevH1.potentialForm_ofSmooth_right V w (pushTestFun p hB_tgt φ)
  have hdir := hdir_eq φ
  rw [hdir, hpot] at hφ_eq
  have hV_int :
      ∫ x, V x * SobolevH1.toLp w x * pushTestFun p hB_tgt φ x ∂riemannianVolume 𝓘(ℝ, E) M =
        ∫ x, c₀ * SobolevH1.toLp w x * pushTestFun p hB_tgt φ x ∂riemannianVolume 𝓘(ℝ, E) M := by
    refine integral_congr_ae ?_
    filter_upwards [hV_ae] with x hx
    rw [hx]
  have hf_int :
      ∫ x, f x * SobolevH1.toLp (SobolevH1.ofSmooth (pushTestFun p hB_tgt φ)) x
          ∂riemannianVolume 𝓘(ℝ, E) M =
        ∫ x, f x * pushTestFun p hB_tgt φ x ∂riemannianVolume 𝓘(ℝ, E) M := by
    refine integral_congr_ae ?_
    filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq (pushTestFun p hB_tgt φ)] with x hx
    rw [hx]
  rw [hV_int, hf_int] at hφ_eq
  have hsupp_V : Function.support
      (fun x ↦ c₀ * SobolevH1.toLp w x * pushTestFun p hB_tgt φ x) ⊆
      (extChartAt 𝓘(ℝ, E) p).source ∩
        extChartAt 𝓘(ℝ, E) p ⁻¹' ((finBasisToEuclidean E).symm '' (B : Set _)) := by
    intro x hx
    refine support_pushTestFun_subset p hB_tgt φ ?_
    intro h0; exact hx (by simp [h0])
  have hsupp_f : Function.support (fun x ↦ f x * pushTestFun p hB_tgt φ x) ⊆
      (extChartAt 𝓘(ℝ, E) p).source ∩
        extChartAt 𝓘(ℝ, E) p ⁻¹' ((finBasisToEuclidean E).symm '' (B : Set _)) := by
    intro x hx
    refine support_pushTestFun_subset p hB_tgt φ ?_
    intro h0; exact hx (by simp [h0])
  have h_int_V := integral_riemannianVolume_eq_coord_integral p hB_tgt hc_map hsupp_V
  have h_int_f := integral_riemannianVolume_eq_coord_integral p hB_tgt hc_map hsupp_f
  rw [h_int_V, h_int_f] at hφ_eq
  have hc_real_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr hc_pos
  have hcancel :
      energyFormH1 a_chart 0 0 u_B (W1p.ofTestFunctionₗ volume B 2 φ) +
        ∫ y in B, ρ_chart y * (c₀ * SobolevH1.toLp w (invMap y) *
          pushTestFun p hB_tgt φ (invMap y)) =
        ∫ y in B, ρ_chart y * (f (invMap y) * pushTestFun p hB_tgt φ (invMap y)) := by
    apply mul_left_cancel₀ hc_real_pos.ne'
    rw [mul_add]
    exact hφ_eq
  have hint_V :
      ∫ y in B, ρ_chart y * (c₀ * SobolevH1.toLp w (invMap y) *
          pushTestFun p hB_tgt φ (invMap y)) =
        ∫ y in B, (c_chart y * W1p.value u_B y) * φ y := by
    refine setIntegral_congr_ae B.isOpen.measurableSet ?_
    filter_upwards [ae_restrict_iff' B.isOpen.measurableSet |>.mp huB_ae] with y hy hyB
    rw [hy hyB, pushTestFun_apply_symm p hB_tgt φ (hB_tgt hyB)]
    simp only [c_chart]; ring
  have hint_f :
      ∫ y in B, ρ_chart y * (f (invMap y) * pushTestFun p hB_tgt φ (invMap y)) =
        ∫ y in B, f_chart y * φ y := by
    refine setIntegral_congr_fun B.isOpen.measurableSet fun y hyB ↦ ?_
    rw [pushTestFun_apply_symm p hB_tgt φ (hB_tgt hyB)]
    simp only [f_chart]; ring
  rw [hint_V, hint_f] at hcancel
  have hint_f_int : Integrable (fun y ↦ f_chart y * φ y) (volume.restrict (B : Set _)) :=
    ((hf_chart_cont.mul φ.contDiff.continuous.continuousOn).integrableOn_compact
      hclB_comp).mono_set subset_closure
  have hint_V_int : Integrable (fun y ↦ (c_chart y * W1p.value u_B y) * φ y)
      (volume.restrict (B : Set _)) := by
    have hcφ_cont : ContinuousOn (fun y ↦ c_chart y * φ y) (closure (B : Set _)) :=
      hc_chart_cont.mul φ.contDiff.continuous.continuousOn
    obtain ⟨C, hC⟩ := hclB_comp.exists_bound_of_continuousOn hcφ_cont
    have hcφ : MemLp (fun y ↦ c_chart y * φ y) ⊤ (volume.restrict (B : Set _)) :=
      memLp_top_of_bound
        ((hcφ_cont.mono subset_closure).aestronglyMeasurable B.isOpen.measurableSet) C
        ((ae_restrict_iff' B.isOpen.measurableSet).2
          (Filter.Eventually.of_forall fun y hy ↦ hC y (subset_closure hy)))
    have hprod : MemLp (fun y ↦ (c_chart y * φ y) * W1p.value u_B y) 2
        (volume.restrict (B : Set _)) := hcφ.fun_mul (Lp.memLp (W1p.value u_B))
    exact (hprod.integrable one_le_two).congr (Filter.Eventually.of_forall fun y ↦ by ring)
  have hsub : ∫ y in B, (f_chart y - c_chart y * W1p.value u_B y) * φ y =
      (∫ y in B, f_chart y * φ y) - ∫ y in B, (c_chart y * W1p.value u_B y) * φ y := by
    rw [← integral_sub hint_f_int hint_V_int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
  exact (eq_sub_of_add_eq hcancel).trans hsub.symm

/-- Coordinate weak Schrödinger equation on a chart ball `B` deduced from the global weak
Schrödinger equation on `M`. -/
private theorem weak_coord_schrodinger_of_weak_schrodinger
    {c₀ : ℝ} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {V : Lp ℝ ∞ (riemannianVolume 𝓘(ℝ, E) M)}
    (hV_ae : ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, E) M, V x = c₀)
    {w : SobolevH1 𝓘(ℝ, E) M}
    (hw : ∀ v : SobolevH1 𝓘(ℝ, E) M,
      SobolevH1.dirichletForm w v + SobolevH1.potentialForm V w v =
        ∫ x, f x * SobolevH1.toLp v x ∂riemannianVolume 𝓘(ℝ, E) M)
    (p : M) {B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hB_tgt : MapsTo (finBasisToEuclidean E).symm B (extChartAt 𝓘(ℝ, E) p).target)
    (hclB_comp : IsCompact (closure (B : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))))
    {c : ℝ≥0} (hc_pos : 0 < c)
    (hc_map : let _ : MeasurableSpace E := borel E
      have : BorelSpace E := ⟨rfl⟩
      ((Module.finBasis ℝ E).addHaar).map (finBasisToEuclidean E) =
        (c : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))))
    {a_chart : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    (hcoeff : MemLp (fun y ↦ energyIntegrand (a_chart y) 0 0) ⊤ (volume.restrict (B : Set _)))
    {u_B : W1p volume B 2}
    (huB_ae : (W1p.value u_B : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ)
      =ᵐ[volume.restrict (B : Set _)]
      fun y ↦ SobolevH1.toLp w ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y)))
    (hdir_eq : ∀ φ : 𝓓(B, ℝ),
      SobolevH1.dirichletForm w (SobolevH1.ofSmooth (pushTestFun p hB_tgt φ)) =
        (c : ℝ) * energyFormH1 a_chart 0 0 u_B (W1p.ofTestFunctionₗ volume B 2 φ))
    (hρ_cont : ContinuousOn
      (fun y ↦ chartVolumeDensity (I := 𝓘(ℝ, E)) p
        ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y)))
      (closure (B : Set _)))
    (hf_cont : ContinuousOn
      (fun y ↦ f ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y)))
      (closure (B : Set _))) :
    ∀ v : W1p0 volume B 2,
      energyFormH1 a_chart 0 0 u_B (v : W1p volume B 2) =
        ∫ y in B,
          (chartVolumeDensity (I := 𝓘(ℝ, E)) p
              ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y)) *
            f ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y)) -
          (c₀ * chartVolumeDensity (I := 𝓘(ℝ, E)) p
              ((extChartAt 𝓘(ℝ, E) p).symm ((finBasisToEuclidean E).symm y))) *
            W1p.value u_B y) * W1p.value (v : W1p volume B 2) y := by
  let L := finBasisToEuclidean E
  let invMap : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → M :=
    fun y ↦ (extChartAt 𝓘(ℝ, E) p).symm (L.symm y)
  let ρ_chart : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun y ↦ chartVolumeDensity (I := 𝓘(ℝ, E)) p (invMap y)
  let f_chart : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun y ↦ ρ_chart y * f (invMap y)
  let c_chart : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun y ↦ c₀ * ρ_chart y
  have hf_chart_cont : ContinuousOn f_chart (closure (B : Set _)) := hρ_cont.mul hf_cont
  have hc_chart_cont : ContinuousOn c_chart (closure (B : Set _)) := continuousOn_const.mul hρ_cont
  have hfin : IsFiniteMeasure
      (volume.restrict (B : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt (hclB_comp.measure_lt_top (μ := volume))⟩
  have hmem_top : ∀ g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ,
      ContinuousOn g (closure (B : Set _)) → MemLp g ⊤ (volume.restrict (B : Set _)) := by
    intro g hg
    obtain ⟨C, hC⟩ := hclB_comp.exists_bound_of_continuousOn hg
    refine memLp_top_of_bound
      ((hg.mono subset_closure).aestronglyMeasurable B.isOpen.measurableSet) C ?_
    exact (ae_restrict_iff' B.isOpen.measurableSet).2
      (Filter.Eventually.of_forall fun y hy ↦ hC y (subset_closure hy))
  have hrhs_memLp : MemLp (fun y ↦ f_chart y - c_chart y * W1p.value u_B y) 2
      (volume.restrict (B : Set _)) := by
    have hf_Lp : MemLp f_chart 2 (volume.restrict (B : Set _)) :=
      (hmem_top f_chart hf_chart_cont).mono_exponent le_top
    have hc_top : MemLp c_chart ⊤ (volume.restrict (B : Set _)) :=
      hmem_top c_chart hc_chart_cont
    exact hf_Lp.sub (hc_top.fun_mul (Lp.memLp (W1p.value u_B)))
  obtain ⟨F_Lp, hF_ae⟩ : ∃ F_Lp : Lp ℝ 2 (volume.restrict (B : Set _)),
      (F_Lp : _ → ℝ) =ᵐ[volume.restrict (B : Set _)]
        fun y ↦ f_chart y - c_chart y * W1p.value u_B y :=
    ⟨hrhs_memLp.toLp _, hrhs_memLp.coeFn_toLp⟩
  have htest (φ : 𝓓(B, ℝ)) :=
    weak_coord_schrodinger_test hV_ae hw p hB_tgt hclB_comp hc_pos hc_map huB_ae hdir_eq
      hρ_cont hf_cont φ
  have h1 := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
      (a := a_chart) (b := 0) (c := 0) (Omega := B) hcoeff F_Lp u_B).2
    fun φ ↦ (htest φ).trans <| integral_congr_ae <|
      hF_ae.mono fun y hy ↦ congrArg (· * φ y) hy.symm
  intro v
  rw [h1 v]
  exact integral_congr_ae <|
    hF_ae.mono fun y hy ↦ congrArg (· * W1p.value (v : W1p volume B 2) y) hy

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- Local smoothness of weak `H¹(M)` solutions of the Schrödinger equation `Δ⁺ w + c₀ w = f`
near every point `p : M`. -/
private theorem exists_local_smooth_rep_of_weak_schrodinger
    {c₀ : ℝ} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {V : Lp ℝ ∞ (riemannianVolume 𝓘(ℝ, E) M)}
    (hV_ae : ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, E) M, V x = c₀)
    {w : SobolevH1 𝓘(ℝ, E) M}
    (hw : ∀ v : SobolevH1 𝓘(ℝ, E) M,
      SobolevH1.dirichletForm w v + SobolevH1.potentialForm V w v =
        ∫ x, f x * SobolevH1.toLp v x ∂riemannianVolume 𝓘(ℝ, E) M)
    (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ ψ : M → ℝ,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ U ∧
        (SobolevH1.toLp w : M → ℝ) =ᵐ[(riemannianVolume 𝓘(ℝ, E) M).restrict U] ψ := by
  let d := Module.finrank ℝ E
  let L := finBasisToEuclidean E
  obtain ⟨Ω, hy₀Ω, hΩ_tgt, T, hT_sm, hT_val⟩ :=
    SobolevH1.exists_continuousLinearMap_w1p_extChartAt (I := 𝓘(ℝ, E)) p L
  set y₀ := L (extChartAt 𝓘(ℝ, E) p p)
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hy₀Ω)
  let B : Opens (EuclideanSpace ℝ (Fin d)) := ⟨ball y₀ ρ, isOpen_ball⟩
  have hBΩ : B ≤ Ω := fun y hy ↦ hρ_sub (ball_subset_closedBall hy)
  have hB_tgt : MapsTo L.symm B (extChartAt 𝓘(ℝ, E) p).target := hΩ_tgt.mono_left hBΩ
  have hclB_Ω : closure (B : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω :=
    closure_ball_subset_closedBall.trans hρ_sub
  have hclB_comp : IsCompact (closure (B : Set (EuclideanSpace ℝ (Fin d)))) :=
    (isCompact_closedBall y₀ ρ).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  let invMap : EuclideanSpace ℝ (Fin d) → M := fun y ↦ (extChartAt 𝓘(ℝ, E) p).symm (L.symm y)
  have hinv_md : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞ invMap Ω :=
    (contMDiffOn_extChartAt_symm p).comp L.symm.contDiff.contMDiff.contMDiffOn hΩ_tgt
  have hinv_base : MapsTo invMap Ω (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).baseSet := by
    intro y hy
    rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := 𝓘(ℝ, E))]
    exact (extChartAt 𝓘(ℝ, E) p).map_target (hΩ_tgt hy)
  let ρ_chart : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    chartVolumeDensity (I := 𝓘(ℝ, E)) p (invMap y)
  let a_chart : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun y ↦
    ρ_chart y • chartInvGramMatrix (I := 𝓘(ℝ, E)) p (invMap y)
  have hρ_smooth : ContDiffOn ℝ ∞ ρ_chart Ω := by
    have : IsManifold 𝓘(ℝ, E) ((∞ : ℕ∞ω) + 1) M := .of_le (n := ∞) (by simp)
    exact ((contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, E)) (n := ∞) p).comp
      hinv_md hinv_base).contDiffOn
  have ha_smooth : ∀ i j : Fin d, ContDiffOn ℝ ∞ (fun y ↦ a_chart y i j) Ω := fun i j ↦ by
    have hGinv : ContDiffOn ℝ ∞
        (fun y ↦ chartInvGramMatrix (I := 𝓘(ℝ, E)) p (invMap y) i j) Ω := by
      have : IsManifold 𝓘(ℝ, E) ((∞ : ℕ∞ω) + 1) M := .of_le (n := ∞) (by simp)
      exact ((contMDiffOn_chartInvGramMatrix_entry (I := 𝓘(ℝ, E)) (n := ∞) p i j).comp
        hinv_md hinv_base).contDiffOn
    exact hρ_smooth.mul hGinv
  have ha_cont_Ω : ContinuousOn a_chart Ω :=
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (ha_smooth i j).continuousOn
  have ha_pos : ∀ y ∈ closedBall y₀ ρ, (a_chart y).PosDef := fun y hy ↦ by
    have hy_base := hinv_base (hρ_sub hy)
    have hρ_pos_y : 0 < ρ_chart y := chartVolumeDensity_pos (I := 𝓘(ℝ, E)) p hy_base
    have hGinv_pos : (chartInvGramMatrix (I := 𝓘(ℝ, E)) p (invMap y)).PosDef := by
      rw [chartInvGramMatrix_def]
      exact posDef_inv_real (posDef_chartGramMatrix (I := 𝓘(ℝ, E)) p hy_base)
    exact hGinv_pos.smul hρ_pos_y
  obtain ⟨lam_a, Lam_a, ha_ue⟩ := exists_uniformlyEllipticOn_of_continuousOn_posDef
    (s := (B : Set _)) (K := closedBall y₀ ρ) ball_subset_closedBall (isCompact_closedBall y₀ ρ)
    (ha_cont_Ω.mono hρ_sub) ha_pos
  have hcoeff : MemLp (fun y ↦ energyIntegrand (a_chart y) 0 0) ⊤ (volume.restrict (B : Set _)) :=
    memLp_energyIntegrand_of_continuousOn hclB_comp (ha_cont_Ω.mono hclB_Ω)
      continuousOn_const continuousOn_const
  obtain ⟨c, hc_pos, hc_map⟩ := exists_haar_map_finBasisToEuclidean (E := E)
  let u_B : W1p volume B 2 := W1p.restrictL hBΩ (T w)
  have huB_ae : (W1p.value u_B : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (B : Set _)]
      fun y ↦ SobolevH1.toLp w (invMap y) :=
    (W1p.value_restrictL_ae hBΩ (T w)).trans (ae_restrict_of_ae_restrict_of_subset hBΩ (hT_val w))
  have hf_comp_sm : ContDiffOn ℝ ∞ (fun y ↦ f (invMap y)) Ω :=
    (f.contMDiff.comp_contMDiffOn hinv_md).contDiffOn
  have hweak_all := weak_coord_schrodinger_of_weak_schrodinger hV_ae hw p hB_tgt hclB_comp hc_pos
    hc_map hcoeff huB_ae (fun φ ↦ dirichletForm_pushTestFun_eq_energyFormH1 p hBΩ hΩ_tgt hT_sm
      hc_map hcoeff φ w) (hρ_smooth.continuousOn.mono hclB_Ω) (hf_comp_sm.continuousOn.mono hclB_Ω)
  obtain ⟨g_p, hg_smooth, hg_ae⟩ := exists_contDiffOn_ae_eq_of_schrodinger
    ha_ue (fun i j ↦ (ha_smooth i j).mono hBΩ)
    ((contDiffOn_const.mul hρ_smooth).mono hBΩ) ((hρ_smooth.mul hf_comp_sm).mono hBΩ) hweak_all
  let U : Set M :=
    (extChartAt 𝓘(ℝ, E) p).source ∩ extChartAt 𝓘(ℝ, E) p ⁻¹' (L.symm '' (B : Set _))
  have hU_open : IsOpen U :=
    isOpen_extChartAt_preimage' p (L.symm.toHomeomorph.isOpenMap _ B.isOpen)
  have hpU : p ∈ U := ⟨mem_extChartAt_source p, y₀, mem_ball_self hρ_pos, L.symm_apply_apply _⟩
  let ψ : M → ℝ := fun x ↦ g_p (L (extChartAt 𝓘(ℝ, E) p x))
  have hψ_smooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ U := by
    have hU_sub : U ⊆ (chartAt E p).source := by
      rw [← extChartAt_source (I := 𝓘(ℝ, E))]
      exact inter_subset_left
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞
        (fun x ↦ L (extChartAt 𝓘(ℝ, E) p x)) U :=
      L.contDiff.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt (I := 𝓘(ℝ, E))).mono hU_sub)
    have hmaps : MapsTo (fun x ↦ L (extChartAt 𝓘(ℝ, E) p x)) U (B : Set _) := by
      rintro x ⟨_, y, hyB, hy_eq⟩
      change L (extChartAt 𝓘(ℝ, E) p x) ∈ (B : Set _)
      rw [← hy_eq, L.apply_symm_apply]
      exact hyB
    exact hg_smooth.contMDiffOn.comp h1 hmaps
  have hψ_ae := ae_eq_pullback_of_coord_ae_eq p hB_tgt hc_map hg_smooth.continuousOn
    (huB_ae.symm.trans hg_ae)
  exact ⟨U, hU_open, hpU, ψ, hψ_smooth, hψ_ae⟩

/-! ### Section 3: Global Smooth Gluing and Riemannian Schrödinger Solvability -/

variable [ConnectedSpace M]

/-- **Smooth solvability and uniqueness of the Riemannian Schrödinger equation**: on a compact
connected smooth Riemannian manifold without boundary, for `c₀ > 0` and smooth `f`, there exists a
unique smooth `ψ` solving `-Δ_g ψ + c₀ * ψ = f`. -/
theorem existsUnique_smooth_schrodinger {c₀ : ℝ} (hc₀ : 0 < c₀) (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    ∃! ψ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      ∀ x : M, -laplaceBeltrami 𝓘(ℝ, E) ψ x + c₀ * ψ x = f x := by
  -- Build the constant potential `V = c₀` in `L^∞(M)` and forcing `f_Lp` in `L²(M)`.
  have hV_mem : MemLp (fun _ : M ↦ c₀) ∞ (riemannianVolume 𝓘(ℝ, E) M) := memLp_top_const c₀
  let V : Lp ℝ ∞ (riemannianVolume 𝓘(ℝ, E) M) := hV_mem.toLp _
  have hV_ae : ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, E) M, V x = c₀ := hV_mem.coeFn_toLp
  have hV_nonneg : ∀ᵐ x ∂riemannianVolume 𝓘(ℝ, E) M, 0 ≤ V x :=
    hV_ae.mono fun x hx ↦ hx.symm ▸ hc₀.le
  have hμ_univ_pos : 0 < (riemannianVolume 𝓘(ℝ, E) M).real univ := by
    have hne : (univ : Set M).Nonempty := by
      obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
      exact ⟨x₀, mem_univ x₀⟩
    have hpos : 0 < riemannianVolume 𝓘(ℝ, E) M univ :=
      isOpen_univ.measure_pos (riemannianVolume 𝓘(ℝ, E) M) hne
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top (riemannianVolume 𝓘(ℝ, E) M) univ)
  have hV_int_pos : 0 < ∫ x, V x ∂riemannianVolume 𝓘(ℝ, E) M := by
    have heq : ∫ x, V x ∂riemannianVolume 𝓘(ℝ, E) M =
        c₀ * (riemannianVolume 𝓘(ℝ, E) M).real univ := by
      rw [integral_congr_ae hV_ae, integral_const, smul_eq_mul, mul_comm]
    rw [heq]
    exact mul_pos hc₀ hμ_univ_pos
  let f_Lp : Lp ℝ 2 (riemannianVolume 𝓘(ℝ, E) M) :=
    ContinuousMap.toLp 2 (riemannianVolume 𝓘(ℝ, E) M) ℝ ⟨f, map_continuous f⟩
  have hf_Lp_ae : (f_Lp : M → ℝ) =ᵐ[riemannianVolume 𝓘(ℝ, E) M] f :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (riemannianVolume 𝓘(ℝ, E) M) _
  -- Weak `H¹(M)` solution via Lax–Milgram (`TauCeti.Manifold.SobolevH1`).
  obtain ⟨w, hw, -⟩ := SobolevH1.existsUnique_dirichletForm_add_potentialForm_eq hV_nonneg
    hV_int_pos f_Lp
  have hw' : ∀ v : SobolevH1 𝓘(ℝ, E) M,
      SobolevH1.dirichletForm w v + SobolevH1.potentialForm V w v =
        ∫ x, f x * SobolevH1.toLp v x ∂riemannianVolume 𝓘(ℝ, E) M := fun v ↦ by
    rw [hw v]
    refine integral_congr_ae ?_
    filter_upwards [hf_Lp_ae] with x hx
    rw [hx]
  -- Local smooth representatives near every point, glued on compact `M`.
  choose U hUo hpU ψloc hψloc_sm hψloc_ae using
    exists_local_smooth_rep_of_weak_schrodinger hV_ae hw'
  let ψ_glob : M → ℝ := fun x ↦ ψloc x x
  have hglue : ∀ p : M, EqOn ψ_glob (ψloc p) (U p) := fun p x hx ↦ by
    change ψloc x x = ψloc p x
    have hae_x : (SobolevH1.toLp w : M → ℝ) =ᵐ[(riemannianVolume 𝓘(ℝ, E) M).restrict (U x ∩ U p)]
        ψloc x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hψloc_ae x)
    have hae_p : (SobolevH1.toLp w : M → ℝ) =ᵐ[(riemannianVolume 𝓘(ℝ, E) M).restrict (U x ∩ U p)]
        ψloc p :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hψloc_ae p)
    exact Measure.eqOn_open_of_ae_eq (hae_x.symm.trans hae_p) ((hUo x).inter (hUo p))
      ((hψloc_sm x).continuousOn.mono inter_subset_left)
      ((hψloc_sm p).continuousOn.mono inter_subset_right) ⟨hpU x, hx⟩
  have hψ_smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ_glob := fun p ↦
    ((hψloc_sm p).contMDiffAt ((hUo p).mem_nhds (hpU p))).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U p, (hUo p).mem_nhds (hpU p), hglue p⟩)
  let ψ_sm : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨ψ_glob, hψ_smooth⟩
  have hψ_ae_glob : (SobolevH1.toLp w : M → ℝ) =ᵐ[riemannianVolume 𝓘(ℝ, E) M] ψ_glob := by
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo fun x _ ↦ mem_iUnion.mpr ⟨x, hpU x⟩
    have hnull_p : ∀ p : M,
        riemannianVolume 𝓘(ℝ, E) M (U p ∩ {x | SobolevH1.toLp w x ≠ ψ_glob x}) = 0 := fun p ↦ by
      have hae_p : (SobolevH1.toLp w : M → ℝ) =ᵐ[(riemannianVolume 𝓘(ℝ, E) M).restrict (U p)]
          ψ_glob :=
        (hψloc_ae p).trans (Filter.EventuallyEq.symm <|
          (ae_restrict_iff' (hUo p).measurableSet).mpr (Filter.Eventually.of_forall (hglue p)))
      have h0 := ae_iff.1 hae_p
      rwa [Measure.restrict_apply' (hUo p).measurableSet, inter_comm] at h0
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {x : M | SobolevH1.toLp w x ≠ ψ_glob x} ⊆
        ⋃ p ∈ t, (U p ∩ {x | SobolevH1.toLp w x ≠ ψ_glob x}) := by
      intro x hx
      have hxU : x ∈ ⋃ p ∈ t, U p := ht (mem_univ x)
      rcases mem_iUnion₂.mp hxU with ⟨p, hp, hxp⟩
      exact mem_iUnion₂.mpr ⟨p, hp, hxp, hx⟩
    exact measure_mono_null hsub (measure_biUnion_null_iff t.countable_toSet |>.mpr
      fun p _ ↦ hnull_p p)
  have hw_eq : w = SobolevH1.ofSmooth ψ_sm :=
    SobolevH1.toLp_injective (Lp.ext (hψ_ae_glob.trans (SobolevH1.toLp_ofSmooth_ae_eq ψ_sm).symm))
  -- Identify pointwise PDE using `dirichletForm_comm` + `dirichletForm_ofSmooth_right`.
  have hΔ_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (laplaceBeltrami 𝓘(ℝ, E) ψ_glob) :=
    contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hψ_smooth
  let res : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ :=
    ⟨fun x ↦ -laplaceBeltrami 𝓘(ℝ, E) ψ_glob x + c₀ * ψ_glob x - f x,
      (hΔ_sm.neg.add (contMDiff_const.mul hψ_smooth)).sub f.contMDiff⟩
  have hres_int : ∫ x, (res x) ^ 2 ∂riemannianVolume 𝓘(ℝ, E) M = 0 := by
    have htest := hw' (SobolevH1.ofSmooth res)
    rw [hw_eq, SobolevH1.dirichletForm_comm, SobolevH1.dirichletForm_ofSmooth_right,
      SobolevH1.potentialForm_ofSmooth] at htest
    have h1 : ∫ x, SobolevH1.toLp (SobolevH1.ofSmooth res) x *
        -laplaceBeltrami 𝓘(ℝ, E) ψ_sm x ∂riemannianVolume 𝓘(ℝ, E) M =
        ∫ x, -laplaceBeltrami 𝓘(ℝ, E) ψ_glob x * res x ∂riemannianVolume 𝓘(ℝ, E) M := by
      refine integral_congr_ae ?_
      filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq res] with x hx
      rw [hx]; change res x * -laplaceBeltrami 𝓘(ℝ, E) ψ_glob x = _; ring
    have h2 : ∫ x, V x * ψ_sm x * res x ∂riemannianVolume 𝓘(ℝ, E) M =
        ∫ x, c₀ * ψ_glob x * res x ∂riemannianVolume 𝓘(ℝ, E) M := by
      refine integral_congr_ae ?_
      filter_upwards [hV_ae] with x hx
      rw [hx]; rfl
    have h3 : ∫ x, f x * SobolevH1.toLp (SobolevH1.ofSmooth res) x ∂riemannianVolume 𝓘(ℝ, E) M =
        ∫ x, f x * res x ∂riemannianVolume 𝓘(ℝ, E) M := by
      refine integral_congr_ae ?_
      filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq res] with x hx
      rw [hx]
    rw [h1, h2, h3] at htest
    have hi1 : Integrable (fun x ↦ -laplaceBeltrami 𝓘(ℝ, E) ψ_glob x * res x)
        (riemannianVolume 𝓘(ℝ, E) M) :=
      integrableOn_univ.mp
        ((hΔ_sm.continuous.neg.mul (map_continuous res)).continuousOn.integrableOn_compact
          isCompact_univ)
    have hi2 : Integrable (fun x ↦ c₀ * ψ_glob x * res x) (riemannianVolume 𝓘(ℝ, E) M) :=
      integrableOn_univ.mp
        (((continuous_const.mul hψ_smooth.continuous).mul
          (map_continuous res)).continuousOn.integrableOn_compact isCompact_univ)
    have hi3 : Integrable (fun x ↦ f x * res x) (riemannianVolume 𝓘(ℝ, E) M) :=
      integrableOn_univ.mp
        (((map_continuous f).mul (map_continuous res)).continuousOn.integrableOn_compact
          isCompact_univ)
    have hsq : (fun x ↦ (res x) ^ 2) =
        fun x ↦ (-laplaceBeltrami 𝓘(ℝ, E) ψ_glob x * res x + c₀ * ψ_glob x * res x) -
          f x * res x := by
      funext x
      have hrx : res x = -laplaceBeltrami 𝓘(ℝ, E) ψ_glob x + c₀ * ψ_glob x - f x := rfl
      rw [hrx]
      ring
    have hi12 : Integrable (fun x ↦ -laplaceBeltrami 𝓘(ℝ, E) ψ_glob x * res x +
        c₀ * ψ_glob x * res x) (riemannianVolume 𝓘(ℝ, E) M) := hi1.add hi2
    rw [hsq, integral_sub hi12 hi3, integral_add hi1 hi2]
    linarith
  have hres_ae : (fun x ↦ (res x) ^ 2) =ᵐ[riemannianVolume 𝓘(ℝ, E) M] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (res x))
      (integrableOn_univ.mp (((map_continuous res).pow 2).continuousOn.integrableOn_compact
        isCompact_univ))).mp hres_int
  have hres_zero : ∀ x : M, res x = 0 := fun x ↦
    pow_eq_zero_iff two_ne_zero |>.mp
      (congrFun ((((map_continuous res).pow 2).ae_eq_iff_eq
        (riemannianVolume 𝓘(ℝ, E) M) continuous_zero).mp hres_ae) x)
  refine ⟨ψ_sm, fun x ↦ sub_eq_zero.mp (hres_zero x), fun ψ₂ hψ₂ ↦ ?_⟩
  -- Uniqueness via `TauCeti.Manifold.eq_zero_of_laplaceBeltrami_eq_mul`.
  have hdiff : (ψ₂ : M → ℝ) - (ψ_sm : M → ℝ) = 0 := by
    have hf_ne : (fun _ : M ↦ c₀) ≠ 0 := by
      intro h0
      obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
      exact hc₀.ne' (congrFun h0 x₀)
    refine eq_zero_of_laplaceBeltrami_eq_mul (I := 𝓘(ℝ, E)) continuous_const
      (fun _ ↦ hc₀.le) hf_ne ((ψ₂.contMDiff.sub ψ_sm.contMDiff).of_le (by simp)) fun x ↦ ?_
    have hsub_lap : laplaceBeltrami 𝓘(ℝ, E) ((ψ₂ : M → ℝ) - (ψ_sm : M → ℝ)) x =
        laplaceBeltrami 𝓘(ℝ, E) ψ₂ x - laplaceBeltrami 𝓘(ℝ, E) ψ_sm x := by
      have hlin := laplaceBeltrami_add (I := 𝓘(ℝ, E)) (x := x)
        (ψ₂.contMDiff.of_le (by simp)) (ψ_sm.contMDiff.neg.of_le (by simp))
      have hneg := laplaceBeltrami_neg (I := 𝓘(ℝ, E)) (f := (ψ_sm : M → ℝ)) (x := x)
        (ψ_sm.contMDiff.of_le (by simp))
      have hfun : (ψ₂ : M → ℝ) - (ψ_sm : M → ℝ) = (ψ₂ : M → ℝ) + (fun y ↦ -ψ_sm y) := by
        funext y; simp [sub_eq_add_neg]
      rw [hfun, hlin]
      change laplaceBeltrami 𝓘(ℝ, E) ψ₂ x + laplaceBeltrami 𝓘(ℝ, E) (-(ψ_sm : M → ℝ)) x = _
      rw [hneg, ← sub_eq_add_neg]
    have h1 := hψ₂ x
    have h2 : -laplaceBeltrami 𝓘(ℝ, E) ψ_sm x + c₀ * ψ_sm x = f x := sub_eq_zero.mp (hres_zero x)
    rw [hsub_lap]
    simp only [Pi.sub_apply]
    linarith
  ext x
  exact sub_eq_zero.mp (congrFun hdiff x)

end SmoothRiemannian

end ManifoldCoordBridge

/-! ### Section 4: Smooth Solvability of the Linearized Complex Monge–Ampère Operator -/

section KahlerLinearized

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Smooth solvability and uniqueness of the linearized complex Monge–Ampère operator**:
for any smooth Kähler potential `φ ∈ σ.kahlerPotentials`, `lam > 0`, and smooth `f`, there exists
a unique smooth `ψ` satisfying
`Re tr_ℂ(M_{σ_φ}(x)⁻¹ * (2 L_ψ(x))) - lam * ψ(x) = f(x)` for all `x : M`. -/
theorem existsUnique_smooth_linearized_mongeAmpere
    [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n)
    {lam : ℝ} (hlam : 0 < lam)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    let b := Module.finBasisOfFinrankEq ℂ E hn
    ∃! ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      ∀ x : M,
        (((twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x))⁻¹ *
          ((2 : ℂ) • manifoldLeviMatrix b ψ x)).trace).re - lam * ψ x = f x := by
  intro b
  have hσ_φ : (σ.perturbedForm φ).IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  let _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ_φ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ_φ.toContMDiffRiemannianMetric
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞) (F := E)
  let g : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun x ↦ (-2 : ℝ) * f x, contMDiff_const.mul f.contMDiff⟩
  have hiff : ∀ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x : M,
        (((twoFormMatrix b (smoothTwoFormAt (σ.perturbedForm φ) x))⁻¹ *
          ((2 : ℂ) • manifoldLeviMatrix b ψ x)).trace).re - lam * ψ x = f x) ↔
      (∀ x : M, -laplaceBeltrami 𝓘(ℝ, E) ψ x + (2 * lam) * ψ x = g x) := by
    intro ψ
    refine forall_congr' fun x ↦ ?_
    have hlap := laplaceBeltrami_eq_two_trace_inv_mul_two_levi b hσ_φ ψ x
    dsimp only at hlap
    change _ ↔ -laplaceBeltrami 𝓘(ℝ, E) ψ x + (2 * lam) * ψ x = (-2 : ℝ) * f x
    rw [hlap]
    constructor <;> intro h <;> linarith
  obtain ⟨ψ, hψ, huniq⟩ := existsUnique_smooth_schrodinger (E := E) (M := M)
    (c₀ := 2 * lam) (by linarith) g
  exact ⟨ψ, (hiff ψ).mpr hψ, fun ψ₂ hψ₂ ↦ huniq ψ₂ ((hiff ψ₂).mp hψ₂)⟩

end KahlerLinearized

end TauCeti.MongeAmpere

