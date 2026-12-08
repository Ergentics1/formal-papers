/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.DirichletMaxMin.Basic
public import TauCeti.Analysis.PDE.Spectrum.Box

import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Geometric Bounds, Reflection Symmetry, and Radial-Gradient Approximation on `W^{1,2}_0(Ω)`

Geometric spectral theory for the Dirichlet Laplacian on `W^{1,2}_0(Ω)`: sharp slab Poincaré
inequalities, exact ground-state eigenvalues on boxes and rectangles, coordinate reflection
symmetry and odd restriction to half-domains, and simultaneous `W^{1,2}_0(Ω)` and weighted
radial-gradient smooth approximation.

## Main declarations

* `TauCeti.PDE.sharp_slab_poincare_w1p0`, `TauCeti.PDE.sharp_slab_poincare_w1p0_energy`
* `TauCeti.PDE.nonempty_boxDomain_iff`, `TauCeti.PDE.dirichletVariationalEigenvalue_box_one_ge`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_box_one`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_rect_one`
* `TauCeti.PDE.coordReflect`, `TauCeti.PDE.upperHalfOpen`,
  `TauCeti.PDE.dirichletVariationalEigenvalue_le_upperHalfOpen`,
  `TauCeti.PDE.restrictUpperHalf_mem_w1p0`, `TauCeti.PDE.restrictUpperHalfOdd`,
  `TauCeti.PDE.restrictUpperHalfOdd_def`,
  `TauCeti.PDE.dirichletL2Inner_restrictUpperHalfOdd`,
  `TauCeti.PDE.dirichletBilin_restrictUpperHalfOdd`
* `TauCeti.PDE.exists_testFunction_tendsto_w1p0_and_radialGrad`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Bornology Filter Laplacian _root_.MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

private theorem gradient_eq_zero_of_eventuallyEq_const {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {c : ℝ} (h : f =ᶠ[𝓝 x] fun _ ↦ c) : ∇ f x = 0 := by
  simp [gradient, ((hasFDerivAt_const (𝕜 := ℝ) c x).congr_of_eventuallyEq h).fderiv]

/-! ### Sharp Slab Poincaré Inequality and Box First Eigenvalue -/

section SlabAndBox

private def slabSplit {m : ℕ} (i : Fin (m + 1)) :
    ℝ × (Fin m → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm.trans
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ))

private theorem measurePreserving_slabSplit {m : ℕ} (i : Fin (m + 1)) :
    MeasurePreserving (slabSplit i) (volume.prod volume) volume :=
  (PiLp.volume_preserving_toLp (Fin (m + 1))).comp <| by
    simpa [volume_pi] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ (volume : Measure ℝ)) i).symm

private theorem slabSplit_eq_add_smul {m : ℕ} (i : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ) :
    slabSplit i (t, y) =
      WithLp.toLp 2 (i.insertNth (0 : ℝ) y) + t • EuclideanSpace.single i (1 : ℝ) := by
  have hpi : i.insertNth t y = i.insertNth (0 : ℝ) y + t • Pi.single i (1 : ℝ) :=
    funext fun j ↦ by refine Fin.succAboveCases i ?_ ?_ j <;> simp
  simp [slabSplit, hpi]

private def lineIso : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

private theorem sharp_slab_poincare_slice {m : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {i : Fin (m + 1)} {a b : ℝ} (hab : a < b)
    (hslab : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))), x i ∈ Set.Ioo a b)
    (φ : 𝓓(Omega, ℝ)) (y : Fin m → ℝ) :
    (Real.pi / (b - a)) ^ 2 * ∫ t : ℝ, (φ (slabSplit i (t, y))) ^ 2 ≤
      ∫ t : ℝ, (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (slabSplit i (t, y)) i) ^ 2 := by
  let p₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let sliceMap : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun s ↦ slabSplit i (s 0, y)
  have hslice_eq : sliceMap = fun s ↦
      WithLp.toLp 2 (i.insertNth (0 : ℝ) y) + p₀ s • EuclideanSpace.single i (1 : ℝ) :=
    funext fun s ↦ slabSplit_eq_add_smul i y (s 0)
  have hslice_smooth : ContDiff ℝ (⊤ : ℕ∞) sliceMap := by rw [hslice_eq]; fun_prop
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun s ↦ φ (sliceMap s)
  have hg_ts : tsupport g ⊆ (intervalDomain a b : Set (EuclideanSpace ℝ (Fin 1))) := fun s hs ↦ by
    simpa [sliceMap, slabSplit] using hslab (sliceMap s)
      (φ.tsupport_subset (tsupport_comp_subset_preimage (φ : _ → ℝ) hslice_smooth.continuous hs))
  have hg_cpt : HasCompactSupport g :=
    HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) (max |a| |b|))
      fun s hs ↦ image_eq_zero_of_notMem_tsupport fun hts ↦ hs <| by
        have hmem := mem_intervalDomain.1 (hg_ts hts)
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
          Real.sqrt_sq (abs_nonneg _)]
        exact abs_le.2 ⟨by linarith [hmem.1, neg_le_abs a, le_max_left |a| |b|],
          by linarith [hmem.2, le_abs_self b, le_max_right |a| |b|]⟩
  let ψ : 𝓓(intervalDomain a b, ℝ) := ⟨g, φ.contDiff.comp hslice_smooth, hg_cpt, hg_ts⟩
  let w : W1p0 volume (intervalDomain a b) 2 :=
    ⟨W1p.ofTestFunctionₗ volume (intervalDomain a b) 2 ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
  have h1d := (isGreatest_mul_norm_value_sq_le_energyFormH1_intervalDomain hab).1 w
  rw [← dirichletEnergy_eq_energyFormH1, dirichletEnergy_eq_setIntegral,
    ← W1p.integral_value_sq_eq_norm_value_sq] at h1d
  have hmp1 : MeasurePreserving lineIso volume volume :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).measurePreserving_repr
  have hline0 (t : ℝ) : lineIso t 0 = t := OrthonormalBasis.singleton_repr (ι := Fin 1) t 0
  have hw_val : ∫ s in (intervalDomain a b : Set _),
      (W1p.value (w : W1p volume (intervalDomain a b) 2) s) ^ 2 =
      ∫ t : ℝ, (φ (slabSplit i (t, y))) ^ 2 := by
    have h1 : ∫ s in (intervalDomain a b : Set _),
        (W1p.value (w : W1p volume (intervalDomain a b) 2) s) ^ 2 =
        ∫ s in (intervalDomain a b : Set _), (g s) ^ 2 :=
      integral_congr_ae <| (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ).mono
        fun _ hs ↦ by dsimp only [w]; rw [hs]; rfl
    rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
        rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hs (hg_ts h))]; simp,
      ← hmp1.integral_comp lineIso.toHomeomorph.measurableEmbedding (fun s ↦ (g s) ^ 2)]
    simp only [g, sliceMap, hline0]
  have hg_grad (s : EuclideanSpace ℝ (Fin 1)) :
      ‖∇ g s‖ ^ 2 = (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (sliceMap s) i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    have hfd_slice :
        HasFDerivAt sliceMap (p₀.smulRight (EuclideanSpace.single i (1 : ℝ))) s := by
      rw [hslice_eq]; simpa using ((p₀.hasFDerivAt (x := s)).smul_const
        (EuclideanSpace.single i (1 : ℝ))).const_add (WithLp.toLp 2 (i.insertNth (0 : ℝ) y))
    have hfd_g := (φ.contDiff.differentiable (by simp) (sliceMap s)).hasFDerivAt.comp s hfd_slice
    have hcomp : ∇ g s 0 = ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (sliceMap s) i := by
      calc ∇ g s 0 = fderiv ℝ g s (EuclideanSpace.single (0 : Fin 1) 1) := by
            rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp
        _ = ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (sliceMap s) i := by
            change fderiv ℝ ((φ : _ → ℝ) ∘ sliceMap) s (EuclideanSpace.single (0 : Fin 1) 1) = _
            rw [hfd_g.fderiv]; simp [p₀, ← inner_gradient_left, EuclideanSpace.inner_single_right]
    rw [hcomp, Real.norm_eq_abs, sq_abs]
  have hw_grad : ∫ s in (intervalDomain a b : Set _),
      ‖W1p.gradient (w : W1p volume (intervalDomain a b) 2) s‖ ^ 2 =
      ∫ t : ℝ, (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (slabSplit i (t, y)) i) ^ 2 := by
    have h1 : ∫ s in (intervalDomain a b : Set _),
        ‖W1p.gradient (w : W1p volume (intervalDomain a b) 2) s‖ ^ 2 =
        ∫ s in (intervalDomain a b : Set _), ‖∇ g s‖ ^ 2 :=
      integral_congr_ae <| (gradientTestFunctionLp_apply_ae (mu := volume)
        (Omega := intervalDomain a b) 2 ψ).mono fun _ hs ↦ by
          simp [w, W1p.gradient_ofTestFunctionₗ, hs, ψ]
    rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
        rw [gradient_eq_zero_of_eventuallyEq_const (notMem_tsupport_iff_eventuallyEq.1
          (fun h ↦ hs (hg_ts h)))]; simp,
      ← hmp1.integral_comp lineIso.toHomeomorph.measurableEmbedding (fun s ↦ ‖∇ g s‖ ^ 2)]
    simp only [hg_grad, sliceMap, hline0]
  rw [hw_val, hw_grad] at h1d; exact h1d

private theorem sharp_slab_poincare_testFunction {m : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {i : Fin (m + 1)} {a b : ℝ} (hab : a < b)
    (hslab : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin (m + 1)))), x i ∈ Set.Ioo a b)
    (φ : 𝓓(Omega, ℝ)) :
    (Real.pi / (b - a)) ^ 2 * ∫ x, (φ x) ^ 2 ≤
      ∫ x, (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x i) ^ 2 := by
  have hphi_int : Integrable (fun x ↦ (φ x) ^ 2) volume :=
    (φ.contDiff.continuous.pow 2).integrable_of_hasCompactSupport
      (φ.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (zero_pow two_ne_zero))
  have hgrad_phi_int : Integrable (fun x ↦
      (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x i) ^ 2) volume :=
    (((EuclideanSpace.proj i).continuous.comp
      (φ.contDiff.continuous_gradient (by simp))).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro φ.hasCompactSupport.isCompact fun x hx ↦ by
        dsimp only [Pi.pow_apply, Function.comp_apply]
        rw [gradient_eq_zero_of_eventuallyEq_const (notMem_tsupport_iff_eventuallyEq.1 hx)]; simp)
  have hmp := measurePreserving_slabSplit i
  have h1 : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ (φ (slabSplit i p)) ^ 2)
      (volume.prod volume) := hmp.integrable_comp_of_integrable hphi_int
  have h2 : Integrable (fun p : ℝ × (Fin m → ℝ) ↦
      (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (slabSplit i p) i) ^ 2)
      (volume.prod volume) := hmp.integrable_comp_of_integrable hgrad_phi_int
  rw [← hmp.integral_comp' (g := fun x ↦ (φ x) ^ 2), integral_prod_symm _ h1,
    ← hmp.integral_comp' (g := fun x ↦ (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x i) ^ 2),
    integral_prod_symm _ h2, ← integral_const_mul]
  exact integral_mono (h1.integral_prod_right.const_mul _) h2.integral_prod_right
    (sharp_slab_poincare_slice hab hslab φ)

/-- **Sharp slab Poincaré inequality on `W^{1,2}_0(Ω)`**: if `Ω` lies inside `{x | a < x i < b}`,
then `(π / (b - a))² ∫_Ω u² ≤ ∫_Ω (∂_i u)²` for every `u ∈ W^{1,2}_0(Ω)`. -/
theorem sharp_slab_poincare_w1p0 {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {i : Fin d} {a b : ℝ} (hab : a < b)
    (hslab : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))), x i ∈ Set.Ioo a b)
    (u : W1p0 volume Omega 2) :
    (Real.pi / (b - a)) ^ 2 * dirichletL2NormSq u ≤
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        (W1p.gradient (u : W1p volume Omega 2) x i) ^ 2 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ m =>
    let proj_i : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := EuclideanSpace.proj i
    let μΩ : Measure (EuclideanSpace ℝ (Fin (m + 1))) := volume.restrict Omega
    let gradCoordL : W1p volume Omega 2 →L[ℝ] Lp ℝ 2 μΩ :=
      (proj_i.compLpL (2 : ℝ≥0∞) μΩ).comp (W1p.gradientL (mu := volume) (Omega := Omega) (p := 2))
    have hgradCoord_sq (v : W1p volume Omega 2) :
        ‖gradCoordL v‖ ^ 2 = ∫ x in (Omega : Set _), (W1p.gradient v x i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae <|
        (proj_i.coeFn_compLpL (p := 2) (μ := μΩ) (W1p.gradient v)).mono fun _ hx ↦ by
          dsimp only [gradCoordL, ContinuousLinearMap.comp_apply]
          rw [W1p.gradientL_apply, hx]; simp [proj_i, sq]
    have hclosed : IsClosed {v : W1p volume Omega 2 |
        (Real.pi / (b - a)) ^ 2 * ‖W1p.valueL v‖ ^ 2 ≤ ‖gradCoordL v‖ ^ 2} :=
      isClosed_le (continuous_const.mul (W1p.valueL.continuous.norm.pow 2))
        (gradCoordL.continuous.norm.pow 2)
    have hmem := w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) u.2
    · rw [mem_ofPred_eq, W1p.valueL_apply, hgradCoord_sq, ← dirichletL2NormSq_def] at hmem
      exact hmem
    have hval_eq : ∫ x in (Omega : Set _),
        (W1p.value (W1p.ofTestFunctionₗ volume Omega 2 φ) x) ^ 2 = ∫ x, (φ x) ^ 2 :=
      (integral_congr_ae <| (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ).mono
        fun _ hx ↦ by rw [hx]).trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (φ.tsupport_subset h))]; simp)
    have hgrad_eq : ∫ x in (Omega : Set _),
        (W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 φ) x i) ^ 2 =
        ∫ x, (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x i) ^ 2 :=
      (integral_congr_ae <|
        (gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 φ).mono
        fun _ hx ↦ by simp [W1p.gradient_ofTestFunctionₗ, hx]).trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          rw [gradient_eq_zero_of_eventuallyEq_const (notMem_tsupport_iff_eventuallyEq.1
            (fun h ↦ hx (φ.tsupport_subset h)))]; simp)
    rw [mem_ofPred_eq, W1p.valueL_apply, hgradCoord_sq, ← W1p.integral_value_sq_eq_norm_value_sq,
      hval_eq, hgrad_eq]
    exact sharp_slab_poincare_testFunction hab hslab φ

private theorem sq_coord_le_norm_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (v i) ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [Real.norm_eq_abs, sq_abs] using
    Finset.single_le_sum (f := fun j : Fin d ↦ (v j) ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)

private theorem integrable_norm_gradient_sq {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (u : W1p volume Omega 2) :
    Integrable (fun x ↦ ‖W1p.gradient u x‖ ^ 2)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp (W1p.gradient u)).aestronglyMeasurable).1
    (Lp.memLp (W1p.gradient u))

private theorem integrable_grad_coord_sq {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (u : W1p0 volume Omega 2) (i : Fin d) :
    Integrable (fun x ↦ (W1p.gradient (u : W1p volume Omega 2) x i) ^ 2)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
  (integrable_norm_gradient_sq _).mono'
    (((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable _)).pow 2)
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact sq_coord_le_norm_sq _ i)

/-- Corollary of `sharp_slab_poincare_w1p0`: `(π / (b - a))² ‖u‖²_{L²} ≤ ‖∇u‖²_{L²}` on a slab. -/
theorem sharp_slab_poincare_w1p0_energy {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {i : Fin d} {a b : ℝ} (hab : a < b)
    (hslab : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))), x i ∈ Set.Ioo a b)
    (u : W1p0 volume Omega 2) :
    (Real.pi / (b - a)) ^ 2 * dirichletL2NormSq u ≤ dirichletEnergy u := by
  refine (sharp_slab_poincare_w1p0 hab hslab u).trans ?_
  rw [dirichletEnergy_eq_setIntegral]
  exact integral_mono (integrable_grad_coord_sq u i) (integrable_norm_gradient_sq _)
    fun _ ↦ sq_coord_le_norm_sq _ i

/-- `boxDomain a b` is nonempty iff `a i < b i` for every coordinate `i`. -/
theorem nonempty_boxDomain_iff {d : ℕ} {a b : Fin d → ℝ} :
    (boxDomain a b : Set (EuclideanSpace ℝ (Fin d))).Nonempty ↔ ∀ i, a i < b i :=
  ⟨fun ⟨_, hx⟩ i ↦ (mem_boxDomain.1 hx i).1.trans (mem_boxDomain.1 hx i).2, fun h ↦
    ⟨WithLp.toLp 2 fun i ↦ (a i + b i) / 2, mem_boxDomain.2 fun i ↦
      ⟨by dsimp; linarith [h i], by dsimp; linarith [h i]⟩⟩⟩

/-- Lower bound for the first variational Dirichlet eigenvalue on a `d`-dimensional box. -/
theorem dirichletVariationalEigenvalue_box_one_ge {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) :
    ∑ i : Fin d, (Real.pi / (b i - a i)) ^ 2 ≤
      dirichletVariationalEigenvalue (boxDomain a b) 1 := by
  refine le_dirichletVariationalEigenvalue_one (nonempty_boxDomain_iff.2 hab) fun u hu ↦ ?_
  rw [dirichletRayleighQuotient_def, le_div_iff₀ (dirichletL2NormSq_pos_iff.2 hu), Finset.sum_mul]
  refine (Finset.sum_le_sum fun i _ ↦
    sharp_slab_poincare_w1p0 (hab i) (fun x hx ↦ mem_boxDomain.1 hx i) u).trans_eq ?_
  rw [← integral_finsetSum Finset.univ fun i _ ↦ integrable_grad_coord_sq u i,
    dirichletEnergy_eq_setIntegral]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs])

private theorem contDiff_prod_sin {d : ℕ} (a b : Fin d → ℝ) :
    ContDiff ℝ (2 : ℕ∞) (fun z : EuclideanSpace ℝ (Fin d) ↦
      ∏ i : Fin d, Real.sin (Real.pi * (z i - a i) / (b i - a i))) :=
  contDiff_prod fun i _ ↦ Real.contDiff_sin.comp
    ((contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.sub contDiff_const)).div_const
      _)

private theorem laplacian_prod_sin {d : ℕ} (a b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun z : EuclideanSpace ℝ (Fin d) ↦
        ∏ i : Fin d, Real.sin (Real.pi * (z i - a i) / (b i - a i))) x =
      -(∑ i : Fin d, (Real.pi / (b i - a i)) ^ 2) *
        ∏ i : Fin d, Real.sin (Real.pi * (x i - a i) / (b i - a i)) := by
  let s : Fin d → ℝ → ℝ := fun i t ↦ Real.sin (Real.pi * (t - a i) / (b i - a i))
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∏ i : Fin d, s i (z i)
  have hwc : ContDiff ℝ (2 : ℕ∞) w := contDiff_prod_sin a b
  rw [laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ)
    ((hwc.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x),
    neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let c : ℝ := Real.pi / (b i - a i)
  have hs1 (t : ℝ) : HasDerivAt (s i) (c * Real.cos (c * (t - a i))) t := by
    have hsin := (show HasDerivAt (fun r ↦ Real.pi * (r - a i) / (b i - a i)) c t by
      simpa [c, mul_div_assoc] using
        (((hasDerivAt_id' t).sub_const (a i)).const_mul Real.pi).div_const (b i - a i)).sin
    simpa [s, c, mul_div_right_comm, mul_comm] using hsin
  have hs2 (t : ℝ) : HasDerivAt (fun r ↦ c * Real.cos (c * (r - a i))) (-(c ^ 2) * s i t) t := by
    simpa [s, c, mul_div_right_comm, sq, mul_assoc, mul_left_comm, mul_comm] using
      (((hasDerivAt_id' t).sub_const (a i)).const_mul c).cos.const_mul c
  have hline (y : EuclideanSpace ℝ (Fin d)) :
      HasDerivAt (fun t : ℝ ↦ y + (t - y i) • EuclideanSpace.basisFun (Fin d) ℝ i)
        (EuclideanSpace.basisFun (Fin d) ℝ i) (y i) := by
    simpa using (((hasDerivAt_id' (y i)).sub_const (y i)).smul_const
      (EuclideanSpace.basisFun (Fin d) ℝ i)).const_add y
  have hprod_line (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
      ∏ j ∈ Finset.univ.erase i, s j ((y + (t - y i) • EuclideanSpace.basisFun (Fin d) ℝ i) j) =
        ∏ j ∈ Finset.univ.erase i, s j (y j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      simp [EuclideanSpace.basisFun_apply, (Finset.mem_erase.1 hj).1]
  have hfd1 (y : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ w y (EuclideanSpace.basisFun (Fin d) ℝ i) =
        (∏ j ∈ Finset.univ.erase i, s j (y j)) * (c * Real.cos (c * (y i - a i))) := by
    have hval : y + (y i - y i) • EuclideanSpace.basisFun (Fin d) ℝ i = y := by simp
    have hcomp := (hval.symm ▸ (hwc.differentiable (by norm_num) y).hasFDerivAt).comp_hasDerivAt
      (y i) (hline y)
    rw [hval, show (w ∘ fun t : ℝ ↦ y + (t - y i) • EuclideanSpace.basisFun (Fin d) ℝ i) =
        fun t ↦ (∏ j ∈ Finset.univ.erase i, s j (y j)) * s i t from funext fun t ↦ by
      dsimp only [Function.comp_apply, w]
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ s j _) (Finset.mem_univ i), mul_comm,
        hprod_line]; simp [EuclideanSpace.basisFun_apply]] at hcomp
    exact hcomp.unique ((hs1 (y i)).const_mul _)
  have hdiff1 : DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ w y (EuclideanSpace.basisFun (Fin d) ℝ i)) x :=
    ((hwc.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).clm_apply
      (differentiableAt_const _)
  have hvalx : x + (x i - x i) • EuclideanSpace.basisFun (Fin d) ℝ i = x := by simp
  have hcomp2 := (hvalx.symm ▸ hdiff1.hasFDerivAt).comp_hasDerivAt (x i) (hline x)
  rw [hvalx, show ((fun y ↦ fderiv ℝ w y (EuclideanSpace.basisFun (Fin d) ℝ i)) ∘
        fun t : ℝ ↦ x + (t - x i) • EuclideanSpace.basisFun (Fin d) ℝ i) =
      fun t ↦ (∏ j ∈ Finset.univ.erase i, s j (x j)) * (c * Real.cos (c * (t - a i))) from
    funext fun t ↦ by
      dsimp only [Function.comp_apply]; rw [hfd1, hprod_line]
      simp [EuclideanSpace.basisFun_apply]] at hcomp2
  rw [hcomp2.unique ((hs2 (x i)).const_mul _)]
  have hprod : (∏ j ∈ Finset.univ.erase i, s j (x j)) * s i (x i) = w x := by
    dsimp only [w]
    rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun j ↦ s j (x j)) (Finset.mem_univ i)]
  change _ = -(c ^ 2 * w x); rw [← hprod]; ring

/-- **Exact first variational Dirichlet eigenvalue on a `d`-dimensional box**:
`λ₁(∏ᵢ (aᵢ, bᵢ)) = ∑ᵢ (π / (bᵢ - aᵢ))²`. -/
theorem dirichletVariationalEigenvalue_box_one {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) :
    dirichletVariationalEigenvalue (boxDomain a b) 1 =
      ∑ i : Fin d, (Real.pi / (b i - a i)) ^ 2 := by
  refine le_antisymm ?_ (dirichletVariationalEigenvalue_box_one_ge hab)
  let s : Fin d → ℝ → ℝ := fun i t ↦ Real.sin (Real.pi * (t - a i) / (b i - a i))
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∏ i : Fin d, s i (x i)
  have hwc : ContDiff ℝ (2 : ℕ∞) w := contDiff_prod_sin a b
  have hbd : IsBounded (boxDomain a b : Set (EuclideanSpace ℝ (Fin d))) :=
    isBounded_boxDomain a b
  have hclos : closure (boxDomain a b : Set (EuclideanSpace ℝ (Fin d))) ⊆
      {x | ∀ i, x i ∈ Set.Icc (a i) (b i)} :=
    closure_boxDomain_subset a b
  have hw0 : ∀ x ∈ frontier (boxDomain a b : Set (EuclideanSpace ℝ (Fin d))), w x = 0 :=
    fun x hx ↦ by
      have hxcl := hclos hx.1
      have hxnot : ¬ ∀ i, x i ∈ Set.Ioo (a i) (b i) :=
        fun h ↦ hx.2 ((boxDomain a b).isOpen.interior_eq.symm ▸ mem_boxDomain.2 h)
      push Not at hxnot; obtain ⟨i, hi⟩ := hxnot
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rcases (hxcl i).1.eq_or_lt with h1 | h1
      · simp [s, ← h1]
      · have h2 : x i = b i := (hxcl i).2.eq_or_lt.resolve_right fun hlt ↦ hi ⟨h1, hlt⟩
        dsimp only [s]; rw [h2, mul_div_cancel_right₀ _ (sub_pos.2 (hab i)).ne', Real.sin_pi]
  obtain ⟨u, huw, heq⟩ := exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq (mu := volume)
    hbd hwc.contDiffOn hwc.continuous.continuousOn hw0 (fun x _ ↦ laplacian_prod_sin a b x)
  have hu0 : u ≠ 0 := fun h0 ↦ by
    have hval0 : W1p.value (u : W1p volume (boxDomain a b) 2) = 0 := by
      rw [← W1p0.valueL_apply, h0, map_zero]
    have heq0 := Measure.eqOn_open_of_ae_eq (μ := volume)
      (huw.symm.trans (hval0 ▸ Lp.coeFn_zero ℝ 2 _)) (boxDomain a b).isOpen
      hwc.continuous.continuousOn continuousOn_const
    let mid : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ (a i + b i) / 2
    have h1 : w mid = 1 := Finset.prod_eq_one fun i _ ↦ by
      have hba : b i - a i ≠ 0 := (sub_pos.2 (hab i)).ne'
      dsimp only [s, mid]
      rw [show Real.pi * ((a i + b i) / 2 - a i) / (b i - a i) = Real.pi / 2 by field_simp; ring,
        Real.sin_pi_div_two]
    have hwmid : w mid = (0 : ℝ) := heq0 (mem_boxDomain.2 fun i ↦
      ⟨by dsimp [mid]; linarith [hab i], by dsimp [mid]; linarith [hab i]⟩)
    exact one_ne_zero (h1.symm.trans hwmid)
  exact (dirichletVariationalEigenvalue_one_le hu0).trans_eq <| by
    rw [dirichletRayleighQuotient_def, dirichletEnergy_eq_energyFormH1, heq u,
      ← dirichletL2Inner_def, dirichletL2Inner_self,
      mul_div_cancel_right₀ _ (dirichletL2NormSq_pos_iff.2 hu0).ne']

/-- **Exact first variational Dirichlet eigenvalue on a 2D rectangle** `(a₀, b₀) × (a₁, b₁)`. -/
theorem dirichletVariationalEigenvalue_rect_one {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) :
    dirichletVariationalEigenvalue (boxDomain ![a₀, a₁] ![b₀, b₁]) 1 =
      (Real.pi / (b₀ - a₀)) ^ 2 + (Real.pi / (b₁ - a₁)) ^ 2 := by
  have hab : ∀ i : Fin 2, (![a₀, a₁] i) < (![b₀, b₁] i) := fun i ↦ by fin_cases i <;> simpa
  rw [dirichletVariationalEigenvalue_box_one hab, Fin.sum_univ_two]; rfl

end SlabAndBox

/-! ### Reflection Symmetry and Odd-Restriction to Half-Domains -/

section ReflectionSymmetry

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}

/-- Isometric coordinate reflection on `EuclideanSpace ℝ (Fin d)` negating coordinate `i`. -/
def coordReflect (i : Fin d) : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ WithLp.toLp 2 fun j ↦ if j = i then -x j else x j
  have hnorm (x : EuclideanSpace ℝ (Fin d)) : ‖f x‖ ≤ ‖x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact le_of_eq (Finset.sum_congr rfl fun j _ ↦ by dsimp [f]; split_ifs <;> simp)
  LinearIsometryEquiv.ofBounds
    { toFun := f, invFun := f
      map_add' := fun _ _ ↦ by ext j; dsimp [f]; split_ifs <;> simp [add_comm]
      map_smul' := fun _ _ ↦ by ext j; dsimp [f]; split_ifs <;> simp
      left_inv := fun _ ↦ by ext j; dsimp [f]; split_ifs <;> simp
      right_inv := fun _ ↦ by ext j; dsimp [f]; split_ifs <;> simp } hnorm hnorm

@[simp, grind =]
theorem coordReflect_apply (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    coordReflect i x j = if j = i then -x j else x j := by rfl

@[simp] theorem coordReflect_symm (i : Fin d) : (coordReflect i).symm = coordReflect i := by rfl

theorem coordReflect_involutive (i : Fin d) : Function.Involutive (coordReflect i) := fun _ ↦ by
  ext j; simp only [coordReflect_apply]; split_ifs <;> simp

@[simp] theorem coordReflect_coordReflect (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordReflect i (coordReflect i x) = x := coordReflect_involutive i x

/-- The open half-domain `{x ∈ Ω | 0 < x i}`. -/
def upperHalfOpen (i : Fin d) (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨{x ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))) | 0 < x i},
    Omega.isOpen.inter (isOpen_lt continuous_const (EuclideanSpace.proj i).continuous)⟩

@[simp, grind =]
theorem mem_upperHalfOpen {i : Fin d} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ upperHalfOpen i Omega ↔ x ∈ Omega ∧ 0 < x i := by rfl

/-- `upperHalfOpen i Ω ≤ Ω`. -/
theorem upperHalfOpen_le (i : Fin d) (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    upperHalfOpen i Omega ≤ Omega := fun _ hx ↦ hx.1

/-- Variational Dirichlet eigenvalues on `Ω` are bounded above by those on `upperHalfOpen i Ω`. -/
theorem dirichletVariationalEigenvalue_le_upperHalfOpen (i : Fin d)
    (hpos : (upperHalfOpen i Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) (n : ℕ) :
    dirichletVariationalEigenvalue Omega n ≤
      dirichletVariationalEigenvalue (upperHalfOpen i Omega) n :=
  dirichletVariationalEigenvalue_anti_domain (upperHalfOpen_le i Omega) hpos n

private theorem compReflect_eq_neg_of_odd {i : Fin d}
    (hsym : (Omega : Set (EuclideanSpace ℝ (Fin d))) = coordReflect i ⁻¹' Omega)
    {u : W1p0 volume Omega 2}
    (hodd : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (u : W1p volume Omega 2) (coordReflect i x) =
        -W1p.value (u : W1p volume Omega 2) x) :
    W1p.compAffineIsometryEquivL (coordReflect i).toAffineIsometryEquiv hsym
      (u : W1p volume Omega 2) = -(u : W1p volume Omega 2) :=
  W1p.ext_value (Lp.ext <| by
    filter_upwards [W1p.value_compAffineIsometryEquivL_ae (coordReflect i).toAffineIsometryEquiv
      hsym (u : W1p volume Omega 2), W1p.value_neg_ae (u : W1p volume Omega 2), hodd] with
      x h1 h2 h3
    rw [h1, h2, Pi.neg_apply]; exact h3)

/-- Restricting an odd `u ∈ W^{1,2}_0(Ω)` on a reflection-symmetric open set `Ω` to
`upperHalfOpen i Ω` lands in `W^{1,2}_0(upperHalfOpen i Ω)`. -/
theorem restrictUpperHalf_mem_w1p0 {i : Fin d}
    (hsym : (Omega : Set (EuclideanSpace ℝ (Fin d))) = coordReflect i ⁻¹' Omega)
    {u : W1p0 volume Omega 2}
    (hodd : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (u : W1p volume Omega 2) (coordReflect i x) =
        -W1p.value (u : W1p volume Omega 2) x) :
    W1p.restrictL (upperHalfOpen_le i Omega) (u : W1p volume Omega 2) ∈
      w1p0Submodule volume (upperHalfOpen i Omega) 2 := by
  let R := (coordReflect i).toAffineIsometryEquiv
  let A : W1p volume Omega 2 →L[ℝ] W1p volume Omega 2 :=
    (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ - W1p.compAffineIsometryEquivL R hsym)
  have hAu : A (u : W1p volume Omega 2) = (u : W1p volume Omega 2) := by
    simp only [A, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
      ContinuousLinearMap.id_apply, R, compReflect_eq_neg_of_odd hsym hodd, sub_neg_eq_add]
    rw [← two_smul ℝ, smul_smul]; norm_num
  have hclosed : IsClosed {v : W1p volume Omega 2 |
      W1p.restrictL (upperHalfOpen_le i Omega) (A v) ∈
        w1p0Submodule volume (upperHalfOpen i Omega) 2} :=
    (w1p0Submodule volume (upperHalfOpen i Omega) 2).isClosed.preimage
      ((W1p.restrictL (upperHalfOpen_le i Omega)).comp A).continuous
  have hmem := w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) u.2
  · rw [mem_ofPred_eq, hAu] at hmem; exact hmem
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 / 2 : ℝ) * (φ x - φ (coordReflect i x))
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    contDiff_const.mul (φ.contDiff.sub (φ.contDiff.comp (coordReflect i).contDiff))
  have hψ_cpt : HasCompactSupport ψ :=
    (φ.hasCompactSupport.sub (φ.hasCompactSupport.comp_homeomorph
      (coordReflect i).toHomeomorph)).comp_left (mul_zero _)
  have hψ_ts : tsupport ψ ⊆ (Omega : Set (EuclideanSpace ℝ (Fin d))) :=
    (tsupport_mul_subset_right.trans (tsupport_sub _ _)).trans
      (union_subset φ.tsupport_subset <|
        (tsupport_comp_subset_preimage (φ : _ → ℝ) (coordReflect i).continuous).trans
          (hsym ▸ preimage_mono φ.tsupport_subset))
  have hAφ_val :
      W1p.value (A (W1p.ofTestFunctionₗ volume Omega 2 φ)) =ᵐ[volume.restrict Omega] ψ := by
    have hmp :
        MeasurePreserving (coordReflect i) (volume.restrict Omega) (volume.restrict Omega) := by
      simpa only [← hsym] using
        (coordReflect i).measurePreserving.restrict_preimage Omega.isOpen.measurableSet
    filter_upwards [W1p.value_smul_ae (1 / 2 : ℝ) (W1p.ofTestFunctionₗ volume Omega 2 φ -
        W1p.compAffineIsometryEquivL R hsym (W1p.ofTestFunctionₗ volume Omega 2 φ)),
      W1p.value_sub_ae (W1p.ofTestFunctionₗ volume Omega 2 φ)
        (W1p.compAffineIsometryEquivL R hsym (W1p.ofTestFunctionₗ volume Omega 2 φ)),
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ,
      W1p.value_compAffineIsometryEquivL_ae R hsym (W1p.ofTestFunctionₗ volume Omega 2 φ),
      hmp.quasiMeasurePreserving.ae (W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) φ)]
      with _ h1 h2 h3 h4 h5
    simp only [A, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
      ContinuousLinearMap.id_apply, h1, h2, h3, h4, smul_eq_mul,
      ψ, R, LinearIsometryEquiv.coe_toAffineIsometryEquiv, h5]
  obtain ⟨M, hM⟩ := hψ_cpt.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  let U : Opens (EuclideanSpace ℝ (Fin d)) :=
    upperHalfOpen i Omega ⊓ ⟨Metric.ball 0 (M + 1), Metric.isOpen_ball⟩
  have hU_le_upper : U ≤ upperHalfOpen i Omega := inf_le_left
  have hU_le_Omega : U ≤ Omega := hU_le_upper.trans (upperHalfOpen_le i Omega)
  have hψ_fr : ∀ x ∈ frontier (U : Set (EuclideanSpace ℝ (Fin d))), ψ x = 0 := fun x hx ↦ by
    by_cases hxts : x ∈ tsupport ψ
    · have hxle : x i ≤ 0 := by
        by_contra hlt; push Not at hlt
        exact hx.2 (U.isOpen.interior_eq.symm ▸
          ⟨⟨hψ_ts hxts, hlt⟩, Metric.ball_subset_ball (by linarith) (hM hxts)⟩)
      have hxge : 0 ≤ x i :=
        closure_minimal (fun y (hy : y ∈ (U : Set (EuclideanSpace ℝ (Fin d)))) ↦ hy.1.2.le)
          (isClosed_le continuous_const (EuclideanSpace.proj i).continuous) hx.1
      have hfix : coordReflect i x = x := by
        ext j; simp only [coordReflect_apply]
        split_ifs with h
        · rw [h, le_antisymm hxle hxge, neg_zero]
        · rfl
      dsimp only [ψ]; rw [hfix, sub_self, mul_zero]
    · exact image_eq_zero_of_notMem_tsupport hxts
  have hU_val : W1p.value (W1p.restrictL hU_le_Omega (A (W1p.ofTestFunctionₗ volume Omega 2 φ)))
      =ᵐ[volume.restrict U] ψ :=
    (W1p.value_restrictL_ae hU_le_Omega _).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hU_le_Omega) hAφ_val)
  have hmemU := W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp)
    (Metric.isBounded_ball.subset fun y (hy : y ∈ (U : Set (EuclideanSpace ℝ (Fin d)))) ↦ hy.2)
    hψ_smooth.continuous.continuousOn hψ_fr hU_val
  have heq_ext :
      W1p.restrictL (upperHalfOpen_le i Omega) (A (W1p.ofTestFunctionₗ volume Omega 2 φ)) =
        (W1p0.extendByZeroL hU_le_upper ⟨_, hmemU⟩ : W1p volume (upperHalfOpen i Omega) 2) := by
    refine W1p.ext_value (Lp.ext ?_)
    have hval1 := (W1p.value_restrictL_ae (upperHalfOpen_le i Omega) _).trans
      (ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.2 (upperHalfOpen_le i Omega)) hAφ_val)
    have hval2 : W1p.value (W1p0.extendByZeroL (mu := volume) (p := 2) hU_le_upper ⟨_, hmemU⟩ :
        W1p volume (upperHalfOpen i Omega) 2) =ᵐ[volume.restrict (upperHalfOpen i Omega)]
        Set.indicator (U : Set _)
          (W1p.value
            (W1p.restrictL hU_le_Omega (A (W1p.ofTestFunctionₗ volume Omega 2 φ)))) := by
      rw [W1p0.value_extendByZeroL]
      exact coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet
        (SetLike.coe_subset_coe.2 hU_le_upper) _
    filter_upwards [hval1, hval2,
      ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 hU_val),
      ae_restrict_mem (upperHalfOpen i Omega).isOpen.measurableSet] with x hx1 hx2 hxU hxup
    refine (hx1.trans ?_).trans hx2.symm
    by_cases hmemx : x ∈ (U : Set _)
    · rw [Set.indicator_of_mem hmemx, hxU hmemx]
    · rw [Set.indicator_of_notMem hmemx]
      exact image_eq_zero_of_notMem_tsupport fun hts ↦
        hmemx ⟨hxup, Metric.ball_subset_ball (by linarith) (hM hts)⟩
  rw [mem_ofPred_eq, heq_ext]; exact (W1p0.extendByZeroL hU_le_upper ⟨_, hmemU⟩).2

/-- The scaled restriction `√2 • u|_{Ω⁺}` of an odd `u ∈ W^{1,2}_0(Ω)` on a reflection-symmetric
open set `Ω` to `upperHalfOpen i Ω`. -/
def restrictUpperHalfOdd {i : Fin d}
    (hsym : (Omega : Set (EuclideanSpace ℝ (Fin d))) = coordReflect i ⁻¹' Omega)
    (u : W1p0 volume Omega 2)
    (hodd : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (u : W1p volume Omega 2) (coordReflect i x) =
        -W1p.value (u : W1p volume Omega 2) x) :
    W1p0 volume (upperHalfOpen i Omega) 2 :=
  Real.sqrt 2 • ⟨W1p.restrictL (upperHalfOpen_le i Omega) (u : W1p volume Omega 2),
    restrictUpperHalf_mem_w1p0 hsym hodd⟩

/-- Definitional unfolding of `restrictUpperHalfOdd`. -/
theorem restrictUpperHalfOdd_def {i : Fin d}
    (hsym : (Omega : Set (EuclideanSpace ℝ (Fin d))) = coordReflect i ⁻¹' Omega)
    (u : W1p0 volume Omega 2)
    (hodd : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (u : W1p volume Omega 2) (coordReflect i x) =
        -W1p.value (u : W1p volume Omega 2) x) :
    restrictUpperHalfOdd hsym u hodd =
      Real.sqrt 2 • ⟨W1p.restrictL (upperHalfOpen_le i Omega) (u : W1p volume Omega 2),
        restrictUpperHalf_mem_w1p0 hsym hodd⟩ := by rfl

private theorem setIntegral_eq_two_mul_upperHalf {i : Fin d}
    (hsym : (Omega : Set (EuclideanSpace ℝ (Fin d))) = coordReflect i ⁻¹' Omega)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IntegrableOn f Omega volume)
    (heven : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
      f (coordReflect i x) = f x) :
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), f x =
      2 * ∫ x in (upperHalfOpen i Omega : Set (EuclideanSpace ℝ (Fin d))), f x := by
  let S_pos : Set (EuclideanSpace ℝ (Fin d)) := upperHalfOpen i Omega
  let S_neg : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ (Omega : Set _) | x i < 0}
  have hzero_meas : volume {x : EuclideanSpace ℝ (Fin d) | x i = 0} = 0 :=
    Measure.addHaar_submodule volume
      (LinearMap.ker (EuclideanSpace.proj i).toLinearMap) fun htop ↦ by
        have : EuclideanSpace.single i (1 : ℝ) ∈
            LinearMap.ker (EuclideanSpace.proj i).toLinearMap := htop ▸ trivial
        simp [LinearMap.mem_ker] at this
  have hSneg_m : MeasurableSet S_neg :=
    (Omega.isOpen.inter
      (isOpen_lt (EuclideanSpace.proj i).continuous continuous_const)).measurableSet
  have hae_eq : (Omega : Set _) =ᵐ[volume] S_pos ∪ S_neg :=
    ae_eq_set.2 ⟨measure_mono_null (fun x ⟨hxO, hxnot⟩ ↦ by
      simp only [S_pos, S_neg, mem_union, SetLike.mem_coe, mem_upperHalfOpen, mem_ofPred_eq,
        not_or, not_and, not_lt] at hxnot
      exact le_antisymm (hxnot.1 hxO) (hxnot.2 hxO)) hzero_meas,
      measure_mono_null (fun _ ⟨hx, hnot⟩ ↦ hx.elim (fun h ↦ hnot h.1) (fun h ↦ hnot h.1))
        (by simp : volume (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0)⟩
  have hsplit : ∫ x in (Omega : Set _), f x = (∫ x in S_pos, f x) + (∫ x in S_neg, f x) := by
    rw [setIntegral_congr_set hae_eq, setIntegral_union
      (Set.disjoint_left.2 fun _ (h1 : _ ∈ S_pos) (h2 : _ ∈ S_neg) ↦ lt_asymm h1.2 h2.2)
      hSneg_m (hf.mono_set fun _ (h : _ ∈ S_pos) ↦ h.1) (hf.mono_set fun _ (h : _ ∈ S_neg) ↦ h.1)]
  have hpre : coordReflect i ⁻¹' S_pos = S_neg := by
    ext x
    simp only [S_pos, S_neg, mem_preimage, SetLike.mem_coe, mem_upperHalfOpen, mem_ofPred_eq,
      coordReflect_apply, ↓reduceIte, Left.neg_pos_iff]
    exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨by change x ∈ (Omega : Set _); rw [hsym]; exact hx, hlt⟩,
      fun ⟨hx, hlt⟩ ↦
        ⟨by change coordReflect i x ∈ (Omega : Set _); exact Set.mem_preimage.1 (hsym ▸ hx), hlt⟩⟩
  have hneg_eq : ∫ x in S_neg, f x = ∫ x in S_pos, f x :=
    (integral_congr_ae <|
      (ae_restrict_of_ae_restrict_of_subset (fun _ (h : _ ∈ S_neg) ↦ h.1) heven).mono
        fun _ h ↦ h.symm).trans <| by
      rw [← hpre]; exact (coordReflect i).measurePreserving.setIntegral_preimage_emb
        (coordReflect i).toHomeomorph.measurableEmbedding f S_pos
  linarith [hsplit, hneg_eq]

/-- Scaled odd restriction preserves the `L²` inner product. -/
theorem dirichletL2Inner_restrictUpperHalfOdd {i : Fin d}
    (hsym : (Omega : Set (EuclideanSpace ℝ (Fin d))) = coordReflect i ⁻¹' Omega)
    {u v : W1p0 volume Omega 2}
    (hu : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (u : W1p volume Omega 2) (coordReflect i x) =
        -W1p.value (u : W1p volume Omega 2) x)
    (hv : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (v : W1p volume Omega 2) (coordReflect i x) =
        -W1p.value (v : W1p volume Omega 2) x) :
    dirichletL2Inner (restrictUpperHalfOdd hsym u hu) (restrictUpperHalfOdd hsym v hv) =
      dirichletL2Inner u v := by
  let u' : W1p0 volume (upperHalfOpen i Omega) 2 := ⟨_, restrictUpperHalf_mem_w1p0 hsym hu⟩
  let v' : W1p0 volume (upperHalfOpen i Omega) 2 := ⟨_, restrictUpperHalf_mem_w1p0 hsym hv⟩
  have hInt : IntegrableOn (fun x ↦ W1p.value (u : W1p volume Omega 2) x *
      W1p.value (v : W1p volume Omega 2) x) Omega volume :=
    (Lp.memLp (W1p.value (u : W1p volume Omega 2))).integrable_mul
      (Lp.memLp (W1p.value (v : W1p volume Omega 2)))
  change dirichletL2Inner (Real.sqrt 2 • u') (Real.sqrt 2 • v') = dirichletL2Inner u v
  rw [dirichletL2Inner_smul_left, dirichletL2Inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt zero_le_two, dirichletL2Inner_eq_setIntegral,
    dirichletL2Inner_eq_setIntegral, setIntegral_eq_two_mul_upperHalf hsym hInt
      (by filter_upwards [hu, hv] with x hux hvx; rw [hux, hvx, neg_mul_neg])]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [W1p.value_restrictL_ae (upperHalfOpen_le i Omega) (u : W1p volume Omega 2),
    W1p.value_restrictL_ae (upperHalfOpen_le i Omega) (v : W1p volume Omega 2)] with x h1 h2
  dsimp only [u', v']; rw [h1, h2]

/-- Scaled odd restriction preserves the Dirichlet bilinear form. -/
theorem dirichletBilin_restrictUpperHalfOdd {i : Fin d}
    (hsym : (Omega : Set (EuclideanSpace ℝ (Fin d))) = coordReflect i ⁻¹' Omega)
    {u v : W1p0 volume Omega 2}
    (hu : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (u : W1p volume Omega 2) (coordReflect i x) =
        -W1p.value (u : W1p volume Omega 2) x)
    (hv : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (v : W1p volume Omega 2) (coordReflect i x) =
        -W1p.value (v : W1p volume Omega 2) x) :
    dirichletBilin (restrictUpperHalfOdd hsym u hu) (restrictUpperHalfOdd hsym v hv) =
      dirichletBilin u v := by
  let R := (coordReflect i).toAffineIsometryEquiv
  have hgrad_odd (w : W1p0 volume Omega 2)
      (hw : ∀ᵐ x ∂volume.restrict (Omega : Set _), W1p.value (w : W1p volume Omega 2)
        (coordReflect i x) = -W1p.value (w : W1p volume Omega 2) x) :
      ∀ᵐ x ∂volume.restrict (Omega : Set _), (coordReflect i).symm
        (W1p.gradient (w : W1p volume Omega 2) (coordReflect i x)) =
          -W1p.gradient (w : W1p volume Omega 2) x := by
    have hneg : W1p.gradient (-(w : W1p volume Omega 2)) =ᵐ[volume.restrict Omega]
        fun x ↦ -W1p.gradient (w : W1p volume Omega 2) x := by
      have hcoe := Lp.coeFn_neg (W1p.gradient (w : W1p volume Omega 2))
      rw [← W1p.gradientL_apply, ← map_neg, W1p.gradientL_apply] at hcoe
      exact hcoe.mono fun _ hx ↦ by simpa [Pi.neg_apply] using hx
    filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae R hsym (w : W1p volume Omega 2),
      hneg] with x h1 h2
    exact (by simpa [compReflect_eq_neg_of_odd hsym hw, R] using h1 :
      W1p.gradient (-(w : W1p volume Omega 2)) x = _).symm.trans h2
  let u' : W1p0 volume (upperHalfOpen i Omega) 2 := ⟨_, restrictUpperHalf_mem_w1p0 hsym hu⟩
  let v' : W1p0 volume (upperHalfOpen i Omega) 2 := ⟨_, restrictUpperHalf_mem_w1p0 hsym hv⟩
  change dirichletBilin (Real.sqrt 2 • u') (Real.sqrt 2 • v') = dirichletBilin u v
  rw [dirichletBilin_smul_left, dirichletBilin_smul_right, ← mul_assoc,
    Real.mul_self_sqrt zero_le_two, dirichletBilin_eq_setIntegral, dirichletBilin_eq_setIntegral,
    setIntegral_eq_two_mul_upperHalf hsym
      (L2.integrable_inner (W1p.gradient (u : W1p volume Omega 2))
        (W1p.gradient (v : W1p volume Omega 2)))
      (by filter_upwards [hgrad_odd u hu, hgrad_odd v hv] with x hux hvx
          rw [← (coordReflect i).symm.inner_map_map, hux, hvx, inner_neg_neg])]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_restrictL_ae (upperHalfOpen_le i Omega) (u : W1p volume Omega 2),
    W1p.gradient_restrictL_ae (upperHalfOpen_le i Omega) (v : W1p volume Omega 2)] with x h1 h2
  dsimp only [u', v']; rw [h1, h2]

end ReflectionSymmetry

/-! ### Weighted Radial-Gradient Smooth Approximation on `W^{1,2}_0(Ω)` -/

section RadialGradientApproximation

variable {d : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin d))}

private def radBump (d : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
  ⟨1, 2, one_pos, one_lt_two⟩

private def radCutoff (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := radBump d (R⁻¹ • x)

private theorem radCutoff_contDiff (d : ℕ) (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radCutoff d R) :=
  (radBump d).contDiff.comp (contDiff_const_smul _)

private theorem abs_radCutoff_sub_one_le (d : ℕ) (R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    |radCutoff d R x - 1| ≤ 1 := by
  dsimp only [radCutoff]
  exact abs_le.2 ⟨by linarith [(radBump d).nonneg (x := R⁻¹ • x)],
    by linarith [(radBump d).le_one (x := R⁻¹ • x)]⟩

private theorem radCutoff_one {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < R) :
    radCutoff d R =ᶠ[𝓝 x] fun _ ↦ 1 := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx)] with y hy
  refine (radBump d).one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR),
    inv_mul_le_iff₀ hR]
  exact (mem_ball_zero_iff.1 hy).le.trans_eq (by dsimp [radBump]; ring)

private theorem radCutoff_zero {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin d)}
    (hx : 2 * R < ‖x‖) : radCutoff d R =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  refine (radBump d).zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), le_inv_mul_iff₀ hR]
  dsimp only [radBump]; linarith

private theorem exists_radBump_deriv_bound (d : ℕ) :
    ∃ C ≥ 0, ∀ x, ‖fderiv ℝ (radBump d : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (((radBump d).contDiff (n := 1)).continuous_fderiv
    one_ne_zero).norm.bddAbove_range_of_hasCompactSupport
      ((radBump d).hasCompactSupport.fderiv ℝ).norm
  exact ⟨C, (norm_nonneg _).trans (hC ⟨0, rfl⟩), fun x ↦ hC ⟨x, rfl⟩⟩

private def radBumpC (d : ℕ) : ℝ := (exists_radBump_deriv_bound d).choose

private theorem radBumpC_nonneg (d : ℕ) : 0 ≤ radBumpC d :=
  (exists_radBump_deriv_bound d).choose_spec.1

private theorem norm_fderiv_radBump_le (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (radBump d : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ≤ radBumpC d :=
  (exists_radBump_deriv_bound d).choose_spec.2 x

private theorem norm_grad_radCutoff_le {R : ℝ} (hR : 1 ≤ R) (x : EuclideanSpace ℝ (Fin d)) :
    ‖∇ (radCutoff d R) x‖ ≤ radBumpC d / R := by
  rw [norm_gradient_eq_norm_fderiv]
  change ‖fderiv ℝ (fun y ↦ radBump d (R⁻¹ • y)) x‖ ≤ radBumpC d / R
  rw [fderiv_comp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith)),
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (norm_fderiv_radBump_le d _) (by linarith)

private theorem abs_inner_grad_radCutoff_le {R : ℝ} (hR : 1 ≤ R) (x : EuclideanSpace ℝ (Fin d)) :
    |⟪x, ∇ (radCutoff d R) x⟫_ℝ| ≤ 2 * radBumpC d := by
  by_cases hx : 2 * R < ‖x‖
  · rw [gradient_eq_zero_of_eventuallyEq_const (radCutoff_zero (by linarith) hx),
      inner_zero_right, abs_zero]
    linarith [radBumpC_nonneg d]
  · push Not at hx
    calc |⟪x, ∇ (radCutoff d R) x⟫_ℝ| ≤ ‖x‖ * ‖∇ (radCutoff d R) x‖ := abs_real_inner_le_norm _ _
      _ ≤ (2 * R) * (radBumpC d / R) :=
          mul_le_mul hx (norm_grad_radCutoff_le hR x) (norm_nonneg _) (by positivity)
      _ = 2 * radBumpC d := by field_simp

private def radCutoffMulL {R : ℝ} (hR : 1 ≤ R) :
    W1p volume Omega 2 →L[ℝ] W1p volume Omega 2 :=
  W1p.contDiffSMulL (radCutoff d R) (radCutoff_contDiff d R) (M := 1 + radBumpC d)
    (by linarith [radBumpC_nonneg d])
    (fun x _ ↦ by
      dsimp only [radCutoff]; rw [abs_of_nonneg (radBump d).nonneg]
      linarith [(radBump d).le_one (x := R⁻¹ • x), radBumpC_nonneg d])
    (fun x _ ↦ by
      linarith [(norm_grad_radCutoff_le hR x).trans (div_le_self (radBumpC_nonneg d) hR)])

private theorem value_radCutoffMulL_ae {R : ℝ} (hR : 1 ≤ R) (v : W1p volume Omega 2) :
    ∀ᵐ x ∂volume.restrict (Omega : Set _),
      W1p.value (radCutoffMulL hR v) x = radCutoff d R x • W1p.value v x := by
  rw [radCutoffMulL, W1p.contDiffSMulL_apply]
  exact W1p.value_contDiffSMul_ae (radCutoff_contDiff d R) (M := 1 + radBumpC d)
    (by linarith [radBumpC_nonneg d]) _ _ v

private theorem gradient_radCutoffMulL_ae {R : ℝ} (hR : 1 ≤ R) (v : W1p volume Omega 2) :
    ∀ᵐ x ∂volume.restrict (Omega : Set _),
      W1p.gradient (radCutoffMulL hR v) x =
        radCutoff d R x • W1p.gradient v x + W1p.value v x • ∇ (radCutoff d R) x := by
  rw [radCutoffMulL, W1p.contDiffSMulL_apply]
  exact W1p.gradient_contDiffSMul_ae (radCutoff_contDiff d R) (M := 1 + radBumpC d)
    (by linarith [radBumpC_nonneg d]) _ _ v

private def radCutoffSeq (v : W1p volume Omega 2) (n : ℕ) : W1p volume Omega 2 :=
  radCutoffMulL (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1) v

private theorem norm_cutoff_grad_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b C : ℝ} {g w : E} (ha : |a - 1| ≤ 1) (hw : ‖w‖ ≤ C) :
    ‖a • g + b • w - g‖ ≤ ‖g‖ + C * ‖b‖ := by
  rw [show a • g + b • w - g = (a - 1) • g + b • w by rw [sub_smul, one_smul, add_sub_right_comm]]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) ha
  · rw [norm_smul, mul_comm C]; exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)

private theorem tendsto_radCutoffSeq_value (v : W1p volume Omega 2) :
    Tendsto (fun n ↦ W1p.value (radCutoffSeq v n)) atTop (𝓝 (W1p.value v)) := by
  have hval (n : ℕ) :=
    value_radCutoffMulL_ae (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) ≤ (n : ℝ) + 1) v
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine tendsto_eLpNorm_sub_of_ae_tendsto (q := 2) (C := 1) (by simp)
    (Eventually.of_forall fun _ ↦ Lp.aestronglyMeasurable _) (Lp.memLp (W1p.value v))
    (Eventually.of_forall fun n ↦ ?_) ?_
  · filter_upwards [hval n] with x hx
    rw [show W1p.value (radCutoffSeq v n) x = _ from hx, smul_eq_mul,
      show radCutoff d ((n : ℝ) + 1) x * W1p.value v x - W1p.value v x =
        (radCutoff d ((n : ℝ) + 1) x - 1) * W1p.value v x by ring,
      ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_radCutoff_sub_one_le d _ x)
  · filter_upwards [ae_all_iff.2 hval] with x hx
    refine (tendsto_congr' ?_).mpr tendsto_const_nhds
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖] with n hn
    rw [show W1p.value (radCutoffSeq v n) x = _ from hx n,
      (radCutoff_one (by positivity) (by linarith : ‖x‖ < (n : ℝ) + 1)).eq_of_nhds, one_smul]

private theorem tendsto_radCutoffSeq_gradient (v : W1p volume Omega 2) :
    Tendsto (fun n ↦ W1p.gradient (radCutoffSeq v n)) atTop (𝓝 (W1p.gradient v)) := by
  have hR (n : ℕ) : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hgr (n : ℕ) := gradient_radCutoffMulL_ae (hR n) v
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine tendsto_eLpNorm_sub_of_ae_tendsto (q := 2) (C := 1) (by simp)
    (Eventually.of_forall fun _ ↦ Lp.aestronglyMeasurable _)
    ((Lp.memLp (W1p.gradient v)).norm.add ((Lp.memLp (W1p.value v)).norm.const_mul (radBumpC d)))
    (Eventually.of_forall fun n ↦ ?_) ?_
  · filter_upwards [hgr n] with x hx
    rw [show W1p.gradient (radCutoffSeq v n) x = _ from hx, ENNReal.coe_one, one_mul,
      ← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Pi.add_apply,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg (radBumpC_nonneg d) (norm_nonneg _)))]
    exact ENNReal.ofReal_le_ofReal (norm_cutoff_grad_sub_le (abs_radCutoff_sub_one_le d _ x)
      ((norm_grad_radCutoff_le (hR n) x).trans (div_le_self (radBumpC_nonneg d) (hR n))))
  · filter_upwards [ae_all_iff.2 hgr] with x hx
    refine (tendsto_congr' ?_).mpr tendsto_const_nhds
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖] with n hn
    have hlt : ‖x‖ < (n : ℝ) + 1 := by linarith
    rw [show W1p.gradient (radCutoffSeq v n) x = _ from hx n,
      (radCutoff_one (by positivity) hlt).eq_of_nhds,
      gradient_eq_zero_of_eventuallyEq_const (radCutoff_one (by positivity) hlt),
      one_smul, smul_zero, add_zero]

private theorem tendsto_radCutoffSeq_radialGrad (v : W1p volume Omega 2)
    (hRad : MemLp (fun x ↦ ⟪x, W1p.gradient v x⟫_ℝ) 2 (volume.restrict (Omega : Set _))) :
    (∀ n, Integrable (fun x ↦ (⟪x, W1p.gradient (radCutoffSeq v n) x⟫_ℝ -
      ⟪x, W1p.gradient v x⟫_ℝ) ^ 2) (volume.restrict Omega)) ∧
    Tendsto (fun n ↦ ∫ x in (Omega : Set _), (⟪x, W1p.gradient (radCutoffSeq v n) x⟫_ℝ -
      ⟪x, W1p.gradient v x⟫_ℝ) ^ 2) atTop (𝓝 0) := by
  have hR (n : ℕ) : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hgr (n : ℕ) := gradient_radCutoffMulL_ae (hR n) v
  have hdom : Integrable (fun x ↦
      (|⟪x, W1p.gradient v x⟫_ℝ| + 2 * radBumpC d * |W1p.value v x|) ^ 2) (volume.restrict Omega) :=
    (hRad.abs.add ((Lp.memLp (W1p.value v)).abs.const_mul (2 * radBumpC d))).integrable_sq
  have hrad_bd (n : ℕ) : ∀ᵐ x ∂volume.restrict Omega,
      ‖(⟪x, W1p.gradient (radCutoffSeq v n) x⟫_ℝ - ⟪x, W1p.gradient v x⟫_ℝ) ^ 2‖ ≤
      (|⟪x, W1p.gradient v x⟫_ℝ| + 2 * radBumpC d * |W1p.value v x|) ^ 2 := by
    filter_upwards [hgr n] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      show W1p.gradient (radCutoffSeq v n) x = _ from hx, inner_add_right, inner_smul_right,
      inner_smul_right, add_sub_right_comm, ← sub_one_mul, ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (add_le_add ?_ ?_)) 2
    · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_radCutoff_sub_one_le d _ x)
    · rw [abs_mul, mul_comm (2 * radBumpC d)]
      exact mul_le_mul_of_nonneg_left (abs_inner_grad_radCutoff_le (hR n) x) (abs_nonneg _)
  have hm (n : ℕ) : AEStronglyMeasurable (fun x ↦
      (⟪x, W1p.gradient (radCutoffSeq v n) x⟫_ℝ - ⟪x, W1p.gradient v x⟫_ℝ) ^ 2)
      (volume.restrict Omega) :=
    ((continuous_id.aestronglyMeasurable.inner (Lp.aestronglyMeasurable _)).sub
      hRad.aestronglyMeasurable).pow 2
  refine ⟨fun n ↦ hdom.mono' (hm n) (hrad_bd n), ?_⟩
  rw [show (0 : ℝ) = ∫ _ in (Omega : Set (EuclideanSpace ℝ (Fin d))), (0 : ℝ) by simp]
  refine tendsto_integral_of_dominated_convergence _ hm hdom hrad_bd ?_
  filter_upwards [ae_all_iff.2 hgr] with x hx
  refine (tendsto_congr' ?_).mpr tendsto_const_nhds
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop ‖x‖] with n hn
  have hlt : ‖x‖ < (n : ℝ) + 1 := by linarith
  rw [show W1p.gradient (radCutoffSeq v n) x = _ from hx n,
    (radCutoff_one (by positivity) hlt).eq_of_nhds,
    gradient_eq_zero_of_eventuallyEq_const (radCutoff_one (by positivity) hlt),
    one_smul, smul_zero, add_zero, sub_self, zero_pow two_ne_zero]

private theorem exists_testFunction_close_radCutoffSeq {v₀ : W1p volume Omega 2}
    (hv₀ : v₀ ∈ w1p0Submodule volume Omega 2) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : 𝓓(Omega, ℝ),
      ‖W1p.ofTestFunctionₗ volume Omega 2 ψ - radCutoffSeq v₀ n‖ < ε / 2 ∧
      Integrable (fun x ↦ (⟪x, ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ -
        ⟪x, W1p.gradient (radCutoffSeq v₀ n) x⟫_ℝ) ^ 2) (volume.restrict Omega) ∧
      ∫ x in (Omega : Set _), (⟪x, ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ -
        ⟪x, W1p.gradient (radCutoffSeq v₀ n) x⟫_ℝ) ^ 2 < ε / 4 := by
  let R : ℝ := (n : ℝ) + 1
  have hR : 1 ≤ R := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h3R : 1 ≤ 3 * R := by linarith
  let v := radCutoffSeq v₀ n
  let Mθ : W1p volume Omega 2 →L[ℝ] W1p volume Omega 2 := radCutoffMulL h3R
  have hMθ_fix : Mθ v = v := W1p.ext_value (Lp.ext <| by
    filter_upwards [value_radCutoffMulL_ae h3R v, value_radCutoffMulL_ae hR v₀] with x h1 h2
    rw [show W1p.value (Mθ v) x = radCutoff d (3 * R) x • W1p.value v x from h1,
      show W1p.value v x = _ from h2]
    by_cases hx : 2 * R < ‖x‖
    · rw [(radCutoff_zero (by linarith) hx).eq_of_nhds, zero_smul, smul_zero]
    · push Not at hx
      rw [(radCutoff_one (by positivity) (by linarith : ‖x‖ < 3 * R)).eq_of_nhds, one_smul])
  have hcl : v ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Omega 2)) := by
    dsimp only [v, radCutoffSeq, radCutoffMulL]
    rw [← coe_w1p0Submodule, SetLike.mem_coe, W1p.contDiffSMulL_apply]
    exact W1p.contDiffSMul_mem_w1p0Submodule (radCutoff_contDiff d R) (M := 1 + radBumpC d)
      (by linarith [radBumpC_nonneg d]) _ _ hv₀
  let δ : ℝ := min (ε / 2) (Real.sqrt (ε / 4) / (6 * R))
  have hδ : 0 < δ :=
    lt_min (half_pos hε) (div_pos (Real.sqrt_pos.2 (by positivity)) (by positivity))
  have hcont : Mθ ⁻¹' Metric.ball v δ ∈ 𝓝 v :=
    Mθ.continuous.continuousAt.preimage_mem_nhds (by rw [hMθ_fix]; exact Metric.ball_mem_nhds v hδ)
  obtain ⟨w, hw_mem, ξ, hξ⟩ := mem_closure_iff_nhds.1 hcl _ hcont
  let ψ : 𝓓(Omega, ℝ) := ⟨radCutoff d (3 * R) * (ξ : _ → ℝ),
    (radCutoff_contDiff d (3 * R)).mul ξ.contDiff,
    ξ.hasCompactSupport.mul_left, tsupport_mul_subset_right.trans ξ.tsupport_subset⟩
  have hψ_emb : W1p.ofTestFunctionₗ volume Omega 2 ψ = Mθ w := by
    rw [← hξ]; dsimp only [Mθ, radCutoffMulL]; rw [W1p.contDiffSMulL_apply]
    exact (W1p.contDiffSMul_ofTestFunctionₗ (radCutoff_contDiff d (3 * R)) (M := 1 + radBumpC d)
      (by linarith [radBumpC_nonneg d]) _ _ ξ ψ TestFunction.coe_mk).symm
  have hdist : ‖W1p.ofTestFunctionₗ volume Omega 2 ψ - v‖ < δ := by
    rw [hψ_emb, ← dist_eq_norm]; exact Metric.mem_ball.1 hw_mem
  have hsubg_ae : W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 ψ - v) =ᵐ[volume.restrict Omega]
      fun x ↦ W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 ψ) x - W1p.gradient v x := by
    have hgrad_sub : W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 ψ - v) =
        W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 ψ) - W1p.gradient v := by
      simpa only [W1p.gradientL_apply] using
        map_sub (W1p.gradientL (mu := volume) (Omega := Omega) (p := 2))
          (W1p.ofTestFunctionₗ volume Omega 2 ψ) v
    rw [hgrad_sub]; exact (Lp.coeFn_sub _ _).mono fun _ hx ↦ by simpa [Pi.sub_apply] using hx
  have hpw : ∀ᵐ x ∂volume.restrict Omega,
      (⟪x, ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ - ⟪x, W1p.gradient v x⟫_ℝ) ^ 2 ≤
        (6 * R) ^ 2 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 ψ - v) x‖ ^ 2 := by
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Omega) 2 ψ,
      hsubg_ae, gradient_radCutoffMulL_ae hR v₀] with x hψg hsubg hvng
    have hgdiff : W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 ψ - v) x =
        ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x - W1p.gradient v x := by
      rw [hsubg, W1p.gradient_ofTestFunctionₗ, hψg]
    rw [← inner_sub_right, ← hgdiff]
    by_cases hx : 6 * R < ‖x‖
    · have hψ0 : (ψ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] fun _ ↦ 0 :=
        (radCutoff_zero (by positivity) (by linarith : 2 * (3 * R) < ‖x‖)).mono
          fun y hy ↦ by change radCutoff d (3 * R) y * ξ y = 0; rw [hy, zero_mul]
      have hgt : 2 * R < ‖x‖ := by linarith
      have h2 : W1p.gradient v x = 0 := by
        rw [show W1p.gradient v x = _ from hvng, (radCutoff_zero (by linarith) hgt).eq_of_nhds,
          gradient_eq_zero_of_eventuallyEq_const (radCutoff_zero (by linarith) hgt),
          zero_smul, smul_zero, add_zero]
      rw [hgdiff, gradient_eq_zero_of_eventuallyEq_const hψ0, h2, sub_self, inner_zero_right,
        zero_pow two_ne_zero]; positivity
    · push Not at hx
      calc ⟪x, W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 ψ - v) x⟫_ℝ ^ 2
          = |⟪x, W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 ψ - v) x⟫_ℝ| ^ 2 :=
              (sq_abs _).symm
        _ ≤ (6 * R * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 ψ - v) x‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _)
              ((abs_real_inner_le_norm _ _).trans
                (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) 2
        _ = (6 * R) ^ 2 * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 ψ - v) x‖ ^ 2 := by
            ring
  have hInt_diff : Integrable (fun x ↦
      (⟪x, ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ - ⟪x, W1p.gradient v x⟫_ℝ) ^ 2)
      (volume.restrict Omega) :=
    ((integrable_norm_gradient_sq (W1p.ofTestFunctionₗ volume Omega 2 ψ - v)).const_mul
      ((6 * R) ^ 2)).mono'
      (((continuous_id.aestronglyMeasurable.inner
        (ψ.contDiff.continuous_gradient (by simp)).aestronglyMeasurable).sub
        (continuous_id.aestronglyMeasurable.inner (Lp.aestronglyMeasurable _))).pow 2)
      (hpw.mono fun _ h ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
  refine ⟨ψ, hdist.trans_le (min_le_left _ _), hInt_diff, ?_⟩
  have hle0 :=
    integral_mono_ae hInt_diff ((integrable_norm_gradient_sq _).const_mul ((6 * R) ^ 2)) hpw
  rw [integral_const_mul, W1p.integral_norm_gradient_sq_eq_norm_gradient_sq] at hle0
  have hnsq :=
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (W1p.ofTestFunctionₗ volume Omega 2 ψ - v)
  have h2 := pow_lt_pow_left₀ ((lt_div_iff₀' (by positivity)).1 (hdist.trans_le (min_le_right _ _)))
    (by positivity) two_ne_zero
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h2
  nlinarith [sq_nonneg (6 * R), sq_nonneg ‖W1p.value (W1p.ofTestFunctionₗ volume Omega 2 ψ - v)‖]

/-- **Simultaneous `W^{1,2}_0(Ω)` and weighted radial-gradient approximation**: for any open set
`Ω ⊆ ℝ^d` and `u ∈ W^{1,2}_0(Ω)` with `x ↦ ⟪x, ∇u(x)⟫ ∈ L²(Ω)`, there exists `φ : ℕ → 𝓓(Ω, ℝ)`
converging to `u` in `W^{1,2}(Ω)` with `∫_Ω (⟪x, ∇φ_k(x)⟫ - ⟪x, ∇u(x)⟫)² → 0`. -/
theorem exists_testFunction_tendsto_w1p0_and_radialGrad (u : W1p0 volume Omega 2)
    (hRad : MemLp (fun x ↦ ⟪x, W1p.gradient (u : W1p volume Omega 2) x⟫_ℝ) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))))) :
    ∃ φ : ℕ → 𝓓(Omega, ℝ),
      Tendsto (fun k ↦ W1p.ofTestFunctionₗ volume Omega 2 (φ k)) atTop
        (𝓝 (u : W1p volume Omega 2)) ∧
      Tendsto (fun k ↦ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        (⟪x, ∇ (φ k : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ -
          ⟪x, W1p.gradient (u : W1p volume Omega 2) x⟫_ℝ) ^ 2) atTop (𝓝 0) := by
  let v₀ : W1p volume Omega 2 := u
  have hvn_tendsto : Tendsto (radCutoffSeq v₀) atTop (𝓝 v₀) :=
    W1p.tendsto_iff_value_gradient.2
      ⟨tendsto_radCutoffSeq_value v₀, tendsto_radCutoffSeq_gradient v₀⟩
  obtain ⟨hInt_rad2, hrad_tendsto⟩ := tendsto_radCutoffSeq_radialGrad v₀ hRad
  have hex (k : ℕ) : ∃ ψ : 𝓓(Omega, ℝ),
      ‖W1p.ofTestFunctionₗ volume Omega 2 ψ - v₀‖ < 1 / ((k : ℝ) + 1) ∧
      ∫ x in (Omega : Set _), (⟪x, ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ -
        ⟪x, W1p.gradient v₀ x⟫_ℝ) ^ 2 < 1 / ((k : ℝ) + 1) := by
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨n, hn1, hn2⟩ :=
      (((tendsto_iff_norm_sub_tendsto_zero.1 hvn_tendsto).eventually
          (gt_mem_nhds (half_pos hε))).and
        (hrad_tendsto.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))).exists
    obtain ⟨ψ, hψ1, hInt_diff, hstep1⟩ := exists_testFunction_close_radCutoffSeq u.2 n hε
    refine ⟨ψ, lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ (radCutoffSeq v₀ n) _)
      (by linarith), ?_⟩
    have hInt_sum : Integrable (fun x ↦
        2 * (⟪x, ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ -
          ⟪x, W1p.gradient (radCutoffSeq v₀ n) x⟫_ℝ) ^ 2 +
        2 * (⟪x, W1p.gradient (radCutoffSeq v₀ n) x⟫_ℝ -
          ⟪x, W1p.gradient v₀ x⟫_ℝ) ^ 2) (volume.restrict Omega) :=
      (hInt_diff.const_mul 2).add ((hInt_rad2 n).const_mul 2)
    have hpt (x : EuclideanSpace ℝ (Fin d)) :
        (⟪x, ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ - ⟪x, W1p.gradient v₀ x⟫_ℝ) ^ 2 ≤
        2 * (⟪x, ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ -
          ⟪x, W1p.gradient (radCutoffSeq v₀ n) x⟫_ℝ) ^ 2 +
        2 * (⟪x, W1p.gradient (radCutoffSeq v₀ n) x⟫_ℝ - ⟪x, W1p.gradient v₀ x⟫_ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((⟪x, ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ -
        ⟪x, W1p.gradient (radCutoffSeq v₀ n) x⟫_ℝ) -
        (⟪x, W1p.gradient (radCutoffSeq v₀ n) x⟫_ℝ - ⟪x, W1p.gradient v₀ x⟫_ℝ))]
    have hInt_tot : Integrable (fun x ↦
        (⟪x, ∇ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ - ⟪x, W1p.gradient v₀ x⟫_ℝ) ^ 2)
        (volume.restrict Omega) :=
      hInt_sum.mono' (((continuous_id.aestronglyMeasurable.inner
        (ψ.contDiff.continuous_gradient (by simp)).aestronglyMeasurable).sub
        hRad.aestronglyMeasurable).pow 2)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt x)
    have htri := integral_mono hInt_tot hInt_sum hpt
    rw [integral_add (hInt_diff.const_mul 2) ((hInt_rad2 n).const_mul 2), integral_const_mul,
      integral_const_mul] at htri
    linarith [htri, hstep1, hn2]
  choose φ hφ1 hφ2 using hex
  exact ⟨φ,
    tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hφ1 k).le) tendsto_one_div_add_atTop_nhds_zero_nat,
    squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun k ↦ (hφ2 k).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩

end RadialGradientApproximation

end TauCeti.PDE
