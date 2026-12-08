module

public import PaperLib.Geometry.GeometricFlowsMinMax.ParabolicPullback
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Spatial Jets and Hölder Calculus Helpers for Parabolic Regularity

This module provides supporting definitions and lemmas for regularity arguments on parabolic slabs
`U × [t₀, t₁]`:

1. **Hölder composition, cutoffs, and partial-derivative calculus**:
   - `HolderSpace.ofPi` and `HolderSpace.ofPiDep` for assembling finite families of Hölder maps.
   - `HolderSpace.compLipSlab`, `HolderSpace.compCompactSupportContDiffSlab`, and
     `exists_deriv_compCompactSupportContDiffSlab` for composing slab Hölder maps with Lipschitz
     or compactly supported smooth maps.
   - `CkHolderSpace.ofCompactSupportContDiff`, `ParabolicC2HolderSpace.ofCompactSupportSmooth`,
     and `ParabolicC2HolderSpace.mulCompactSupportSmooth` for smooth compactly supported spatial
     cutoffs.
   - `hasFDerivWithinAt_of_continuous_partials_prod_Icc`, upgrading continuous spatial and time
     partial derivatives on `U ×ˢ Icc t₀ t₁` to `HasFDerivWithinAt`.
2. **Spatial jets, ellipticity, and difference quotients**:
   - `SpatialJet`, `spatialPartialDeriv`, `jetVal`, `jetDom`, and continuous linear jet maps
     (`jetTruncL`, `jetShiftL`, `jetBaseL`, `jetGradL`, `jetCoordL`).
   - `exists_uniform_ellipticity_on_isCompact`, upgrading pointwise strict ellipticity on
     `U ×ˢ Ω` to uniform ellipticity on compact subsets.
   - `tendsto_diffQuotCk_of_compactSupport_contDiff`, proving `C^{2,β}` convergence (`0 < β < α`)
     of `C^{2,α}` difference quotients for compactly supported smooth functions.
-/

public noncomputable section

open Set Filter Topology TauCeti ParabolicSpaceTime
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff

namespace TauCeti

/-! ### 1. Hölder Composition, Pi Assembly, Cutoffs, and Partial-Derivative Calculus -/

section Helpers

variable {α : ℝ≥0}

/-- Assemble a finite family of `HolderSpace` functions into a `Pi`-valued `HolderSpace` map. -/
def HolderSpace.ofPi {X Y κ : Type*} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [Fintype κ] (g : κ → HolderSpace α X Y) : HolderSpace α X (κ → Y) :=
  let M : ℝ := ∑ k : κ, ‖g k‖
  let K : ℝ≥0 := ∑ k : κ, nnHolderNorm α (g k : X → Y)
  let bcf : X →ᵇ (κ → Y) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x k ↦ g k x)
    (continuous_pi fun k ↦ (g k).continuous)
    M
    (fun x ↦
      (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).2 fun k ↦ by
        have hk := (g k).toBoundedContinuousFunction.norm_coe_le_norm x
        rw [HolderSpace.toBoundedContinuousFunction_apply] at hk
        exact (hk.trans (g k).norm_toBoundedContinuousFunction_le).trans
          (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)))
  have hhold : HolderWith K α (bcf : X → (κ → Y)) := fun x y ↦ by
    change edist (fun k ↦ g k x) (fun k ↦ g k y) ≤ (K : ℝ≥0∞) * edist x y ^ (α : ℝ)
    rw [edist_pi_def]
    refine Finset.sup_le fun k _ ↦ ?_
    calc edist (g k x) (g k y)
        ≤ (nnHolderNorm α (g k : X → Y) : ℝ≥0∞) * edist x y ^ (α : ℝ) :=
          (g k).holderWith x y
      _ ≤ (K : ℝ≥0∞) * edist x y ^ (α : ℝ) := by
          gcongr
          exact_mod_cast Finset.single_le_sum (f := fun j ↦ nnHolderNorm α (g j : X → Y))
            (fun _ _ ↦ by positivity) (Finset.mem_univ k)
  HolderSpace.ofBoundedContinuousFunction bcf hhold.memHolder

@[simp]
theorem HolderSpace.ofPi_apply {X Y κ : Type*} [MetricSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [Fintype κ] (g : κ → HolderSpace α X Y) (x : X) (k : κ) :
    HolderSpace.ofPi g x k = g k x := by
  rw [HolderSpace.ofPi, HolderSpace.ofBoundedContinuousFunction_apply]
  rfl

/-- Assemble a finite dependent family of `HolderSpace` functions into a `Pi`-valued
`HolderSpace` map. -/
def HolderSpace.ofPiDep {X κ : Type*} {Y : κ → Type*} [MetricSpace X] [Fintype κ]
    [∀ k, NormedAddCommGroup (Y k)] [∀ k, NormedSpace ℝ (Y k)]
    (g : ∀ k, HolderSpace α X (Y k)) : HolderSpace α X (∀ k, Y k) :=
  let M : ℝ := ∑ k : κ, ‖g k‖
  let K : ℝ≥0 := ∑ k : κ, nnHolderNorm α (g k : X → Y k)
  let bcf : X →ᵇ (∀ k, Y k) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x k ↦ g k x)
    (continuous_pi fun k ↦ (g k).continuous)
    M
    (fun x ↦
      (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).2 fun k ↦ by
        have hk := (g k).toBoundedContinuousFunction.norm_coe_le_norm x
        rw [HolderSpace.toBoundedContinuousFunction_apply] at hk
        exact (hk.trans (g k).norm_toBoundedContinuousFunction_le).trans
          (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)))
  have hhold : HolderWith K α (bcf : X → (∀ k, Y k)) := fun x y ↦ by
    change edist (fun k ↦ g k x) (fun k ↦ g k y) ≤ (K : ℝ≥0∞) * edist x y ^ (α : ℝ)
    rw [edist_pi_def]
    refine Finset.sup_le fun k _ ↦ ?_
    calc edist (g k x) (g k y)
        ≤ (nnHolderNorm α (g k : X → Y k) : ℝ≥0∞) * edist x y ^ (α : ℝ) :=
          (g k).holderWith x y
      _ ≤ (K : ℝ≥0∞) * edist x y ^ (α : ℝ) := by
          gcongr
          exact_mod_cast Finset.single_le_sum (f := fun j ↦ nnHolderNorm α (g j : X → Y j))
            (fun _ _ ↦ by positivity) (Finset.mem_univ k)
  HolderSpace.ofBoundedContinuousFunction bcf hhold.memHolder

@[simp]
theorem HolderSpace.ofPiDep_apply {X κ : Type*} {Y : κ → Type*} [MetricSpace X] [Fintype κ]
    [∀ k, NormedAddCommGroup (Y k)] [∀ k, NormedSpace ℝ (Y k)]
    (g : ∀ k, HolderSpace α X (Y k)) (x : X) (k : κ) :
    HolderSpace.ofPiDep g x k = g k x := by
  rw [HolderSpace.ofPiDep, HolderSpace.ofBoundedContinuousFunction_apply]
  rfl

/-- Composing a globally bounded, globally Lipschitz map `G : E × W → Y` with
`p ↦ (p.space, Z p)` for `Z ∈ HolderSpace α (slab t₀ t₁) W` (`α ≤ 1`) yields an element
of `HolderSpace α (slab t₀ t₁) Y`. -/
def HolderSpace.compLipSlab {E W Y : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {t₀ t₁ : ℝ} (hα : α ≤ 1) (G : E × W → Y) {M : ℝ} (hM : ∀ z, ‖G z‖ ≤ M)
    {K : ℝ≥0} (hK : LipschitzWith K G) (Z : HolderSpace α (slab (E := E) t₀ t₁) W) :
    HolderSpace α (slab (E := E) t₀ t₁) Y :=
  let bcf : slab (E := E) t₀ t₁ →ᵇ Y := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p ↦ G ((p : ParabolicSpaceTime E).space, Z p))
    (hK.continuous.comp ((continuous_space.comp continuous_subtype_val).prodMk Z.continuous))
    M
    (fun p ↦ hM _)
  have hM0 : 0 ≤ M := by
    by_cases hne : Nonempty (E × W)
    · exact (norm_nonneg (G hne.some)).trans (hM hne.some)
    · exact le_of_lt (by exfalso; exact hne ⟨(0, 0)⟩)
  let CZ : ℝ≥0 := nnHolderNorm α (Z : slab (E := E) t₀ t₁ → W)
  let C : ℝ≥0 := max (K * (1 + CZ)) (NNReal.mk (2 * M) (by positivity))
  have hhold : HolderWith C α (bcf : slab (E := E) t₀ t₁ → Y) := fun p q ↦ by
    change edist (G ((p : ParabolicSpaceTime E).space, Z p))
      (G ((q : ParabolicSpaceTime E).space, Z q)) ≤ (C : ℝ≥0∞) * edist p q ^ (α : ℝ)
    by_cases hpq : dist p q ≤ 1
    · have hsp : dist (p : ParabolicSpaceTime E).space (q : ParabolicSpaceTime E).space ≤
          dist p q := by
        have hed : edist (p : ParabolicSpaceTime E).space (q : ParabolicSpaceTime E).space ≤
            edist p q := by
          obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
          obtain ⟨y, s, rfl⟩ : ∃ y s, slabMk y s = q := ⟨_, _, slabMk_space_slabTime q⟩
          rw [space_slabMk, space_slabMk, edist_slabMk]
          exact le_self_add
        rw [← ENNReal.ofReal_le_ofReal_iff dist_nonneg, ← edist_dist, ← edist_dist]
        exact hed
      have hrpow : dist p q ≤ dist p q ^ (α : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hpq
          α.coe_nonneg (by exact_mod_cast hα : (α : ℝ) ≤ 1)
      have hZ : dist (Z p) (Z q) ≤ (CZ : ℝ) * dist p q ^ (α : ℝ) :=
        Z.holderWith.dist_le p q
      have hprod : dist ((p : ParabolicSpaceTime E).space, Z p)
          ((q : ParabolicSpaceTime E).space, Z q) ≤ (1 + (CZ : ℝ)) * dist p q ^ (α : ℝ) := by
        rw [Prod.dist_eq, max_le_iff]
        constructor
        · calc dist (p : ParabolicSpaceTime E).space (q : ParabolicSpaceTime E).space
              ≤ dist p q := hsp
            _ ≤ dist p q ^ (α : ℝ) := hrpow
            _ ≤ (1 + (CZ : ℝ)) * dist p q ^ (α : ℝ) := by
                nlinarith [NNReal.coe_nonneg CZ,
                  Real.rpow_nonneg (dist_nonneg (x := p) (y := q)) (α : ℝ)]
        · exact hZ.trans (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left zero_le_one) (by positivity))
      have hG : dist (G ((p : ParabolicSpaceTime E).space, Z p))
          (G ((q : ParabolicSpaceTime E).space, Z q)) ≤ (C : ℝ) * dist p q ^ (α : ℝ) := by
        have h1 := (hK.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hprod K.coe_nonneg)
        have hCK : (K : ℝ) * (1 + (CZ : ℝ)) ≤ (C : ℝ) := by
          exact_mod_cast le_max_left (K * (1 + CZ)) (NNReal.mk (2 * M) (by positivity))
        exact h1.trans ((mul_assoc _ _ _).symm.le.trans
          (mul_le_mul_of_nonneg_right hCK (by positivity)))
      simpa only [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] using
        ENNReal.ofReal_le_ofReal hG
    · push Not at hpq
      have h1 : dist (G ((p : ParabolicSpaceTime E).space, Z p))
          (G ((q : ParabolicSpaceTime E).space, Z q)) ≤ 2 * M := by
        rw [dist_eq_norm]
        calc ‖G ((p : ParabolicSpaceTime E).space, Z p) -
              G ((q : ParabolicSpaceTime E).space, Z q)‖
            ≤ ‖G ((p : ParabolicSpaceTime E).space, Z p)‖ +
              ‖G ((q : ParabolicSpaceTime E).space, Z q)‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hM _) (hM _)
          _ = 2 * M := by ring
      have h2 : (1 : ℝ) ≤ dist p q ^ (α : ℝ) := Real.one_le_rpow hpq.le α.coe_nonneg
      have hCM : 2 * M ≤ (C : ℝ) := by
        have hle : (NNReal.mk (2 * M) (by positivity) : ℝ≥0) ≤ C :=
          le_max_right (K * (1 + CZ)) (NNReal.mk (2 * M) (by positivity))
        exact NNReal.coe_le_coe.2 hle
      have hG : dist (G ((p : ParabolicSpaceTime E).space, Z p))
          (G ((q : ParabolicSpaceTime E).space, Z q)) ≤ (C : ℝ) * dist p q ^ (α : ℝ) := by
        calc _ ≤ 2 * M := h1
          _ ≤ (2 * M) * dist p q ^ (α : ℝ) := le_mul_of_one_le_right (by positivity) h2
          _ ≤ (C : ℝ) * dist p q ^ (α : ℝ) := mul_le_mul_of_nonneg_right hCM (by positivity)
      simpa only [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] using
        ENNReal.ofReal_le_ofReal hG
  HolderSpace.ofBoundedContinuousFunction bcf hhold.memHolder

@[simp]
theorem HolderSpace.compLipSlab_apply {E W Y : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {t₀ t₁ : ℝ} (hα : α ≤ 1) (G : E × W → Y) {M : ℝ} (hM : ∀ z, ‖G z‖ ≤ M)
    {K : ℝ≥0} (hK : LipschitzWith K G) (Z : HolderSpace α (slab (E := E) t₀ t₁) W)
    (p : slab (E := E) t₀ t₁) :
    HolderSpace.compLipSlab hα G hM hK Z p = G ((p : ParabolicSpaceTime E).space, Z p) := by
  rw [HolderSpace.compLipSlab, HolderSpace.ofBoundedContinuousFunction_apply]
  rfl

/-- Composing a compactly supported `C¹` map `G : E × W → Y` with `p ↦ (p.space, Z p)` yields
a `HolderSpace α (slab t₀ t₁) Y` element (`α ≤ 1`). -/
def HolderSpace.compCompactSupportContDiffSlab {E W Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {t₀ t₁ : ℝ} (hα : α ≤ 1) {G : E × W → Y}
    (hG : ContDiff ℝ 1 G) (hsupp : HasCompactSupport G)
    (Z : HolderSpace α (slab (E := E) t₀ t₁) W) :
    HolderSpace α (slab (E := E) t₀ t₁) Y :=
  HolderSpace.compLipSlab hα G
    (Classical.choose_spec (hsupp.exists_bound_of_continuous hG.continuous))
    (Classical.choose_spec (ContDiff.lipschitzWith_of_hasCompactSupport hsupp hG (by simp))) Z

@[simp]
theorem HolderSpace.compCompactSupportContDiffSlab_apply {E W Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {t₀ t₁ : ℝ} (hα : α ≤ 1) {G : E × W → Y}
    (hG : ContDiff ℝ 1 G) (hsupp : HasCompactSupport G)
    (Z : HolderSpace α (slab (E := E) t₀ t₁) W) (p : slab (E := E) t₀ t₁) :
    HolderSpace.compCompactSupportContDiffSlab hα hG hsupp Z p =
      G ((p : ParabolicSpaceTime E).space, Z p) :=
  HolderSpace.compLipSlab_apply _ _ _ _ _ _

/-- Directional derivative of `compCompactSupportContDiffSlab` in direction `v : E`. -/
theorem exists_deriv_compCompactSupportContDiffSlab {E W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] {t₀ t₁ : ℝ}
    (hα : α ≤ 1) {G : E × W → ℝ} (hG : ContDiff ℝ 2 G) (hsupp : HasCompactSupport G)
    (Z dZ : HolderSpace α (slab (E := E) t₀ t₁) W) (v : E)
    (hdZ : ∀ (t : Icc t₀ t₁) (x : E),
      HasDerivAt (fun s : ℝ ↦ Z (slabMk (x + s • v) t)) (dZ (slabMk x t)) 0) :
    ∃ dg : HolderSpace α (slab (E := E) t₀ t₁) ℝ,
      (∀ p, dg p = fderiv ℝ G ((p : ParabolicSpaceTime E).space, Z p) (v, dZ p)) ∧
      (∀ (t : Icc t₀ t₁) (x : E),
        HasDerivAt (fun s : ℝ ↦
          HolderSpace.compCompactSupportContDiffSlab hα (hG.of_le (by norm_num)) hsupp Z
            (slabMk (x + s • v) t))
          (dg (slabMk x t)) 0) := by
  let Gx : E × W → ℝ := fun z ↦ fderiv ℝ G z (v, (0 : W))
  let Gw : E × W → (W →L[ℝ] ℝ) :=
    fun z ↦ (fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ E W)
  have hDF : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hGx_cd : ContDiff ℝ 1 Gx :=
    (ContinuousLinearMap.apply ℝ ℝ (v, (0 : W))).contDiff.comp hDF
  have hGw_cd : ContDiff ℝ 1 Gw :=
    ((ContinuousLinearMap.compL ℝ W (E × W) ℝ).flip
      (ContinuousLinearMap.inr ℝ E W)).contDiff.comp hDF
  have hGx_supp : HasCompactSupport Gx :=
    (hsupp.fderiv ℝ).comp_left (g := ContinuousLinearMap.apply ℝ ℝ (v, (0 : W))) (map_zero _)
  have hGw_supp : HasCompactSupport Gw :=
    (hsupp.fderiv ℝ).comp_left
      (g := (ContinuousLinearMap.compL ℝ W (E × W) ℝ).flip (ContinuousLinearMap.inr ℝ E W))
      (map_zero _)
  let dg : HolderSpace α (slab (E := E) t₀ t₁) ℝ :=
    HolderSpace.compCompactSupportContDiffSlab hα hGx_cd hGx_supp Z +
      (ContinuousLinearMap.id ℝ (W →L[ℝ] ℝ)).compHolder₂
        (HolderSpace.compCompactSupportContDiffSlab hα hGw_cd hGw_supp Z) dZ
  refine ⟨dg, fun p ↦ ?_, fun t x ↦ ?_⟩
  · simp only [dg, HolderSpace.add_apply, ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.id_apply, HolderSpace.compCompactSupportContDiffSlab_apply, Gx, Gw,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    rw [← map_add]
    simp
  · have hlin : HasDerivAt (fun s : ℝ ↦ (x + s • v, Z (slabMk (x + s • v) t)))
        (v, dZ (slabMk x t)) 0 := by
      have hx : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      exact hx.prodMk (hdZ t x)
    have hGd : HasFDerivAt G
        (fderiv ℝ G (x + (0 : ℝ) • v, Z (slabMk (x + (0 : ℝ) • v) t)))
        (x + (0 : ℝ) • v, Z (slabMk (x + (0 : ℝ) • v) t)) := by
      simpa using (hG.differentiable (by norm_num) (x, Z (slabMk x t))).hasFDerivAt
    have hcomp := hGd.comp_hasDerivAt (0 : ℝ) hlin
    have heq : fderiv ℝ G (x, Z (slabMk x t)) (v, dZ (slabMk x t)) = dg (slabMk x t) := by
      simp only [dg, HolderSpace.add_apply, ContinuousLinearMap.compHolder₂_apply,
        ContinuousLinearMap.id_apply, HolderSpace.compCompactSupportContDiffSlab_apply, Gx, Gw,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, space_slabMk]
      rw [← map_add]; simp
    simpa only [Function.comp_def, HolderSpace.compCompactSupportContDiffSlab_apply,
      space_slabMk, zero_smul, add_zero, heq] using hcomp

private theorem hasCompactSupport_iteratedFDeriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : HasCompactSupport f) : ∀ k : ℕ, HasCompactSupport (iteratedFDeriv ℝ k f)
  | 0 => by
    refine HasCompactSupport.of_support_subset_isCompact hf fun x hx ↦ ?_
    refine subset_tsupport f ?_
    intro h0
    apply hx
    ext m
    simp [iteratedFDeriv_zero_apply, h0]
  | k + 1 => by
    have ih := hasCompactSupport_iteratedFDeriv hf k
    have hd := ih.fderiv ℝ
    refine HasCompactSupport.of_support_subset_isCompact hd fun x hx ↦ ?_
    refine subset_tsupport (fderiv ℝ (iteratedFDeriv ℝ k f)) ?_
    intro h0
    apply hx
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, h0, map_zero]

/-- A compactly supported `C^{k+1}` function belongs to `CkHolderSpace k α E F` (`α ≤ 1`). -/
def CkHolderSpace.ofCompactSupportContDiff {k : ℕ} {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (hα : α ≤ 1) {f : E → F}
    (hf : ContDiff ℝ (k + 1) f) (hsupp : HasCompactSupport f) : CkHolderSpace k α E F :=
  CkHolderSpace.ofContDiff f (hf.of_le (by norm_cast; omega))
    (fun i hi ↦
      (hasCompactSupport_iteratedFDeriv hsupp i).exists_bound_of_continuous
        (hf.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_succ_of_le hi)))
    (by
      have hk1 : ContDiff ℝ 1 (_root_.iteratedFDeriv ℝ k f) :=
        hf.iteratedFDeriv_right (m := 1) (by rw [add_comm])
      have h := (HolderSpace.ofCompactSupportContDiff hα hk1
        (hasCompactSupport_iteratedFDeriv hsupp k)).memHolder
      have heq : ((HolderSpace.ofCompactSupportContDiff hα hk1
          (hasCompactSupport_iteratedFDeriv hsupp k)).toBoundedContinuousFunction :
            E → E [×k]→L[ℝ] F) = _root_.iteratedFDeriv ℝ k f :=
        funext fun x ↦ by
          rw [HolderSpace.toBoundedContinuousFunction_apply,
            HolderSpace.ofCompactSupportContDiff_apply]
      rwa [heq] at h)

@[simp]
theorem CkHolderSpace.ofCompactSupportContDiff_apply {k : ℕ} {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (hα : α ≤ 1) {f : E → F}
    (hf : ContDiff ℝ (k + 1) f) (hsupp : HasCompactSupport f) (x : E) :
    CkHolderSpace.ofCompactSupportContDiff hα hf hsupp x = f x := by
  simp [CkHolderSpace.ofCompactSupportContDiff, CkHolderSpace.coe_ofContDiff]

/-- Time-independent lift of a compactly supported smooth function to
`ParabolicC2HolderSpace α E ℝ hab` (`α ≤ 1`). -/
def ParabolicC2HolderSpace.ofCompactSupportSmooth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {hab : a < b} (hα : α ≤ 1) {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ) :
    ParabolicC2HolderSpace α E ℝ hab :=
  have hχ3 : ContDiff ℝ 3 χ := hχ.of_le (by simp)
  have hd1' : ContDiff ℝ 2 (fderiv ℝ χ) := hχ3.fderiv_right (m := 2) (by norm_num)
  have hd1 : ContDiff ℝ 1 (fderiv ℝ χ) := hd1'.of_le (by norm_num)
  have hd2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ χ)) := hd1'.fderiv_right (m := 1) (by norm_num)
  let h0 := HolderSpace.ofCompactSupportContDiff hα (hχ3.of_le (by norm_num)) hsupp
  let h1 := HolderSpace.ofCompactSupportContDiff hα hd1 (hsupp.fderiv ℝ)
  let h2 := HolderSpace.ofCompactSupportContDiff hα hd2 ((hsupp.fderiv ℝ).fderiv ℝ)
  ParabolicC2HolderSpace.mk
    (HolderSpace.compSlabSpaceL h0).toBoundedContinuousFunction
    (HolderSpace.compSlabSpaceL h1).toBoundedContinuousFunction
    (HolderSpace.compSlabSpaceL h2) 0
    (fun t x ↦ by
      have hfun : (fun y ↦ (HolderSpace.compSlabSpaceL h0).toBoundedContinuousFunction
          (slabMk y t)) = χ := funext fun y ↦ by
        simp [h0, HolderSpace.toBoundedContinuousFunction_apply]
      rw [hfun]
      simpa [h1, HolderSpace.toBoundedContinuousFunction_apply] using
        ((hχ3.of_le (by norm_num)).differentiable one_ne_zero x).hasFDerivAt)
    (fun t x ↦ by
      have hfun : (fun y ↦ (HolderSpace.compSlabSpaceL h1).toBoundedContinuousFunction
          (slabMk y t)) = fderiv ℝ χ := funext fun y ↦ by
        simp [h1, HolderSpace.toBoundedContinuousFunction_apply]
      rw [hfun]
      simpa [h2] using (hd1.differentiable one_ne_zero x).hasFDerivAt)
    (fun x t ↦ by
      have heq : ParabolicC2HolderSpace.timeExtension hab.le
          (HolderSpace.compSlabSpaceL h0).toBoundedContinuousFunction x = fun _ ↦ χ x := by
        funext s
        simp [ParabolicC2HolderSpace.timeExtension_def, h0]
      rw [heq]
      simpa using hasDerivWithinAt_const (t : ℝ) (Icc a b) (χ x))

@[simp]
theorem ParabolicC2HolderSpace.ofCompactSupportSmooth_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {hab : a < b} (hα : α ≤ 1) {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ) (p : slab (E := E) a b) :
    ParabolicC2HolderSpace.ofCompactSupportSmooth (hab := hab) hα hχ hsupp p =
      χ (p : ParabolicSpaceTime E).space := by
  simp [ParabolicC2HolderSpace.ofCompactSupportSmooth,
    HolderSpace.toBoundedContinuousFunction_apply]

/-- Multiply `u ∈ ParabolicC2HolderSpace α E ℝ hab` by a smooth compactly supported spatial
cutoff `χ : E → ℝ`. -/
def ParabolicC2HolderSpace.mulCompactSupportSmooth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {hab : a < b} (hα : α ≤ 1) {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ)
    (u : ParabolicC2HolderSpace α E ℝ hab) : ParabolicC2HolderSpace α E ℝ hab :=
  (ContinuousLinearMap.mul ℝ ℝ).compParabolicC2Holder₂ hα
    (ParabolicC2HolderSpace.ofCompactSupportSmooth hα hχ hsupp) u

@[simp]
theorem ParabolicC2HolderSpace.mulCompactSupportSmooth_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} {hab : a < b} (hα : α ≤ 1) {χ : E → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ)
    (u : ParabolicC2HolderSpace α E ℝ hab) (p : slab (E := E) a b) :
    ParabolicC2HolderSpace.mulCompactSupportSmooth hα hχ hsupp u p =
      χ (p : ParabolicSpaceTime E).space * u p := by
  simp [ParabolicC2HolderSpace.mulCompactSupportSmooth]

/-- Continuous partial derivatives in space (on open `U ⊆ EuclideanSpace ℝ (Fin n)`) and in time
(within `Icc t₀ t₁`) imply `HasFDerivWithinAt` on `U ×ˢ Icc t₀ t₁`. -/
theorem hasFDerivWithinAt_of_continuous_partials_prod_Icc {n : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {t₀ t₁ : ℝ} (_ht : t₀ < t₁)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → G}
    {dx : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → G}
    {dt : EuclideanSpace ℝ (Fin n) × ℝ → G}
    (hdx_cont : ∀ i, ContinuousOn (dx i) (U ×ˢ Icc t₀ t₁))
    (hdt_cont : ContinuousOn dt (U ×ˢ Icc t₀ t₁))
    (hdx : ∀ i, ∀ x ∈ U, ∀ t ∈ Icc t₀ t₁,
      HasDerivAt (fun s : ℝ ↦ f (x + s • EuclideanSpace.single i 1, t)) (dx i (x, t)) 0)
    (hdt : ∀ x ∈ U, ∀ t ∈ Icc t₀ t₁,
      HasDerivWithinAt (fun s : ℝ ↦ f (x, s)) (dt (x, t)) (Icc t₀ t₁) t)
    {q : EuclideanSpace ℝ (Fin n) × ℝ} (hq : q ∈ U ×ˢ Icc t₀ t₁) :
    HasFDerivWithinAt f
      ((∑ i : Fin n, (ContinuousLinearMap.smulRight
          ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ ℝ)) (dx i q))) +
        ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ _ ℝ) (dt q))
      (U ×ˢ Icc t₀ t₁) q := by
  rcases q with ⟨x, t⟩
  rcases hq with ⟨hxU, htI⟩
  set L : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] G :=
    (∑ i : Fin n, (ContinuousLinearMap.smulRight
        ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ _ ℝ)) (dx i (x, t)))) +
      ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ _ ℝ) (dt (x, t))
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set ε : ℝ := c / (n + 1 : ℝ)
  have hε : 0 < ε := div_pos hc (by positivity)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.1 hU x hxU
  have hcont_t : ∀ᶠ q' in 𝓝[U ×ˢ Icc t₀ t₁] (x, t), ‖dt q' - dt (x, t)‖ < ε := by
    have h := (hdt_cont (x, t) ⟨hxU, htI⟩).tendsto
    rw [Metric.tendsto_nhds] at h
    exact h ε hε |>.mono fun q' hq' ↦ by rwa [dist_eq_norm] at hq'
  have hcont_x : ∀ i : Fin n, ∀ᶠ q' in 𝓝[U ×ˢ Icc t₀ t₁] (x, t),
      ‖dx i q' - dx i (x, t)‖ < ε := fun i ↦ by
    have h := (hdx_cont i (x, t) ⟨hxU, htI⟩).tendsto
    rw [Metric.tendsto_nhds] at h
    exact h ε hε |>.mono fun q' hq' ↦ by rwa [dist_eq_norm] at hq'
  have hall : ∀ᶠ q' in 𝓝[U ×ˢ Icc t₀ t₁] (x, t),
      ‖dt q' - dt (x, t)‖ < ε ∧ ∀ i : Fin n, ‖dx i q' - dx i (x, t)‖ < ε :=
    hcont_t.and (eventually_all.2 hcont_x)
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.1 hall
  set δ : ℝ := min (δ₀ / 2) (δ₁ / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (half_pos hδ₁)
  refine Metric.nhdsWithin_basis_ball.eventually_iff.2 ⟨δ, hδ, ?_⟩
  rintro ⟨y, s⟩ ⟨hdist, hyU, hsI⟩
  rw [Metric.mem_ball] at hdist
  have hdist_y : ‖y - x‖ < δ := by
    have : dist y x ≤ dist (y, s) (x, t) := le_max_left _ _
    rw [dist_eq_norm] at this
    exact this.trans_lt hdist
  have hdist_s : |s - t| < δ := by
    have : dist s t ≤ dist (y, s) (x, t) := le_max_right _ _
    rw [Real.dist_eq] at this
    exact this.trans_lt hdist
  set v : EuclideanSpace ℝ (Fin n) := y - x
  -- Partial coordinate sums along `v`.
  let p (k : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
    x + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k),
      v j • EuclideanSpace.single j (1 : ℝ)
  have hp_norm (k : Fin (n + 1)) (r : ℝ) (hk : (k : ℕ) < n)
      (hr : r ∈ uIcc (0 : ℝ) (v ⟨k, hk⟩)) :
      ‖p ⟨k, Nat.lt_succ_of_lt hk⟩ +
        r • EuclideanSpace.single ⟨k, hk⟩ 1 - x‖ ≤ ‖v‖ := by
    have hnorm_sq :
        ‖p ⟨k, Nat.lt_succ_of_lt hk⟩ +
          r • EuclideanSpace.single ⟨k, hk⟩ 1 - x‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [add_assoc, add_sub_cancel_left, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hsing (l j : Fin n) :
          (EuclideanSpace.single l (1 : ℝ)) j = if j = l then 1 else 0 := by
        simp [EuclideanSpace.single]
      have hcoord :
          ((∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ (l : ℕ) < k),
              v l • EuclideanSpace.single l (1 : ℝ)) +
            r • EuclideanSpace.single (⟨k, hk⟩ : Fin n) (1 : ℝ)) j =
          (if (j : ℕ) < k then v j else if j = ⟨k, hk⟩ then r else 0) := by
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hsing]
        have hsum_apply :
            (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ (l : ℕ) < k),
              v l • EuclideanSpace.single l (1 : ℝ)) j =
            ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ (l : ℕ) < k),
              v l * (if j = l then (1 : ℝ) else 0) := by
          rw [WithLp.ofLp_sum, Finset.sum_apply]
          exact Finset.sum_congr rfl fun l _ ↦ by
            rw [PiLp.smul_apply, smul_eq_mul, hsing]
        rw [hsum_apply]
        by_cases hjk : (j : ℕ) < k
        · have hjne : j ≠ ⟨k, hk⟩ := fun h ↦ by subst h; exact lt_irrefl _ hjk
          simp only [hjk, ↓reduceIte, hjne, mul_zero, add_zero]
          rw [Finset.sum_eq_single j]
          · simp
          · intro l _ hlj; simp [Ne.symm hlj]
          · intro hj; simp [hjk] at hj
        · simp only [hjk, ↓reduceIte]
          have hsum0 : ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ (l : ℕ) < k),
              v l * (if j = l then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun l hl ↦ by
              have hlt : (l : ℕ) < k := (Finset.mem_filter.1 hl).2
              have hne : j ≠ l := fun h ↦ by subst h; exact hjk hlt
              simp [hne]
          rw [hsum0, zero_add]
          by_cases hjeq : j = ⟨k, hk⟩
          · simp [hjeq]
          · simp [hjeq]
      rw [hcoord]
      split_ifs with h1 h2
      · exact le_rfl
      · subst h2
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        rcases le_total 0 (v ⟨k, hk⟩) with hv0 | hv0
        · rw [uIcc_of_le hv0] at hr
          rw [abs_of_nonneg hr.1, abs_of_nonneg hv0]
          nlinarith [hr.1, hr.2]
        · rw [uIcc_of_ge hv0] at hr
          rw [abs_of_nonpos hr.2, abs_of_nonpos hv0]
          nlinarith [hr.1, hr.2]
      · simp [sq_nonneg]
    exact le_of_sq_le_sq hnorm_sq (norm_nonneg _)
  -- Time segment estimate on `[t, s]` at fixed `y`.
  have htime_est : ‖f (y, s) - f (y, t) - (s - t) • dt (x, t)‖ ≤ ε * |s - t| := by
    have hconv : Convex ℝ (uIcc t s) := convex_uIcc t s
    have hsubI : uIcc t s ⊆ Icc t₀ t₁ := uIcc_subset_Icc htI hsI
    have hd_all : ∀ r ∈ uIcc t s,
        HasDerivWithinAt (fun u ↦ f (y, u) - u • dt (x, t))
          (dt (y, r) - dt (x, t)) (uIcc t s) r := fun r hr ↦ by
      have h1 := (hdt y hyU r (hsubI hr)).mono hsubI
      have h2 := ((hasDerivAt_id r).smul_const (dt (x, t))).hasDerivWithinAt (s := uIcc t s)
      simpa only [one_smul, id_eq] using h1.fun_sub h2
    have hbd : ∀ r ∈ uIcc t s, ‖dt (y, r) - dt (x, t)‖ ≤ ε := fun r hr ↦ by
      have hdist_r : dist (y, r) (x, t) < δ₁ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, ?_⟩
        · rw [dist_eq_norm]
          exact hdist_y.trans_le ((min_le_right _ _).trans (by linarith))
        · rw [Real.dist_eq]
          have hrt : |r - t| ≤ |s - t| := by
            rcases le_total t s with hts | hts
            · rw [uIcc_of_le hts] at hr
              rw [abs_of_nonneg (sub_nonneg.2 hr.1), abs_of_nonneg (sub_nonneg.2 hts)]
              linarith [hr.2]
            · rw [uIcc_of_ge hts] at hr
              rw [abs_of_nonpos (sub_nonpos.2 hr.2), abs_of_nonpos (sub_nonpos.2 hts)]
              linarith [hr.1]
          exact hrt.trans_lt (hdist_s.trans_le ((min_le_right _ _).trans (by linarith)))
      exact (hδ₁_spec ⟨Metric.mem_ball.2 hdist_r, hyU, hsubI hr⟩).1.le
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd_all hbd hconv
      left_mem_uIcc right_mem_uIcc
    have heq : (f (y, s) - s • dt (x, t)) - (f (y, t) - t • dt (x, t)) =
        f (y, s) - f (y, t) - (s - t) • dt (x, t) := by
      rw [sub_smul]; abel
    rw [heq, Real.norm_eq_abs] at hmv
    exact hmv
  -- Coordinate segment estimates along each `k : Fin n`.
  have hspace_est (k : Fin n) :
      ‖f (p k.succ, t) - f (p k.castSucc, t) - v k • dx k (x, t)‖ ≤ ε * |v k| := by
    have hstep : p k.succ = p k.castSucc + v k • EuclideanSpace.single k 1 := by
      simp only [p, Fin.val_succ, Fin.val_castSucc]
      rw [add_assoc]
      congr 1
      have hfilt : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < (k : ℕ) + 1) =
          insert k (Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff]
        tauto
      rw [hfilt, Finset.sum_insert (by simp), add_comm]
    rw [hstep]
    have hd_all : ∀ r ∈ uIcc (0 : ℝ) (v k),
        HasDerivWithinAt (fun u ↦ f (p k.castSucc + u • EuclideanSpace.single k 1, t) -
            u • dx k (x, t))
          (dx k (p k.castSucc + r • EuclideanSpace.single k 1, t) - dx k (x, t))
          (uIcc 0 (v k)) r := fun r hr ↦ by
      have hmemU : p k.castSucc + r • EuclideanSpace.single k 1 ∈ U := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        exact (hp_norm ⟨k, Nat.lt_succ_of_lt k.2⟩ r k.2 hr).trans_lt
          (hdist_y.trans_le ((min_le_left _ _).trans (by linarith)))
      have h0 := hdx k (p k.castSucc + r • EuclideanSpace.single k 1) hmemU t htI
      have hlin : HasDerivAt (fun u : ℝ ↦ u - r) 1 r := by
        simpa using (hasDerivAt_id r).sub_const r
      have hcomp := HasDerivAt.scomp (h := fun u : ℝ ↦ u - r) r
        (by simpa only [sub_self] using h0) hlin
      have hfun_eq : (fun u : ℝ ↦ f ((p k.castSucc + r • EuclideanSpace.single k 1) +
            (u - r) • EuclideanSpace.single k 1, t)) =
          fun u : ℝ ↦ f (p k.castSucc + u • EuclideanSpace.single k 1, t) := by
        funext u; congr 2; rw [add_assoc, ← add_smul, add_sub_cancel]
      have h1 : HasDerivAt (fun u : ℝ ↦ f (p k.castSucc + u • EuclideanSpace.single k 1, t))
          (dx k (p k.castSucc + r • EuclideanSpace.single k 1, t)) r := by
        rw [← hfun_eq]
        simpa only [Function.comp_def, one_smul] using hcomp
      have h2 := (hasDerivAt_id r).smul_const (dx k (x, t))
      exact (h1.fun_sub (by simpa only [one_smul, id_eq] using h2)).hasDerivWithinAt
    have hbd : ∀ r ∈ uIcc (0 : ℝ) (v k),
        ‖dx k (p k.castSucc + r • EuclideanSpace.single k 1, t) - dx k (x, t)‖ ≤ ε := by
      intro r hr
      have hmemU : p k.castSucc + r • EuclideanSpace.single k 1 ∈ U := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        exact (hp_norm ⟨k, Nat.lt_succ_of_lt k.2⟩ r k.2 hr).trans_lt
          (hdist_y.trans_le ((min_le_left _ _).trans (by linarith)))
      have hdist_r : dist (p k.castSucc + r • EuclideanSpace.single k 1, t) (x, t) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_lt_iff]
        refine ⟨?_, hδ₁⟩
        rw [dist_eq_norm]
        exact (hp_norm ⟨k, Nat.lt_succ_of_lt k.2⟩ r k.2 hr).trans_lt
          (hdist_y.trans_le ((min_le_right _ _).trans (by linarith)))
      exact ((hδ₁_spec ⟨Metric.mem_ball.2 hdist_r, hmemU, htI⟩).2 k).le
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd_all hbd (convex_uIcc 0 (v k))
      left_mem_uIcc right_mem_uIcc
    have heq : (f (p k.castSucc + v k • EuclideanSpace.single k 1, t) - v k • dx k (x, t)) -
        (f (p k.castSucc + (0 : ℝ) • EuclideanSpace.single k 1, t) -
          (0 : ℝ) • dx k (x, t)) =
        f (p k.castSucc + v k • EuclideanSpace.single k 1, t) - f (p k.castSucc, t) -
          v k • dx k (x, t) := by
      simp only [zero_smul, add_zero, sub_zero]; abel
    rw [heq, sub_zero, Real.norm_eq_abs] at hmv
    exact hmv
  -- Telescope the spatial increments from `p 0 = x` to `p (Fin.last n) = y`.
  have hp0 : p 0 = x := by simp [p]
  have hpn : p (Fin.last n) = y := by
    simp only [p, Fin.val_last]
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n) = Finset.univ :=
      Finset.filter_true_of_mem fun j _ ↦ j.2
    rw [hfilt]
    have hv_sum : ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) = v := by
      ext i
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single i]
      · simp [EuclideanSpace.single]
      · intro j _ hji
        simp [EuclideanSpace.single, Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hv_sum, add_sub_cancel]
  have hteles : f (y, t) - f (x, t) =
      ∑ k : Fin n, (f (p k.succ, t) - f (p k.castSucc, t)) := by
    have haux : ∀ m (hm : m ≤ n),
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < m),
          (f (p k.succ, t) - f (p k.castSucc, t)) =
        f (p ⟨m, Nat.lt_succ_of_le hm⟩, t) - f (p 0, t) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hkm : m < n := Nat.lt_of_succ_le hm
        have hfilt : Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < m + 1) =
            insert ⟨m, hkm⟩ (Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < m)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Nat.lt_succ_iff, le_iff_lt_or_eq, Fin.ext_iff]
          tauto
        rw [hfilt, Finset.sum_insert (by simp), ih (Nat.le_of_lt hkm)]
        have h1 : (⟨m, hkm⟩ : Fin n).succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
        have h2 : (⟨m, hkm⟩ : Fin n).castSucc =
            ⟨m, Nat.lt_succ_of_le (Nat.le_of_lt hkm)⟩ := rfl
        rw [h1, h2]
        abel
    have hfull := haux n le_rfl
    have hfilt : Finset.univ.filter (fun k : Fin n ↦ (k : ℕ) < n) = Finset.univ :=
      Finset.filter_true_of_mem fun k _ ↦ k.2
    rw [hfilt] at hfull
    rw [← hpn, ← hp0]
    exact hfull.symm
  have hL_eval : L ((y, s) - (x, t)) =
      (∑ k : Fin n, v k • dx k (x, t)) + (s - t) • dt (x, t) := by
    simp [L, v]
  have hdecomp : f (y, s) - f (x, t) - L ((y, s) - (x, t)) =
      (f (y, s) - f (y, t) - (s - t) • dt (x, t)) +
        ∑ k : Fin n, (f (p k.succ, t) - f (p k.castSucc, t) - v k • dx k (x, t)) := by
    rw [hL_eval, Finset.sum_sub_distrib, ← hteles]
    abel
  rw [hdecomp]
  have hnorm_v : ∀ k : Fin n, |v k| ≤ ‖(y, s) - (x, t)‖ := fun k ↦ by
    have hk : |v k| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v k
    exact hk.trans (le_max_left ‖y - x‖ ‖s - t‖)
  have hnorm_s : |s - t| ≤ ‖(y, s) - (x, t)‖ := by
    rw [← Real.norm_eq_abs]
    exact le_max_right ‖y - x‖ ‖s - t‖
  calc ‖(f (y, s) - f (y, t) - (s - t) • dt (x, t)) +
        ∑ k : Fin n, (f (p k.succ, t) - f (p k.castSucc, t) - v k • dx k (x, t))‖
      ≤ ‖f (y, s) - f (y, t) - (s - t) • dt (x, t)‖ +
          ∑ k : Fin n, ‖f (p k.succ, t) - f (p k.castSucc, t) - v k • dx k (x, t)‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ ε * |s - t| + ∑ k : Fin n, ε * |v k| :=
        add_le_add htime_est (Finset.sum_le_sum fun k _ ↦ hspace_est k)
    _ ≤ ε * ‖(y, s) - (x, t)‖ + ∑ _k : Fin n, ε * ‖(y, s) - (x, t)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hnorm_s hε.le)
          (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hnorm_v k) hε.le)
    _ = c * ‖(y, s) - (x, t)‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
        simp only [ε]
        field_simp [hpos]
        ring

end Helpers

/-! ### 2. Spatial Jets and Partial Derivatives -/

section SpatialJet

/-- The finite-dimensional real vector space of all spatial partial derivatives up to order `m`
of an `ι_sys`-component function on `EuclideanSpace ℝ (Fin n)`. -/
abbrev SpatialJet (n : ℕ) (ι_sys : Type*) (m : ℕ) : Type _ :=
  (s : Fin (m + 1)) → ι_sys → (Fin s → Fin n) → ℝ

/-- Iterated coordinate partial derivative `∂_{γ 0} ⋯ ∂_{γ (r-1)} f` on
`EuclideanSpace ℝ (Fin n)`. -/
def spatialPartialDeriv (n : ℕ) :
    (r : ℕ) → (Fin r → Fin n) → (EuclideanSpace ℝ (Fin n) → ℝ) →
      EuclideanSpace ℝ (Fin n) → ℝ
  | 0, _, f, x => f x
  | r + 1, γ, f, x =>
      fderiv ℝ (spatialPartialDeriv n r (Fin.tail γ) f) x (EuclideanSpace.single (γ 0) 1)

@[simp]
theorem partialDeriv_zero (n : ℕ) (γ : Fin 0 → Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : spatialPartialDeriv n 0 γ f x = f x := by
  unfold spatialPartialDeriv; rfl

@[simp]
theorem partialDeriv_succ (n r : ℕ) (γ : Fin (r + 1) → Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spatialPartialDeriv n (r + 1) γ f x =
      fderiv ℝ (spatialPartialDeriv n r (Fin.tail γ) f) x (EuclideanSpace.single (γ 0) 1) := by
  unfold spatialPartialDeriv; rfl

theorem partialDeriv_cons (n r : ℕ) (i : Fin n) (γ : Fin r → Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    spatialPartialDeriv n (r + 1) (Fin.cons i γ) f x =
      fderiv ℝ (spatialPartialDeriv n r γ f) x (EuclideanSpace.single i 1) := by
  simp [partialDeriv_succ]

/-- `spatialPartialDeriv` depends only on the germ of `f` at `x`. -/
theorem partialDeriv_congr_nhds {n : ℕ} :
    ∀ (r : ℕ) (γ : Fin r → Fin n) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
      {x : EuclideanSpace ℝ (Fin n)}, f =ᶠ[𝓝 x] g →
      spatialPartialDeriv n r γ f x = spatialPartialDeriv n r γ g x
  | 0, _, _, _, _, h => by rw [partialDeriv_zero, partialDeriv_zero]; exact h.eq_of_nhds
  | r + 1, γ, f, g, x, h => by
    have hev : spatialPartialDeriv n r (Fin.tail γ) f =ᶠ[𝓝 x]
        spatialPartialDeriv n r (Fin.tail γ) g := by
      filter_upwards [eventually_eventually_nhds.2 h] with y hy
      exact partialDeriv_congr_nhds r (Fin.tail γ) hy
    simp only [partialDeriv_succ]
    rw [hev.fderiv_eq]

/-- `spatialPartialDeriv` of a `ParabolicC2HolderSpace` slice at order 1 equals `spatialFDerivL`. -/
theorem partialDeriv_one_parabolic {α : ℝ≥0} {n : ℕ} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ ht) (p : Fin n)
    (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin n)) :
    spatialPartialDeriv n 1 ![p] (fun y ↦ w (slabMk y t)) x =
      ParabolicC2HolderSpace.spatialFDerivL w (slabMk x t) (EuclideanSpace.single p 1) := by
  have h0 : spatialPartialDeriv n 0 (Fin.tail ![p]) (fun y ↦ w (slabMk y t)) =
      fun y ↦ w (slabMk y t) := funext fun y ↦ partialDeriv_zero _ _ _ _
  simp only [partialDeriv_succ, Matrix.cons_val_zero, h0]
  rw [(w.hasSpatialFDerivAt t x).fderiv]

/-- `spatialPartialDeriv` of a `ParabolicC2HolderSpace` slice at order 2 equals
`spatialSecondFDerivL`. -/
theorem partialDeriv_two_parabolic {α : ℝ≥0} {n : ℕ} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ ht) (p q : Fin n)
    (t : Icc t₀ t₁) (x : EuclideanSpace ℝ (Fin n)) :
    spatialPartialDeriv n 2 ![p, q] (fun y ↦ w (slabMk y t)) x =
      ParabolicC2HolderSpace.spatialSecondFDerivL w (slabMk x t)
        (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
  have heq : spatialPartialDeriv n 1 (Fin.tail ![p, q]) (fun y ↦ w (slabMk y t)) =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q 1)) ∘
        (fun y ↦ ParabolicC2HolderSpace.spatialFDerivL w (slabMk y t)) := by
    funext y
    simpa [Fin.tail, Function.comp_def] using partialDeriv_one_parabolic w q t y
  simp only [partialDeriv_succ, Matrix.cons_val_zero, heq]
  have hd := ((ContinuousLinearMap.apply ℝ ℝ
    (EuclideanSpace.single q 1)).hasFDerivAt).comp x (w.hasSpatialSecondFDerivAt t x)
  rw [hd.fderiv]
  rfl

/-- The order-`m` spatial jet of a vector-valued function `u : ι_sys → E_n → ℝ` at `x`. -/
def jetVal (n : ℕ) {ι_sys : Type*} (m : ℕ)
    (u : ι_sys → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    SpatialJet n ι_sys m :=
  fun s k γ ↦ spatialPartialDeriv n s γ (u k) x

@[simp]
theorem jetVal_apply (n : ℕ) {ι_sys : Type*} (m : ℕ)
    (u : ι_sys → EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (s : Fin (m + 1)) (k : ι_sys) (γ : Fin s → Fin n) :
    jetVal n m u x s k γ = spatialPartialDeriv n s γ (u k) x := by
  unfold jetVal; rfl

/-- Open domain in `SpatialJet n ι_sys m` where the 0-th order component lies in `Ω`. -/
def jetDom (n : ℕ) {ι_sys : Type*} (Ω : Set (ι_sys → ℝ)) (m : ℕ) :
    Set (SpatialJet n ι_sys m) :=
  {J | (fun k ↦ J 0 k Fin.elim0) ∈ Ω}

@[simp]
theorem mem_jetDom {n : ℕ} {ι_sys : Type*} {Ω : Set (ι_sys → ℝ)} {m : ℕ}
    {J : SpatialJet n ι_sys m} :
    J ∈ jetDom n Ω m ↔ (fun k ↦ J 0 k Fin.elim0) ∈ Ω := by
  unfold jetDom; rfl

variable {n : ℕ} {ι_sys : Type*} [Fintype ι_sys]

/-- Continuous linear truncation `SpatialJet (m + 1) →L[ℝ] SpatialJet m`. -/
def jetTruncL (m : ℕ) : SpatialJet n ι_sys (m + 1) →L[ℝ] SpatialJet n ι_sys m :=
  LinearMap.toContinuousLinearMap
    { toFun J s k γ := J ⟨s, Nat.lt_succ_of_lt s.2⟩ k γ
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

/-- Continuous linear coordinate-derivative shift `SpatialJet (m + 1) →L[ℝ] SpatialJet m`
corresponding to differentiating in direction `e_i`. -/
def jetShiftL (i : Fin n) (m : ℕ) : SpatialJet n ι_sys (m + 1) →L[ℝ] SpatialJet n ι_sys m :=
  LinearMap.toContinuousLinearMap
    { toFun J s k γ := J ⟨(s : ℕ) + 1, Nat.succ_lt_succ s.2⟩ k (Fin.cons i γ)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

/-- Continuous linear projection to 0-th order values `SpatialJet m →L[ℝ] (ι_sys → ℝ)`. -/
def jetBaseL (m : ℕ) : SpatialJet n ι_sys m →L[ℝ] (ι_sys → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun J k := J 0 k Fin.elim0
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

/-- Continuous linear projection to 1st order `e_i`-derivatives `SpatialJet (m + 1) →L[ℝ]
(ι_sys → ℝ)`. -/
def jetGradL (i : Fin n) (m : ℕ) : SpatialJet n ι_sys (m + 1) →L[ℝ] (ι_sys → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun J k := J ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ k ![i]
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

/-- Continuous linear evaluation at a specific jet coordinate `(s, k, γ)`. -/
def jetCoordL {m : ℕ} (s : Fin (m + 1)) (k : ι_sys) (γ : Fin s → Fin n) :
    SpatialJet n ι_sys m →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun J := J s k γ
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

@[simp]
theorem jetTruncL_apply (m : ℕ) (J : SpatialJet n ι_sys (m + 1)) (s : Fin (m + 1))
    (k : ι_sys) (γ : Fin s → Fin n) :
    jetTruncL m J s k γ = J ⟨s, Nat.lt_succ_of_lt s.2⟩ k γ := by
  unfold jetTruncL; rfl

@[simp]
theorem jetShiftL_apply (i : Fin n) (m : ℕ) (J : SpatialJet n ι_sys (m + 1)) (s : Fin (m + 1))
    (k : ι_sys) (γ : Fin s → Fin n) :
    jetShiftL i m J s k γ = J ⟨(s : ℕ) + 1, Nat.succ_lt_succ s.2⟩ k (Fin.cons i γ) := by
  unfold jetShiftL; rfl

@[simp]
theorem jetBaseL_apply (m : ℕ) (J : SpatialJet n ι_sys m) (k : ι_sys) :
    jetBaseL m J k = J 0 k Fin.elim0 := by
  unfold jetBaseL; rfl

@[simp]
theorem jetGradL_apply (i : Fin n) (m : ℕ) (J : SpatialJet n ι_sys (m + 1)) (k : ι_sys) :
    jetGradL i m J k = J ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ m)⟩ k ![i] := by
  unfold jetGradL; rfl

@[simp]
theorem jetCoordL_apply {m : ℕ} (s : Fin (m + 1)) (k : ι_sys) (γ : Fin s → Fin n)
    (J : SpatialJet n ι_sys m) : jetCoordL s k γ J = J s k γ := by
  unfold jetCoordL; rfl

omit [Fintype ι_sys] in
theorem isOpen_jetDom [Finite ι_sys] {Ω : Set (ι_sys → ℝ)} (hΩ : IsOpen Ω) (m : ℕ) :
    IsOpen (jetDom n Ω m) := by
  rcases nonempty_fintype ι_sys with ⟨_⟩
  have heq : jetDom n Ω m = jetBaseL m ⁻¹' Ω := by
    ext J
    exact Iff.of_eq (congrArg (· ∈ Ω) (funext fun k ↦ (jetBaseL_apply m J k).symm))
  rw [heq]
  exact hΩ.preimage (jetBaseL m).continuous

omit [Fintype ι_sys] in
/-- Pointwise strict ellipticity on `U ×ˢ Ω` upgrades to uniform ellipticity on any compact
subset `K ⊆ U ×ˢ Ω`. -/
theorem exists_uniform_ellipticity_on_isCompact
    {U : Set (EuclideanSpace ℝ (Fin n))} {Ω : Set (ι_sys → ℝ)}
    (A : EuclideanSpace ℝ (Fin n) × (ι_sys → ℝ) → Fin n → Fin n → ℝ)
    (hA_cont : ∀ p q, ContinuousOn (fun z ↦ A z p q) (U ×ˢ Ω))
    (hA_ell : ∀ x ∈ U, ∀ y ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n), ξ ≠ 0 →
      0 < (Matrix.of fun p q ↦ A (x, y) p q).toQuadraticForm' ξ)
    {K : Set (EuclideanSpace ℝ (Fin n) × (ι_sys → ℝ))}
    (hK : IsCompact K) (hKU : K ⊆ U ×ˢ Ω) :
    ∃ lam > 0, ∀ z ∈ K, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun p q ↦ A z p q).toQuadraticForm' ξ := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, zero_lt_one, fun z _ ξ ↦ ?_⟩
    have hξ0 : ξ = 0 := Subsingleton.elim _ _
    subst hξ0
    simp [Matrix.toQuadraticForm'_apply]
  · by_cases hKne : K.Nonempty
    · let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
      have hS_cpt : IsCompact S := isCompact_sphere 0 1
      have hS_ne : S.Nonempty := by
        refine ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1, ?_⟩
        simp [S]
      let Q : (EuclideanSpace ℝ (Fin n) × (ι_sys → ℝ)) ×
          EuclideanSpace ℝ (Fin n) → ℝ :=
        fun p ↦ (Matrix.of fun i j ↦ A p.1 i j).toQuadraticForm' p.2
      have hQ_cont : ContinuousOn Q (K ×ˢ S) := by
        have hQ_eq : Q = fun p ↦ ∑ i : Fin n, ∑ j : Fin n, A p.1 i j * p.2 i * p.2 j := by
          funext ⟨z, ξ⟩
          dsimp only [Q]
          rw [Matrix.toQuadraticForm'_apply]
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hQ_eq]
        have hsum_cont {α_i : Type} [DecidableEq α_i] (s : Finset α_i)
            (f : α_i → (EuclideanSpace ℝ (Fin n) × (ι_sys → ℝ)) ×
              EuclideanSpace ℝ (Fin n) → ℝ)
            (hf : ∀ i ∈ s, ContinuousOn (f i) (K ×ˢ S)) :
            ContinuousOn (fun p ↦ ∑ i ∈ s, f i p) (K ×ˢ S) := by
          induction s using Finset.induction_on with
          | empty => simpa using continuousOn_const
          | @insert a t hat ih =>
            have h1 := hf a (Finset.mem_insert_self a t)
            have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
            simpa only [Finset.sum_insert hat] using h1.fun_add h2
        refine hsum_cont Finset.univ _ fun i _ ↦ hsum_cont Finset.univ _ fun j _ ↦ ?_
        have hAij : ContinuousOn (fun p : (EuclideanSpace ℝ (Fin n) × (ι_sys → ℝ)) ×
            EuclideanSpace ℝ (Fin n) ↦ A p.1 i j) (K ×ˢ S) :=
          ((hA_cont i j).mono hKU).comp continuousOn_fst (fun _ h ↦ h.1)
        have hξi : ContinuousOn (fun p : (EuclideanSpace ℝ (Fin n) × (ι_sys → ℝ)) ×
            EuclideanSpace ℝ (Fin n) ↦ p.2 i) (K ×ˢ S) :=
          ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn
        have hξj : ContinuousOn (fun p : (EuclideanSpace ℝ (Fin n) × (ι_sys → ℝ)) ×
            EuclideanSpace ℝ (Fin n) ↦ p.2 j) (K ×ˢ S) :=
          ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn
        exact (hAij.mul hξi).mul hξj
      obtain ⟨⟨z₀, ξ₀⟩, ⟨hz₀, hξ₀⟩, hmin⟩ :=
        (hK.prod hS_cpt).exists_isMinOn (hKne.prod hS_ne) hQ_cont
      have hξ₀_ne : ξ₀ ≠ 0 := by
        intro h0
        simp [S, h0] at hξ₀
      have hlam : 0 < Q (z₀, ξ₀) :=
        hA_ell z₀.1 (hKU hz₀).1 z₀.2 (hKU hz₀).2 ξ₀ hξ₀_ne
      refine ⟨Q (z₀, ξ₀), hlam, fun z hz ξ ↦ ?_⟩
      by_cases hξ : ξ = 0
      · subst hξ
        simp [Matrix.toQuadraticForm'_apply]
      · let ξ₁ : EuclideanSpace ℝ (Fin n) := ‖ξ‖⁻¹ • ξ
        have hξ₁ : ξ₁ ∈ S := by
          simp [S, ξ₁, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hξ)]
        have hle : Q (z₀, ξ₀) ≤ Q (z, ξ₁) := hmin ⟨hz, hξ₁⟩
        have hhom : Q (z, ξ) = ‖ξ‖ ^ 2 * Q (z, ξ₁) := by
          have hξeq : ξ = ‖ξ‖ • ξ₁ := by
            simp [ξ₁, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hξ)]
          dsimp only [Q]
          conv_lhs => rw [hξeq]
          rw [WithLp.ofLp_smul, QuadraticMap.map_smul, smul_eq_mul, sq]
        change Q (z₀, ξ₀) * ‖ξ‖ ^ 2 ≤ Q (z, ξ)
        rw [hhom]
        nlinarith [sq_nonneg ‖ξ‖]
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      exact ⟨1, zero_lt_one, fun _ h ↦ absurd h (notMem_empty _)⟩

@[simp]
theorem jetVal_zero_apply (n : ℕ) {ι_sys : Type*} (m : ℕ)
    (u : ι_sys → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : ι_sys) :
    jetVal n m u x 0 k Fin.elim0 = u k x := by
  unfold jetVal
  exact partialDeriv_zero n Fin.elim0 (u k) x

@[simp]
theorem jetBaseL_mem_iff {Ω : Set (ι_sys → ℝ)} (m : ℕ) (J : SpatialJet n ι_sys m) :
    jetBaseL m J ∈ Ω ↔ J ∈ jetDom n Ω m := by
  rw [mem_jetDom]
  exact Iff.of_eq (congrArg (· ∈ Ω) (funext fun k ↦ jetBaseL_apply m J k))

theorem jetTruncL_mem_jetDom_iff {Ω : Set (ι_sys → ℝ)} (m : ℕ)
    (J : SpatialJet n ι_sys (m + 1)) :
    jetTruncL m J ∈ jetDom n Ω m ↔ J ∈ jetDom n Ω (m + 1) := by
  rw [mem_jetDom, mem_jetDom]
  exact Iff.of_eq (congrArg (· ∈ Ω) (funext fun k ↦ jetTruncL_apply m J 0 k Fin.elim0))

omit [Fintype ι_sys] in
theorem hasDerivAt_pi_fin {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    {f : ℝ → ∀ i, G i} {f' : ∀ i, G i} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun τ ↦ f τ i) (f' i) t) : HasDerivAt f f' t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hf : HasFDerivAt f
      (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' i)) t :=
    hasFDerivAt_pi.2 fun i ↦ hasDerivAt_iff_hasFDerivAt.1 (h i)
  convert hf using 1
  ext i
  simp

omit [Fintype ι_sys] in
theorem hasDerivWithinAt_pi_fin {ι : Type*} {G : ι → Type*}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)]
    {f : ℝ → ∀ i, G i} {f' : ∀ i, G i} {s : Set ℝ} {t : ℝ}
    (h : ∀ i, HasDerivWithinAt (fun τ ↦ f τ i) (f' i) s t) :
    HasDerivWithinAt f f' s t := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  have hf : HasFDerivWithinAt f
      (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' i)) s t :=
    hasFDerivWithinAt_pi.2 fun i ↦ hasDerivWithinAt_iff_hasFDerivWithinAt.1 (h i)
  convert hf using 1
  ext i
  simp

omit [Fintype ι_sys] in
theorem hasDerivAt_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) : HasDerivAt (fun τ : ℝ ↦ x + τ • v) v 0 := by
  simpa only [id_eq, zero_add, one_smul] using
    (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)

omit [Fintype ι_sys] in
theorem hasDerivAt_comp_add_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) (v : E) :
    HasDerivAt (fun τ : ℝ ↦ f (x + τ • v)) (f' v) 0 := by
  have hx0 : x + (0 : ℝ) • v = x := by simp
  rw [← hx0] at hf
  exact hf.comp_hasDerivAt (0 : ℝ) (hasDerivAt_add_smul x v)

omit [Fintype ι_sys] in
theorem smooth_partialDeriv_of_contDiffOn {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ (r : ℕ) (γ : Fin r → Fin n), ContDiffOn ℝ ∞ (spatialPartialDeriv n r γ f) U
  | 0, γ => by
    have heq : spatialPartialDeriv n 0 γ f = f := funext fun x ↦ partialDeriv_zero n γ f x
    rw [heq]; exact hf
  | r + 1, γ => by
    have ih := smooth_partialDeriv_of_contDiffOn hU hf r (Fin.tail γ)
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (spatialPartialDeriv n r (Fin.tail γ) f)) U := by
      have h := ih.fderivWithin hU.uniqueDiffOn (m := ∞) (by simp)
      refine h.congr fun x hx ↦ ?_
      rw [fderivWithin_of_isOpen hU hx]
    have heq : spatialPartialDeriv n (r + 1) γ f =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (γ 0) 1)) ∘
          fderiv ℝ (spatialPartialDeriv n r (Fin.tail γ) f) :=
      funext fun x ↦ partialDeriv_succ n r γ f x
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single (γ 0) 1)).contDiff.comp_contDiffOn hfd

omit [Fintype ι_sys] in
/-- For any smooth compactly supported `g₀ : EuclideanSpace ℝ (Fin n) → ℝ`, its `C^{2,α}`
difference quotients in direction `v` converge in `C^{2,β}` (`0 < β < α ≤ 1`) to
`fderiv ℝ g₀ · v`. -/
theorem tendsto_diffQuotCk_of_compactSupport_contDiff
    {α β : ℝ≥0} (hβ0 : 0 < β) (hβα : β < α) (hα1 : α ≤ 1)
    {g₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₀_cd : ContDiff ℝ ∞ g₀) (hg₀_supp : HasCompactSupport g₀)
    (v : EuclideanSpace ℝ (Fin n)) :
    let dg₀ : EuclideanSpace ℝ (Fin n) → ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ g₀
    let hdg₀_cd : ContDiff ℝ ∞ dg₀ :=
      (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hg₀_cd.fderiv_right (by simp))
    let hdg₀_supp : HasCompactSupport dg₀ :=
      (hg₀_supp.fderiv ℝ).comp_left (map_zero (ContinuousLinearMap.apply ℝ ℝ v))
    Tendsto
      (fun h : ℝ ↦
        CkHolderSpace.embedL hβα.le (ne_of_gt (hβ0.trans hβα))
          (CkHolderSpace.diffQuotCk h v
            (CkHolderSpace.ofCompactSupportContDiff hα1 (hg₀_cd.of_le (by simp)) hg₀_supp)))
      (𝓝[≠] 0)
      (𝓝 (CkHolderSpace.embedL hβα.le (ne_of_gt (hβ0.trans hβα))
        (CkHolderSpace.ofCompactSupportContDiff (k := 2) hα1
          (hdg₀_cd.of_le (by simp)) hdg₀_supp))) := by
  intro dg₀ hdg₀_cd hdg₀_supp
  let dg_ck : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin n)) ℝ :=
    CkHolderSpace.ofCompactSupportContDiff hα1 (hdg₀_cd.of_le (by simp)) hdg₀_supp
  refine CkHolderSpace.tendsto_embedL_diffQuotCk hβα v _ dg_ck fun m x ↦ ?_
  have hcoe1 : (CkHolderSpace.ofCompactSupportContDiff (k := 2) hα1
      (hg₀_cd.of_le (by simp)) hg₀_supp : EuclideanSpace ℝ (Fin n) → ℝ) = g₀ :=
    funext fun y ↦ CkHolderSpace.ofCompactSupportContDiff_apply _ _ _ y
  have hcoe2 : (dg_ck : EuclideanSpace ℝ (Fin n) → ℝ) = dg₀ :=
    funext fun y ↦ CkHolderSpace.ofCompactSupportContDiff_apply _ _ _ y
  rw [hcoe1, hcoe2]
  have h1 := hasDerivAt_comp_add_smul
    ((hg₀_cd.iteratedFDeriv_right (i := m) (m := 1) (by simp)).differentiable
      one_ne_zero x).hasFDerivAt v
  have heq_deriv : fderiv ℝ (iteratedFDeriv ℝ m g₀) x v = iteratedFDeriv ℝ m dg₀ x := by
    have hiter (j : ℕ) : ∀ y,
        fderiv ℝ (iteratedFDeriv ℝ j g₀) y v = iteratedFDeriv ℝ j dg₀ y := by
      induction j with
      | zero =>
        intro y
        ext w
        let hL0 := (continuousMultilinearCurryFin0 ℝ
          (EuclideanSpace ℝ (Fin n)) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
        have h0 : iteratedFDeriv ℝ 0 g₀ = ⇑hL0 ∘ g₀ :=
          funext fun z ↦ by ext _; simp [hL0]
        rw [h0]
        have hd := (hL0.hasFDerivAt.comp y
          ((hg₀_cd.of_le (by simp)).differentiable one_ne_zero y).hasFDerivAt).fderiv
        rw [hd]
        simp [hL0, dg₀]
      | succ j ihj =>
        intro y
        have hcdj : ContDiff ℝ 2 (iteratedFDeriv ℝ j g₀) :=
          hg₀_cd.iteratedFDeriv_right (i := j) (m := 2) (by simp)
        let hL := (continuousMultilinearCurryLeftEquiv ℝ
          (fun _ : Fin (j + 1) ↦ EuclideanSpace ℝ (Fin n))
          ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
        have hfun : iteratedFDeriv ℝ (j + 1) g₀ =
            ⇑hL ∘ fderiv ℝ (iteratedFDeriv ℝ j g₀) :=
          funext fun z ↦ by rw [iteratedFDeriv_succ_eq_comp_left]; rfl
        have hfun_dg : iteratedFDeriv ℝ (j + 1) dg₀ =
            ⇑hL ∘ fderiv ℝ (iteratedFDeriv ℝ j dg₀) :=
          funext fun z ↦ by rw [iteratedFDeriv_succ_eq_comp_left]; rfl
        have hcomm : fderiv ℝ (iteratedFDeriv ℝ j dg₀) y =
            (ContinuousLinearMap.apply ℝ _ v).comp
              (fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ j g₀)) y) := by
          have heq_j : iteratedFDeriv ℝ j dg₀ =
              (ContinuousLinearMap.apply ℝ _ v) ∘ fderiv ℝ (iteratedFDeriv ℝ j g₀) :=
            funext fun z ↦ (ihj z).symm
          rw [heq_j]
          exact ((ContinuousLinearMap.apply ℝ _ v).hasFDerivAt.comp y
            (((hcdj.fderiv_right (by norm_num)).differentiable
              one_ne_zero y).hasFDerivAt)).fderiv
        have hsym := (hcdj.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
        have hfd1 := (hL.hasFDerivAt.comp y
          (((hcdj.fderiv_right (by norm_num)).differentiable
            one_ne_zero y).hasFDerivAt)).fderiv
        rw [hfun, hfun_dg, hfd1, Function.comp_apply, hcomm]
        ext w
        simp only [hL, ContinuousLinearMap.comp_apply,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearMap.apply_apply,
          continuousMultilinearCurryLeftEquiv_symm_apply]
        exact congrArg (fun M : EuclideanSpace ℝ (Fin n) [×j]→L[ℝ] ℝ ↦ M (Fin.tail w))
          (hsym v (w 0))
    exact hiter m x
  simpa [Function.comp_def, heq_deriv] using h1

end SpatialJet

end TauCeti
