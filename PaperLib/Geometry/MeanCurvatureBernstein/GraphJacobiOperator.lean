module

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphSimonsIdentity
import PaperLib.Geometry.MeanCurvatureBernstein.HolderCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Graphical Beltrami Laplacian and Direct Jacobi Equation

This module develops the intrinsic Laplace–Beltrami operator `Δ_g` on `C²`–`C³` minimal graphs:

1. The Beltrami matrix `√g g^{ij}`, graphical Laplacian `Δ_g`, vanishing divergence of `√g g^{ij}`
   on minimal graphs (`Δ_g f = ∑ g^{ij} ∂ᵢ∂ⱼ f`), integration by parts, intrinsic gradient inner
   product formula, and exact Laplacians of `⟪X_u, w⟫` and `‖X_u‖`.
2. Direct algebraic proof of the gradient elliptic PDE and the pointwise Jacobi equation
   `Δ_g ⟪ν_u, w⟫ + |A_u|² ⟪ν_u, w⟫ = 0` on every `C³` minimal graph.
-/

public section

open Filter Function InnerProductSpace Matrix MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace

open PaperLib.Geometry.MeanCurvatureBernstein (tangentialProj)

namespace TauCeti

/-! ### Section 1: Beltrami matrix, graphical Laplacian, IBP, and coordinate Laplacians -/

section GraphLaplacian

/-- The Beltrami matrix `B(p) = √(1 + ‖p‖²) g⁻¹(p)` with entries `v δᵢⱼ - pᵢ pⱼ / v`. -/
noncomputable def graphBeltramiMatrix {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  √(1 + ‖p‖ ^ 2) • invGraphMetricMatrix p

lemma graphBeltramiMatrix_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    graphBeltramiMatrix p i j =
      √(1 + ‖p‖ ^ 2) * (if i = j then 1 else 0) - p i * p j / √(1 + ‖p‖ ^ 2) := by
  have hv_pos : 0 < √(1 + ‖p‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hv_sq : √(1 + ‖p‖ ^ 2) ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
  simp only [graphBeltramiMatrix, Matrix.smul_apply, smul_eq_mul, invGraphMetricMatrix_apply,
    mul_sub]
  congr 1
  calc √(1 + ‖p‖ ^ 2) * (p i * p j / (1 + ‖p‖ ^ 2))
      = √(1 + ‖p‖ ^ 2) * (p i * p j / (√(1 + ‖p‖ ^ 2) ^ 2)) := by rw [hv_sq]
    _ = p i * p j / √(1 + ‖p‖ ^ 2) := by field_simp [hv_pos.ne']

lemma graphBeltramiMatrix_isSymm {n : ℕ} (p : EuclideanSpace ℝ (Fin n)) :
    (graphBeltramiMatrix p).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, graphBeltramiMatrix_apply, eq_comm]
  ring

@[simp] lemma graphBeltramiMatrix_zero {n : ℕ} :
    graphBeltramiMatrix (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
  ext i j
  simp [graphBeltramiMatrix_apply, Matrix.one_apply]

/-- The Beltrami flux vector `(√g g⁻¹ ∇f)(x)` in `ℝⁿ`. -/
noncomputable def graphBeltramiFlux {n : ℕ}
    (u f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (graphBeltramiMatrix (∇ u x) *ᵥ (∇ f x).ofLp)

lemma graphBeltramiFlux_apply {n : ℕ} (u f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    graphBeltramiFlux u f x i = ∑ j : Fin n, graphBeltramiMatrix (∇ u x) i j * (∇ f x) j := by
  simp [graphBeltramiFlux, Matrix.mulVec, dotProduct]

/-- The graphical Laplace–Beltrami operator `Δ_g f(x) = v⁻¹ ∑ᵢ ∂ᵢ (∑ⱼ (v g^{ij}) ∂ⱼ f)(x)`. -/
noncomputable def graphLaplacian {n : ℕ}
    (u f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (graphAreaElement u x)⁻¹ *
    ∑ i : Fin n, fderiv ℝ (fun y ↦ graphBeltramiFlux u f y i) x (EuclideanSpace.single i 1)

lemma contDiffOn_graphBeltramiMatrix_entry {n k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : IsOpen s)
    (hu : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) u s) (i j : Fin n) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (fun x ↦ graphBeltramiMatrix (∇ u x) i j) s := by
  have hf1 : ContDiffOn ℝ (k : WithTop ℕ∞) (fderiv ℝ u) s :=
    hu.fderiv_of_isOpen hs (by push_cast; rfl)
  have hgrad (l : Fin n) : ContDiffOn ℝ (k : WithTop ℕ∞) (fun x ↦ (∇ u x) l) s := by
    have heq : (fun x ↦ (∇ u x) l) = fun x ↦ fderiv ℝ u x (EuclideanSpace.single l 1) :=
      funext fun x ↦ gradient_euclidean_apply u x l
    rw [heq]; exact hf1.clm_apply contDiffOn_const
  have hden : ContDiffOn ℝ (k : WithTop ℕ∞) (fun x ↦ 1 + ‖∇ u x‖ ^ 2) s := by
    have heq : (fun x ↦ 1 + ‖∇ u x‖ ^ 2) = fun x ↦ 1 + ∑ l : Fin n, ((∇ u x) l) ^ 2 :=
      funext fun x ↦ by rw [EuclideanSpace.real_norm_sq_eq]
    rw [heq]; exact contDiffOn_const.add (ContDiffOn.sum fun l _ ↦ (hgrad l).pow 2)
  have hv : ContDiffOn ℝ (k : WithTop ℕ∞) (fun x ↦ √(1 + ‖∇ u x‖ ^ 2)) s :=
    hden.sqrt fun x _ ↦ by positivity
  have heq : (fun x ↦ graphBeltramiMatrix (∇ u x) i j) = fun x ↦
      √(1 + ‖∇ u x‖ ^ 2) * (if i = j then 1 else 0) -
        (∇ u x) i * (∇ u x) j / √(1 + ‖∇ u x‖ ^ 2) :=
    funext fun x ↦ graphBeltramiMatrix_apply (∇ u x) i j
  rw [heq]
  exact (hv.mul contDiffOn_const).sub
    (((hgrad i).mul (hgrad j)).div hv fun x _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne')

/-- **Beltrami divergence identity**: for any `C²` graph `u`,
`∑ᵢ ∂ᵢ (√g g^{ij})(x) = -H_u(x) (∇ u x)ⱼ`. In particular, it vanishes on minimal graphs. -/
lemma sum_fderiv_graphBeltramiMatrix_eq {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (j : Fin n) :
    (∑ i : Fin n,
      fderiv ℝ (fun y ↦ graphBeltramiMatrix (∇ u y) i j) x (EuclideanSpace.single i 1)) =
      -graphMeanCurvature u x * (∇ u x) j := by
  have hgrad_fd (l : Fin n) : HasFDerivAt (fun y ↦ (∇ u y) l)
      ((fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single l 1)) x := by
    rw [funext fun y ↦ gradient_euclidean_apply u y l]
    exact hu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single l 1)
  have hsum_sq_fd : HasFDerivAt (fun y ↦ 1 + ‖∇ u y‖ ^ 2)
      (∑ l : Fin n, (2 * (∇ u x) l) •
        ((fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single l 1))) x := by
    have heq : (fun y ↦ 1 + ‖∇ u y‖ ^ 2) = fun y ↦ 1 + ∑ l : Fin n, ((∇ u y) l) ^ 2 :=
      funext fun y ↦ by rw [EuclideanSpace.real_norm_sq_eq]
    rw [heq]
    exact (HasFDerivAt.fun_sum fun l _ ↦ by
      simpa [sq, two_mul, add_smul] using (hgrad_fd l).fun_mul (hgrad_fd l)).const_add 1
  have hv_ne : graphAreaElement u x ≠ 0 := graphAreaElement_ne_zero u x
  have hv_fd : HasFDerivAt (graphAreaElement u)
      ((1 / (2 * graphAreaElement u x)) •
        ∑ l : Fin n, (2 * (∇ u x) l) •
          ((fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single l 1))) x := by
    rw [show graphAreaElement u = fun y ↦ √(1 + ‖∇ u y‖ ^ 2) from
      funext fun y ↦ graphAreaElement_apply u y]
    simpa only [Function.comp_def, ← graphAreaElement_apply] using
      (Real.hasDerivAt_sqrt (by positivity)).comp_hasFDerivAt x hsum_sq_fd
  have hdiv_diff (i : Fin n) :
      DifferentiableAt ℝ (fun y ↦ (∇ u y) i / graphAreaElement u y) x := by
    have hinv : DifferentiableAt ℝ (fun y ↦ (graphAreaElement u y)⁻¹) x := by
      simpa [Function.comp_def] using
        ((hasDerivAt_inv hv_ne).comp_hasFDerivAt x hv_fd).differentiableAt
    simpa only [div_eq_mul_inv] using (hgrad_fd i).differentiableAt.fun_mul hinv
  have hterm (i : Fin n) :
      fderiv ℝ (fun y ↦ graphBeltramiMatrix (∇ u y) i j) x (EuclideanSpace.single i 1) =
        (if i = j then
          (graphAreaElement u x)⁻¹ *
            ∑ l : Fin n, (∇ u x) l * graphHessianMatrix u x j l
        else 0) -
        (fderiv ℝ (fun y ↦ (∇ u y) i / graphAreaElement u y) x (EuclideanSpace.single i 1) *
          (∇ u x) j +
         ((∇ u x) i / graphAreaElement u x) * graphHessianMatrix u x i j) := by
    have hfun : (fun y ↦ graphBeltramiMatrix (∇ u y) i j) =
        fun y ↦ graphAreaElement u y * (if i = j then 1 else 0) -
          ((∇ u y) i / graphAreaElement u y) * (∇ u y) j := by
      ext y; rw [graphBeltramiMatrix_apply, graphAreaElement_apply]; ring
    rw [hfun]
    have h1 : HasFDerivAt (fun y ↦ graphAreaElement u y * (if i = j then (1 : ℝ) else 0))
        ((if i = j then (1 : ℝ) else 0) • fderiv ℝ (graphAreaElement u) x) x := by
      simpa [mul_comm] using (hv_fd.differentiableAt.hasFDerivAt.mul_const
        (if i = j then (1 : ℝ) else 0))
    have h2 : HasFDerivAt (fun y ↦ ((∇ u y) i / graphAreaElement u y) * (∇ u y) j)
        (((∇ u x) j) • fderiv ℝ (fun y ↦ (∇ u y) i / graphAreaElement u y) x +
         ((∇ u x) i / graphAreaElement u x) • fderiv ℝ (fun y ↦ (∇ u y) j) x) x := by
      simpa [add_comm] using
        (hdiv_diff i).hasFDerivAt.fun_mul (hgrad_fd j).differentiableAt.hasFDerivAt
    rw [(h1.fun_sub h2).fderiv]
    simp only [sub_apply, add_apply,
      smul_apply, smul_eq_mul, hv_fd.fderiv, (hgrad_fd j).fderiv,
      FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.flip_apply]
    congr 1
    · split_ifs with hij
      · subst hij
        rw [one_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← graphHessianMatrix_apply]; field_simp [hv_ne]
      · simp
    · rw [← graphHessianMatrix_apply]; ring
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul,
    ← graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hu]
  have hcancel : (graphAreaElement u x)⁻¹ *
      (∑ l : Fin n, (∇ u x) l * graphHessianMatrix u x j l) =
      ∑ i : Fin n, (∇ u x) i / graphAreaElement u x * graphHessianMatrix u x i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsym : graphHessianMatrix u x j l = graphHessianMatrix u x l j :=
      congrFun (congrFun (graphHessianMatrix_isSymm hu).eq l) j
    rw [hsym, div_eq_mul_inv]; ring
  linarith [hcancel]

/-- **Non-divergence formula for the graphical Laplacian**: for `C²` `u` and `C²` `f` at `x`,
`Δ_g f(x) = ∑ᵢ∑ⱼ g^{ij}(∇u(x)) ∂ᵢ∂ⱼ f(x) - (H_u(x) / v(x)) ⟪∇u(x), ∇f(x)⟫`.
In particular, on any minimal graph (`H_u(x) = 0`), `Δ_g f(x) = ∑ᵢ∑ⱼ g^{ij}(∇u(x)) ∂ᵢ∂ⱼ f(x)`. -/
theorem graphLaplacian_eq_sum {n : ℕ} {u f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hf : ContDiffAt ℝ 2 f x) :
    graphLaplacian u f x =
      (∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u x) i j * graphHessianMatrix f x i j) -
        (graphAreaElement u x)⁻¹ * graphMeanCurvature u x * ⟪∇ u x, ∇ f x⟫ := by
  obtain ⟨U₀, hU₀_nhds, huU₀⟩ := hu.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨U, hUU₀, hU_open, hUx⟩ := _root_.mem_nhds_iff.mp hU₀_nhds
  have huU : ContDiffOn ℝ 2 u U := huU₀.mono hUU₀
  have hB_diff (i j : Fin n) : DifferentiableAt ℝ (fun y ↦ graphBeltramiMatrix (∇ u y) i j) x :=
    ((contDiffOn_graphBeltramiMatrix_entry (k := 1) hU_open (by simpa using huU) i j)
      |>.differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds hUx)
  have hgf_fd (j : Fin n) : HasFDerivAt (fun y ↦ (∇ f y) j)
      ((fderiv ℝ (fderiv ℝ f) x).flip (EuclideanSpace.single j 1)) x := by
    rw [funext fun y ↦ gradient_euclidean_apply f y j]
    exact hf.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
  have hterm (i : Fin n) :
      fderiv ℝ (fun y ↦ graphBeltramiFlux u f y i) x (EuclideanSpace.single i 1) =
        ∑ j : Fin n,
          (fderiv ℝ (fun y ↦ graphBeltramiMatrix (∇ u y) i j) x (EuclideanSpace.single i 1) *
            (∇ f x) j +
           graphBeltramiMatrix (∇ u x) i j * graphHessianMatrix f x i j) := by
    have hfun : (fun y ↦ graphBeltramiFlux u f y i) =
        fun y ↦ ∑ j : Fin n, graphBeltramiMatrix (∇ u y) i j * (∇ f y) j :=
      funext fun y ↦ graphBeltramiFlux_apply u f y i
    rw [hfun]
    have hsum_fd : HasFDerivAt
        (fun y ↦ ∑ j : Fin n, graphBeltramiMatrix (∇ u y) i j * (∇ f y) j)
        (∑ j : Fin n,
          ((∇ f x) j • fderiv ℝ (fun y ↦ graphBeltramiMatrix (∇ u y) i j) x +
           graphBeltramiMatrix (∇ u x) i j • fderiv ℝ (fun y ↦ (∇ f y) j) x)) x :=
      HasFDerivAt.fun_sum fun j _ ↦ by
        simpa [add_comm] using
          (hB_diff i j).hasFDerivAt.fun_mul (hgf_fd j).differentiableAt.hasFDerivAt
    rw [hsum_fd.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply,
      smul_apply, smul_eq_mul, (hgf_fd _).fderiv, ContinuousLinearMap.flip_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← graphHessianMatrix_apply]; ring
  rw [graphLaplacian]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦
    fderiv ℝ (fun y ↦ graphBeltramiMatrix (∇ u y) i j) x (EuclideanSpace.single i 1) * (∇ f x) j)]
  have hdiv_part : (∑ j : Fin n, ∑ i : Fin n,
      fderiv ℝ (fun y ↦ graphBeltramiMatrix (∇ u y) i j) x (EuclideanSpace.single i 1) *
        (∇ f x) j) = -graphMeanCurvature u x * ⟪∇ u x, ∇ f x⟫ := by
    have h1 : (∑ j : Fin n, ∑ i : Fin n,
        fderiv ℝ (fun y ↦ graphBeltramiMatrix (∇ u y) i j) x (EuclideanSpace.single i 1) *
          (∇ f x) j) =
        ∑ j : Fin n, (-graphMeanCurvature u x * (∇ u x) j) * (∇ f x) j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, sum_fderiv_graphBeltramiMatrix_eq hu j]
    rw [h1, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hhess_part : (graphAreaElement u x)⁻¹ *
      (∑ i : Fin n, ∑ j : Fin n, graphBeltramiMatrix (∇ u x) i j * graphHessianMatrix f x i j) =
      ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u x) i j * graphHessianMatrix f x i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hB : graphBeltramiMatrix (∇ u x) i j =
        graphAreaElement u x * invGraphMetricMatrix (∇ u x) i j := by
      rw [graphBeltramiMatrix, Matrix.smul_apply, smul_eq_mul, ← graphAreaElement_apply]
    rw [hB, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (graphAreaElement_ne_zero u x), one_mul]
  rw [hdiv_part, mul_add, hhess_part]; ring

lemma graphLaplacian_eq_sum_of_minimal {n : ℕ} {u f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hf : ContDiffAt ℝ 2 f x)
    (hH : graphMeanCurvature u x = 0) :
    graphLaplacian u f x =
      ∑ i : Fin n, ∑ j : Fin n, invGraphMetricMatrix (∇ u x) i j * graphHessianMatrix f x i j := by
  rw [graphLaplacian_eq_sum hu hf, hH]; ring

lemma graphLaplacian_at_grad_zero {n : ℕ} {u f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hf : ContDiffAt ℝ 2 f x)
    (hp : ∇ u x = 0) :
    graphLaplacian u f x = ∑ i : Fin n, graphHessianMatrix f x i i := by
  rw [graphLaplacian_eq_sum hu hf, hp, inner_zero_left, mul_zero, sub_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [invGraphMetricMatrix_apply]
  · intro j _ hji; simp [invGraphMetricMatrix_apply, hji.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- **Integration by parts for the graphical Laplacian**: for `C²` `u, f` on an open set `s` and
any compactly supported `C¹` test function `φ` with `tsupport φ ⊆ s`,
`∫_s φ (Δ_g f) √g = -∫_s ⟪∇ φ, √g g⁻¹ ∇ f⟫`. -/
theorem integral_graphLaplacian_mul {m : ℕ} {u f φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 2 u s) (hf : ContDiffOn ℝ 2 f s)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_hc : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ s) :
    ∫ x in s, φ x * graphLaplacian u f x * graphAreaElement u x =
      -∫ x in s, ⟪∇ φ x, graphBeltramiFlux u f x⟫ := by
  have hflux_cd (i : Fin (m + 1)) :
      ContDiffOn ℝ 1 (fun x ↦ graphBeltramiFlux u f x i) s := by
    have heq : (fun x ↦ graphBeltramiFlux u f x i) =
        fun x ↦ ∑ j : Fin (m + 1), graphBeltramiMatrix (∇ u x) i j * (∇ f x) j :=
      funext fun x ↦ graphBeltramiFlux_apply u f x i
    rw [heq]
    have hgf (j : Fin (m + 1)) : ContDiffOn ℝ 1 (fun x ↦ (∇ f x) j) s := by
      have h1 : (fun x ↦ (∇ f x) j) = fun x ↦ fderiv ℝ f x (EuclideanSpace.single j 1) :=
        funext fun x ↦ gradient_euclidean_apply f x j
      rw [h1]; exact (hf.fderiv_of_isOpen hs (by norm_num)).clm_apply contDiffOn_const
    exact ContDiffOn.sum fun j _ ↦
      (contDiffOn_graphBeltramiMatrix_entry (k := 1) hs (by simpa using hu) i j).mul (hgf j)
  have hterm_eq (i : Fin (m + 1)) :
      ∫ x in s, φ x *
          fderiv ℝ (fun y ↦ graphBeltramiFlux u f y i) x (EuclideanSpace.single i 1) =
        -∫ x in s, (∇ φ x) i * graphBeltramiFlux u f x i := by
    let g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ φ x * graphBeltramiFlux u f x i
    have hg_supp : tsupport g ⊆ tsupport φ :=
      closure_minimal (fun x hx ↦ subset_tsupport φ fun h0 ↦ hx (by simp [g, h0]))
        (isClosed_tsupport φ)
    have hg_hc : HasCompactSupport g := hφ_hc.of_isClosed_subset (isClosed_tsupport g) hg_supp
    have hg_cd : ContDiff ℝ 1 g := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ s
      · exact hφ_cd.contDiffAt.mul ((hflux_cd i).contDiffAt (hs.mem_nhds hx))
      · have hnot : x ∉ tsupport g := fun h ↦ hx (hφ_supp (hg_supp h))
        have hev : g =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have h0 := integral_fderiv_eq_zero_of_compact_contDiff hg_cd hg_hc (EuclideanSpace.single i 1)
    have hsplit : ∀ x ∈ s, fderiv ℝ g x (EuclideanSpace.single i 1) =
        (∇ φ x) i * graphBeltramiFlux u f x i +
        φ x * fderiv ℝ (fun y ↦ graphBeltramiFlux u f y i) x (EuclideanSpace.single i 1) := by
      intro x hx
      have h1 := (hφ_cd.differentiable one_ne_zero x).hasFDerivAt
      have h2 := ((hflux_cd i).differentiableOn one_ne_zero).differentiableAt
        (hs.mem_nhds hx) |>.hasFDerivAt
      rw [(h1.fun_mul h2).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul,
        ← gradient_euclidean_apply]
      ring
    have h0_s : ∫ x in s, fderiv ℝ g x (EuclideanSpace.single i 1) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        have hnot : x ∉ tsupport g := fun h ↦ hx (hφ_supp (hg_supp h))
        have hev : g =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        rw [hev.fderiv_eq]; simp]
      exact h0
    have hint1 : IntegrableOn (fun x ↦ (∇ φ x) i * graphBeltramiFlux u f x i) s volume := by
      have hc : ContinuousOn (fun x ↦ (∇ φ x) i * graphBeltramiFlux u f x i) s := by
        have h1 : Continuous (fun x ↦ (∇ φ x) i) := by
          have : (fun x ↦ (∇ φ x) i) = fun x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) :=
            funext fun x ↦ gradient_euclidean_apply φ x i
          rw [this]; exact (hφ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
        exact h1.continuousOn.mul (hflux_cd i).continuousOn
      exact integrableOn_of_continuousOn_support_subset hφ_hc.isCompact hφ_supp hc
        fun x hx ↦ by simp [gradient_of_notMem_tsupport hx]
    have hint2 : IntegrableOn (fun x ↦
        φ x * fderiv ℝ (fun y ↦ graphBeltramiFlux u f y i) x (EuclideanSpace.single i 1)) s
        volume := by
      have hc : ContinuousOn (fun x ↦
          φ x * fderiv ℝ (fun y ↦ graphBeltramiFlux u f y i) x (EuclideanSpace.single i 1)) s :=
        hφ_cd.continuous.continuousOn.mul
          (((hflux_cd i).continuousOn_fderiv_of_isOpen hs le_rfl).clm_apply continuousOn_const)
      exact integrableOn_of_continuousOn_support_subset hφ_hc.isCompact hφ_supp hc
        fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
    rw [setIntegral_congr_fun hs.measurableSet hsplit, integral_add hint1 hint2] at h0_s
    linarith
  have hlhs : ∫ x in s, φ x * graphLaplacian u f x * graphAreaElement u x =
      ∑ i : Fin (m + 1), ∫ x in s,
        φ x * fderiv ℝ (fun y ↦ graphBeltramiFlux u f y i) x (EuclideanSpace.single i 1) := by
    have hfun : EqOn (fun x ↦ φ x * graphLaplacian u f x * graphAreaElement u x)
        (fun x ↦ ∑ i : Fin (m + 1),
          φ x * fderiv ℝ (fun y ↦ graphBeltramiFlux u f y i) x (EuclideanSpace.single i 1)) s := by
      intro x _
      dsimp only
      rw [graphLaplacian]
      have hv : graphAreaElement u x ≠ 0 := graphAreaElement_ne_zero u x
      have hmul : φ x * ((graphAreaElement u x)⁻¹ *
          ∑ i : Fin (m + 1),
            fderiv ℝ (fun y ↦ graphBeltramiFlux u f y i) x (EuclideanSpace.single i 1)) *
          graphAreaElement u x =
          φ x * ∑ i : Fin (m + 1),
            fderiv ℝ (fun y ↦ graphBeltramiFlux u f y i) x (EuclideanSpace.single i 1) := by
        field_simp [hv]
      rw [hmul, Finset.mul_sum]
    rw [setIntegral_congr_fun hs.measurableSet hfun, integral_finsetSum]
    intro i _
    have hc : ContinuousOn (fun x ↦
        φ x * fderiv ℝ (fun y ↦ graphBeltramiFlux u f y i) x (EuclideanSpace.single i 1)) s :=
      hφ_cd.continuous.continuousOn.mul
        (((hflux_cd i).continuousOn_fderiv_of_isOpen hs le_rfl).clm_apply continuousOn_const)
    exact integrableOn_of_continuousOn_support_subset hφ_hc.isCompact hφ_supp hc
      fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  have hrhs : ∫ x in s, ⟪∇ φ x, graphBeltramiFlux u f x⟫ =
      ∑ i : Fin (m + 1), ∫ x in s, (∇ φ x) i * graphBeltramiFlux u f x i := by
    have hfun : EqOn (fun x ↦ ⟪∇ φ x, graphBeltramiFlux u f x⟫)
        (fun x ↦ ∑ i : Fin (m + 1), (∇ φ x) i * graphBeltramiFlux u f x i) s := by
      intro x _
      dsimp only
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    rw [setIntegral_congr_fun hs.measurableSet hfun, integral_finsetSum]
    intro i _
    have hc : ContinuousOn (fun x ↦ (∇ φ x) i * graphBeltramiFlux u f x i) s := by
      have h1 : Continuous (fun x ↦ (∇ φ x) i) := by
        have : (fun x ↦ (∇ φ x) i) = fun x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) :=
          funext fun x ↦ gradient_euclidean_apply φ x i
        rw [this]; exact (hφ_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact h1.continuousOn.mul (hflux_cd i).continuousOn
    exact integrableOn_of_continuousOn_support_subset hφ_hc.isCompact hφ_supp hc
      fun x hx ↦ by simp [gradient_of_notMem_tsupport hx]
  rw [hlhs, hrhs, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hterm_eq i

/-- **Intrinsic tangential gradient inner product in a scaled/rotated graph chart**:
for `φ(y) = x₀ + r • Q (graphImmersion u y)` (`r > 0`) and ambient functions `f, g` differentiable
at `z = φ(y)`,
`⟪P_ν (∇ f z), P_ν (∇ g z)⟫ = r⁻² ∑ᵢ∑ⱼ g^{ij}(∇ u y) (∇ (f ∘ φ) y)ᵢ (∇ (g ∘ φ) y)ⱼ`. -/
theorem inner_tangentialProj_gradient_eq_invGraphMetric {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)}
    (hu : DifferentiableAt ℝ u y) {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1)
    (x₀ : EuclideanSpace ℝ (Fin (n + 1)))
    (Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {f g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : DifferentiableAt ℝ f (x₀ + r • Q (graphImmersion u y)))
    (hg : DifferentiableAt ℝ g (x₀ + r • Q (graphImmersion u y))) :
    let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
      fun y' ↦ x₀ + r • Q (graphImmersion u y')
    let ν : EuclideanSpace ℝ (Fin (n + 1)) := σ • Q (graphUpwardNormal u y)
    ⟪tangentialProj ν (∇ f (φ y)), tangentialProj ν (∇ g (φ y))⟫ =
      r⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ u y) i j * (∇ (f ∘ φ) y) i * (∇ (g ∘ φ) y) j := by
  intro φ ν
  have hσ_abs : |σ| = 1 := by nlinarith [sq_abs σ, abs_nonneg σ]
  have hν : ‖ν‖ = 1 := by
    simp [ν, norm_smul, Real.norm_eq_abs, hσ_abs, Q.norm_map, norm_graphUpwardNormal_eq_one]
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    r • Q.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (graphImmersion u) y)
  have hX_diff : DifferentiableAt ℝ (graphImmersion u) y := by
    let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      ∑ i : Fin n,
        (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i.castSucc (1 : ℝ))
    have hrep : graphImmersion u = fun y' ↦
        L y' + u y' • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
      ext y' j
      simp only [L, PiLp.add_apply, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]
      refine Fin.lastCases ?_ (fun i ↦ ?_) j <;>
        simp [Fin.castSucc_ne_last, Fin.castSucc_inj, Pi.single_apply]
    rw [hrep]
    exact L.differentiableAt.add (hu.smul_const _)
  have hφ_d : HasFDerivAt φ T y := by
    have h1 := (Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp y
      hX_diff.hasFDerivAt).const_smul r
    simpa [φ, T, Function.comp_def] using h1.const_add x₀
  have hcoord_f (i : Fin n) :
      (∇ (f ∘ φ) y) i = ⟪∇ f (φ y), T (EuclideanSpace.single i 1)⟫ := by
    rw [gradient_euclidean_apply, (hf.hasFDerivAt.comp y hφ_d).fderiv,
      ContinuousLinearMap.comp_apply, inner_gradient_left]
  have hcoord_g (i : Fin n) :
      (∇ (g ∘ φ) y) i = ⟪∇ g (φ y), T (EuclideanSpace.single i 1)⟫ := by
    rw [gradient_euclidean_apply, (hg.hasFDerivAt.comp y hφ_d).fderiv,
      ContinuousLinearMap.comp_apply, inner_gradient_left]
  have hT_orth (v : EuclideanSpace ℝ (Fin n)) : ⟪ν, T v⟫ = 0 := by
    change ⟪σ • Q (graphUpwardNormal u y), r • Q (fderiv ℝ (graphImmersion u) y v)⟫ = 0
    rw [real_inner_smul_left, real_inner_smul_right, Q.inner_map_map, real_inner_comm]
    have h0 : ⟪fderiv ℝ (graphImmersion u) y v, graphUpwardNormal u y⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (K := (fderiv ℝ (graphImmersion u) y).range) ⟨v, rfl⟩
        (graphUpwardNormal_mem_orthogonal hu)
    rw [h0, mul_zero, mul_zero]
  -- Decompose any vector `w` in the `T eᵢ` + `ν` basis via `g⁻¹`.
  have hproj_eq (w : EuclideanSpace ℝ (Fin (n + 1))) :
      tangentialProj ν w =
        r⁻¹ ^ 2 • ∑ i : Fin n, ∑ j : Fin n,
          (invGraphMetricMatrix (∇ u y) i j * ⟪w, T (EuclideanSpace.single j 1)⟫) •
            T (EuclideanSpace.single i 1) := by
    let w' : EuclideanSpace ℝ (Fin (n + 1)) :=
      r⁻¹ ^ 2 • ∑ i : Fin n, ∑ j : Fin n,
        (invGraphMetricMatrix (∇ u y) i j * ⟪w, T (EuclideanSpace.single j 1)⟫) •
          T (EuclideanSpace.single i 1)
    have hT_gram (k i : Fin n) :
        ⟪T (EuclideanSpace.single k 1), T (EuclideanSpace.single i 1)⟫ =
          r ^ 2 * graphMetricMatrix (∇ u y) k i := by
      change ⟪r • Q (fderiv ℝ (graphImmersion u) y (EuclideanSpace.single k 1)),
        r • Q (fderiv ℝ (graphImmersion u) y (EuclideanSpace.single i 1))⟫ = _
      rw [real_inner_smul_left, real_inner_smul_right, Q.inner_map_map,
        inner_fderiv_graphImmersion hu, ← gradient_euclidean_apply, ← gradient_euclidean_apply,
        graphMetricMatrix_apply]
      have hsing : ⟪EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫ =
          if k = i then 1 else 0 := by
        rw [EuclideanSpace.inner_single_left, map_one, one_mul]
        change (Pi.single i (1 : ℝ) : Fin n → ℝ) k = _
        rw [Pi.single_apply, eq_comm]
      rw [hsing]; ring
    have hw'_T (k : Fin n) :
        ⟪T (EuclideanSpace.single k 1), w'⟫ = ⟪w, T (EuclideanSpace.single k 1)⟫ := by
      simp only [w', real_inner_smul_right, inner_sum, hT_gram]
      have hre : (∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ u y) i j * ⟪w, T (EuclideanSpace.single j 1)⟫ *
            (r ^ 2 * graphMetricMatrix (∇ u y) k i)) =
          r ^ 2 * ∑ j : Fin n,
            (graphMetricMatrix (∇ u y) * invGraphMetricMatrix (∇ u y)) k j *
              ⟪w, T (EuclideanSpace.single j 1)⟫ := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hre, graphMetricMatrix_mul_invGraphMetricMatrix]
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      field_simp [hr.ne']
    have hdiff_orth : Q.symm (tangentialProj ν w - w') ∈
        (fderiv ℝ (graphImmersion u) y).rangeᗮ := by
      rw [Submodule.mem_orthogonal']
      rintro _ ⟨v, rfl⟩
      have hv : v = ∑ k : Fin n, v k • EuclideanSpace.single k (1 : ℝ) := by
        ext k; simp [Pi.single_apply]
      rw [ContinuousLinearMap.coe_coe, hv, map_sum, inner_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [map_smul, real_inner_smul_right]
      refine mul_eq_zero_of_right _ ?_
      rw [real_inner_comm]
      have hQ : ⟪fderiv ℝ (graphImmersion u) y (EuclideanSpace.single k 1),
          Q.symm (tangentialProj ν w - w')⟫ =
          r⁻¹ * ⟪T (EuclideanSpace.single k 1), tangentialProj ν w - w'⟫ := by
        rw [← Q.inner_map_map, Q.apply_symm_apply]
        change ⟪Q (fderiv ℝ (graphImmersion u) y (EuclideanSpace.single k 1)), _⟫ =
          r⁻¹ * ⟪r • Q (fderiv ℝ (graphImmersion u) y (EuclideanSpace.single k 1)), _⟫
        rw [real_inner_smul_left, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
      rw [hQ, inner_sub_right, hw'_T k, ← inner_tangentialProj_left,
        tangentialProj_apply, hT_orth, zero_smul, sub_zero, real_inner_comm, sub_self, mul_zero]
    have hdiff_ν : ⟪graphUpwardNormal u y, Q.symm (tangentialProj ν w - w')⟫ = 0 := by
      have h1 : ⟪ν, tangentialProj ν w - w'⟫ = 0 := by
        rw [inner_sub_right, inner_tangentialProj_self hν, zero_sub, neg_eq_zero]
        simp only [w', real_inner_smul_right, inner_sum, hT_orth, mul_zero, Finset.sum_const_zero]
      rw [← Q.inner_map_map, Q.apply_symm_apply]
      have h2 : ⟪σ • Q (graphUpwardNormal u y), tangentialProj ν w - w'⟫ = 0 := h1
      rw [real_inner_smul_left] at h2
      have hσ0 : σ ≠ 0 := fun h0 ↦ by rw [h0] at hσ; norm_num at hσ
      exact (mul_eq_zero.mp h2).resolve_left hσ0
    have h0 : Q.symm (tangentialProj ν w - w') = 0 := by
      rw [(mem_orthogonal_fderiv_graphImmersion_iff hu).mp hdiff_orth, hdiff_ν, zero_smul]
    exact sub_eq_zero.mp (Q.symm.injective (h0.trans (map_zero Q.symm).symm))
  rw [inner_tangentialProj_left, tangentialProj_idem hν, hproj_eq (∇ g (φ y)),
    real_inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_right, ← hcoord_f i, ← hcoord_g j]; ring

/-- Every linear ambient coordinate `y ↦ ⟪graphImmersion u y, w⟫` is harmonic on any `C²` minimal
graph. -/
theorem graphLaplacian_inner_graphImmersion {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x)
    (hH : graphMeanCurvature u x = 0) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    graphLaplacian u (fun y ↦ ⟪graphImmersion u y, w⟫) x = 0 := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ∑ k : Fin n, w k.castSucc • (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  have hfun : (fun y ↦ ⟪graphImmersion u y, w⟫) = fun y ↦ L y + w (Fin.last n) * u y := by
    ext y
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [L, graphImmersion_castSucc, graphImmersion_last, RCLike.inner_apply, conj_trivial,
      FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hf_cd : ContDiffAt ℝ 2 (fun y ↦ ⟪graphImmersion u y, w⟫) x := by
    rw [hfun]
    exact L.contDiff.contDiffAt.add (contDiffAt_const.mul hu)
  have hH_eq (i j : Fin n) :
      graphHessianMatrix (fun y ↦ ⟪graphImmersion u y, w⟫) x i j =
        w (Fin.last n) * graphHessianMatrix u x i j := by
    have h1 : (fderiv ℝ fun z ↦ ⟪graphImmersion u z, w⟫) =ᶠ[𝓝 x]
        fun y ↦ L + w (Fin.last n) • fderiv ℝ u y := by
      filter_upwards [hu.eventually (by simp)] with y hy
      have hy_d : DifferentiableAt ℝ u y := hy.differentiableAt (by norm_num)
      rw [hfun]
      exact (L.hasFDerivAt.fun_add (hy_d.hasFDerivAt.const_mul (w (Fin.last n)))).fderiv
    have h2 : HasFDerivAt (fun y ↦ L + w (Fin.last n) • fderiv ℝ u y)
        (w (Fin.last n) • fderiv ℝ (fderiv ℝ u) x) x :=
      ((hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
        one_ne_zero).hasFDerivAt.const_smul (w (Fin.last n)) |>.const_add L
    have h3 : fderiv ℝ (fderiv ℝ (fun z ↦ ⟪graphImmersion u z, w⟫)) x =
        w (Fin.last n) • fderiv ℝ (fderiv ℝ u) x := by
      rw [h1.fderiv_eq, h2.fderiv]
    rw [graphHessianMatrix_apply, graphHessianMatrix_apply, h3, smul_apply, smul_apply,
      smul_eq_mul]
  rw [graphLaplacian_eq_sum_of_minimal hu hf_cd hH]
  have hsum : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ u x) i j * graphHessianMatrix u x i j) = 0 := by
    have h := graphMeanCurvature_eq_sum hu
    rw [hH] at h
    simpa only [graphHessianMatrix_apply] using
      (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (graphAreaElement_ne_zero u x))
  simp_rw [hH_eq]
  have hfact : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ u x) i j * (w (Fin.last n) * graphHessianMatrix u x i j)) =
      w (Fin.last n) * ∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ u x) i j * graphHessianMatrix u x i j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfact, hsum, mul_zero]

/-- **Laplacian of Euclidean distance on a minimal graph**: at any point `x` of a `C²` minimal
graph with `X = graphImmersion u x ≠ 0`,
`Δ_g (‖X‖)(x) = ((n - 1) ‖X‖² + ⟪X, ν_u(x)⟫²) / ‖X‖³`. -/
theorem graphLaplacian_norm_graphImmersion {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x)
    (hH : graphMeanCurvature u x = 0) (hx : graphImmersion u x ≠ 0) :
    graphLaplacian u (fun y ↦ ‖graphImmersion u y‖) x =
      (((n : ℝ) - 1) * ‖graphImmersion u x‖ ^ 2 +
        ⟪graphImmersion u x, graphUpwardNormal u x⟫ ^ 2) / ‖graphImmersion u x‖ ^ 3 := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖graphImmersion u y‖ ^ 2
  let projCLM (k : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) k
  have hF_eq : F = fun y ↦ (∑ k : Fin n, (projCLM k y) ^ 2) + (u y) ^ 2 := by
    ext y
    dsimp only [F, projCLM]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp
  have hF_cd : ContDiffAt ℝ 2 F x := by
    rw [hF_eq]
    exact (ContDiffAt.sum fun k _ ↦ (projCLM k).contDiff.contDiffAt.pow 2).add (hu.pow 2)
  have hF_pos : 0 < F x := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hr_eq : (fun y ↦ ‖graphImmersion u y‖) = fun y ↦ √(F y) :=
    funext fun y ↦ (Real.sqrt_sq (norm_nonneg _)).symm
  have hr_cd : ContDiffAt ℝ 2 (fun y ↦ ‖graphImmersion u y‖) x := by
    rw [hr_eq]; exact hF_cd.sqrt hF_pos.ne'
  set r : ℝ := ‖graphImmersion u x‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hx
  have hr_sq : r ^ 2 = F x := rfl
  -- Compute `∂ᵢ F(x) = 2 (xᵢ + u(x) uᵢ(x))` and `∂ᵢ∂ⱼ F(x) = 2 (gᵢⱼ + u(x) uᵢⱼ(x))`.
  have hDF (y : EuclideanSpace ℝ (Fin n)) (hy : DifferentiableAt ℝ u y) (j : Fin n) :
      fderiv ℝ F y (EuclideanSpace.single j 1) = 2 * (y j + u y * (∇ u y) j) := by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ k : Fin n, (projCLM k z) ^ 2)
        (∑ k : Fin n, (2 * y k) • projCLM k) y :=
      HasFDerivAt.fun_sum fun k _ ↦ by
        simpa [sq, two_mul, add_smul, projCLM] using
          (projCLM k).hasFDerivAt.fun_mul (projCLM k).hasFDerivAt
    have h2 : HasFDerivAt (fun z ↦ (u z) ^ 2) ((2 * u y) • fderiv ℝ u y) y := by
      simpa [sq, two_mul, add_smul] using hy.hasFDerivAt.fun_mul hy.hasFDerivAt
    rw [hF_eq, (h1.fun_add h2).fderiv]
    have hproj_s (k : Fin n) : projCLM k (EuclideanSpace.single j (1 : ℝ)) =
        if k = j then 1 else 0 := by
      change (Pi.single j (1 : ℝ) : Fin n → ℝ) k = _
      rw [Pi.single_apply]
    simp only [add_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, ← gradient_euclidean_apply, hproj_s,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hD2F (i j : Fin n) :
      graphHessianMatrix F x i j =
        2 * (graphMetricMatrix (∇ u x) i j + u x * graphHessianMatrix u x i j) := by
    have hev : (fun y ↦ fderiv ℝ F y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
        fun y ↦ 2 * (projCLM j y + u y * (∇ u y) j) := by
      filter_upwards [hu.eventually (by simp)] with y hy
      exact hDF y (hy.differentiableAt (by norm_num)) j
    have hgu_j : HasFDerivAt (fun y ↦ (∇ u y) j)
        ((fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single j 1)) x := by
      rw [funext fun y ↦ gradient_euclidean_apply u y j]
      exact hu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
    have hprod := (hu.differentiableAt (by norm_num)).hasFDerivAt.fun_mul hgu_j
    have hrhs := ((projCLM j).hasFDerivAt.fun_add hprod).const_mul 2
    have hlhs : HasFDerivAt (fun y ↦ fderiv ℝ F y (EuclideanSpace.single j 1))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
          (fderiv ℝ (fderiv ℝ F) x)) x := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x
          ((hF_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
            one_ne_zero).hasFDerivAt
    have heq := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
      ((hlhs.congr_of_eventuallyEq hev.symm).unique hrhs)
    have hproj_ji : projCLM j (EuclideanSpace.single i (1 : ℝ)) = if j = i then 1 else 0 := by
      change (Pi.single i (1 : ℝ) : Fin n → ℝ) j = _; rw [Pi.single_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      smul_apply, add_apply, smul_eq_mul, hproj_ji, ContinuousLinearMap.flip_apply,
      ← gradient_euclidean_apply] at heq
    rw [graphHessianMatrix_apply, heq, graphMetricMatrix_apply, ← graphHessianMatrix_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; ring
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]; ring
  -- Chain rule for `∂ᵢ∂ⱼ (√F)`.
  have hD2r (i j : Fin n) :
      graphHessianMatrix (fun y ↦ ‖graphImmersion u y‖) x i j =
        graphHessianMatrix F x i j / (2 * r) -
          (fderiv ℝ F x (EuclideanSpace.single i 1) * fderiv ℝ F x (EuclideanSpace.single j 1)) /
            (4 * r ^ 3) := by
    have hev_Fpos : ∀ᶠ y in 𝓝 x, 0 < F y :=
      hF_cd.continuousAt.eventually (Ioi_mem_nhds hF_pos)
    have hev_dr : (fun y ↦ fderiv ℝ (fun z ↦ ‖graphImmersion u z‖) y (EuclideanSpace.single j 1))
        =ᶠ[𝓝 x] fun y ↦ (2 * √(F y))⁻¹ * fderiv ℝ F y (EuclideanSpace.single j 1) := by
      filter_upwards [hev_Fpos, hF_cd.eventually (by simp)] with y hy_pos hy_cd
      have h1 := (Real.hasDerivAt_sqrt hy_pos.ne').comp_hasFDerivAt y
        (hy_cd.differentiableAt (by norm_num)).hasFDerivAt
      rw [hr_eq]
      have h1' : HasFDerivAt (fun z ↦ √(F z)) ((1 / (2 * √(F y))) • fderiv ℝ F y) y := h1
      rw [h1'.fderiv]; simp [smul_eq_mul, one_div]
    have hinv_d : HasFDerivAt (fun y ↦ (2 * √(F y))⁻¹)
        ((-(4 * r ^ 3)⁻¹) • fderiv ℝ F x) x := by
      have hsqrt_d : HasFDerivAt (fun y ↦ √(F y)) ((2 * r)⁻¹ • fderiv ℝ F x) x := by
        simpa [Function.comp_def, ← hr_sq, Real.sqrt_sq hr_pos.le, mul_comm] using
          (Real.hasDerivAt_sqrt hF_pos.ne').comp_hasFDerivAt x
            (hF_cd.differentiableAt (by norm_num)).hasFDerivAt
      have h2s := hsqrt_d.const_mul 2
      have hne : 2 * √(F x) ≠ 0 := by rw [← hr_sq, Real.sqrt_sq hr_pos.le]; positivity
      have hinv := (hasDerivAt_inv hne).comp_hasFDerivAt x h2s
      refine hinv.congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul, ← hr_sq, Real.sqrt_sq hr_pos.le]
      field_simp [hr_pos.ne']; ring
    have hDFj_d : HasFDerivAt (fun y ↦ fderiv ℝ F y (EuclideanSpace.single j 1))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
          (fderiv ℝ (fderiv ℝ F) x)) x := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x
          ((hF_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
            one_ne_zero).hasFDerivAt
    have hprod := hinv_d.fun_mul hDFj_d
    have hlhs : HasFDerivAt
        (fun y ↦ fderiv ℝ (fun z ↦ ‖graphImmersion u z‖) y (EuclideanSpace.single j 1))
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
          (fderiv ℝ (fderiv ℝ (fun z ↦ ‖graphImmersion u z‖)) x)) x := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).hasFDerivAt.comp x
          ((hr_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
            one_ne_zero).hasFDerivAt
    have heq := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
      ((hlhs.congr_of_eventuallyEq hev_dr.symm).unique hprod)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      add_apply, smul_apply, smul_eq_mul,
      ← hr_sq, Real.sqrt_sq hr_pos.le] at heq
    rw [graphHessianMatrix_apply, graphHessianMatrix_apply, heq]
    field_simp [hr_pos.ne']; ring
  -- Evaluate `∑ g^{ij} ∂ᵢ∂ⱼ F = 2 n` and `∑ g^{ij} (∂ᵢ F)(∂ⱼ F) = 4 (r² - ⟪X, ν⟫²)`.
  have hsum_H0 : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ u x) i j * graphHessianMatrix u x i j) = 0 := by
    have h := graphMeanCurvature_eq_sum hu
    rw [hH] at h
    simpa only [graphHessianMatrix_apply] using
      (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (graphAreaElement_ne_zero u x))
  have hsum_F : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ u x) i j * graphHessianMatrix F x i j) = 2 * (n : ℝ) := by
    simp_rw [hD2F, mul_add, mul_left_comm (invGraphMetricMatrix (∇ u x) _ _) 2,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have htr : (∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ u x) i j * graphMetricMatrix (∇ u x) i j) = (n : ℝ) := by
      have h1 : (∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ u x) i j * graphMetricMatrix (∇ u x) i j) =
          Matrix.trace (invGraphMetricMatrix (∇ u x) * graphMetricMatrix (∇ u x)) := by
        rw [Matrix.trace]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsym : graphMetricMatrix (∇ u x) i j = graphMetricMatrix (∇ u x) j i := by
          simp only [graphMetricMatrix_apply, eq_comm]; ring
        rw [hsym]
      rw [h1, invGraphMetricMatrix_mul_graphMetricMatrix, Matrix.trace_one, Fintype.card_fin]
    have hu_part : (∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ u x) i j * (u x * graphHessianMatrix u x i j)) = 0 := by
      have : (∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ u x) i j * (u x * graphHessianMatrix u x i j)) =
          u x * ∑ i : Fin n, ∑ j : Fin n,
            invGraphMetricMatrix (∇ u x) i j * graphHessianMatrix u x i j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [this, hsum_H0, mul_zero]
    rw [htr, hu_part]; ring
  have hsum_DF : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ u x) i j *
        (fderiv ℝ F x (EuclideanSpace.single i 1) * fderiv ℝ F x (EuclideanSpace.single j 1))) =
      4 * (r ^ 2 - ⟪graphImmersion u x, graphUpwardNormal u x⟫ ^ 2) := by
    let p := ∇ u x
    let ξ : EuclideanSpace ℝ (Fin n) := x + u x • p
    have hDF' (k : Fin n) : fderiv ℝ F x (EuclideanSpace.single k 1) = 2 * ξ k := by
      rw [hDF x (hu.differentiableAt (by norm_num)) k]; simp [ξ, p]
    have hq : (∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix p i j * (fderiv ℝ F x (EuclideanSpace.single i 1) *
          fderiv ℝ F x (EuclideanSpace.single j 1))) = 4 * invGraphMetricForm p ξ := by
      rw [← sum_invGraphMetricMatrix_mul_eq_invGraphMetricForm p ξ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hDF' i, hDF' j]; ring
    rw [hq, invGraphMetricForm_apply]
    have hnorm_ξ : ‖ξ‖ ^ 2 = ‖x‖ ^ 2 + 2 * u x * ⟪p, x⟫ + (u x) ^ 2 * ‖p‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [ξ, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm x p, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]
      ring
    have hinner_pξ : ⟪p, ξ⟫ = ⟪p, x⟫ + u x * ‖p‖ ^ 2 := by
      simp only [ξ, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hr2_eq : r ^ 2 = ‖x‖ ^ 2 + (u x) ^ 2 := by
      rw [hr_sq, hF_eq, EuclideanSpace.real_norm_sq_eq]; rfl
    have hXN : ⟪graphImmersion u x, graphUpwardNormal u x⟫ =
        (u x - ⟪p, x⟫) / graphAreaElement u x := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc, PiLp.inner_apply]
      simp only [graphImmersion_castSucc, graphImmersion_last, graphUpwardNormal_castSucc,
        graphUpwardNormal_last, RCLike.inner_apply, conj_trivial, p]
      have h1 : (∑ i : Fin n, -(graphAreaElement u x)⁻¹ * (∇ u x) i * x i) =
          -(graphAreaElement u x)⁻¹ * ∑ i : Fin n, x i * (∇ u x) i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, div_eq_mul_inv]; ring
    have hv_pos : 0 < 1 + ‖p‖ ^ 2 := by positivity
    rw [hnorm_ξ, hinner_pξ, hr2_eq, hXN, div_pow, sq_graphAreaElement]
    field_simp [hv_pos.ne']
    ring
  rw [graphLaplacian_eq_sum_of_minimal hu hr_cd hH]
  simp_rw [hD2r, mul_sub, Finset.sum_sub_distrib, ← mul_div_assoc, ← Finset.sum_div]
  rw [hsum_F, hsum_DF]
  field_simp [hr_pos.ne']
  ring

end GraphLaplacian

/-! ### Section 2: Direct algebraic proof of the Jacobi equation on `C³` minimal graphs -/

section JacobiEquation

lemma graphHessianMatrix_symm_apply {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (i j : Fin n) :
    graphHessianMatrix u x i j = graphHessianMatrix u x j i := by
  rw [graphHessianMatrix_apply, graphHessianMatrix_apply]
  exact (hu.isSymmSndFDerivAt (by simp)).eq _ _

lemma contDiffAt_grad_coord {n k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) u x) (j : Fin n) :
    ContDiffAt ℝ (k : WithTop ℕ∞) (fun y ↦ (∇ u y) j) x := by
  have heq : (fun y ↦ (∇ u y) j) = fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1) :=
    funext fun y ↦ gradient_euclidean_apply u y j
  rw [heq]
  exact (hu.fderiv_right (by norm_cast)).clm_apply contDiffAt_const

lemma contDiffAt_graphAreaElement {n k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) u x) :
    ContDiffAt ℝ (k : WithTop ℕ∞) (graphAreaElement u) x := by
  have heq : graphAreaElement u = fun y ↦ √(1 + ∑ l : Fin n, ((∇ u y) l) ^ 2) :=
    funext fun y ↦ by rw [graphAreaElement_apply, EuclideanSpace.real_norm_sq_eq]
  rw [heq]
  refine (contDiffAt_const.add (ContDiffAt.sum fun l _ ↦
    (contDiffAt_grad_coord hu l).pow 2)).sqrt ?_
  rw [← EuclideanSpace.real_norm_sq_eq]; positivity

lemma contDiffAt_graphHessianMatrix_entry {n k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ ((k + 2 : ℕ) : WithTop ℕ∞) u x) (i j : Fin n) :
    ContDiffAt ℝ (k : WithTop ℕ∞) (fun y ↦ graphHessianMatrix u y i j) x := by
  have heq : (fun y ↦ graphHessianMatrix u y i j) =
      fun y ↦ (fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1) :=
    funext fun y ↦ graphHessianMatrix_apply u y i j
  rw [heq]
  have hf1 : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fderiv ℝ u) x :=
    hu.fderiv_right (by norm_cast)
  have hf2 : ContDiffAt ℝ (k : WithTop ℕ∞) (fderiv ℝ (fderiv ℝ u)) x :=
    hf1.fderiv_right (by norm_cast)
  exact (hf2.clm_apply contDiffAt_const).clm_apply contDiffAt_const

lemma fderiv_grad_coord_eq_graphHessianMatrix {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (i j : Fin n) :
    fderiv ℝ (fun y ↦ (∇ u y) j) x (EuclideanSpace.single i 1) = graphHessianMatrix u x i j := by
  have h1 : HasFDerivAt (fun y ↦ (∇ u y) j)
      ((fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single j 1)) x := by
    rw [funext fun y ↦ gradient_euclidean_apply u y j]
    exact hu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
  rw [h1.fderiv, ContinuousLinearMap.flip_apply, graphHessianMatrix_apply]

lemma fderiv_inv_graphAreaElement {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (j : Fin n) :
    fderiv ℝ (fun z ↦ (graphAreaElement u z)⁻¹) x (EuclideanSpace.single j 1) =
      -(graphAreaElement u x)⁻¹ ^ 3 *
        ∑ l : Fin n, (∇ u x) l * graphHessianMatrix u x l j := by
  have hgrad_fd (l : Fin n) : HasFDerivAt (fun z ↦ (∇ u z) l)
      ((fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single l 1)) x := by
    rw [funext fun z ↦ gradient_euclidean_apply u z l]
    exact hu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single l 1)
  have hden_fd : HasFDerivAt (fun z ↦ 1 + ‖∇ u z‖ ^ 2)
      (∑ l : Fin n, (2 * (∇ u x) l) •
        ((fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single l 1))) x := by
    have heq : (fun z ↦ 1 + ‖∇ u z‖ ^ 2) = fun z ↦ 1 + ∑ l : Fin n, ((∇ u z) l) ^ 2 :=
      funext fun z ↦ by rw [EuclideanSpace.real_norm_sq_eq]
    rw [heq]
    exact (HasFDerivAt.fun_sum fun l _ ↦ by
      simpa [sq, two_mul, add_smul] using (hgrad_fd l).fun_mul (hgrad_fd l)).const_add 1
  have hv_ne : graphAreaElement u x ≠ 0 := graphAreaElement_ne_zero u x
  have hv_fd : HasFDerivAt (graphAreaElement u)
      ((1 / (2 * graphAreaElement u x)) • ∑ l : Fin n, (2 * (∇ u x) l) •
        ((fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single l 1))) x := by
    have h1 := (Real.hasDerivAt_sqrt (by positivity : (1 + ‖∇ u x‖ ^ 2) ≠ 0)).comp_hasFDerivAt
      x hden_fd
    simpa only [Function.comp_def, ← graphAreaElement_apply] using h1
  have hinv_fd : HasFDerivAt (fun z ↦ (graphAreaElement u z)⁻¹)
      ((-((graphAreaElement u x) ^ 2)⁻¹) • ((1 / (2 * graphAreaElement u x)) •
        ∑ l : Fin n, (2 * (∇ u x) l) •
          ((fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single l 1)))) x :=
    (hasDerivAt_inv hv_ne).comp_hasFDerivAt x hv_fd
  rw [hinv_fd.fderiv]
  simp only [smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.flip_apply, ← graphHessianMatrix_apply]
  have hsum : (∑ l : Fin n, 2 * (∇ u x) l * graphHessianMatrix u x j l) =
      2 * ∑ l : Fin n, (∇ u x) l * graphHessianMatrix u x l j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [graphHessianMatrix_symm_apply hu j l]; ring
  rw [hsum]; field_simp [hv_ne]

lemma fderiv_graphHessianMatrix_eq_hessian_grad {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 3 u x) (i j k : Fin n) :
    fderiv ℝ (fun y ↦ graphHessianMatrix u y i j) x (EuclideanSpace.single k 1) =
      graphHessianMatrix (fun y ↦ (∇ u y) k) x i j := by
  have hg (l : Fin n) : ContDiffAt ℝ 2 (fun y ↦ (∇ u y) l) x :=
    contDiffAt_grad_coord (k := 2) (by simpa using hu) l
  have hev1 : (fun y ↦ graphHessianMatrix u y i j) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fun z ↦ (∇ u z) j) y (EuclideanSpace.single i 1) := by
    filter_upwards [hu.eventually (by simp)] with y hy
    exact (fderiv_grad_coord_eq_graphHessianMatrix (hy.of_le (by norm_num)) i j).symm
  have hstep1 : fderiv ℝ (fun y ↦ graphHessianMatrix u y i j) x (EuclideanSpace.single k 1) =
      graphHessianMatrix (fun y ↦ (∇ u y) j) x k i := by
    rw [hev1.fderiv_eq]
    have hfd := (hg j).hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single i 1)
    rw [hfd.fderiv, ContinuousLinearMap.flip_apply, graphHessianMatrix_apply]
  have hstep2 : graphHessianMatrix (fun y ↦ (∇ u y) j) x k i =
      graphHessianMatrix (fun y ↦ (∇ u y) j) x i k :=
    graphHessianMatrix_symm_apply (hg j) k i
  have hev2 : (fun y ↦ fderiv ℝ (fun z ↦ (∇ u z) j) y (EuclideanSpace.single k 1)) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fun z ↦ (∇ u z) k) y (EuclideanSpace.single j 1) := by
    filter_upwards [hu.eventually (by simp)] with y hy
    have hy2 : ContDiffAt ℝ 2 u y := hy.of_le (by norm_num)
    rw [fderiv_grad_coord_eq_graphHessianMatrix hy2 k j,
      fderiv_grad_coord_eq_graphHessianMatrix hy2 j k]
    exact graphHessianMatrix_symm_apply hy2 k j
  rw [hstep1, hstep2]
  have hfd_j := (hg j).hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single k 1)
  have hfd_k := (hg k).hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
  have h1 : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ (∇ u z) j) y (EuclideanSpace.single k 1)) x
      (EuclideanSpace.single i 1) = graphHessianMatrix (fun y ↦ (∇ u y) j) x i k := by
    rw [hfd_j.fderiv, ContinuousLinearMap.flip_apply, graphHessianMatrix_apply]
  have h2 : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ (∇ u z) k) y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1) = graphHessianMatrix (fun y ↦ (∇ u y) k) x i j := by
    rw [hfd_k.fderiv, ContinuousLinearMap.flip_apply, graphHessianMatrix_apply]
  rw [← h1, hev2.fderiv_eq, h2]

/-- Explicit algebraic expansion of `|A_u(x)|²` in terms of `p = ∇u(x)`, `H = D²u(x)`, and
`q_j = ∑_l p_l H_{lj}`. -/
lemma graphSecondFFNormSq_eq_expanded {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    graphSecondFFNormSq u x =
      (1 + ‖∇ u x‖ ^ 2)⁻¹ *
        ((∑ i : Fin n, ∑ j : Fin n, graphHessianMatrix u x i j ^ 2) -
          2 * (1 + ‖∇ u x‖ ^ 2)⁻¹ *
            (∑ i : Fin n, (∑ l : Fin n, (∇ u x) l * graphHessianMatrix u x l i) ^ 2) +
          (1 + ‖∇ u x‖ ^ 2)⁻¹ ^ 2 *
            (∑ i : Fin n, (∇ u x) i *
              (∑ l : Fin n, (∇ u x) l * graphHessianMatrix u x l i)) ^ 2) := by
  let p := ∇ u x
  let H := graphHessianMatrix u x
  let v2 : ℝ := 1 + ‖p‖ ^ 2
  let q : Fin n → ℝ := fun j ↦ ∑ l : Fin n, p l * H l j
  have hsym (i j : Fin n) : H i j = H j i := graphHessianMatrix_symm_apply hu i j
  have hM (i j : Fin n) :
      (invGraphMetricMatrix p * H) i j = H i j - p i * v2⁻¹ * q j := by
    rw [Matrix.mul_apply]
    simp_rw [invGraphMetricMatrix_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [div_eq_mul_inv]; ring
  rw [graphSecondFFNormSq_apply, inv_pow, sq_graphAreaElement]
  congr 1
  change ∑ i : Fin n, ((invGraphMetricMatrix p * H) * (invGraphMetricMatrix p * H)) i i = _
  have hdiag (i : Fin n) :
      ((invGraphMetricMatrix p * H) * (invGraphMetricMatrix p * H)) i i =
        ∑ j : Fin n, (H i j ^ 2 - p i * v2⁻¹ * q j * H i j - p j * v2⁻¹ * q i * H i j +
          v2⁻¹ ^ 2 * (p i * q i) * (p j * q j)) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hM i j, hM j i, hsym j i]; ring
  simp_rw [hdiag, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ht1 : (∑ i : Fin n, ∑ j : Fin n, p i * v2⁻¹ * q j * H i j) =
      v2⁻¹ * ∑ j : Fin n, q j ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have : (∑ i : Fin n, p i * v2⁻¹ * q j * H i j) =
        v2⁻¹ * q j * ∑ i : Fin n, p i * H i j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [this]; change v2⁻¹ * q j * q j = v2⁻¹ * q j ^ 2; ring
  have ht2 : (∑ i : Fin n, ∑ j : Fin n, p j * v2⁻¹ * q i * H i j) =
      v2⁻¹ * ∑ i : Fin n, q i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : (∑ j : Fin n, p j * v2⁻¹ * q i * H i j) =
        v2⁻¹ * q i * ∑ j : Fin n, p j * H j i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsym i j]; ring
    rw [this]; change v2⁻¹ * q i * q i = v2⁻¹ * q i ^ 2; ring
  have ht3 : (∑ i : Fin n, ∑ j : Fin n, v2⁻¹ ^ 2 * (p i * q i) * (p j * q j)) =
      v2⁻¹ ^ 2 * (∑ i : Fin n, p i * q i) ^ 2 := by
    conv_rhs => rw [sq (∑ i : Fin n, p i * q i), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [ht1, ht2, ht3]; ring

lemma graphLaplacian_mul_of_minimal {n : ℕ} {u f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (hH : graphMeanCurvature u x = 0) :
    graphLaplacian u (fun y ↦ f y * g y) x =
      g x * graphLaplacian u f x + f x * graphLaplacian u g x +
        2 * ∑ i : Fin n, ∑ j : Fin n,
          invGraphMetricMatrix (∇ u x) i j * ((∇ f x) i * (∇ g x) j) := by
  have hhess (i j : Fin n) :
      graphHessianMatrix (fun y ↦ f y * g y) x i j =
        g x * graphHessianMatrix f x i j + f x * graphHessianMatrix g x i j +
          (∇ f x) i * (∇ g x) j + (∇ f x) j * (∇ g x) i := by
    have hev : (fun y ↦ fderiv ℝ (fun z ↦ f z * g z) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
        fun y ↦ g y * (∇ f y) j + f y * (∇ g y) j := by
      filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hyf hyg
      have hdf := (hyf.differentiableAt (by norm_num)).hasFDerivAt
      have hdg := (hyg.differentiableAt (by norm_num)).hasFDerivAt
      rw [(hdf.fun_mul hdg).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, ← gradient_euclidean_apply]; ring
    have hdf_j : HasFDerivAt (fun y ↦ (∇ f y) j)
        ((fderiv ℝ (fderiv ℝ f) x).flip (EuclideanSpace.single j 1)) x := by
      rw [funext fun y ↦ gradient_euclidean_apply f y j]
      exact hf.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
    have hdg_j : HasFDerivAt (fun y ↦ (∇ g y) j)
        ((fderiv ℝ (fderiv ℝ g) x).flip (EuclideanSpace.single j 1)) x := by
      rw [funext fun y ↦ gradient_euclidean_apply g y j]
      exact hg.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
    have h1 := ((hg.differentiableAt (by norm_num)).hasFDerivAt.fun_mul hdf_j).fun_add
      ((hf.differentiableAt (by norm_num)).hasFDerivAt.fun_mul hdg_j)
    have hfg_cd : ContDiffAt ℝ 2 (fun z ↦ f z * g z) x := hf.mul hg
    have hlhs := hfg_cd.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
    have heq := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
      ((hlhs.congr_of_eventuallyEq hev.symm).unique h1)
    simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply, smul_eq_mul,
      ← gradient_euclidean_apply, ← graphHessianMatrix_apply] at heq
    rw [heq]; ring
  rw [graphLaplacian_eq_sum_of_minimal hu (hf.mul hg) hH,
    graphLaplacian_eq_sum_of_minimal hu hf hH, graphLaplacian_eq_sum_of_minimal hu hg hH]
  simp_rw [hhess, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ u x) i j * (g x * graphHessianMatrix f x i j)) =
      g x * ∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ u x) i j * graphHessianMatrix f x i j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ u x) i j * (f x * graphHessianMatrix g x i j)) =
      f x * ∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ u x) i j * graphHessianMatrix g x i j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h3 : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ u x) i j * ((∇ f x) j * (∇ g x) i)) =
      ∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ u x) i j * ((∇ f x) i * (∇ g x) j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsym : invGraphMetricMatrix (∇ u x) j i = invGraphMetricMatrix (∇ u x) i j := by
      simp only [invGraphMetricMatrix_apply, eq_comm]; ring
    rw [hsym]
  rw [h1, h2, h3]; ring

lemma fderiv_invGraphMetricMatrix_entry {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (i j k : Fin n) :
    fderiv ℝ (fun y ↦ invGraphMetricMatrix (∇ u y) i j) x (EuclideanSpace.single k 1) =
      -(1 + ‖∇ u x‖ ^ 2)⁻¹ *
          (graphHessianMatrix u x k i * (∇ u x) j + (∇ u x) i * graphHessianMatrix u x k j) +
        2 * (1 + ‖∇ u x‖ ^ 2)⁻¹ ^ 2 * (∇ u x) i * (∇ u x) j *
          (∑ l : Fin n, (∇ u x) l * graphHessianMatrix u x l k) := by
  have hgrad_fd (l : Fin n) : HasFDerivAt (fun y ↦ (∇ u y) l)
      ((fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single l 1)) x := by
    rw [funext fun y ↦ gradient_euclidean_apply u y l]
    exact hu.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single l 1)
  have hden_fd : HasFDerivAt (fun y ↦ 1 + ‖∇ u y‖ ^ 2)
      (∑ l : Fin n, (2 * (∇ u x) l) •
        ((fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single l 1))) x := by
    have heq : (fun y ↦ 1 + ‖∇ u y‖ ^ 2) = fun y ↦ 1 + ∑ l : Fin n, ((∇ u y) l) ^ 2 :=
      funext fun y ↦ by rw [EuclideanSpace.real_norm_sq_eq]
    rw [heq]
    exact (HasFDerivAt.fun_sum fun l _ ↦ by
      simpa [sq, two_mul, add_smul] using (hgrad_fd l).fun_mul (hgrad_fd l)).const_add 1
  have hden_ne : 1 + ‖∇ u x‖ ^ 2 ≠ 0 := by positivity
  have hinv_fd : HasFDerivAt (fun y ↦ (1 + ‖∇ u y‖ ^ 2)⁻¹)
      ((-((1 + ‖∇ u x‖ ^ 2) ^ 2)⁻¹) •
        ∑ l : Fin n, (2 * (∇ u x) l) •
          ((fderiv ℝ (fderiv ℝ u) x).flip (EuclideanSpace.single l 1))) x :=
    (hasDerivAt_inv hden_ne).comp_hasFDerivAt x hden_fd
  have hfun : (fun y ↦ invGraphMetricMatrix (∇ u y) i j) =
      fun y ↦ (if i = j then (1 : ℝ) else 0) - ((∇ u y) i * (∇ u y) j) * (1 + ‖∇ u y‖ ^ 2)⁻¹ := by
    ext y; rw [invGraphMetricMatrix_apply, div_eq_mul_inv]
  rw [hfun]
  have hprod := ((hgrad_fd i).fun_mul (hgrad_fd j)).fun_mul hinv_fd
  have hsub := (hasFDerivAt_const (if i = j then (1 : ℝ) else 0) x).fun_sub hprod
  rw [hsub.fderiv]
  simp only [zero_sub, neg_apply, add_apply, smul_apply, smul_eq_mul, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.flip_apply, ← graphHessianMatrix_apply]
  have hq : (∑ l : Fin n, 2 * (∇ u x) l * graphHessianMatrix u x k l) =
      2 * ∑ l : Fin n, (∇ u x) l * graphHessianMatrix u x l k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [graphHessianMatrix_symm_apply hu k l]; ring
  rw [hq, ← inv_pow]; ring

/-- **Laplacian of a gradient coordinate on a `C³` minimal graph**:
`Δ_g (u_k) = 2 v⁻² (H q)_k - 2 v⁻⁴ α q_k`. -/
theorem graphLaplacian_grad_coord {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 3 u x)
    (hH : ∀ᶠ y in 𝓝 x, graphMeanCurvature u y = 0) (k : Fin n) :
    graphLaplacian u (fun y ↦ (∇ u y) k) x =
      2 * (1 + ‖∇ u x‖ ^ 2)⁻¹ *
          (∑ i : Fin n, graphHessianMatrix u x k i *
            (∑ l : Fin n, (∇ u x) l * graphHessianMatrix u x l i)) -
        2 * (1 + ‖∇ u x‖ ^ 2)⁻¹ ^ 2 *
          (∑ i : Fin n, (∇ u x) i * (∑ l : Fin n, (∇ u x) l * graphHessianMatrix u x l i)) *
          (∑ l : Fin n, (∇ u x) l * graphHessianMatrix u x l k) := by
  have hu2 : ContDiffAt ℝ 2 u x := hu.of_le (by norm_num)
  have hgk_cd : ContDiffAt ℝ 2 (fun y ↦ (∇ u y) k) x :=
    contDiffAt_grad_coord (k := 2) (by simpa using hu) k
  have hH_x : graphMeanCurvature u x = 0 := hH.self_of_nhds
  have hev_zero : (fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ u y) i j * graphHessianMatrix u y i j) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hu.eventually (by simp), hH] with y hy hyH
    have h := graphMeanCurvature_eq_sum (hy.of_le (by norm_num))
    rw [hyH] at h
    simpa only [graphHessianMatrix_apply] using
      (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero (graphAreaElement_ne_zero u y))
  have hg_diff (i j : Fin n) : DifferentiableAt ℝ (fun y ↦ invGraphMetricMatrix (∇ u y) i j) x := by
    have h1 : ContDiffAt ℝ 2 (fun y ↦ invGraphMetricMatrix (∇ u y) i j) x := by
      have heq : (fun y ↦ invGraphMetricMatrix (∇ u y) i j) =
          fun y ↦ (if i = j then (1 : ℝ) else 0) -
            (∇ u y) i * (∇ u y) j / (1 + ∑ l : Fin n, ((∇ u y) l) ^ 2) :=
        funext fun y ↦ by rw [invGraphMetricMatrix_apply, EuclideanSpace.real_norm_sq_eq]
      rw [heq]
      refine contDiffAt_const.sub
        (((contDiffAt_grad_coord (k := 2) (by simpa using hu) i).mul
          (contDiffAt_grad_coord (k := 2) (by simpa using hu) j)).div
          (contDiffAt_const.add (ContDiffAt.sum fun l _ ↦
            (contDiffAt_grad_coord (k := 2) (by simpa using hu) l).pow 2)) ?_)
      rw [← EuclideanSpace.real_norm_sq_eq]; positivity
    exact h1.differentiableAt (by norm_num)
  have hH_diff (i j : Fin n) : DifferentiableAt ℝ (fun y ↦ graphHessianMatrix u y i j) x :=
    (contDiffAt_graphHessianMatrix_entry (k := 1) (by simpa using hu) i j).differentiableAt
      one_ne_zero
  have hsum_fd : HasFDerivAt
      (fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ u y) i j * graphHessianMatrix u y i j)
      (∑ i : Fin n, ∑ j : Fin n,
        (invGraphMetricMatrix (∇ u x) i j • fderiv ℝ (fun y ↦ graphHessianMatrix u y i j) x +
         graphHessianMatrix u x i j • fderiv ℝ (fun y ↦ invGraphMetricMatrix (∇ u y) i j) x)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
      (hg_diff i j).hasFDerivAt.fun_mul (hH_diff i j).hasFDerivAt
  have h0 : fderiv ℝ (fun y ↦ ∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ u y) i j * graphHessianMatrix u y i j) x
      (EuclideanSpace.single k 1) = 0 := by rw [hev_zero.fderiv_eq]; simp
  rw [hsum_fd.fderiv] at h0
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul,
    fderiv_invGraphMetricMatrix_entry hu2, fderiv_graphHessianMatrix_eq_hessian_grad hu] at h0
  simp_rw [Finset.sum_add_distrib] at h0
  rw [graphLaplacian_eq_sum_of_minimal hu2 hgk_cd hH_x]
  let p := ∇ u x; let H := graphHessianMatrix u x; let v2 : ℝ := 1 + ‖p‖ ^ 2
  let q : Fin n → ℝ := fun j ↦ ∑ l : Fin n, p l * H l j
  have hsym (a b : Fin n) : H a b = H b a := graphHessianMatrix_symm_apply hu2 a b
  have hfirst : (∑ i : Fin n, ∑ j : Fin n,
      H i j * (-v2⁻¹ * (H k i * p j + p i * H k j) + 2 * v2⁻¹ ^ 2 * p i * p j * q k)) =
      -2 * v2⁻¹ * (∑ i : Fin n, H k i * q i) +
        2 * v2⁻¹ ^ 2 * (∑ i : Fin n, p i * q i) * q k := by
    have hexp (i j : Fin n) :
        H i j * (-v2⁻¹ * (H k i * p j + p i * H k j) + 2 * v2⁻¹ ^ 2 * p i * p j * q k) =
          -(v2⁻¹ * H k i * (p j * H j i)) - (v2⁻¹ * H k j * (p i * H i j)) +
            2 * v2⁻¹ ^ 2 * q k * (p i * (p j * H j i)) := by rw [hsym i j]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have ha : (∑ i : Fin n, ∑ j : Fin n, v2⁻¹ * H k i * (p j * H j i)) =
        v2⁻¹ * ∑ i : Fin n, H k i * q i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum]; change v2⁻¹ * H k i * q i = _; ring
    have hb : (∑ i : Fin n, ∑ j : Fin n, v2⁻¹ * H k j * (p i * H i j)) =
        v2⁻¹ * ∑ j : Fin n, H k j * q j := by
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum]; change v2⁻¹ * H k j * q j = _; ring
    have hc : (∑ i : Fin n, ∑ j : Fin n, 2 * v2⁻¹ ^ 2 * q k * (p i * (p j * H j i))) =
        2 * v2⁻¹ ^ 2 * (∑ i : Fin n, p i * q i) * q k := by
      have : (∑ i : Fin n, ∑ j : Fin n, 2 * v2⁻¹ ^ 2 * q k * (p i * (p j * H j i))) =
          2 * v2⁻¹ ^ 2 * q k * ∑ i : Fin n, p i * q i := by
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [this]; ring
    rw [ha, hb, hc]; ring
  change (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix p i j * graphHessianMatrix (fun y ↦ (∇ u y) k) x i j) +
      (∑ i : Fin n, ∑ j : Fin n,
        H i j * (-v2⁻¹ * (H k i * p j + p i * H k j) + 2 * v2⁻¹ ^ 2 * p i * p j * q k)) = 0 at h0
  rw [hfirst] at h0; linarith

/-- **Linear elliptic PDE satisfied by every gradient coordinate `u_k` on a `C³` minimal graph**:
`∑ g^{ij}(∇u) ∂ᵢ∂ⱼ(u_k) + fderiv (u_k) x (b x) = 0`, where the drift vector `b x` is independent
of `k` and continuous in `x`. -/
theorem grad_coord_elliptic_pde {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 3 u x)
    (hH : ∀ᶠ y in 𝓝 x, graphMeanCurvature u y = 0) (k : Fin n) :
    let p := ∇ u x
    let H := graphHessianMatrix u x
    let v2 := 1 + ‖p‖ ^ 2
    let q : Fin n → ℝ := fun j ↦ ∑ l : Fin n, p l * H l j
    let b : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i ↦
        -2 * v2⁻¹ * q i + 2 * v2⁻¹ ^ 2 * (∑ j : Fin n, p j * q j) * p i
    (∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix (∇ u x) i j *
          fderiv ℝ (fderiv ℝ (fun y ↦ (∇ u y) k)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
      fderiv ℝ (fun y ↦ (∇ u y) k) x b = 0 := by
  intro p H v2 q b
  have hu2 : ContDiffAt ℝ 2 u x := hu.of_le (by norm_num)
  have hgk_cd : ContDiffAt ℝ 2 (fun y ↦ (∇ u y) k) x :=
    contDiffAt_grad_coord (k := 2) (by simpa using hu) k
  have hlap := graphLaplacian_grad_coord hu hH k
  rw [graphLaplacian_eq_sum_of_minimal hu2 hgk_cd hH.self_of_nhds] at hlap
  have hb_exp : b = ∑ i : Fin n, b i • EuclideanSpace.single i (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  have hfb : fderiv ℝ (fun y ↦ (∇ u y) k) x b = ∑ i : Fin n, b i * H i k := by
    conv_lhs => rw [hb_exp]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, fderiv_grad_coord_eq_graphHessianMatrix hu2 i k]
  have hfb_val : fderiv ℝ (fun y ↦ (∇ u y) k) x b =
      -2 * v2⁻¹ * (∑ i : Fin n, H k i * q i) +
        2 * v2⁻¹ ^ 2 * (∑ j : Fin n, p j * q j) * q k := by
    rw [hfb]
    have h1 : ∀ i : Fin n, b i * H i k =
        (-2 * v2⁻¹) * (H k i * q i) +
          (2 * v2⁻¹ ^ 2 * (∑ j : Fin n, p j * q j)) * (p i * H i k) := fun i ↦ by
      have hsym : H i k = H k i := graphHessianMatrix_symm_apply hu2 i k
      rw [hsym]; change (-2 * v2⁻¹ * q i + 2 * v2⁻¹ ^ 2 * (∑ j : Fin n, p j * q j) * p i) *
        H k i = _; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
  simp only [← graphHessianMatrix_apply]; linarith

/-- **Jacobi equation for the vertical normal component `v⁻¹ = ⟪ν_u, e_{n+1}⟫`**:
`Δ_g (v⁻¹) = -v⁻¹ |A_u|²` on any `C³` minimal graph. -/
theorem graphLaplacian_inv_graphAreaElement {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 3 u x)
    (hH : ∀ᶠ y in 𝓝 x, graphMeanCurvature u y = 0) :
    graphLaplacian u (fun y ↦ (graphAreaElement u y)⁻¹) x =
      -(graphAreaElement u x)⁻¹ * graphSecondFFNormSq u x := by
  have hu2 : ContDiffAt ℝ 2 u x := hu.of_le (by norm_num)
  have hH_x : graphMeanCurvature u x = 0 := hH.self_of_nhds
  let v : EuclideanSpace ℝ (Fin n) → ℝ := graphAreaElement u
  have hv_cd : ContDiffAt ℝ 2 v x := contDiffAt_graphAreaElement (k := 2) (by simpa using hu)
  have hinv_cd : ContDiffAt ℝ 2 (fun y ↦ (v y)⁻¹) x := hv_cd.inv (graphAreaElement_ne_zero u x)
  let p := ∇ u x; let H := graphHessianMatrix u x
  let q : Fin n → ℝ := fun j ↦ ∑ l : Fin n, p l * H l j
  have hD2 (i j : Fin n) :
      graphHessianMatrix (fun y ↦ (v y)⁻¹) x i j =
        3 * (v x)⁻¹ ^ 5 * q i * q j - (v x)⁻¹ ^ 3 * (∑ l : Fin n, H i l * H l j) -
          (v x)⁻¹ ^ 3 * (∑ l : Fin n, p l * graphHessianMatrix (fun y ↦ (∇ u y) l) x i j) := by
    have hev : (fun y ↦ fderiv ℝ (fun z ↦ (v z)⁻¹) y (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
        fun y ↦ -(v y)⁻¹ ^ 3 * ∑ l : Fin n, (∇ u y) l * graphHessianMatrix u y l j := by
      filter_upwards [hu.eventually (by simp)] with y hy
      exact fderiv_inv_graphAreaElement (hy.of_le (by norm_num)) j
    have hpow_fd : HasFDerivAt (fun y ↦ -(v y)⁻¹ ^ 3)
        ((-3 * (v x)⁻¹ ^ 2) • fderiv ℝ (fun y ↦ (v y)⁻¹) x) x := by
      have h1 := ((hasDerivAt_pow 3 (v x)⁻¹).comp_hasFDerivAt x
        (hinv_cd.differentiableAt (by norm_num)).hasFDerivAt).neg
      refine h1.congr_fderiv ?_; ext w; simp [smul_eq_mul]
    have hq_fd : HasFDerivAt (fun y ↦ ∑ l : Fin n, (∇ u y) l * graphHessianMatrix u y l j)
        (∑ l : Fin n,
          (H l j • fderiv ℝ (fun y ↦ (∇ u y) l) x +
           p l • fderiv ℝ (fun y ↦ graphHessianMatrix u y l j) x)) x :=
      HasFDerivAt.fun_sum fun l _ ↦ by
        have hg_d := (contDiffAt_grad_coord (k := 2) (by simpa using hu) l).differentiableAt
          (by norm_num)
        have hH_d := (contDiffAt_graphHessianMatrix_entry (k := 1) (by simpa using hu) l j)
          |>.differentiableAt one_ne_zero
        simpa [add_comm] using hg_d.hasFDerivAt.fun_mul hH_d.hasFDerivAt
    have hlhs := hinv_cd.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
    have heq := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (EuclideanSpace.single i 1))
      ((hlhs.congr_of_eventuallyEq hev.symm).unique (hpow_fd.fun_mul hq_fd))
    simp only [ContinuousLinearMap.flip_apply, add_apply, smul_apply, smul_eq_mul,
      FunLike.coe_sum, Finset.sum_apply, fderiv_grad_coord_eq_graphHessianMatrix hu2,
      fderiv_graphHessianMatrix_eq_hessian_grad hu] at heq
    have hdi : fderiv ℝ (fun y ↦ (v y)⁻¹) x (EuclideanSpace.single i 1) = -(v x)⁻¹ ^ 3 * q i :=
      fderiv_inv_graphAreaElement hu2 i
    have hH_sym_grad (l : Fin n) :
        graphHessianMatrix (fun y ↦ (∇ u y) i) x l j =
          graphHessianMatrix (fun y ↦ (∇ u y) l) x i j := by
      rw [← fderiv_graphHessianMatrix_eq_hessian_grad hu l j i]
      have hsym1 : (fun y ↦ graphHessianMatrix u y l j) =ᶠ[𝓝 x]
          fun y ↦ fderiv ℝ (fun z ↦ (∇ u z) l) y (EuclideanSpace.single j 1) := by
        filter_upwards [hu.eventually (by simp)] with y hy
        have hy2 : ContDiffAt ℝ 2 u y := hy.of_le (by norm_num)
        rw [fderiv_grad_coord_eq_graphHessianMatrix hy2 j l]
        exact graphHessianMatrix_symm_apply hy2 l j
      rw [hsym1.fderiv_eq,
        ((contDiffAt_grad_coord (k := 2) (by simpa using hu) l).hasFDerivAt_fderiv_apply
          le_rfl (EuclideanSpace.single j 1)).fderiv,
        ContinuousLinearMap.flip_apply, graphHessianMatrix_apply]
    simp_rw [hH_sym_grad, Finset.sum_add_distrib] at heq
    rw [graphHessianMatrix_apply, heq, hdi]
    have hsum1 : (∑ l : Fin n, H l j * H i l) = ∑ l : Fin n, H i l * H l j :=
      Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    rw [hsum1]; change -(v x)⁻¹ ^ 3 * ((∑ l, H i l * H l j) +
      ∑ l, p l * graphHessianMatrix (fun y ↦ (∇ u y) l) x i j) +
      q j * (-3 * (v x)⁻¹ ^ 2 * (-(v x)⁻¹ ^ 3 * q i)) = _; ring
  rw [graphLaplacian_eq_sum_of_minimal hu2 hinv_cd hH_x, graphSecondFFNormSq_eq_expanded hu2]
  simp_rw [hD2, mul_sub, Finset.sum_sub_distrib]
  have hsym (a b : Fin n) : H a b = H b a := graphHessianMatrix_symm_apply hu2 a b
  have hv2_eq : (v x) ^ 2 = 1 + ‖p‖ ^ 2 := sq_graphAreaElement u x
  have hv_ne : v x ≠ 0 := graphAreaElement_ne_zero u x
  let α : ℝ := ∑ i : Fin n, p i * q i; let β : ℝ := ∑ i : Fin n, q i ^ 2
  let γ : ℝ := ∑ i : Fin n, ∑ j : Fin n, H i j ^ 2
  have hT1 : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix p i j * (3 * (v x)⁻¹ ^ 5 * q i * q j)) =
      3 * (v x)⁻¹ ^ 5 * (β - (1 + ‖p‖ ^ 2)⁻¹ * α ^ 2) := by
    simp_rw [invGraphMetricMatrix_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
    have ha : (∑ i : Fin n, 3 * (v x)⁻¹ ^ 5 * q i * q i) = 3 * (v x)⁻¹ ^ 5 * β := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hb : (∑ i : Fin n, ∑ j : Fin n,
        p i * p j / (1 + ‖p‖ ^ 2) * (3 * (v x)⁻¹ ^ 5 * q i * q j)) =
        3 * (v x)⁻¹ ^ 5 * (1 + ‖p‖ ^ 2)⁻¹ * α ^ 2 := by
      have hsq : α ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (p i * q i) * (p j * q j) := by
        rw [sq, Finset.sum_mul_sum]
      rw [hsq]; conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_rhs => rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv]; ring
    rw [ha, hb]; ring
  have hT2 : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix p i j * ((v x)⁻¹ ^ 3 * ∑ l : Fin n, H i l * H l j)) =
      (v x)⁻¹ ^ 3 * (γ - (1 + ‖p‖ ^ 2)⁻¹ * β) := by
    simp_rw [invGraphMetricMatrix_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
    have ha : (∑ i : Fin n, (v x)⁻¹ ^ 3 * ∑ l : Fin n, H i l * H l i) = (v x)⁻¹ ^ 3 * γ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [hsym l i, sq]
    have hb : (∑ i : Fin n, ∑ j : Fin n,
        p i * p j / (1 + ‖p‖ ^ 2) * ((v x)⁻¹ ^ 3 * ∑ l : Fin n, H i l * H l j)) =
        (v x)⁻¹ ^ 3 * (1 + ‖p‖ ^ 2)⁻¹ * β := by
      have hswap : (∑ i : Fin n, ∑ j : Fin n,
          p i * p j / (1 + ‖p‖ ^ 2) * ((v x)⁻¹ ^ 3 * ∑ l : Fin n, H i l * H l j)) =
          ∑ l : Fin n, (v x)⁻¹ ^ 3 * (1 + ‖p‖ ^ 2)⁻¹ *
            ((∑ i : Fin n, p i * H i l) * (∑ j : Fin n, p j * H l j)) := by
        have h1 : (∑ i : Fin n, ∑ j : Fin n,
            p i * p j / (1 + ‖p‖ ^ 2) * ((v x)⁻¹ ^ 3 * ∑ l : Fin n, H i l * H l j)) =
            ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
              p i * p j / (1 + ‖p‖ ^ 2) * ((v x)⁻¹ ^ 3 * (H i l * H l j)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum, Finset.mul_sum]
        rw [h1]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        conv_rhs => rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_rhs => rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv]; ring
      rw [hswap, ← Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
      have h2 : (∑ j : Fin n, p j * H l j) = q l :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hsym l j]
      rw [h2]; change q l * q l = q l ^ 2; ring
    rw [ha, hb]; ring
  have hT3 : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix p i j *
        ((v x)⁻¹ ^ 3 * ∑ l : Fin n, p l * graphHessianMatrix (fun y ↦ (∇ u y) l) x i j)) =
      (v x)⁻¹ ^ 3 * (2 * (1 + ‖p‖ ^ 2)⁻¹ * β - 2 * (1 + ‖p‖ ^ 2)⁻¹ ^ 2 * α ^ 2) := by
    have hswap : (∑ i : Fin n, ∑ j : Fin n,
        invGraphMetricMatrix p i j *
          ((v x)⁻¹ ^ 3 * ∑ l : Fin n, p l * graphHessianMatrix (fun y ↦ (∇ u y) l) x i j)) =
        (v x)⁻¹ ^ 3 * ∑ l : Fin n, p l * graphLaplacian u (fun y ↦ (∇ u y) l) x := by
      simp_rw [Finset.mul_sum]; conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [graphLaplacian_eq_sum_of_minimal hu2
        (contDiffAt_grad_coord (k := 2) (by simpa using hu) l) hH_x, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hswap]; congr 1
    simp_rw [graphLaplacian_grad_coord hu hH, mul_sub, Finset.sum_sub_distrib]
    have ha : (∑ l : Fin n, p l * (2 * (1 + ‖p‖ ^ 2)⁻¹ * ∑ i : Fin n, H l i * q i)) =
        2 * (1 + ‖p‖ ^ 2)⁻¹ * β := by
      have : (∑ l : Fin n, p l * (2 * (1 + ‖p‖ ^ 2)⁻¹ * ∑ i : Fin n, H l i * q i)) =
          2 * (1 + ‖p‖ ^ 2)⁻¹ * ∑ i : Fin n, (∑ l : Fin n, p l * H l i) * q i := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [this]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by change q i * q i = q i ^ 2; ring
    have hb : (∑ l : Fin n, p l * (2 * (1 + ‖p‖ ^ 2)⁻¹ ^ 2 * α * q l)) =
        2 * (1 + ‖p‖ ^ 2)⁻¹ ^ 2 * α ^ 2 := by
      have : (∑ l : Fin n, p l * (2 * (1 + ‖p‖ ^ 2)⁻¹ ^ 2 * α * q l)) =
          2 * (1 + ‖p‖ ^ 2)⁻¹ ^ 2 * α * ∑ l : Fin n, p l * q l := by
        conv_rhs => rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      rw [this]; change 2 * (1 + ‖p‖ ^ 2)⁻¹ ^ 2 * α * α = _; ring
    rw [ha, hb]
  rw [hT1, hT2, hT3]
  change 3 * (v x)⁻¹ ^ 5 * (β - (1 + ‖p‖ ^ 2)⁻¹ * α ^ 2) -
      (v x)⁻¹ ^ 3 * (γ - (1 + ‖p‖ ^ 2)⁻¹ * β) -
      (v x)⁻¹ ^ 3 * (2 * (1 + ‖p‖ ^ 2)⁻¹ * β - 2 * (1 + ‖p‖ ^ 2)⁻¹ ^ 2 * α ^ 2) =
    -(v x)⁻¹ * ((1 + ‖p‖ ^ 2)⁻¹ * (γ - 2 * (1 + ‖p‖ ^ 2)⁻¹ * β + (1 + ‖p‖ ^ 2)⁻¹ ^ 2 * α ^ 2))
  rw [← hv2_eq]; field_simp [hv_ne]; ring

/-- **Jacobi equation for the horizontal normal components `-v⁻¹ u_k`**:
`Δ_g (v⁻¹ u_k) = -(v⁻¹ u_k) |A_u|²` on any `C³` minimal graph. -/
theorem graphLaplacian_inv_graphAreaElement_mul_grad {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 3 u x)
    (hH : ∀ᶠ y in 𝓝 x, graphMeanCurvature u y = 0) (k : Fin n) :
    graphLaplacian u (fun y ↦ (graphAreaElement u y)⁻¹ * (∇ u y) k) x =
      -((graphAreaElement u x)⁻¹ * (∇ u x) k) * graphSecondFFNormSq u x := by
  have hu2 : ContDiffAt ℝ 2 u x := hu.of_le (by norm_num)
  have hH_x : graphMeanCurvature u x = 0 := hH.self_of_nhds
  have hinv_cd : ContDiffAt ℝ 2 (fun y ↦ (graphAreaElement u y)⁻¹) x :=
    (contDiffAt_graphAreaElement (k := 2) (by simpa using hu)).inv (graphAreaElement_ne_zero u x)
  have hgk_cd : ContDiffAt ℝ 2 (fun y ↦ (∇ u y) k) x :=
    contDiffAt_grad_coord (k := 2) (by simpa using hu) k
  rw [graphLaplacian_mul_of_minimal hu2 hinv_cd hgk_cd hH_x,
    graphLaplacian_inv_graphAreaElement hu hH, graphLaplacian_grad_coord hu hH k]
  let p := ∇ u x; let H := graphHessianMatrix u x; let v := graphAreaElement u x
  let q : Fin n → ℝ := fun j ↦ ∑ l : Fin n, p l * H l j
  have hv_ne : v ≠ 0 := graphAreaElement_ne_zero u x
  have hv2_eq : v ^ 2 = 1 + ‖p‖ ^ 2 := sq_graphAreaElement u x
  have hgrad_inv (i : Fin n) :
      (∇ (fun y ↦ (graphAreaElement u y)⁻¹) x) i = -v⁻¹ ^ 3 * q i := by
    rw [gradient_euclidean_apply, fderiv_inv_graphAreaElement hu2 i]
  have hgrad_gk (j : Fin n) : (∇ (fun y ↦ (∇ u y) k) x) j = H j k := by
    rw [gradient_euclidean_apply, fderiv_grad_coord_eq_graphHessianMatrix hu2 j k]
  have hcross : (∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix p i j *
        ((∇ (fun y ↦ (graphAreaElement u y)⁻¹) x) i * (∇ (fun y ↦ (∇ u y) k) x) j)) =
      -v⁻¹ ^ 3 *
        ((∑ i : Fin n, H k i * q i) - (1 + ‖p‖ ^ 2)⁻¹ * (∑ i : Fin n, p i * q i) * q k) := by
    simp_rw [hgrad_inv, hgrad_gk, invGraphMetricMatrix_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]; simp only [Finset.mem_univ, ↓reduceIte]
    have ha : (∑ i : Fin n, -v⁻¹ ^ 3 * q i * H i k) = -v⁻¹ ^ 3 * ∑ i : Fin n, H k i * q i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsym : H i k = H k i := graphHessianMatrix_symm_apply hu2 i k
      rw [hsym]; ring
    have hb : (∑ i : Fin n, ∑ j : Fin n,
        p i * p j / (1 + ‖p‖ ^ 2) * (-v⁻¹ ^ 3 * q i * H j k)) =
        -v⁻¹ ^ 3 * (1 + ‖p‖ ^ 2)⁻¹ * (∑ i : Fin n, p i * q i) * q k := by
      have : (∑ i : Fin n, ∑ j : Fin n,
          p i * p j / (1 + ‖p‖ ^ 2) * (-v⁻¹ ^ 3 * q i * H j k)) =
          (-v⁻¹ ^ 3 * (1 + ‖p‖ ^ 2)⁻¹) *
            ((∑ i : Fin n, p i * q i) * (∑ j : Fin n, p j * H j k)) := by
        conv_rhs => rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_rhs => rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv]; ring
      rw [this]; ring
    rw [ha, hb]; ring
  rw [hcross]
  change p k * (-v⁻¹ * graphSecondFFNormSq u x) +
      v⁻¹ * (2 * (1 + ‖p‖ ^ 2)⁻¹ * (∑ i : Fin n, H k i * q i) -
        2 * (1 + ‖p‖ ^ 2)⁻¹ ^ 2 * (∑ i : Fin n, p i * q i) * q k) +
      2 * (-v⁻¹ ^ 3 * ((∑ i : Fin n, H k i * q i) -
        (1 + ‖p‖ ^ 2)⁻¹ * (∑ i : Fin n, p i * q i) * q k)) =
    -(v⁻¹ * p k) * graphSecondFFNormSq u x
  rw [← hv2_eq]; field_simp [hv_ne]; ring

end JacobiEquation

end TauCeti
