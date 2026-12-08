module

public import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureEvolution
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Metric-Section Laplacians and Joint Regularity of Curvature Observables

This module establishes:

1. **Metric-section covariant derivatives and Laplacians** (`contMDiff_innerSL`,
   `bilinTensorConn_innerSL`, `bilinTensorLaplacian_innerSL`, `bilinTensorLaplacian_smul_innerSL`,
   and linearity of `bilinTensorLaplacian`).
2. **Intrinsic metric-dependent curvature observables** (`metricRicciCLM`, `metricRicciNormSq`,
   `metricTracelessRicciNormSq`, `metricGradScalarNormSq`), their joint `C^∞` smoothness on open
   time intervals `U ×ˢ univ`, and their joint continuity up to the initial time on `Ico a c ×ˢ
   univ` via the parabolic-time pullback `τ ↦ a + τ²`.
-/

public noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Manifold Module
  Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

/-! ### 1. Metric-Section Laplacian and `Ico` Curvature Continuity Bridge -/

section MetricSectionLaplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The Riemannian metric inner product as a smooth section of the `(0, 2)`-tensor bundle. -/
theorem contMDiff_innerSL :
    CMDiff ∞ (bilinTensorSection I M (fun _ : M ↦ (innerSL ℝ :
      TangentSpace I _ →L[ℝ] TangentSpace I _ →L[ℝ] ℝ))) := by
  obtain ⟨g, hg, heq⟩ :=
    IsContMDiffRiemannianBundle.exists_contMDiff (IB := I) (n := ∞) (F := E)
      (E := fun x : M ↦ TangentSpace I x)
  have hmetric : ∀ y : M, g y = innerSL ℝ := fun y ↦ by ext u w; exact (heq y u w).symm
  exact hg.congr fun y ↦ congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y) (hmetric y).symm

omit [T2Space M] in
/-- Metric compatibility of the Levi-Civita connection implies `∇ g = 0` for `bilinTensorConn`. -/
@[simp]
theorem bilinTensorConn_innerSL (x : M) (u v w : TangentSpace I x) :
    bilinTensorConn I M (fun y : M ↦ (innerSL ℝ :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) x u v w = 0 := by
  have hba := bilinTensorConn_apply I M ((contMDiff_innerSL (I := I) (M := M) x).mdifferentiableAt
    (by simp)) (mdifferentiableAt_extend I E v) (mdifferentiableAt_extend I E w) u
  have hmc := (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq
    (x := x) (extend E u) (mdifferentiableAt_extend I E v) (mdifferentiableAt_extend I E w)
  simp only [extend_apply_self] at hba hmc
  have hba' : bilinTensorConn I M (fun y : M ↦ (innerSL ℝ :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) x u v w =
      mvfderiv I (fun y ↦ inner ℝ (extend E v y) (extend E w y)) x u -
        inner ℝ (leviCivitaConnection I M (extend E v) x u) w -
        inner ℝ v (leviCivitaConnection I M (extend E w) x u) := hba
  linarith

/-- The rough Laplacian of the Riemannian metric tensor vanishes identically: `Δ g = 0`. -/
@[simp]
theorem bilinTensorLaplacian_innerSL (x : M) (v w : TangentSpace I x) :
    bilinTensorLaplacian I M (fun y : M ↦ (innerSL ℝ :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) x v w = 0 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [bilinTensorLaplacian_eq_sum I M _ x b]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  obtain ⟨Y, hY, hYx⟩ := exists_contMDiff_section_eq I E ∞ (b i)
  have hzero : (fun y : M ↦ bilinTensorConn I M (fun z : M ↦ (innerSL ℝ :
      TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)) y (Y y)) = 0 := by
    funext y; ext a c; exact bilinTensorConn_innerSL y (Y y) a c
  have h2 := congrArg (fun T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ T v w)
    (CovariantDerivative.secondCovariantDerivative_apply (bilinTensorConn I M)
      (leviCivitaConnection I M) (contMDiff_innerSL (I := I) (M := M)) x hY (b i))
  rw [hYx, hzero] at h2
  have hcz : bilinTensorConn I M
      (0 : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (b i) = 0 :=
    congrArg (fun L : TangentSpace I x →L[ℝ] _ ↦ L (b i))
      ((bilinTensorConn I M).isCovariantDerivativeOn.zero (mem_univ x))
  rw [hcz] at h2
  simp only [zero_sub, neg_apply, bilinTensorConn_innerSL, neg_zero] at h2
  exact h2

/-- Rough Laplacian of a scalar multiple of the metric: `Δ(f g) = (Δ f) g`. -/
theorem bilinTensorLaplacian_smul_innerSL {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (x : M) (v w : TangentSpace I x) :
    bilinTensorLaplacian I M (fun y : M ↦ f y • (innerSL ℝ :
      TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)) x v w =
      laplaceBeltrami I f x * inner ℝ v w := by
  let gsec : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    fun _ ↦ innerSL ℝ
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [bilinTensorLaplacian_eq_sum I M _ x b, laplaceBeltrami_eq_sum_hessian I f x b,
    Finset.sum_mul]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨Y, hY, hYx⟩ := exists_contMDiff_section_eq I E ∞ (b i)
  have hsm := (bilinTensorConn I M).secondCovariantDerivative_smul_apply
    (leviCivitaConnection I M) hf (contMDiff_innerSL (I := I) (M := M)) x hY (b i)
  have hzero_g : bilinTensorConn I M gsec x (b i) = 0 := by
    ext a c; exact bilinTensorConn_innerSL x (b i) a c
  have h2_g : (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M) gsec
      x (b i) (b i) = 0 := by
    have h0 : (fun y : M ↦ bilinTensorConn I M gsec y (Y y)) = 0 := by
      funext y; ext a c; exact bilinTensorConn_innerSL y (Y y) a c
    have h2 := CovariantDerivative.secondCovariantDerivative_apply (bilinTensorConn I M)
      (leviCivitaConnection I M) (contMDiff_innerSL (I := I) (M := M)) x hY (b i)
    rw [hYx, h0] at h2
    have hcz : bilinTensorConn I M
        (0 : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (b i) = 0 :=
      congrArg (fun L : TangentSpace I x →L[ℝ] _ ↦ L (b i))
        ((bilinTensorConn I M).isCovariantDerivativeOn.zero (mem_univ x))
    rw [hcz] at h2
    ext a c; rw [h2]; simp [bilinTensorConn_innerSL]
  rw [hYx, hzero_g, h2_g] at hsm
  have hhess := hessian_apply_eq_mvfderiv_sub x ((hf.of_le (m := 2) (by simp)) x) Y Y
    (hY.mdifferentiableAt (by simp))
  rw [hYx] at hhess
  have happ := congrArg
    (fun T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ T v w) hsm
  change (bilinTensorConn I M).secondCovariantDerivative (leviCivitaConnection I M)
      (f • gsec) x (b i) (b i) v w = _
  rw [happ, ← hhess]
  simp only [smul_zero, add_zero, zero_add, smul_apply, smul_eq_mul]; rfl

/-- Additivity of `bilinTensorLaplacian` on smooth `(0, 2)`-tensor fields. -/
theorem bilinTensorLaplacian_add
    {S T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hS : CMDiff ∞ (bilinTensorSection I M S)) (hT : CMDiff ∞ (bilinTensorSection I M T))
    (x : M) (v w : TangentSpace I x) :
    bilinTensorLaplacian I M (S + T) x v w =
      bilinTensorLaplacian I M S x v w + bilinTensorLaplacian I M T x v w := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [bilinTensorLaplacian_eq_sum I M (S + T) x b, bilinTensorLaplacian_eq_sum I M S x b,
    bilinTensorLaplacian_eq_sum I M T x b]
  simp only [FunLike.coe_sum, Finset.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hadd := (bilinTensorConn I M).secondCovariantDerivative_add
    (leviCivitaConnection I M) hS hT x
  simpa only [LinearMap.add_apply, add_apply] using congrArg (fun L ↦ L (b i) (b i) v w) hadd

/-- Constant scalar linearity of `bilinTensorLaplacian`. -/
theorem bilinTensorLaplacian_smul_const (c : ℝ)
    {T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (x : M) (v w : TangentSpace I x) :
    bilinTensorLaplacian I M (c • T) x v w = c * bilinTensorLaplacian I M T x v w := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [bilinTensorLaplacian_eq_sum I M (c • T) x b, bilinTensorLaplacian_eq_sum I M T x b]
  simp only [FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsm := (bilinTensorConn I M).secondCovariantDerivative_const_smul
    (leviCivitaConnection I M) (σ := T) c x
  simpa only [LinearMap.smul_apply, smul_apply, smul_eq_mul] using
    congrArg (fun L ↦ L (b i) (b i) v w) hsm

/-- Subtractivity of `bilinTensorLaplacian` on smooth `(0, 2)`-tensor fields. -/
theorem bilinTensorLaplacian_sub
    {S T : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hS : CMDiff ∞ (bilinTensorSection I M S)) (hT : CMDiff ∞ (bilinTensorSection I M T))
    (x : M) (v w : TangentSpace I x) :
    bilinTensorLaplacian I M (S - T) x v w =
      bilinTensorLaplacian I M S x v w - bilinTensorLaplacian I M T x v w := by
  have hneg : CMDiff ∞ (bilinTensorSection I M ((-1 : ℝ) • T)) :=
    contMDiff_const.smul_section hT
  have heq : S - T = S + (-1 : ℝ) • T := by
    funext y; ext a c; simp [sub_eq_add_neg]
  rw [heq, bilinTensorLaplacian_add hS hneg, bilinTensorLaplacian_smul_const]; ring

end MetricSectionLaplacian

section MetricCurvatureObservables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Intrinsic Ricci `(0, 2)`-tensor of a smooth Riemannian metric `g` at `x : M`. -/
def metricRicciCLM (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  ricciTensorCLM I M x

/-- Intrinsic squared Frobenius norm `|Ric_g|²_g` at `x : M`. -/
def metricRicciNormSq (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) : ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  bilinTensorNormSq I M (ricciTensorCLM I M x)

/-- Intrinsic squared Frobenius norm `|Ric_g - (R_g / n) g|²_g = |Ric_g|²_g - R_g² / n` of the
traceless Ricci tensor at `x : M`, where `n = finrank ℝ E`. -/
def metricTracelessRicciNormSq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) : ℝ :=
  metricRicciNormSq g x - metricScalarCurvature g x ^ 2 / (finrank ℝ E : ℝ)

/-- Intrinsic squared gradient norm `‖∇_g R_g‖²_g` at `x : M`. -/
def metricGradScalarNormSq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) : ℝ :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  ‖mgradient I (leviCivitaConnection I M).scalarCurvature x‖ ^ 2

/-- `metricRicciCLM g x v w` agrees with the Ricci tensor of `g.toNondegenerateMetric`. -/
theorem metricRicciCLM_eq_toNondegenerateMetric
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (v w : TangentSpace I x) :
    let _ := contMDiffCovariantDerivative_toNondegenerateMetric g
    metricRicciCLM g x v w =
      g.toNondegenerateMetric.leviCivitaConnection.ricciTensor x v w := by
  dsimp only [metricRicciCLM]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  rw [ricciTensorCLM_apply]
  exact (ricciTensor_toNondegenerateMetric_eq_leviCivita g (fun _ _ _ ↦ rfl) x v w).symm

/-- `metricRicciCLM g x` is symmetric in its two vector arguments. -/
theorem metricRicciCLM_symm
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (v w : TangentSpace I x) :
    metricRicciCLM g x v w = metricRicciCLM g x w v := by
  dsimp only [metricRicciCLM]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  rw [ricciTensorCLM_apply, ricciTensorCLM_apply]
  exact IsMetricCompatible.ricciTensor_comm (cov := leviCivitaConnection I M)
    (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) x v w

/-- When `g` matches an installed `RiemannianBundle`, `metricRicciCLM g` agrees with
`ricciTensorCLM I M`. -/
theorem metricRicciCLM_eq_ricciTensorCLM
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = inner ℝ v w) (x : M) :
    metricRicciCLM g x = ricciTensorCLM I M x := by
  ext v w
  rw [metricRicciCLM_eq_toNondegenerateMetric, ricciTensorCLM_apply]
  exact ricciTensor_toNondegenerateMetric_eq_leviCivita g hg x v w

private theorem metricRicciNormSq_eq_sum_of_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M)
    (b : ι → TangentSpace I x) (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hspan : ⊤ ≤ Submodule.span ℝ (Set.range b)) :
    metricRicciNormSq g x = ∑ i, ∑ j, (metricRicciCLM g x (b i) (b j)) ^ 2 := by
  dsimp only [metricRicciNormSq]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let bg : OrthonormalBasis ι ℝ (TangentSpace I x) :=
    OrthonormalBasis.mk (orthonormal_iff_ite.mpr hb) hspan
  rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M bg]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hbi : bg i = b i := by simp [bg, OrthonormalBasis.coe_mk]
  have hbj : bg j = b j := by simp [bg, OrthonormalBasis.coe_mk]
  rw [hbi, hbj, sq]; rfl

/-- When `g` matches an installed `RiemannianBundle`, `metricRicciNormSq g x` agrees with
`bilinTensorNormSq I M (ricciTensorCLM I M x)`. -/
theorem metricRicciNormSq_eq_bilinTensorNormSq
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = inner ℝ v w) (x : M) :
    metricRicciNormSq g x = bilinTensorNormSq I M (ricciTensorCLM I M x) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [metricRicciNormSq_eq_sum_of_orthonormal g x (fun i ↦ b i)
      (fun i j ↦ by rw [hg]; exact orthonormal_iff_ite.mp b.orthonormal i j) b.toBasis.span_eq.ge,
    bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [metricRicciCLM_eq_ricciTensorCLM g hg, sq]

/-- Intrinsic trace formula `metricRicciNormSq g x = tr((g_x⁻¹ ∘ Ric_g(x))²)`. -/
theorem metricRicciNormSq_eq_trace
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    let A : TangentSpace I x →L[ℝ] TangentSpace I x :=
      (g.toNondegenerateMetric x).inverse.comp (metricRicciCLM g x)
    metricRicciNormSq g x = LinearMap.trace ℝ (TangentSpace I x) (A.comp A).toLinearMap := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let A : TangentSpace I x →L[ℝ] TangentSpace I x :=
    (g.toNondegenerateMetric x).inverse.comp (metricRicciCLM g x)
  have hA_inner (v w : TangentSpace I x) : inner ℝ (A v) w = metricRicciCLM g x v w := by
    have hinv := (g.toNondegenerateMetric.isInvertible x).self_apply_inverse (metricRicciCLM g x v)
    have happ := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L w) hinv
    change g.toNondegenerateMetric x (A v) w = metricRicciCLM g x v w at happ
    rwa [g.toNondegenerateMetric_apply] at happ
  have hA_symm (v w : TangentSpace I x) : inner ℝ (A v) w = inner ℝ v (A w) := by
    rw [hA_inner, metricRicciCLM_symm, ← hA_inner, real_inner_comm]
  dsimp only
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, coe_coe,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]
  have hnorm : metricRicciNormSq g x =
      ∑ i, ∑ j, metricRicciCLM g x (b i) (b j) * metricRicciCLM g x (b i) (b j) := by
    dsimp only [metricRicciNormSq]; rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b]
    rfl
  rw [hnorm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change _ = inner ℝ (b i) (A (A (b i)))
  rw [real_inner_comm, hA_symm (A (b i)) (b i), real_inner_self_eq_norm_sq,
    ← b.sum_sq_inner_right (A (b i))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm (A (b i)) (b j), hA_inner, sq]

/-- When `g` matches an installed `RiemannianBundle`, `metricTracelessRicciNormSq g x` agrees with
the squared Frobenius norm of the traceless Ricci tensor `Ric - (R / n) g` (`n = finrank ℝ E`). -/
theorem metricTracelessRicciNormSq_eq_bilinTensorNormSq
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = inner ℝ v w) (x : M) :
    let gSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := innerSL ℝ
    metricTracelessRicciNormSq g x =
      bilinTensorNormSq I M
        (ricciTensorCLM I M x -
          ((leviCivitaConnection I M).scalarCurvature x / (finrank ℝ E : ℝ)) • gSL) := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let gSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := innerSL ℝ
  let R : ℝ := (leviCivitaConnection I M).scalarCurvature x
  let n : ℝ := (finrank ℝ E : ℝ)
  have hfin : finrank ℝ (TangentSpace I x) = finrank ℝ E :=
    ((trivializationAt E (TangentSpace I) x).linearEquivAt ℝ x
      (mem_baseSet_trivializationAt _ _ x)).finrank_eq
  have hRic : metricRicciNormSq g x =
      ∑ i, ∑ j, (ricciTensorCLM I M x (b i) (b j)) ^ 2 := by
    rw [metricRicciNormSq_eq_bilinTensorNormSq g hg x, bilinTensorNormSq_def,
      bilinTensorInner_eq_sum I M b]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sq]
  have hScal : metricScalarCurvature g x = R :=
    metricScalarCurvature_eq_scalarCurvature g hg x
  have hinner_g :
      ∑ i, ∑ j, ricciTensorCLM I M x (b i) (b j) * inner ℝ (b i) (b j) = R := by
    dsimp only [R]
    rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag (j : Fin (finrank ℝ (TangentSpace I x))) :
        ricciTensorCLM I M x (b i) (b j) * inner ℝ (b i) (b j) =
          if i = j then (leviCivitaConnection I M).ricciTensor x (b i) (b i) else 0 := by
      rw [ricciTensorCLM_apply, orthonormal_iff_ite.mp b.orthonormal i j]
      split_ifs with h
      · subst h; rw [mul_one]
      · rw [mul_zero]
    simp only [hdiag, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hgnorm : ∑ i, ∑ j, (inner ℝ (b i) (b j)) ^ 2 = n := by
    have hrow (i : Fin (finrank ℝ (TangentSpace I x))) :
        ∑ j, (inner ℝ (b i) (b j)) ^ 2 = 1 := by
      have h1 (j : Fin (finrank ℝ (TangentSpace I x))) :
          (inner ℝ (b i) (b j)) ^ 2 = if i = j then (1 : ℝ) else 0 := by
        rw [orthonormal_iff_ite.mp b.orthonormal i j]; split_ifs <;> norm_num
      simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, hfin, n]
  have hrhs :
      bilinTensorNormSq I M (ricciTensorCLM I M x - (R / n) • gSL) =
        (∑ i, ∑ j, (ricciTensorCLM I M x (b i) (b j)) ^ 2) -
          2 * (R / n) * (∑ i, ∑ j, ricciTensorCLM I M x (b i) (b j) * inner ℝ (b i) (b j)) +
          (R / n) ^ 2 * (∑ i, ∑ j, (inner ℝ (b i) (b j)) ^ 2) := by
    rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b]
    have hterm (i j : Fin (finrank ℝ (TangentSpace I x))) :
        (ricciTensorCLM I M x - (R / n) • gSL) (b i) (b j) *
          (ricciTensorCLM I M x - (R / n) • gSL) (b i) (b j) =
          (ricciTensorCLM I M x (b i) (b j)) ^ 2 -
            2 * (R / n) * (ricciTensorCLM I M x (b i) (b j) * inner ℝ (b i) (b j)) +
            (R / n) ^ 2 * (inner ℝ (b i) (b j)) ^ 2 := by
      have hgij : gSL (b i) (b j) = inner ℝ (b i) (b j) := rfl
      simp only [sub_apply, smul_apply, smul_eq_mul, hgij]
      ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  dsimp only
  change metricTracelessRicciNormSq g x =
    bilinTensorNormSq I M (ricciTensorCLM I M x - (R / n) • gSL)
  rw [metricTracelessRicciNormSq, hRic, hScal, hrhs, hinner_g, hgnorm]
  by_cases hn : finrank ℝ E = 0
  · simp [n, hn]
  · have hn' : n ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp [hn']
    ring

/-- The intrinsic squared traceless Ricci norm is nonnegative in every dimension. -/
theorem metricTracelessRicciNormSq_nonneg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    0 ≤ metricTracelessRicciNormSq g x := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  rw [metricTracelessRicciNormSq_eq_bilinTensorNormSq g (fun _ _ _ ↦ rfl) x]
  exact bilinTensorNormSq_nonneg I M _

private theorem metricGradScalarNormSq_eq_sum_of_orthonormal {ι : Type*} [Fintype ι]
    [DecidableEq ι]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M)
    (b : ι → TangentSpace I x) (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hspan : ⊤ ≤ Submodule.span ℝ (Set.range b)) :
    metricGradScalarNormSq g x = ∑ i, (mvfderiv I (metricScalarCurvature g) x (b i)) ^ 2 := by
  dsimp only [metricGradScalarNormSq]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let bg : OrthonormalBasis ι ℝ (TangentSpace I x) :=
    OrthonormalBasis.mk (orthonormal_iff_ite.mpr hb) hspan
  rw [← bg.sum_sq_inner_right (mgradient I (leviCivitaConnection I M).scalarCurvature x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : bg i = b i := by simp [bg, OrthonormalBasis.coe_mk]
  have hsc : metricScalarCurvature g = (leviCivitaConnection I M).scalarCurvature :=
    funext fun y ↦ metricScalarCurvature_eq_scalarCurvature g (fun _ _ _ ↦ rfl) y
  rw [hbi, real_inner_comm, inner_mgradient, hsc]

/-- When `g` matches an installed `RiemannianBundle`, `metricGradScalarNormSq g x` agrees with
`‖mgradient I (leviCivitaConnection I M).scalarCurvature x‖ ^ 2`. -/
theorem metricGradScalarNormSq_eq
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = inner ℝ v w) (x : M) :
    metricGradScalarNormSq g x =
      ‖mgradient I (leviCivitaConnection I M).scalarCurvature x‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hscal : metricScalarCurvature g = (leviCivitaConnection I M).scalarCurvature :=
    funext fun y ↦ metricScalarCurvature_eq_scalarCurvature g hg y
  rw [metricGradScalarNormSq_eq_sum_of_orthonormal g x (fun i ↦ b i)
      (fun i j ↦ by rw [hg]; exact orthonormal_iff_ite.mp b.orthonormal i j) b.toBasis.span_eq.ge,
    ← b.sum_sq_inner_right (mgradient I (leviCivitaConnection I M).scalarCurvature x), hscal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, inner_mgradient]

/-- Intrinsic formula `metricGradScalarNormSq g x = dR_x(g_x⁻¹(dR_x))`. -/
theorem metricGradScalarNormSq_eq_inverse
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    metricGradScalarNormSq g x =
      mvfderiv I (metricScalarCurvature g) x
        ((g.toNondegenerateMetric x).inverse (mvfderiv I (metricScalarCurvature g) x)) := by
  dsimp only [metricGradScalarNormSq]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let u := (g.toNondegenerateMetric x).inverse (mvfderiv I (metricScalarCurvature g) x)
  have hsc : metricScalarCurvature g = (leviCivitaConnection I M).scalarCurvature :=
    funext fun y ↦ metricScalarCurvature_eq_scalarCurvature g (fun _ _ _ ↦ rfl) y
  have hu : u = mgradient I (leviCivitaConnection I M).scalarCurvature x := by
    refine ext_inner_right ℝ fun v ↦ ?_
    have hinv := (g.toNondegenerateMetric.isInvertible x).self_apply_inverse
      (mvfderiv I (metricScalarCurvature g) x)
    have happ := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v) hinv
    have h1 : inner ℝ u v = mvfderiv I (metricScalarCurvature g) x v := by
      change g.toNondegenerateMetric x u v = _ at happ
      rwa [g.toNondegenerateMetric_apply] at happ
    rw [h1, hsc, inner_mgradient]
  rw [← real_inner_self_eq_norm_sq, ← hu, real_inner_comm, hu, inner_mgradient, ← hu, ← hsc]

/-- Local smooth frame agreeing with `e.localFrame b` on an open neighborhood of `x`. -/
private theorem exists_frame_triv (x : M) :
    let e := trivializationAt E (TangentSpace I) x
    let b := finBasis ℝ E
    ∃ (V' : Set M) (_ : IsOpen V') (_ : x ∈ V') (_ : V' ⊆ e.baseSet)
      (s : Fin (finrank ℝ E) → Π y : M, TangentSpace I y)
      (_ : ∀ i, CMDiff ∞ (T% (s i))) (_ : IsLocalFrameOn I E ∞ s V'),
      ∀ y ∈ V', ∀ i, s i y = e.localFrame b i y := by
  let e := trivializationAt E (TangentSpace I) x
  let b := finBasis ℝ E
  obtain ⟨s, hs_smooth, hs_eq⟩ :=
    e.exists_contMDiff_eventuallyEq_localFrame (I := I) b (mem_baseSet_trivializationAt _ _ x)
  obtain ⟨V, hVs, hV_open, hxV⟩ := eventually_nhds_iff.mp (Filter.eventually_all.mpr hs_eq)
  let V' := V ∩ e.baseSet
  have hframe : IsLocalFrameOn I E ∞ s V' := by
    refine ⟨fun {y} hy ↦ ?_, fun {y} hy ↦ ?_, fun i ↦ (hs_smooth i).contMDiffOn⟩
    · have heq : (fun i ↦ s i y) = fun i ↦ e.basisAt b hy.2 i :=
        funext fun i ↦ (hVs y hy.1 i).trans (e.localFrame_apply_of_mem_baseSet b hy.2)
      rw [heq]; exact (e.basisAt b hy.2).linearIndependent
    · have heq : (fun i ↦ s i y) = fun i ↦ e.basisAt b hy.2 i :=
        funext fun i ↦ (hVs y hy.1 i).trans (e.localFrame_apply_of_mem_baseSet b hy.2)
      rw [heq]; exact (e.basisAt b hy.2).span_eq.ge
  exact ⟨V', hV_open.inter e.open_baseSet, ⟨hxV, mem_baseSet_trivializationAt _ _ x⟩,
    inter_subset_right, s, hs_smooth, hframe, fun y hy i ↦ hVs y hy.1 i⟩

omit [T2Space M] in
private theorem basisAt_repr_coord {x y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (i : Fin (finrank ℝ E)) (v : TangentSpace I y) :
    let e := trivializationAt E (TangentSpace I) x
    let b := finBasis ℝ E
    (e.basisAt b hy).repr v i = (b.coord i).toContinuousLinearMap (e ⟨y, v⟩).2 := by
  let e := trivializationAt E (TangentSpace I) x
  let b := finBasis ℝ E
  change ((b.map (e.linearEquivAt ℝ y hy).symm).repr v) i = b.repr (e ⟨y, v⟩).2 i
  rw [Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply]; rfl

omit [T2Space M] in
private theorem contMDiffAt_lc_apply_of_open
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ))
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    {t : ℝ} (ht : t ∈ U) (x : M) :
    ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2
        ((g q.1).toNondegenerateMetric.leviCivitaConnection Y q.2 (X q.2))) (t, x) := by
  classical
  let P : TopologicalSpace.Opens ℝ := ⟨U, hU⟩
  let gP : P → ContMDiffNondegenerateMetric (I := I) (M := M) :=
    fun p ↦ (g p.1).toNondegenerateMetric
  have hval : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : P → ℝ) := contMDiff_subtype_val
  have hgP : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ))
      (∞ + 1)
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 (gP q.1 q.2))
      (Set.univ ×ˢ Set.univ) := by
    have hcomp := hg.comp ((hval.prodMap contMDiff_id).contMDiffOn
      (s := Set.univ ×ˢ Set.univ)) (fun q _ ↦ ⟨q.1.2, mem_univ q.2⟩)
    refine hcomp.congr fun q _ ↦ congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) q.2) ?_
    ext u v; exact (g q.1.1).toNondegenerateMetric_apply q.2 u v
  have hcovP := contMDiffOn_covariantDerivative_of_isLeviCivitaConnection
    (g := gP) (cov := fun p ↦ (gP p).leviCivitaConnection)
    (fun p ↦ (gP p).isLeviCivitaConnection_leviCivitaConnection) (n := ∞) le_rfl isOpen_univ
    hgP (by simpa using hY.contMDiffOn)
  have hcovAtP : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        q.2 ((gP q.1).leviCivitaConnection Y q.2)) (⟨t, ht⟩, x) :=
    hcovP.contMDiffAt (by simp)
  let ι : ℝ → P := fun r ↦ if hr : r ∈ U then ⟨r, hr⟩ else ⟨t, ht⟩
  have hι : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ ι t := by
    rw [← contMDiffWithinAt_univ, ← ContMDiffWithinAt.subtypeVal_comp_iff]
    refine contMDiffWithinAt_id.congr_of_eventuallyEq ?_ (by simp [ι, ht])
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds ht)] with r hr; simp [ι, hr]
  have hcovAt : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        q.2 ((g q.1).toNondegenerateMetric.leviCivitaConnection Y q.2)) (t, x) := by
    refine (hcovAtP.comp_of_eq (hι.prodMap (contMDiffAt_id (x := x)))
      (by simp [ι, ht])).congr_of_eventuallyEq ?_
    filter_upwards [(hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩] with q hq
    simp [ι, hq.1, gP]
  exact hcovAt.clm_bundle_apply ((hX x).comp (t, x) contMDiffAt_snd)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiffAt_spatial_mvfderiv
    {f : ℝ × M → ℝ} {X : Π y : M, TangentSpace I y} {t : ℝ} {x : M}
    (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ f (t, x)) (hX : CMDiff ∞ (T% X)) :
    ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ mvfderiv I (fun y ↦ f (q.1, y)) q.2 (X q.2)) (t, x) := by
  let sec : ℝ × M → TangentBundle (𝓘(ℝ).prod I) (ℝ × M) :=
    fun q ↦ TotalSpace.mk' (ℝ × E) q ((0 : ℝ), X q.2)
  have hsec : ContMDiffAt (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞ sec (t, x) := by
    have h0 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ).tangent ∞
        (fun r : ℝ ↦ TotalSpace.mk' ℝ (E := TangentSpace 𝓘(ℝ)) r (0 : ℝ)) t :=
      contMDiff_zeroSection (𝕜 := ℝ) (F := ℝ) (E := TangentSpace 𝓘(ℝ)) (n := ∞) t
    have hsym := contMDiff_equivTangentBundleProd_symm
      (I := 𝓘(ℝ)) (M := ℝ) (I' := I) (M' := M) (n := ∞) (⟨t, (0 : ℝ)⟩, ⟨x, X x⟩)
    exact hsym.comp (t, x)
      ((h0.comp (t, x) contMDiffAt_fst).prodMk ((hX x).comp (t, x) contMDiffAt_snd))
  refine ((hf.contMDiffAt_mvfderiv_apply (m := ∞) (by simp)).comp (t, x) hsec
    |>.congr_of_eventuallyEq ?_)
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hf.of_le (by simp))]
    with q hfq
  have hcomp := mfderiv_comp q.2 (hfq.mdifferentiableAt one_ne_zero)
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have happ := congrArg (fun L : TangentSpace I q.2 →L[ℝ] ℝ ↦ L (X q.2)) hcomp
  have hpair :
      mfderiv I (𝓘(ℝ).prod I) (fun y : M ↦ (q.1, y)) q.2 (X q.2) = ((0 : ℝ), X q.2) := by
    have h12 : mfderiv I (𝓘(ℝ).prod I) (fun y : M ↦ (q.1, y)) q.2 =
        (0 : TangentSpace I q.2 →L[ℝ] TangentSpace 𝓘(ℝ) q.1).prod
          (ContinuousLinearMap.id ℝ (TangentSpace I q.2)) :=
      ((hasMFDerivAt_const (I := I) q.1 q.2).prodMk (hasMFDerivAt_id q.2)).mfderiv
    rw [h12]; rfl
  change mfderiv I 𝓘(ℝ) (fun y ↦ f (q.1, y)) q.2 (X q.2) =
    mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) f q
      ((mfderiv I (𝓘(ℝ).prod I) (fun y ↦ (q.1, y)) q.2) (X q.2)) at happ
  rw [hpair] at happ
  exact (mvfderiv_apply_eq_mfderiv_apply (I := I) (f := fun y ↦ f (q.1, y)) (x := q.2)
    (v := X q.2)).trans ((show (mfderiv I 𝓘(ℝ) (fun y ↦ f (q.1, y)) q.2 (X q.2) : ℝ) =
      (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) f q ((0 : ℝ), X q.2) : ℝ) from happ).trans
    (mvfderiv_apply_eq_mfderiv_apply (I := 𝓘(ℝ).prod I) (f := f) (x := q)
      (v := ((0 : ℝ), X q.2))).symm)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiffAt_add_prod_sec {t : ℝ} {x : M}
    {σ₁ σ₂ : Π q : ℝ × M, TangentSpace I q.2}
    (h₁ : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q ↦ TotalSpace.mk' E q.2 (σ₁ q)) (t, x))
    (h₂ : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q ↦ TotalSpace.mk' E q.2 (σ₂ q)) (t, x)) :
    ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q ↦ TotalSpace.mk' E q.2 (σ₁ q + σ₂ q)) (t, x) := by
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x
  rw [e.contMDiffAt_iff (IB := I) (n := ∞) (e.mem_source.mpr hx)] at h₁ h₂ ⊢
  refine ⟨contMDiffAt_snd, (h₁.2.add h₂.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [(isOpen_univ.prod e.open_baseSet).mem_nhds ⟨mem_univ t, hx⟩] with q hq
  change (e.linearEquivAt ℝ q.2 hq.2) (σ₁ q + σ₂ q) = _
  rw [map_add]; rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiffAt_smul_prod_sec {t : ℝ} {x : M}
    {f : ℝ × M → ℝ} {σ : Π q : ℝ × M, TangentSpace I q.2}
    (hf : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ f (t, x))
    (hσ : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q ↦ TotalSpace.mk' E q.2 (σ q)) (t, x)) :
    ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q ↦ TotalSpace.mk' E q.2 (f q • σ q)) (t, x) := by
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x
  rw [e.contMDiffAt_iff (IB := I) (n := ∞) (e.mem_source.mpr hx)] at hσ ⊢
  refine ⟨contMDiffAt_snd, (hf.smul hσ.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [(isOpen_univ.prod e.open_baseSet).mem_nhds ⟨mem_univ t, hx⟩] with q hq
  change (e.linearEquivAt ℝ q.2 hq.2) (f q • σ q) = _
  rw [map_smul]; rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem contMDiffAt_sum_prod_sec {ι : Type*} (s : Finset ι) {t : ℝ} {x : M}
    {σ : ι → Π q : ℝ × M, TangentSpace I q.2}
    (hσ : ∀ i ∈ s, ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q ↦ TotalSpace.mk' E q.2 (σ i q)) (t, x)) :
    ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q ↦ TotalSpace.mk' E q.2 (∑ i ∈ s, σ i q)) (t, x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ((contMDiff_zeroSection (IB := I) (𝕜 := ℝ) (F := E) (E := TangentSpace I)
      (n := ∞) x).comp (t, x) (contMDiffAt_snd (I := 𝓘(ℝ)) (J := I))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
  | insert i s' hi ih =>
    have h1 := hσ i (Finset.mem_insert_self i s')
    have h2 := ih fun j hj ↦ hσ j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using contMDiffAt_add_prod_sec h1 h2

private theorem contMDiffAt_lc_section_of_open
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ))
    {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X))
    {W : ℝ → Π y : M, TangentSpace I y} {t : ℝ} (ht : t ∈ U) (x : M)
    (hW : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (W q.1 q.2)) (t, x)) :
    ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2
        ((g q.1).toNondegenerateMetric.leviCivitaConnection (W q.1) q.2 (X q.2))) (t, x) := by
  let e := trivializationAt E (TangentSpace I) x
  let b := finBasis ℝ E
  obtain ⟨V', hV'_open, hxV', hsub, s, hs_sm, hframe, hVs⟩ := exists_frame_triv (I := I) x
  have hfs (k : Fin (finrank ℝ E)) : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ hframe.coeff k q.2 (W q.1 q.2)) (t, x) := by
    have hWc := ((e.contMDiffAt_iff (IB := I) (n := ∞)
      (e.mem_source.mpr (mem_baseSet_trivializationAt _ _ x))).mp hW).2
    refine ((b.coord k).toContinuousLinearMap.contMDiff.contMDiffAt.comp (t, x) hWc
      |>.congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_univ.prod hV'_open).mem_nhds ⟨mem_univ t, hxV'⟩] with q hq
    have hb_eq : hframe.toBasisAt hq.2 = e.basisAt b (hsub hq.2) := by
      ext m; rw [IsLocalFrameOn.toBasisAt_coe, hVs q.2 hq.2 m,
        e.localFrame_apply_of_mem_baseSet b (hsub hq.2)]
    simp only [IsLocalFrameOn.coeff, hq.2, ↓reduceDIte, hb_eq]
    exact basisAt_repr_coord (hsub hq.2) k (W q.1 q.2)
  have hsum : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2
        (∑ k, (hframe.coeff k q.2 (W q.1 q.2) •
            (g q.1).toNondegenerateMetric.leviCivitaConnection (s k) q.2 (X q.2) +
          mvfderiv I (fun y ↦ hframe.coeff k y (W q.1 y)) q.2 (X q.2) • s k q.2))) (t, x) :=
    contMDiffAt_sum_prod_sec Finset.univ
      (σ := fun k q ↦ hframe.coeff k q.2 (W q.1 q.2) •
          (g q.1).toNondegenerateMetric.leviCivitaConnection (s k) q.2 (X q.2) +
        mvfderiv I (fun z ↦ hframe.coeff k z (W q.1 z)) q.2 (X q.2) • s k q.2) fun k _ ↦
      contMDiffAt_add_prod_sec
        (contMDiffAt_smul_prod_sec (hfs k) (contMDiffAt_lc_apply_of_open hU hg hX (hs_sm k) ht x))
        (contMDiffAt_smul_prod_sec (contMDiffAt_spatial_mvfderiv (hfs k) hX)
          ((hs_sm k x).comp (t, x) contMDiffAt_snd))
  refine hsum.congr_of_eventuallyEq ?_
  have hall : ∀ᶠ q in 𝓝 (t, x), ∀ k, ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) 1
      (fun p : ℝ × M ↦ hframe.coeff k p.2 (W p.1 p.2)) q :=
    Filter.eventually_all.mpr fun k ↦
      (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp ((hfs k).of_le (by simp))
  filter_upwards [(isOpen_univ.prod hV'_open).mem_nhds ⟨mem_univ t, hxV'⟩, hall] with q hq hfq
  congr 1
  have hcov_eq := hframe.covariantDerivative_eq_sum (by simp) (hV'_open.mem_nhds hq.2)
    ((g q.1).toNondegenerateMetric.leviCivitaConnection.isCovariantDerivativeOn (s := V'))
    (σ := W q.1) fun k ↦
      ((hfq k).comp q.2 (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt one_ne_zero
  simpa only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add, Pi.add_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply] using
      congrArg (fun L : TangentSpace I q.2 →L[ℝ] TangentSpace I q.2 ↦ L (X q.2)) hcov_eq

private theorem contMDiffAt_metricRicci_apply_of_open
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ))
    {Y Z : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    {t : ℝ} (ht : t ∈ U) (x : M) :
    ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ metricRicciCLM (g q.1) q.2 (Y q.2) (Z q.2)) (t, x) := by
  let e := trivializationAt E (TangentSpace I) x
  let b := finBasis ℝ E
  obtain ⟨V', hV'_open, hxV', hsub, s, hs_sm, _, hVs⟩ := exists_frame_triv (I := I) x
  have hcurv_coord (k : Fin (finrank ℝ E)) :
      ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, E) ∞
        (fun q : ℝ × M ↦ (e ⟨q.2,
          let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g q.1)
          (g q.1).toNondegenerateMetric.leviCivitaConnection.curvatureTensor
            q.2 (s k q.2) (Y q.2) (Z q.2)⟩).2) (t, x) := by
    have h1 := ((e.contMDiffAt_iff (IB := I) (n := ∞)
      (e.mem_source.mpr (mem_baseSet_trivializationAt _ _ x))).mp
        (contMDiffAt_lc_section_of_open hU hg (hs_sm k)
          (W := fun r y ↦ (g r).toNondegenerateMetric.leviCivitaConnection Z y (Y y)) ht x
          (contMDiffAt_lc_apply_of_open hU hg hY hZ ht x))).2
    have h2 := ((e.contMDiffAt_iff (IB := I) (n := ∞)
      (e.mem_source.mpr (mem_baseSet_trivializationAt _ _ x))).mp
        (contMDiffAt_lc_section_of_open hU hg hY
          (W := fun r y ↦ (g r).toNondegenerateMetric.leviCivitaConnection Z y (s k y)) ht x
          (contMDiffAt_lc_apply_of_open hU hg (hs_sm k) hZ ht x))).2
    have h3 := ((e.contMDiffAt_iff (IB := I) (n := ∞)
      (e.mem_source.mpr (mem_baseSet_trivializationAt _ _ x))).mp
        (contMDiffAt_lc_apply_of_open hU hg
          (VectorField.contMDiff_mlieBracket (hs_sm k) hY) hZ ht x)).2
    refine ((h1.sub h2).sub h3).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_univ.prod hV'_open).mem_nhds ⟨mem_univ t, hxV'⟩] with q hq
    let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g q.1)
    change (e.linearEquivAt ℝ q.2 (hsub hq.2)) _ = _
    rw [curvatureTensor_apply _ q.2 (hs_sm k) hY hZ, curvatureOperator_apply,
      map_sub, map_sub]; rfl
  refine (contMDiffAt_finsetSum (t := Finset.univ) fun k _ ↦
    (b.coord k).toContinuousLinearMap.contMDiff.contMDiffAt.comp (t, x) (hcurv_coord k))
    |>.congr_of_eventuallyEq ?_
  filter_upwards [(hU.prod hV'_open).mem_nhds ⟨ht, hxV'⟩] with q hq
  let _ := contMDiffCovariantDerivative_toNondegenerateMetric (g q.1)
  rw [metricRicciCLM_eq_toNondegenerateMetric,
    CovariantDerivative.ricciTensor_eq_sum _ q.2 (e.basisAt b (hsub hq.2))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsk : s k q.2 = e.basisAt b (hsub hq.2) k := by
    rw [hVs q.2 hq.2 k, e.localFrame_apply_of_mem_baseSet b (hsub hq.2)]
  dsimp only [Function.comp_apply]
  rw [hsk, basisAt_repr_coord (hsub hq.2) k]

/-- Joint `C^∞` smoothness of `metricRicciCLM` along a smooth metric family on `U ×ˢ univ`. -/
theorem contMDiffOn_metricRicciCLM_family
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 (metricRicciCLM (g q.1) q.2)) (U ×ˢ Set.univ) := by
  rintro ⟨t, x⟩ ⟨ht, _⟩
  let e := trivializationAt E (TangentSpace I) x
  let b := finBasis ℝ E
  obtain ⟨V', hV'_open, hxV', hsub, s, hs_sm, _, hVs⟩ := exists_frame_triv (I := I) x
  have hW_open : IsOpen (U ×ˢ V') := hU.prod hV'_open
  have htriv_base : MapsTo Prod.snd (U ×ˢ V')
      (e.baseSet ∩ (trivializationAt (E →L[ℝ] ℝ)
        (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x).baseSet) := fun _ hq ↦
    ⟨hsub hq.2, ⟨hsub hq.2, by simp [Trivial.eq_trivialization]⟩⟩
  have htriv_base1 : MapsTo Prod.snd (U ×ˢ V')
      (e.baseSet ∩ (trivializationAt ℝ (Trivial M ℝ) x).baseSet) :=
    fun _ hq ↦ ⟨hsub hq.2, by simp [Trivial.eq_trivialization]⟩
  have hRic_on : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 (metricRicciCLM (g q.1) q.2)) (U ×ˢ V') := by
    refine contMDiffOn_hom_of_localFrame (I := I) (e := e)
      (e' := trivializationAt (E →L[ℝ] ℝ) (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x)
      b contMDiffOn_snd htriv_base fun i ↦ ?_
    have hrow : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
          (metricRicciCLM (g q.1) q.2 (s i q.2))) (U ×ˢ V') := by
      refine contMDiffOn_hom_of_localFrame (I := I) (e := e)
        (e' := trivializationAt ℝ (Trivial M ℝ) x) b contMDiffOn_snd htriv_base1 fun j ↦ ?_
      rintro q hq
      rw [contMDiffWithinAt_totalSpace_iff]
      refine ⟨contMDiffWithinAt_snd, ?_⟩
      have hij := contMDiffAt_metricRicci_apply_of_open hU hg (hs_sm i) (hs_sm j) hq.1 q.2
      refine (hij.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hW_open.mem_nhds hq] with p hp
      simp only [Trivial.eq_trivialization]; rw [← hVs p.2 hp.2 j]; rfl
    exact hrow.congr fun q hq ↦ by congr 1; rw [← hVs q.2 hq.2 i]
  exact (hRic_on.contMDiffAt (hW_open.mem_nhds ⟨ht, hxV'⟩)).contMDiffWithinAt

/-- Joint `C^∞` smoothness of `metricRicciNormSq` on `U ×ˢ univ` (`IsOpen U`). -/
theorem contMDiffOn_metricRicciNormSq_family
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ metricRicciNormSq (g q.1) q.2) (U ×ˢ Set.univ) := by
  have hRic := contMDiffOn_metricRicciCLM_family hU hg
  rintro ⟨t, x⟩ ⟨ht, _⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  let e := trivializationAt E (TangentSpace I) x
  let b := finBasis ℝ E
  obtain ⟨V', hV'_open, hxV', hsub, s, hs_sm, _, hVs⟩ := exists_frame_triv (I := I) x
  have hW_open : IsOpen (U ×ˢ V') := hU.prod hV'_open
  have hgN : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).toNondegenerateMetric q.2)) (U ×ˢ V') :=
    (hg.mono (prod_mono subset_rfl (subset_univ _))).congr fun q _ ↦
      congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) q.2) (by
        ext u v; exact (g q.1).toNondegenerateMetric_apply q.2 u v)
  have hinv := ContMDiffOn.clm_bundle_inverse (E₁ := TangentSpace I)
    (E₂ := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
    (ϕ := fun q : ℝ × M ↦ (g q.1).toNondegenerateMetric q.2) hgN
    fun q _ ↦ (g q.1).toNondegenerateMetric.isInvertible q.2
  have hRicW : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 (metricRicciCLM (g q.1) q.2)) (U ×ˢ V') :=
    hRic.mono (prod_mono subset_rfl (subset_univ _))
  have hA2 (i : Fin (finrank ℝ E)) : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' E q.2
        (((g q.1).toNondegenerateMetric q.2).inverse
          (metricRicciCLM (g q.1) q.2
            (((g q.1).toNondegenerateMetric q.2).inverse
              (metricRicciCLM (g q.1) q.2 (s i q.2)))))) (t, x) := by
    have hs_on : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' E q.2 (s i q.2)) (U ×ˢ V') :=
      ((hs_sm i).comp contMDiff_snd).contMDiffOn
    have hR1 : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
          (metricRicciCLM (g q.1) q.2 (s i q.2))) (U ×ˢ V') :=
      hRicW.clm_bundle_apply (F₂ := E →L[ℝ] ℝ)
        (E₂ := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) hs_on
    have hA1 : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' E q.2
          (((g q.1).toNondegenerateMetric q.2).inverse
            (metricRicciCLM (g q.1) q.2 (s i q.2)))) (U ×ˢ V') :=
      hinv.clm_bundle_apply (F₂ := E) (E₂ := TangentSpace I) hR1
    have hR2 : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
          (metricRicciCLM (g q.1) q.2
            (((g q.1).toNondegenerateMetric q.2).inverse
              (metricRicciCLM (g q.1) q.2 (s i q.2))))) (U ×ˢ V') :=
      hRicW.clm_bundle_apply (F₂ := E →L[ℝ] ℝ)
        (E₂ := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) hA1
    exact (hinv.clm_bundle_apply (F₂ := E) (E₂ := TangentSpace I) hR2).contMDiffAt
      (hW_open.mem_nhds ⟨ht, hxV'⟩)
  refine (contMDiffAt_finsetSum (t := Finset.univ) fun i _ ↦
    (b.coord i).toContinuousLinearMap.contMDiff.contMDiffAt.comp (t, x)
      ((e.contMDiffAt_iff (IB := I) (n := ∞)
        (e.mem_source.mpr (mem_baseSet_trivializationAt _ _ x))).mp (hA2 i)).2)
    |>.congr_of_eventuallyEq ?_
  filter_upwards [hW_open.mem_nhds ⟨ht, hxV'⟩] with q hq
  rw [metricRicciNormSq_eq_trace (g q.1) q.2,
    LinearMap.trace_eq_matrix_trace ℝ (e.basisAt b (hsub hq.2))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, coe_coe, comp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsi : s i q.2 = e.basisAt b (hsub hq.2) i := by
    rw [hVs q.2 hq.2 i, e.localFrame_apply_of_mem_baseSet b (hsub hq.2)]
  rw [basisAt_repr_coord (hsub hq.2) i, ← hsi]; rfl

/-- Joint `C^∞` smoothness of `metricTracelessRicciNormSq` on `U ×ˢ univ` (`IsOpen U`). -/
theorem contMDiffOn_metricTracelessRicciNormSq_family
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ metricTracelessRicciNormSq (g q.1) q.2) (U ×ˢ Set.univ) :=
  (contMDiffOn_metricRicciNormSq_family hU hg).sub
    (((contMDiffOn_metricScalarCurvature_family hU hg).pow 2).div_const (finrank ℝ E : ℝ))

/-- Joint `C^∞` smoothness of `metricGradScalarNormSq` on `U ×ˢ univ` (`IsOpen U`). -/
theorem contMDiffOn_metricGradScalarNormSq_family
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (U ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M ↦ metricGradScalarNormSq (g q.1) q.2) (U ×ˢ Set.univ) := by
  have hR := contMDiffOn_metricScalarCurvature_family hU hg
  rintro ⟨t, x⟩ ⟨ht, _⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  let e := trivializationAt E (TangentSpace I) x
  let b := finBasis ℝ E
  obtain ⟨V', hV'_open, hxV', hsub, s, hs_sm, _, hVs⟩ := exists_frame_triv (I := I) x
  have hW_open : IsOpen (U ×ˢ V') := hU.prod hV'_open
  have htriv_base : MapsTo Prod.snd (U ×ˢ V')
      (e.baseSet ∩ (trivializationAt ℝ (Trivial M ℝ) x).baseSet) :=
    fun _ hq ↦ ⟨hsub hq.2, by simp [Trivial.eq_trivialization]⟩
  have hdR : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) q.2
        (mvfderiv I (metricScalarCurvature (g q.1)) q.2)) (U ×ˢ V') := by
    refine contMDiffOn_hom_of_localFrame (I := I) (e := e)
      (e' := trivializationAt ℝ (Trivial M ℝ) x) b contMDiffOn_snd htriv_base fun j ↦ ?_
    rintro q hq
    rw [contMDiffWithinAt_totalSpace_iff]
    refine ⟨contMDiffWithinAt_snd, ?_⟩
    have hsp := contMDiffAt_spatial_mvfderiv
      (hR.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hq.1, mem_univ q.2⟩)) (hs_sm j)
    refine (hsp.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hW_open.mem_nhds hq] with p hp
    simp only [Trivial.eq_trivialization]
    rw [← hVs p.2 hp.2 j]; rfl
  have hgN : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).toNondegenerateMetric q.2)) (U ×ˢ V') :=
    (hg.mono (prod_mono subset_rfl (subset_univ _))).congr fun q _ ↦
      congrArg (TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) q.2) (by
        ext u v; exact (g q.1).toNondegenerateMetric_apply q.2 u v)
  have hinv := ContMDiffOn.clm_bundle_inverse (E₁ := TangentSpace I)
    (E₂ := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
    (ϕ := fun q : ℝ × M ↦ (g q.1).toNondegenerateMetric q.2) hgN
    fun q _ ↦ (g q.1).toNondegenerateMetric.isInvertible q.2
  have hgrad := hinv.clm_bundle_apply hdR
  have heval := hdR.clm_bundle_apply (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) hgrad
  have hval := (contMDiffAt_totalSpace_iff.mp (heval.contMDiffAt (hW_open.mem_nhds ⟨ht, hxV'⟩))).2
  refine hval.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
  simp only [Trivial.eq_trivialization]
  exact metricGradScalarNormSq_eq_inverse (g q.1) q.2

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **Parabolic-time pullback bridge**: given a smooth metric family `g` on `Ico a c ×ˢ univ`
(`a < c`), pulling back along `τ ↦ a + τ²` yields a smooth metric family on the open interval
`Ioo (-√(c - a)) (√(c - a))`, so any metric-determined observable continuous on open families is
automatically `ContinuousOn` `Ico a c ×ˢ univ` (including at the initial time `a`). -/
theorem continuousOn_Ico_of_continuousOn_open_family {α : Type*} [TopologicalSpace α]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a c : ℝ} (hac : a < c)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (Ico a c ×ˢ Set.univ))
    (Φ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) → M → α)
    (hΦ : ∀ (g' : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
      {U : Set ℝ} (_ : IsOpen U),
      ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
          q.2 ((g' q.1).inner q.2)) (U ×ˢ Set.univ) →
      ContinuousOn (fun q : ℝ × M ↦ Φ (g' q.1) q.2) (U ×ˢ Set.univ)) :
    ContinuousOn (fun q : ℝ × M ↦ Φ (g q.1) q.2) (Ico a c ×ˢ Set.univ) := by
  let R : ℝ := Real.sqrt (c - a)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (sub_pos.mpr hac)
  let U : Set ℝ := Ioo (-R) R
  let ψ : ℝ → ℝ := fun τ ↦ a + τ ^ 2
  have hψ_maps :
      MapsTo (fun q : ℝ × M ↦ (ψ q.1, q.2)) (U ×ˢ Set.univ) (Ico a c ×ˢ Set.univ) := by
    rintro ⟨τ, x⟩ ⟨⟨h1, h2⟩, _⟩
    refine ⟨⟨by dsimp [ψ]; nlinarith [sq_nonneg τ], ?_⟩, mem_univ x⟩
    have hsq : τ ^ 2 < R ^ 2 := by nlinarith [sq_abs τ, abs_lt.mpr ⟨h1, h2⟩]
    rw [Real.sq_sqrt (sub_pos.mpr hac).le] at hsq
    dsimp [ψ]; linarith
  have hψ_sm :
      ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞ (fun q : ℝ × M ↦ (ψ q.1, q.2)) :=
    ((contDiff_const.add (contDiff_id.pow 2)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hg_sq : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g (ψ q.1)).inner q.2)) (U ×ˢ Set.univ) :=
    hg.comp hψ_sm.contMDiffOn hψ_maps
  have hcont_sq := hΦ (fun τ ↦ g (ψ τ)) isOpen_Ioo hg_sq
  have hinv_maps : MapsTo (fun q : ℝ × M ↦ (Real.sqrt (q.1 - a), q.2))
      (Ico a c ×ˢ Set.univ) (U ×ˢ Set.univ) := by
    rintro ⟨t, x⟩ ⟨⟨h1, h2⟩, _⟩
    refine ⟨⟨lt_of_lt_of_le (neg_lt_zero.mpr hR_pos) (Real.sqrt_nonneg _),
      Real.sqrt_lt_sqrt (sub_nonneg.mpr h1) (by linarith)⟩, mem_univ x⟩
  have hinv_cont : Continuous (fun q : ℝ × M ↦ (Real.sqrt (q.1 - a), q.2)) :=
    (Real.continuous_sqrt.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd
  refine (hcont_sq.comp hinv_cont.continuousOn hinv_maps).congr fun q hq ↦ ?_
  have hsq : ψ (Real.sqrt (q.1 - a)) = q.1 := by
    dsimp [ψ]; rw [Real.sq_sqrt (sub_nonneg.mpr hq.1.1)]; ring
  simp only [Function.comp_apply, hsq]

/-- Joint continuity of `metricScalarCurvature` on `Ico a c ×ˢ univ`. -/
theorem continuousOn_metricScalarCurvature_Ico
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a c : ℝ} (hac : a < c)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (Ico a c ×ˢ Set.univ)) :
    ContinuousOn (fun q : ℝ × M ↦ metricScalarCurvature (g q.1) q.2) (Ico a c ×ˢ Set.univ) :=
  continuousOn_Ico_of_continuousOn_open_family hac hg metricScalarCurvature fun _ {_} hU hg' ↦
    (contMDiffOn_metricScalarCurvature_family hU hg').continuousOn

/-- Joint continuity of `metricRicciCLM` on `Ico a c ×ˢ univ`. -/
theorem continuousOn_metricRicciCLM_Ico
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a c : ℝ} (hac : a < c)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (Ico a c ×ˢ Set.univ)) :
    ContinuousOn (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
      q.2 (metricRicciCLM (g q.1) q.2)) (Ico a c ×ˢ Set.univ) :=
  continuousOn_Ico_of_continuousOn_open_family hac hg
    (fun g₀ y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
      y (metricRicciCLM g₀ y))
    fun _ {_} hU hg' ↦ (contMDiffOn_metricRicciCLM_family hU hg').continuousOn

/-- Joint continuity of `metricRicciNormSq` on `Ico a c ×ˢ univ`. -/
theorem continuousOn_metricRicciNormSq_Ico
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a c : ℝ} (hac : a < c)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (Ico a c ×ˢ Set.univ)) :
    ContinuousOn (fun q : ℝ × M ↦ metricRicciNormSq (g q.1) q.2) (Ico a c ×ˢ Set.univ) :=
  continuousOn_Ico_of_continuousOn_open_family hac hg metricRicciNormSq fun _ {_} hU hg' ↦
    (contMDiffOn_metricRicciNormSq_family hU hg').continuousOn

/-- Joint continuity of `metricTracelessRicciNormSq` on `Ico a c ×ˢ univ`. -/
theorem continuousOn_metricTracelessRicciNormSq_Ico
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a c : ℝ} (hac : a < c)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (Ico a c ×ˢ Set.univ)) :
    ContinuousOn (fun q : ℝ × M ↦ metricTracelessRicciNormSq (g q.1) q.2)
      (Ico a c ×ˢ Set.univ) :=
  continuousOn_Ico_of_continuousOn_open_family hac hg metricTracelessRicciNormSq fun _ {_} hU hg' ↦
    (contMDiffOn_metricTracelessRicciNormSq_family hU hg').continuousOn

/-- Joint continuity of `metricGradScalarNormSq` on `Ico a c ×ˢ univ`. -/
theorem continuousOn_metricGradScalarNormSq_Ico
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {a c : ℝ} (hac : a < c)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (Ico a c ×ˢ Set.univ)) :
    ContinuousOn (fun q : ℝ × M ↦ metricGradScalarNormSq (g q.1) q.2)
      (Ico a c ×ˢ Set.univ) :=
  continuousOn_Ico_of_continuousOn_open_family hac hg metricGradScalarNormSq fun _ {_} hU hg' ↦
    (contMDiffOn_metricGradScalarNormSq_family hU hg').continuousOn

end MetricCurvatureObservables


end TauCeti.Manifold
