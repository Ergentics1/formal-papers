module

public import PaperLib.Geometry.GeometricFlowsMinMax.CurvatureObservables
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# DeTurck Vector Field, Lie Derivative of Metrics, and Coordinate Cancellation Identity

1. **Matrix inverse calculus**: `contDiffWithinAt_matrix_det`, `contDiffWithinAt_matrix_inv_entry`,
   `fderiv_matrix_inv_entry`.
2. **Connection difference tensor & DeTurck vector field**: `connDiff`, `deTurckField`,
   basis-independence (`deTurckField_eq_sum_basis`), coordinate formula
   `W^k = ∑ p q, g^{pq} (Γ(g)^k_{pq} - Γ(g₀)^k_{pq})`, and joint `C^∞` smoothness along any
   smooth 1-parameter metric family on `s ×ˢ univ` (`contMDiffOn_deTurckField_family`).
3. **Lie derivative of a metric & DeTurck coordinate cancellation**: `metricLieDeriv`,
   `deTurckLowerOrder`, `contDiffOn_deTurckLowerOrder`, and `deTurck_coord_formula`, splitting
   `-2 Ric(g) + ℒ_W g` in charts into `∑ p q, G⁻¹ p q * ∂_p ∂_q G_{jk}` plus a smooth
   lower-order term in `(z, G, dG)`.
-/

public noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Manifold Module
  Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

/-! ### 1. Smooth Matrix Inversion and Derivative Formula -/

section MatrixInverse

/-- Determinant of a matrix-valued map with `ContDiffWithinAt` entries is `ContDiffWithinAt`. -/
theorem contDiffWithinAt_matrix_det {E' ι : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [Fintype ι] [DecidableEq ι]
    {A : E' → Matrix ι ι ℝ} {s : Set E'} {q₀ : E'} {n : WithTop ℕ∞}
    (hA : ∀ i j, ContDiffWithinAt ℝ n (fun q ↦ A q i j) s q₀) :
    ContDiffWithinAt ℝ n (fun q ↦ (A q).det) s q₀ := by
  have hdet : (fun q ↦ (A q).det) =
      fun q ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, A q (σ i) i := by
    ext q; rw [Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine ContDiffWithinAt.sum fun σ _ ↦ contDiffWithinAt_const.mul ?_
  classical
  refine Finset.induction_on (Finset.univ : Finset ι) ?_ (fun a t hat ih ↦ ?_)
  · simp only [Finset.prod_empty]; exact contDiffWithinAt_const
  · simp only [Finset.prod_insert hat]; exact (hA (σ a) a).mul ih

/-- Entrywise smoothness of `q ↦ (A q)⁻¹ i j` wherever `(A q₀).det ≠ 0`. -/
theorem contDiffWithinAt_matrix_inv_entry {E' ι : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [Fintype ι] [DecidableEq ι]
    {A : E' → Matrix ι ι ℝ} {s : Set E'} {q₀ : E'} {n : WithTop ℕ∞}
    (hA : ∀ i j, ContDiffWithinAt ℝ n (fun q ↦ A q i j) s q₀)
    (hdet : (A q₀).det ≠ 0) (i j : ι) :
    ContDiffWithinAt ℝ n (fun q ↦ (A q)⁻¹ i j) s q₀ := by
  have hadj : ContDiffWithinAt ℝ n (fun q ↦ (A q).adjugate i j) s q₀ := by
    have hdef : (fun q ↦ (A q).adjugate i j) =
        fun q ↦ (Matrix.updateRow (A q) j (Pi.single i (1 : ℝ))).det := by
      ext q; rw [Matrix.adjugate_apply]
    rw [hdef]
    refine contDiffWithinAt_matrix_det fun a c ↦ ?_
    by_cases haj : a = j
    · subst haj; simp only [Matrix.updateRow_self]; exact contDiffWithinAt_const
    · simp only [Matrix.updateRow_ne haj]; exact hA a c
  have hinv_eq : (fun q ↦ (A q)⁻¹ i j) = fun q ↦ (A q).det⁻¹ * (A q).adjugate i j := by
    ext q; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact ((contDiffWithinAt_matrix_det hA).inv hdet).mul hadj

/-- Directional derivative of matrix inverse entries:
`∂_u (A⁻¹)_{pq} = - ∑ a c, (A⁻¹)_{pa} (∂_u A_{ac}) (A⁻¹)_{cq}`. -/
theorem fderiv_matrix_inv_entry {E' ι : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [Fintype ι] [DecidableEq ι]
    {A : E' → Matrix ι ι ℝ} {z₀ : E'}
    (hA : ∀ i j, ContDiffAt ℝ 1 (fun z ↦ A z i j) z₀)
    (hdet : (A z₀).det ≠ 0) (p q : ι) (u : E') :
    fderiv ℝ (fun z ↦ (A z)⁻¹ p q) z₀ u =
      -∑ a, ∑ c, (A z₀)⁻¹ p a * fderiv ℝ (fun z ↦ A z a c) z₀ u *
        (A z₀)⁻¹ c q := by
  have hAd (i j : ι) : DifferentiableAt ℝ (fun z ↦ A z i j) z₀ :=
    (hA i j).differentiableAt one_ne_zero
  have hAinv_cd (i j : ι) : ContDiffAt ℝ 1 (fun z ↦ (A z)⁻¹ i j) z₀ :=
    (contDiffWithinAt_matrix_inv_entry (s := Set.univ)
      (fun a c ↦ (hA a c).contDiffWithinAt) hdet i j).contDiffAt Filter.univ_mem
  have hAinv_d (i j : ι) : DifferentiableAt ℝ (fun z ↦ (A z)⁻¹ i j) z₀ :=
    (hAinv_cd i j).differentiableAt one_ne_zero
  have hdet_ev : ∀ᶠ z in 𝓝 z₀, (A z).det ≠ 0 :=
    ((contDiffWithinAt_matrix_det (s := Set.univ)
      (fun a c ↦ (hA a c).contDiffWithinAt)).contDiffAt
      Filter.univ_mem).continuousAt.eventually_ne hdet
  have hprod_d (a : ι) :
      ∑ c, (fderiv ℝ (fun z ↦ A z a c) z₀ u * (A z₀)⁻¹ c q +
        A z₀ a c * fderiv ℝ (fun z ↦ (A z)⁻¹ c q) z₀ u) = 0 := by
    have hev : (fun z ↦ ∑ c, A z a c * (A z)⁻¹ c q) =ᶠ[𝓝 z₀]
        fun _ ↦ (if a = q then (1 : ℝ) else 0) := by
      filter_upwards [hdet_ev] with z hz
      have hmul := congrArg (fun M : Matrix ι ι ℝ ↦ M a q)
        (Matrix.mul_nonsing_inv (A z) (isUnit_iff_ne_zero.mpr hz))
      simpa only [Matrix.mul_apply, Matrix.one_apply] using hmul
    have hsum_d : HasFDerivAt (fun z ↦ ∑ c, A z a c * (A z)⁻¹ c q)
        (∑ c, (A z₀)⁻¹ c q • fderiv ℝ (fun z ↦ A z a c) z₀ +
          ∑ c, A z₀ a c • fderiv ℝ (fun z ↦ (A z)⁻¹ c q) z₀) z₀ := by
      rw [← Finset.sum_add_distrib]
      have hfn : (fun z ↦ ∑ c, A z a c * (A z)⁻¹ c q) =
          ∑ c : ι, fun z ↦ A z a c * (A z)⁻¹ c q := by ext z; simp
      rw [hfn]
      refine HasFDerivAt.sum fun c _ ↦ ?_
      have hmul := (hAd a c).hasFDerivAt.fun_mul (hAinv_d c q).hasFDerivAt
      simpa only [add_comm] using hmul
    have h0 := (hasFDerivAt_const (𝕜 := ℝ) (if a = q then (1 : ℝ) else 0) z₀)
      |>.congr_of_eventuallyEq hev
    have heq' : (∑ c, (A z₀)⁻¹ c q * fderiv ℝ (fun z ↦ A z a c) z₀ u) +
        (∑ c, A z₀ a c * fderiv ℝ (fun z ↦ (A z)⁻¹ c q) z₀ u) = 0 := by
      simpa [smul_eq_mul] using congrArg (fun L : E' →L[ℝ] ℝ ↦ L u) (hsum_d.unique h0)
    rw [Finset.sum_add_distrib]
    exact (congrArg (· + _) (Finset.sum_congr rfl fun c _ ↦ mul_comm _ _)).trans heq'
  have hmulL := Matrix.nonsing_inv_mul (A z₀) (isUnit_iff_ne_zero.mpr hdet)
  have hlin : ∑ a, (A z₀)⁻¹ p a *
      ∑ c, (fderiv ℝ (fun z ↦ A z a c) z₀ u * (A z₀)⁻¹ c q +
        A z₀ a c * fderiv ℝ (fun z ↦ (A z)⁻¹ c q) z₀ u) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ by rw [hprod_d a, mul_zero]
  have hsplit : ∑ a, (A z₀)⁻¹ p a *
      ∑ c, (fderiv ℝ (fun z ↦ A z a c) z₀ u * (A z₀)⁻¹ c q +
        A z₀ a c * fderiv ℝ (fun z ↦ (A z)⁻¹ c q) z₀ u) =
      (∑ a, ∑ c, (A z₀)⁻¹ p a * fderiv ℝ (fun z ↦ A z a c) z₀ u *
        (A z₀)⁻¹ c q) +
      fderiv ℝ (fun z ↦ (A z)⁻¹ p q) z₀ u := by
    simp_rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    · rw [Finset.sum_comm]
      have hinner (c : ι) :
          ∑ a, (A z₀)⁻¹ p a * (A z₀ a c * fderiv ℝ (fun z ↦ (A z)⁻¹ c q) z₀ u) =
          (if p = c then (1 : ℝ) else 0) * fderiv ℝ (fun z ↦ (A z)⁻¹ c q) z₀ u := by
        have h1 : ∑ a, (A z₀)⁻¹ p a * A z₀ a c = if p = c then (1 : ℝ) else 0 := by
          simpa only [Matrix.mul_apply, Matrix.one_apply] using
            congrArg (fun M : Matrix ι ι ℝ ↦ M p c) hmulL
        rw [← h1, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
      simp [hinner]
  linarith

end MatrixInverse

/-! ### 2. Connection Difference Tensor and the DeTurck Vector Field -/

section DeTurckField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **connection difference tensor** `(∇^g - ∇^{g₀})(u, v)` of two smooth metrics
`g` and `g₀`, defined intrinsically using `extend E v` and proven tensorial. -/
def connDiff
    (g g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (u v : TangentSpace I x) : TangentSpace I x :=
  g.toNondegenerateMetric.leviCivitaConnection (extend E v) x u -
    g₀.toNondegenerateMetric.leviCivitaConnection (extend E v) x u

/-- The connection difference of a metric with itself vanishes. -/
@[simp]
theorem connDiff_self
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (u v : TangentSpace I x) : connDiff g g x u v = 0 :=
  sub_self _

/-- **Tensoriality of `connDiff`**: for any differentiable vector field `Y`,
`connDiff g g₀ x u (Y x) = ∇^g_u Y - ∇^{g₀}_u Y`. -/
theorem connDiff_apply_section
    (g g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {Y : Π y : M, TangentSpace I y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I x) :
    connDiff g g₀ x u (Y x) =
      g.toNondegenerateMetric.leviCivitaConnection Y x u -
        g₀.toNondegenerateMetric.leviCivitaConnection Y x u := by
  let e := trivializationAt E (TangentSpace I) x
  let b := finBasis ℝ E
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x
  let yCoord : M → E := fun y ↦ (e ⟨y, Y y⟩).2
  have hyCoord : MDifferentiableAt I 𝓘(ℝ, E) yCoord x :=
    (e.mdifferentiableAt_section_iff I Y hx).mp hY
  have hev : Y =ᶠ[𝓝 x] fun y ↦ e.symm y (yCoord y) := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    exact (e.symm_apply_apply_mk hy (Y y)).symm
  have hY2 : MDiffAt (T% (fun y ↦ e.symm y (yCoord y))) x :=
    hY.congr_of_eventuallyEq (hev.mono fun y hy ↦ by simp [hy])
  have hself (v : E) : e.symm x v = v := by
    rw [← e.symmL_apply (R := ℝ) hx, TangentBundle.symmL_trivializationAt_eq_core
      (mem_chart_source H x)]
    exact tangentCoordChange_self (I := I) (x := x) (z := x) (mem_extChartAt_source x)
  have hdiff_cov (g' : ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y)) :
      g'.toNondegenerateMetric.leviCivitaConnection Y x u =
        e.symm x (mvfderiv I yCoord x u +
          christoffelMap b (g'.toNondegenerateMetric.leviCivitaConnection.isCovariantDerivativeOn
            (s := e.baseSet)) x (Y x) u) := by
    have hcongr := (g'.toNondegenerateMetric.leviCivitaConnection.isCovariantDerivativeOn
      (s := Set.univ)).congr_of_eventuallyEq hY hY2 Filter.univ_mem hev
    rw [congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L u) hcongr]
    have hcomp := covariantDerivative_symm_comp_apply_symm (I := I) (e := e) b
      (g'.toNondegenerateMetric.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet))
      hx hyCoord u
    have hy_self : yCoord x = Y x := by
      change (e ⟨x, Y x⟩).2 = Y x
      rw [TangentBundle.trivializationAt_apply]
      exact tangentCoordChange_self (I := I) (x := x) (z := x) (mem_extChartAt_source x)
    simpa only [hself u, hy_self] using hcomp
  rw [hdiff_cov g, hdiff_cov g₀]
  have hsub (a c : E) : e.symm x a - e.symm x c = e.symm x (a - c) := by
    simp only [← e.symmL_apply (R := ℝ) hx, map_sub]
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  rw [hsub, add_sub_add_left_eq_sub, ← hsub]
  simp only [connDiff, covariantDerivative_extend_eq_christoffelMap b u (Y x), hself]

/-- `connDiff g g₀ x` is symmetric in its two tangent vector arguments. -/
theorem connDiff_comm
    (g g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (u v : TangentSpace I x) :
    connDiff g g₀ x u v = connDiff g g₀ x v u := by
  let b := finBasis ℝ E
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  have htf (g' : ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y)) :
      g'.toNondegenerateMetric.leviCivitaConnection.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mpr
      g'.toNondegenerateMetric.isLeviCivitaConnection_leviCivitaConnection.torsion
  have hsym (g' : ContMDiffRiemannianMetric I ∞ E (fun y : M ↦ TangentSpace I y)) :
      g'.toNondegenerateMetric.leviCivitaConnection (extend E v) x u =
        g'.toNondegenerateMetric.leviCivitaConnection (extend E u) x v := by
    rw [covariantDerivative_extend_eq_christoffelMap b u v,
      covariantDerivative_extend_eq_christoffelMap b v u]
    exact christoffelMap_comm (htf g') b x (mem_extChartAt_source x) v u
  simp only [connDiff, hsym g, hsym g₀]

/-- `connDiff g g₀ x` is additive in the first vector argument. -/
theorem connDiff_add_left
    (g g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (u₁ u₂ v : TangentSpace I x) :
    connDiff g g₀ x (u₁ + u₂) v = connDiff g g₀ x u₁ v + connDiff g g₀ x u₂ v := by
  simp only [connDiff, map_add]; abel

/-- `connDiff g g₀ x` is scalar-linear in the first vector argument. -/
theorem connDiff_smul_left
    (g g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (c : ℝ) (u v : TangentSpace I x) :
    connDiff g g₀ x (c • u) v = c • connDiff g g₀ x u v := by
  simp only [connDiff, map_smul, smul_sub]

/-- `connDiff g g₀ x` is additive in the second vector argument. -/
theorem connDiff_add_right
    (g g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (u v₁ v₂ : TangentSpace I x) :
    connDiff g g₀ x u (v₁ + v₂) = connDiff g g₀ x u v₁ + connDiff g g₀ x u v₂ := by
  rw [connDiff_comm, connDiff_add_left, connDiff_comm g g₀ x v₁, connDiff_comm g g₀ x v₂]

/-- `connDiff g g₀ x` is scalar-linear in the second vector argument. -/
theorem connDiff_smul_right
    (g g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (c : ℝ) (u v : TangentSpace I x) :
    connDiff g g₀ x u (c • v) = c • connDiff g g₀ x u v := by
  rw [connDiff_comm, connDiff_smul_left, connDiff_comm]

/-- `connDiff g g₀ x` as a bilinear map on `TangentSpace I x`. -/
def connDiffBilin
    (g g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  LinearMap.mk₂ ℝ (connDiff g g₀ x) (connDiff_add_left g g₀ x) (connDiff_smul_left g g₀ x)
    (connDiff_add_right g g₀ x) (connDiff_smul_right g g₀ x)

/-- Evaluation of `connDiffBilin` recovers `connDiff`. -/
@[simp]
theorem connDiffBilin_apply
    (g g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (u v : TangentSpace I x) : connDiffBilin g g₀ x u v = connDiff g g₀ x u v := by
  simp [connDiffBilin]

/-- Coordinate coefficients of `connDiff g g₀` in a chart frame equal `Γ(g) - Γ(g₀)`. -/
theorem localFrameCoeff_connDiff {ι : Type*} (b : Basis ι ℝ E)
    (g g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source) (i j k : ι) :
    let e := trivializationAt E (TangentSpace I) x₀
    e.localFrameCoeff I b k y
        (connDiff g g₀ y (e.localFrame b i y) (e.localFrame b j y)) =
      christoffelSymbol I b e g.toNondegenerateMetric.leviCivitaConnection i j k y -
        christoffelSymbol I b e g₀.toNondegenerateMetric.leviCivitaConnection i j k y := by
  intro e
  have hbase : y ∈ e.baseSet := by simpa [e] using hy
  have hframe : MDiffAt (T% (e.localFrame b j)) y :=
    (e.contMDiffOn_localFrame_baseSet ∞ b j |>.contMDiffAt
      (e.open_baseSet.mem_nhds hbase)).mdifferentiableAt (by simp)
  rw [connDiff_apply_section g g₀ hframe]
  simp only [map_sub, christoffelSymbol_apply]

/-- The **DeTurck vector field** `W(g, g₀) = tr_g (∇^g - ∇^{g₀})`: at each point `x : M`,
`deTurckField g g₀ x = ∑ i, (∇^g - ∇^{g₀})(b_i, b_i)` for any `g`-orthonormal basis. -/
def deTurckField
    (g g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) : TangentSpace I x :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  ∑ i, connDiff g g₀ x (b i) (b i)

/-- The DeTurck vector field vanishes when `g = g₀`. -/
@[simp]
theorem deTurckField_self
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x : M) :
    deTurckField g g x = 0 := by
  simp only [deTurckField, connDiff_self, Finset.sum_const_zero]

/-- **Basis-independent formula for `deTurckField`**: for any basis `B` of `TangentSpace I x`
with Gram matrix `G p q = g.inner x (B p) (B q)`,
`deTurckField g g₀ x = ∑ p, ∑ q, G⁻¹ p q • connDiff g g₀ x (B p) (B q)`. -/
theorem deTurckField_eq_sum_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (B : Basis ι ℝ (TangentSpace I x)) :
    deTurckField g g₀ x =
      ∑ p, ∑ q, (Matrix.of fun a c ↦ g.inner x (B a) (B c))⁻¹ p q •
        connDiff g g₀ x (B p) (B q) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  let G : Matrix ι ι ℝ := Matrix.of fun a c ↦ g.inner x (B a) (B c)
  have hG_eq : G = Matrix.gram ℝ B := by
    ext a c; simp [G, Matrix.gram_apply, g.inner_riemannianBundle]
  let A : Matrix ι (Fin (finrank ℝ (TangentSpace I x))) ℝ :=
    Matrix.of fun p i ↦ B.repr (e i) p
  have hB_repr (i : Fin (finrank ℝ (TangentSpace I x))) :
      e i = ∑ p, A p i • B p := by
    conv_lhs => rw [← B.sum_repr (e i)]
    rfl
  have hG_inv : A * Aᵀ = G⁻¹ := by
    have hAG : G * (A * Aᵀ) = 1 := by
      ext p q
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, G, A,
        Matrix.of_apply]
      have hinner : ∑ a, g.inner x (B p) (B a) * ∑ i, B.repr (e i) a * B.repr (e i) q =
          ∑ i, g.inner x (B p) (e i) * B.repr (e i) q := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsum : ∑ a, g.inner x (B p) (B a) * (B.repr (e i) a * B.repr (e i) q) =
            (∑ a, B.repr (e i) a * g.inner x (B p) (B a)) * B.repr (e i) q := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
        rw [hsum]; congr 1
        conv_rhs => rw [hB_repr i, map_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by simp [A]
      rw [hinner]
      have hcoord : ∑ i, g.inner x (B p) (e i) * B.repr (e i) q = B.repr (B p) q := by
        have hBp : B p = ∑ i, g.inner x (B p) (e i) • e i := by
          conv_lhs => rw [← e.sum_repr' (B p)]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]; rfl
        conv_rhs => rw [hBp, map_sum]
        simp [Finset.sum_apply, smul_eq_mul]
      rw [hcoord, B.repr_self, Finsupp.single_apply, eq_comm]
    have hdet : IsUnit G.det := by
      rw [isUnit_iff_ne_zero, hG_eq]
      exact (Matrix.posDef_gram_of_linearIndependent B.linearIndependent).det_pos.ne'
    calc A * Aᵀ = G⁻¹ * (G * (A * Aᵀ)) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul G hdet, Matrix.one_mul]
      _ = G⁻¹ := by rw [hAG, Matrix.mul_one]
  dsimp only [deTurckField]
  have hexp (i : Fin (finrank ℝ (TangentSpace I x))) :
      connDiff g g₀ x (e i) (e i) =
        ∑ p, ∑ q, (A p i * A q i) • connDiff g g₀ x (B p) (B q) := by
    change connDiffBilin g g₀ x (e i) (e i) = _
    rw [hB_repr i, map_sum]
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [mul_comm]; rfl
  rw [Finset.sum_congr rfl fun i _ ↦ hexp i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.sum_smul]; congr 1
  simpa only [Matrix.mul_apply, Matrix.transpose_apply] using
    congrArg (fun M : Matrix ι ι ℝ ↦ M p q) hG_inv

/-- For any `g`-orthonormal basis `b` of `TangentSpace I x`,
`deTurckField g g₀ x = ∑ i, connDiff g g₀ x (b i) (b i)`. -/
theorem deTurckField_eq_sum_orthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (b : Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    deTurckField g g₀ x = ∑ i, connDiff g g₀ x (b i) (b i) := by
  rw [deTurckField_eq_sum_basis g g₀ x b]
  have hG : (Matrix.of fun a c ↦ g.inner x (b a) (b c)) = (1 : Matrix ι ι ℝ) := by
    ext a c; simp [Matrix.one_apply, hb]
  have hinv1 : (1 : Matrix ι ι ℝ)⁻¹ = 1 := by
    ext a c; rw [Matrix.inv_def, Matrix.det_one, Matrix.adjugate_one, Ring.inverse_one, one_smul]
  rw [hG, hinv1]
  exact Finset.sum_congr rfl fun p _ ↦ by simp [Matrix.one_apply]

/-- Coordinate formula for `deTurckField` in any chart frame:
`W^k = ∑ p, ∑ q, G⁻¹ p q * (Γ(g)^k_{pq} - Γ(g₀)^k_{pq})`. -/
theorem localFrameCoeff_deTurckField {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (g g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source) (k : ι) :
    let e := trivializationAt E (TangentSpace I) x₀
    e.localFrameCoeff I b k y (deTurckField g g₀ y) =
      ∑ p, ∑ q, (LinearMap.toMatrix₂ b b
          (g.toNondegenerateMetric.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm)⁻¹ p q *
        (christoffelSymbol I b e g.toNondegenerateMetric.leviCivitaConnection p q k y -
          christoffelSymbol I b e g₀.toNondegenerateMetric.leviCivitaConnection p q k y) := by
  intro e
  have hbase : y ∈ e.baseSet := by simpa [e] using hy
  let B := e.basisAt b hbase
  have hB (i : ι) : B i = e.localFrame b i y := (e.localFrame_apply_of_mem_baseSet b hbase).symm
  have hG : (Matrix.of fun p q ↦ g.inner y (B p) (B q)) =
      LinearMap.toMatrix₂ b b
        (g.toNondegenerateMetric.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm := by
    ext p q
    simp only [Matrix.of_apply, LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply,
      ContMDiffNondegenerateMetric.chartMetric_extChartAt_apply_basis _ b hy, hB,
      ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
    rfl
  rw [deTurckField_eq_sum_basis g g₀ y B, hG]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [hB, hB, localFrameCoeff_connDiff b g g₀ hy p q k]

/-- Coordinate jet formula for `deTurckField` at interior chart points. -/
theorem localFrameCoeff_deTurckField_eq_christoffelOfJet
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (g g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source)
    (hint : extChartAt I x₀ y ∈ interior (range I)) (k : ι) :
    let e := trivializationAt E (TangentSpace I) x₀
    let G := LinearMap.toMatrix₂ b b
      (g.toNondegenerateMetric.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm
    let dG : ι → ι → ι → ℝ := fun m i j ↦
      fderiv ℝ (fun z ↦ g.toNondegenerateMetric.chartMetric x₀ z (b i) (b j))
        (extChartAt I x₀ y) (b m)
    let G₀ := LinearMap.toMatrix₂ b b
      (g₀.toNondegenerateMetric.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm
    let dG₀ : ι → ι → ι → ℝ := fun m i j ↦
      fderiv ℝ (fun z ↦ g₀.toNondegenerateMetric.chartMetric x₀ z (b i) (b j))
        (extChartAt I x₀ y) (b m)
    e.localFrameCoeff I b k y (deTurckField g g₀ y) =
      ∑ p, ∑ q, G⁻¹ p q *
        (christoffelOfJet G dG p q k - christoffelOfJet G₀ dG₀ p q k) := by
  intro e G dG G₀ dG₀
  rw [localFrameCoeff_deTurckField b g g₀ hy k]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hlc := g.toNondegenerateMetric.isLeviCivitaConnection_leviCivitaConnection
  have hlc₀ := g₀.toNondegenerateMetric.isLeviCivitaConnection_leviCivitaConnection
  rw [hlc.christoffelSymbol_eq_christoffelOfJet b hy hint p q k,
    hlc₀.christoffelSymbol_eq_christoffelOfJet b hy hint p q k]

/-- **Joint `C^∞` smoothness of `deTurckField (g t) g₀`** along any jointly `C^∞` 1-parameter
family of metrics on `s ×ˢ univ` (`UniqueDiffOn ℝ s`, covering open and closed intervals). -/
theorem contMDiffOn_deTurckField_family [I.Boundaryless]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        q.2 ((g q.1).inner q.2)) (s ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ).prod I) I.tangent ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' E (E := TangentSpace I) q.2
        (deTurckField (g q.1) g₀ q.2))
      (s ×ˢ Set.univ) := by
  rintro ⟨t, x₀⟩ ⟨ht, _⟩
  let e := trivializationAt E (TangentSpace I) x₀
  let b := finBasis ℝ E
  let ι := Fin (finrank ℝ E)
  let U := (extChartAt I x₀).target
  have hU_open : IsOpen U := isOpen_extChartAt_target x₀
  have huniq : UniqueDiffOn ℝ (s ×ˢ U) := hs.prod hU_open.uniqueDiffOn
  have hx₀_src : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hx₀_base : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x₀
  let Gmat : ℝ × E → Matrix ι ι ℝ := fun p ↦
    LinearMap.toMatrix₂ b b ((g p.1).toNondegenerateMetric.chartMetric x₀ p.2).toBilinForm
  have hG_entry (i j : ι) : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ Gmat p i j) (s ×ˢ U) := by
    have hsymm : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ).prod I) ∞
        (fun p : ℝ × E ↦ (p.1, (extChartAt I x₀).symm p.2)) (s ×ˢ U) :=
      contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt_symm x₀).comp contMDiffOn_snd
        (fun _ hp ↦ hp.2))
    have hcomp := hg.comp hsymm (fun _ hp ↦ ⟨hp.1, mem_univ _⟩)
    let eB := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀
    have heB : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
        (fun p : ℝ × E ↦ (eB ⟨(extChartAt I x₀).symm p.2,
          (g p.1).inner ((extChartAt I x₀).symm p.2)⟩).2) (s ×ˢ U) := fun p hp ↦
      ((eB.contMDiffWithinAt_iff (IB := I) (n := ∞) (eB.mem_source.mpr
        (by simpa [eB] using (extChartAt I x₀).map_target hp.2))).mp (hcomp p hp)).2
    have heval' : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ) ∞
        (fun p : ℝ × E ↦ (eB ⟨(extChartAt I x₀).symm p.2,
          (g p.1).inner ((extChartAt I x₀).symm p.2)⟩).2 (b i) (b j)) (s ×ˢ U) :=
      ((heB.clm_apply contMDiffOn_const).clm_apply contMDiffOn_const).comp
        (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff).contMDiffOn (fun _ hp ↦ hp)
    refine (contMDiffOn_iff_contDiffOn.mp heval').congr fun p hp ↦ ?_
    have hsrc : (extChartAt I x₀).symm p.2 ∈ (extChartAt I x₀).source :=
      (extChartAt I x₀).map_target hp.2
    have hsrc' : (extChartAt I x₀).symm p.2 ∈ (chartAt H x₀).source := by simpa using hsrc
    have hbase' : (extChartAt I x₀).symm p.2 ∈ e.baseSet := by simpa [e] using hsrc
    have h1 := Bundle.trivializationAt_bilinearForm_apply hsrc'
      ((g p.1).inner ((extChartAt I x₀).symm p.2)) (b i) (b j)
    have h2 (v : E) : tangentCoordChange I x₀ ((extChartAt I x₀).symm p.2)
        ((extChartAt I x₀).symm p.2) v = e.symm ((extChartAt I x₀).symm p.2) v := by
      rw [← e.symmL_apply (R := ℝ) hbase',
        TangentBundle.symmL_trivializationAt_eq_core hsrc']; rfl
    change _ = (eB ⟨(extChartAt I x₀).symm p.2,
      (g p.1).inner ((extChartAt I x₀).symm p.2)⟩).2 (b i) (b j)
    rw [h1, h2 (b i), h2 (b j)]
    simp only [Gmat, LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply]
    have hch := (g p.1).toNondegenerateMetric.chartMetric_extChartAt_apply hsrc (b i) (b j)
    rw [(extChartAt I x₀).right_inv hp.2] at hch
    rw [hch]; exact (g p.1).toNondegenerateMetric_apply _ _ _
  let dG : ℝ × E → ι → ι → ι → ℝ := fun p m i j ↦
    fderiv ℝ (fun z ↦ (g p.1).toNondegenerateMetric.chartMetric x₀ z (b i) (b j)) p.2 (b m)
  have hdG_cd (m i j : ι) : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ dG p m i j) (s ×ˢ U) := by
    refine (((hG_entry i j).fderivWithin huniq (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := ((0 : ℝ), b m)))).congr fun p hp ↦ ?_
    have hfd_p := ((hG_entry i j).differentiableOn (by simp) p hp).hasFDerivWithinAt
    have hlin : HasFDerivWithinAt (fun z : E ↦ (p.1, z))
        (ContinuousLinearMap.inr ℝ ℝ E) U p.2 :=
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)).hasFDerivWithinAt
    have hcomp := (hfd_p.comp p.2 hlin
      (fun z (hz : z ∈ U) ↦ (⟨hp.1, hz⟩ : (p.1, z) ∈ s ×ˢ U))).hasFDerivAt
      (hU_open.mem_nhds hp.2)
    have hfd_eq := congrArg (fun L : E →L[ℝ] ℝ ↦ L (b m)) hcomp.fderiv
    simpa only [Function.comp_def, dG, Gmat, LinearMap.toMatrix₂_apply,
      ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply] using hfd_eq
  have hGinv_cd (p q : ι) :
      ContDiffOn ℝ ∞ (fun r : ℝ × E ↦ (Gmat r)⁻¹ p q) (s ×ˢ U) :=
    fun r hr ↦ contDiffWithinAt_matrix_inv_entry (fun i j ↦ hG_entry i j r hr)
      ((LinearMap.nondegenerate_iff_det_ne_zero b).1
        ((g r.1).toNondegenerateMetric.nondegenerate_chartMetric hr.2)) p q
  let G₀mat : E → Matrix ι ι ℝ := fun z ↦
    LinearMap.toMatrix₂ b b (g₀.toNondegenerateMetric.chartMetric x₀ z).toBilinForm
  have hG₀_entry (i j : ι) : ContDiffOn ℝ ∞ (fun z : E ↦ G₀mat z i j) U :=
    ((g₀.toNondegenerateMetric.contDiffOn_chartMetric x₀).clm_apply
      contDiffOn_const).clm_apply contDiffOn_const
  let dG₀ : E → ι → ι → ι → ℝ := fun z m i j ↦
    fderiv ℝ (fun z' ↦ g₀.toNondegenerateMetric.chartMetric x₀ z' (b i) (b j)) z (b m)
  have hdG₀_cd (m i j : ι) : ContDiffOn ℝ ∞ (fun z : E ↦ dG₀ z m i j) U := by
    refine (((hG₀_entry i j).fderivWithin hU_open.uniqueDiffOn (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := b m))).congr fun z hz ↦ ?_
    rw [fderivWithin_of_isOpen hU_open hz]
    simp only [dG₀, G₀mat, LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply]
  have hG₀inv_cd (p q : ι) : ContDiffOn ℝ ∞ (fun z : E ↦ (G₀mat z)⁻¹ p q) U :=
    fun z hz ↦ contDiffWithinAt_matrix_inv_entry (fun i j ↦ hG₀_entry i j z hz)
      ((LinearMap.nondegenerate_iff_det_ne_zero b).1
        (g₀.toNondegenerateMetric.nondegenerate_chartMetric hz)) p q
  have hΓ_cd (p q k : ι) :
      ContDiffOn ℝ ∞ (fun r ↦ christoffelOfJet (Gmat r) (dG r) p q k) (s ×ˢ U) := by
    simp only [christoffelOfJet_def]
    exact contDiffOn_const.mul (ContDiffOn.sum fun l _ ↦
      (hGinv_cd k l).mul (((hdG_cd p q l).add (hdG_cd q p l)).sub (hdG_cd l p q)))
  have hΓ₀_cd (p q k : ι) :
      ContDiffOn ℝ ∞ (fun r : ℝ × E ↦ christoffelOfJet (G₀mat r.2) (dG₀ r.2) p q k)
        (s ×ˢ U) := by
    simp only [christoffelOfJet_def]
    exact (contDiffOn_const.mul (ContDiffOn.sum fun l _ ↦
      (hG₀inv_cd k l).mul (((hdG₀_cd p q l).add (hdG₀_cd q p l)).sub (hdG₀_cd l p q)))).comp
      contDiffOn_snd (fun _ hr ↦ hr.2)
  let Wvec : ℝ × E → E := fun r ↦
    ∑ k, (∑ p, ∑ q, (Gmat r)⁻¹ p q *
      (christoffelOfJet (Gmat r) (dG r) p q k -
        christoffelOfJet (G₀mat r.2) (dG₀ r.2) p q k)) • b k
  have hWvec_cd : ContDiffOn ℝ ∞ Wvec (s ×ˢ U) :=
    ContDiffOn.sum fun k _ ↦
      (ContDiffOn.sum fun p _ ↦ ContDiffOn.sum fun q _ ↦
        (hGinv_cd p q).mul ((hΓ_cd p q k).sub (hΓ₀_cd p q k))).smul contDiffOn_const
  rw [e.contMDiffWithinAt_iff (IB := I) (n := ∞) (e.mem_source.mpr hx₀_base)]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  let chartPair : ℝ × M → ℝ × E := fun q ↦ (q.1, extChartAt I x₀ q.2)
  have hchart_cm : ContMDiffWithinAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
      chartPair (s ×ˢ (extChartAt I x₀).source) (t, x₀) :=
    contMDiffWithinAt_fst.prodMk_space ((contMDiffAt_extChartAt (I := I)
      (x := x₀)).contMDiffWithinAt.comp (t, x₀) contMDiffWithinAt_snd (fun _ _ ↦ mem_univ _))
  have hcomp_src : ContMDiffWithinAt (𝓘(ℝ).prod I) 𝓘(ℝ, E) ∞
      (fun q ↦ Wvec (chartPair q)) (s ×ˢ (extChartAt I x₀).source) (t, x₀) :=
    ContMDiffWithinAt.comp (t, x₀) (g := Wvec) (f := chartPair)
      ((contMDiffOn_iff_contDiffOn.mpr hWvec_cd) (t, extChartAt I x₀ x₀)
        ⟨ht, mem_extChartAt_target x₀⟩)
      hchart_cm (fun q hq ↦ ⟨hq.1, (extChartAt I x₀).map_source hq.2⟩)
  have hcomp : ContMDiffWithinAt (𝓘(ℝ).prod I) 𝓘(ℝ, E) ∞
      (fun q : ℝ × M ↦ Wvec (q.1, extChartAt I x₀ q.2)) (s ×ˢ Set.univ) (t, x₀) := by
    rw [← contMDiffWithinAt_inter
      ((isOpen_univ.prod (isOpen_extChartAt_source x₀)).mem_nhds ⟨mem_univ t, hx₀_src⟩)]
    simpa only [prod_inter_prod, inter_univ, univ_inter] using hcomp_src
  have hpt_eq (r : ℝ) (y : M) (hy : y ∈ (extChartAt I x₀).source) (hyb : y ∈ e.baseSet) :
      (e ⟨y, deTurckField (g r) g₀ y⟩).2 = Wvec (r, extChartAt I x₀ y) := by
    have hhint : extChartAt I x₀ y ∈ interior (range I) := by
      rw [I.range_eq_univ, interior_univ]; exact mem_univ _
    have hW_eq := localFrameCoeff_deTurckField_eq_christoffelOfJet b (g r) g₀ hy hhint
    conv_lhs => rw [← b.sum_repr (e ⟨y, deTurckField (g r) g₀ y⟩).2]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (· • b k) ?_
    exact ((e.localFrameCoeff_eq_coeff (I := I) (b := b)
      (s := deTurckField (g r) g₀) hyb).symm).trans (hW_eq k)
  refine hcomp.congr_of_eventuallyEq ?_ (hpt_eq t x₀ hx₀_src hx₀_base)
  filter_upwards [nhdsWithin_le_nhds
    ((isOpen_univ.prod ((isOpen_extChartAt_source x₀).inter e.open_baseSet)).mem_nhds
      ⟨mem_univ t, hx₀_src, hx₀_base⟩)] with q hq
  exact hpt_eq q.1 q.2 hq.2.1 hq.2.2

/-- Smoothness of `deTurckField g g₀` as a vector field on a boundaryless manifold `M`. -/
theorem contMDiff_deTurckField [I.Boundaryless]
    (g g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    CMDiff ∞ (T% (deTurckField g g₀)) := by
  have hfam := contMDiffOn_deTurckField_family (g := fun _ ↦ g) g₀ uniqueDiffOn_univ
    (g.contMDiff.comp contMDiff_snd).contMDiffOn
  rw [univ_prod_univ, contMDiffOn_univ] at hfam
  exact hfam.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

end DeTurckField

/-! ### 3. Lie Derivative of a Metric and the DeTurck Coordinate Cancellation Identity -/

section LieDerivAndCancellation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The **Lie derivative of a smooth Riemannian metric** `g` along a vector field `W`, expressed
via the Levi-Civita connection of `g`:
`(ℒ_W g)_x(v, w) = g_x(∇^g_v W, w) + g_x(v, ∇^g_w W)`. -/
def metricLieDeriv
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (W : Π x : M, TangentSpace I x) (x : M) (v w : TangentSpace I x) : ℝ :=
  g.inner x (g.toNondegenerateMetric.leviCivitaConnection W x v) w +
    g.inner x v (g.toNondegenerateMetric.leviCivitaConnection W x w)

/-- `metricLieDeriv g W x` is symmetric in `v` and `w`. -/
theorem lieDerivMetric_symm
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (W : Π x : M, TangentSpace I x) (x : M) (v w : TangentSpace I x) :
    metricLieDeriv g W x v w = metricLieDeriv g W x w v := by
  simp only [metricLieDeriv, g.symm x, add_comm]

/-- `metricLieDeriv g (-W) = - metricLieDeriv g W` for a differentiable vector field `W`. -/
theorem lieDerivMetric_neg
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {W : Π x : M, TangentSpace I x} {x : M} (hW : MDiffAt (T% W) x)
    (v w : TangentSpace I x) :
    metricLieDeriv g (fun y ↦ -W y) x v w = -metricLieDeriv g W x v w := by
  have hcov := g.toNondegenerateMetric.leviCivitaConnection.isCovariantDerivativeOn (s := Set.univ)
  have hneg (u : TangentSpace I x) :
      g.toNondegenerateMetric.leviCivitaConnection (fun y ↦ -W y) x u =
        -g.toNondegenerateMetric.leviCivitaConnection W x u :=
    congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L u)
      (hcov.neg hW (mem_univ x))
  simp only [metricLieDeriv, hneg, map_neg, neg_apply]; ring

/-- The Lie derivative of a metric along the zero vector field vanishes. -/
@[simp]
theorem metricLieDeriv_zero
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x : M) (v w : TangentSpace I x) :
    metricLieDeriv g (fun _ ↦ 0) x v w = 0 := by
  have h := lieDerivMetric_neg g
    ((contMDiff_zeroSection (𝕜 := ℝ) (F := E) (E := TangentSpace I) (IB := I)
      (n := ∞) x).mdifferentiableAt (by simp)) v w
  simp only [neg_zero] at h; linarith

/-- `metricLieDeriv g W` agrees with `⟪∇_v W, w⟫ + ⟪v, ∇_w W⟫` when `g` matches an
installed `RiemannianBundle`. -/
theorem lieDerivMetric_eq_leviCivita
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (u z : TangentSpace I y), g.inner y u z = inner ℝ u z)
    {W : Π y : M, TangentSpace I y} {x : M} (hW : MDiffAt (T% W) x)
    (v w : TangentSpace I x) :
    metricLieDeriv g W x v w =
      inner ℝ (leviCivitaConnection I M W x v) w +
        inner ℝ v (leviCivitaConnection I M W x w) := by
  have hlc : g.toNondegenerateMetric.IsLeviCivitaConnection (leviCivitaConnection I M) :=
    (ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner fun y u z ↦ by
      rw [g.toNondegenerateMetric_apply, hg]).mpr (isLeviCivitaConnection_leviCivitaConnection I)
  have heq (u : TangentSpace I x) :
      g.toNondegenerateMetric.leviCivitaConnection W x u = leviCivitaConnection I M W x u :=
    g.toNondegenerateMetric.isLeviCivitaConnection_leviCivitaConnection.uniqueness hlc hW u
  simp only [metricLieDeriv, hg, heq]

/-- Coordinate formula for `g(∇^g_{∂_j} W, ∂_k)` in a chart frame at an interior point `y`. -/
theorem inner_leviCivita_localFrame_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {W : Π x : M, TangentSpace I x} {x₀ y : M} (hy : y ∈ (extChartAt I x₀).source)
    (hint : extChartAt I x₀ y ∈ interior (range I)) (hW : MDiffAt (T% W) y) (j k : ι) :
    let e := trivializationAt E (TangentSpace I) x₀
    let G := LinearMap.toMatrix₂ b b
      (g.toNondegenerateMetric.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm
    let dG : ι → ι → ι → ℝ := fun m a c ↦
      fderiv ℝ (fun z ↦ g.toNondegenerateMetric.chartMetric x₀ z (b a) (b c))
        (extChartAt I x₀ y) (b m)
    g.inner y (g.toNondegenerateMetric.leviCivitaConnection W y (e.localFrame b j y))
        (e.localFrame b k y) =
      ∑ r, G k r *
        (mvfderiv I (fun y' ↦ e.localFrameCoeff I b r y' (W y')) y (e.localFrame b j y) +
          ∑ s, christoffelOfJet G dG j s r * e.localFrameCoeff I b s y (W y)) := by
  intro e G dG
  have hbase : y ∈ e.baseSet := by simpa [e] using hy
  let wCoord : M → E := fun y' ↦ (e ⟨y', W y'⟩).2
  have hwCoord : MDifferentiableAt I 𝓘(ℝ, E) wCoord y :=
    (e.mdifferentiableAt_section_iff I W hbase).mp hW
  have hev : W =ᶠ[𝓝 y] fun y' ↦ e.symm y' (wCoord y') := by
    filter_upwards [e.open_baseSet.mem_nhds hbase] with y' hy'
    exact (e.symm_apply_apply_mk hy' (W y')).symm
  have hW2 : MDiffAt (T% (fun y' ↦ e.symm y' (wCoord y'))) y :=
    hW.congr_of_eventuallyEq (hev.mono fun y' hy' ↦ by simp [hy'])
  have hcongr := (g.toNondegenerateMetric.leviCivitaConnection.isCovariantDerivativeOn
    (s := Set.univ)).congr_of_eventuallyEq hW hW2 Filter.univ_mem hev
  have hfj : e.localFrame b j y = e.symm y (b j) := by
    rw [← symmL_basis_eq_localFrame b hbase j, e.symmL_apply hbase]
  have hfk : e.localFrame b k y = e.symm y (b k) := by
    rw [← symmL_basis_eq_localFrame b hbase k, e.symmL_apply hbase]
  rw [congrArg (fun L : TangentSpace I y →L[ℝ] TangentSpace I y ↦
    L (e.localFrame b j y)) hcongr, hfj, hfk]
  have hcomp := covariantDerivative_symm_comp_apply_symm (I := I) (e := e) b
    (g.toNondegenerateMetric.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet))
    hbase hwCoord (b j)
  rw [hcomp]
  have hpair (u : E) :
      g.inner y (e.symm y u) (e.symm y (b k)) =
        ∑ r, LinearMap.toMatrix₂ b b
          (g.toNondegenerateMetric.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm k r *
          b.repr u r := by
    have hch := g.toNondegenerateMetric.chartMetric_extChartAt_apply hy u (b k)
    have hsym : g.toNondegenerateMetric.chartMetric x₀ (extChartAt I x₀ y) u (b k) =
        g.toNondegenerateMetric.chartMetric x₀ (extChartAt I x₀ y) (b k) u :=
      (g.toNondegenerateMetric.isSymm_chartMetric ((extChartAt I x₀).map_source hy)).eq u (b k)
    rw [← g.toNondegenerateMetric_apply, ← hch, hsym]
    conv_lhs => rw [← b.sum_repr u]
    simp only [map_sum, map_smul, smul_eq_mul, LinearMap.toMatrix₂_apply,
      ContinuousLinearMap.toBilinForm_apply]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  rw [hpair]
  refine Finset.sum_congr rfl fun r _ ↦ congrArg (G k r * ·) ?_
  rw [map_add, Finsupp.coe_add, Pi.add_apply]; congr 1
  · have hcoord_eq : (fun y' ↦ e.localFrameCoeff I b r y' (W y')) =ᶠ[𝓝 y]
        fun y' ↦ (b.coord r).toContinuousLinearMap (wCoord y') := by
      filter_upwards [e.open_baseSet.mem_nhds hbase] with y' hy'
      rw [e.localFrameCoeff_eq_coeff (I := I) (b := b) (s := W) hy']; rfl
    rw [hcoord_eq.mvfderiv_eq]
    have hL : HasMFDerivAt I 𝓘(ℝ) (fun y' ↦ (b.coord r).toContinuousLinearMap (wCoord y')) y
        ((b.coord r).toContinuousLinearMap.comp (mfderiv I 𝓘(ℝ, E) wCoord y)) :=
      (b.coord r).toContinuousLinearMap.hasMFDerivAt.comp y hwCoord.hasMFDerivAt
    rw [mvfderiv, mvfderiv, hL.mfderiv]; rfl
  · conv_lhs => rw [← b.sum_repr (wCoord y)]
    simp only [map_sum, map_smul, sum_apply, smul_apply]
    change (Finsupp.lapply r : (ι →₀ ℝ) →ₗ[ℝ] ℝ) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, Finsupp.lapply_apply, smul_eq_mul,
      (e.localFrameCoeff_eq_coeff (I := I) (b := b) (s := W) hbase).symm]
    change _ * (b.coord r) _ = _
    have hlc := g.toNondegenerateMetric.isLeviCivitaConnection_leviCivitaConnection
    rw [coord_christoffelMap_apply_basis b
      (g.toNondegenerateMetric.leviCivitaConnection.isCovariantDerivativeOn (s := e.baseSet))
      hbase j s r, hlc.christoffelSymbol_eq_christoffelOfJet b hy hint j s r, mul_comm]

/-- Pure algebraic second-derivative cancellation identity for the Ricci–DeTurck operator:
all cross-derivatives `∂_p ∂_k g_{jq}`, `∂_p ∂_j g_{kq}`, and `∂_j ∂_k g_{pq}` cancel
identically, leaving `+ ∑ p q, G⁻¹ p q * ∂_p ∂_q g_{jk}`. -/
theorem deTurck_principal_cancellation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℝ) (hdet : G.det ≠ 0) (hGs : ∀ i j, G i j = G j i)
    (ddG : ι → ι → ι → ι → ℝ)
    (hdd_d : ∀ m k i j, ddG m k i j = ddG k m i j)
    (hdd_m : ∀ m k i j, ddG m k i j = ddG m k j i)
    (j k : ι) :
    let DΓ_top : ι → ι → ι → ι → ℝ := fun m a c r ↦
      2⁻¹ * ∑ l, G⁻¹ r l * (ddG m a c l + ddG m c a l - ddG m l a c)
    (-2 * ∑ i, (DΓ_top i j k i - DΓ_top j i k i)) +
      (∑ r, G k r * ∑ p, ∑ q, G⁻¹ p q * DΓ_top j p q r) +
      (∑ r, G j r * ∑ p, ∑ q, G⁻¹ p q * DΓ_top k p q r) =
      ∑ p, ∑ q, G⁻¹ p q * ddG p q j k := by
  intro DΓ_top
  have hGinv_symm (p q : ι) : G⁻¹ p q = G⁻¹ q p := by
    have hT : Gᵀ = G := by ext a c; exact hGs c a
    have hinvT : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hT]
    exact congrArg (fun M : Matrix ι ι ℝ ↦ M q p) hinvT
  have hmulR : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hdet)
  have hpart1 : -2 * ∑ i, (DΓ_top i j k i - DΓ_top j i k i) =
      ∑ p, ∑ q, G⁻¹ p q * (ddG p q j k - ddG p k j q - ddG p j k q + ddG j k p q) := by
    have hstep1 : -2 * ∑ i, (DΓ_top i j k i - DΓ_top j i k i) =
        ∑ p, ∑ q, G⁻¹ p q *
          (ddG p q j k - ddG p j k q - ddG p k j q +
            ddG j p k q + ddG j k p q - ddG j q p k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [DΓ_top]
      rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc,
        show (-2 : ℝ) * 2⁻¹ = -1 by norm_num, neg_one_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hstep1]
    have hswap : ∑ p, ∑ q, G⁻¹ p q * ddG j q p k =
        ∑ p, ∑ q, G⁻¹ p q * ddG p j k q := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hGinv_symm q p, hdd_d j p q k, hdd_m p j q k]
    have hcancel : ∀ p q, ddG p q j k - ddG p j k q - ddG p k j q + ddG j p k q + ddG j k p q -
        ddG j q p k = (ddG p q j k - ddG p k j q + ddG j k p q) - ddG j q p k := fun p q ↦ by
      rw [hdd_d j p k q]; ring
    simp_rw [hcancel, mul_sub, Finset.sum_sub_distrib, hswap, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hhalf (a' b' : ι) :
      ∑ r, G b' r * ∑ p, ∑ q, G⁻¹ p q * DΓ_top a' p q r =
        ∑ p, ∑ q, G⁻¹ p q * (ddG p a' b' q - 2⁻¹ * ddG a' b' p q) := by
    have hcomm : ∑ r, G b' r * ∑ p, ∑ q, G⁻¹ p q * DΓ_top a' p q r =
        ∑ p, ∑ q, G⁻¹ p q * ∑ r, G b' r * DΓ_top a' p q r := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hcomm]
    have hcontr (p q : ι) :
        ∑ r, G b' r * DΓ_top a' p q r =
          2⁻¹ * (ddG a' p q b' + ddG a' q p b' - ddG a' b' p q) := by
      dsimp only [DΓ_top]
      let T : ι → ℝ := fun l ↦ ddG a' p q l + ddG a' q p l - ddG a' l p q
      have h1 : ∑ r, G b' r * (2⁻¹ * ∑ l, G⁻¹ r l * T l) =
          2⁻¹ * ∑ l, (∑ r, G b' r * G⁻¹ r l) * T l := by
        rw [Finset.mul_sum]
        have h2 : ∑ r, G b' r * (2⁻¹ * ∑ l, G⁻¹ r l * T l) =
            ∑ r, ∑ l, 2⁻¹ * (G b' r * G⁻¹ r l * T l) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← mul_assoc, mul_comm (G b' r) (2⁻¹), mul_assoc, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by ring
        rw [h2, Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [Finset.sum_mul, Finset.mul_sum]
      rw [h1]; congr 1
      have hdelta (l : ι) : ∑ r, G b' r * G⁻¹ r l = if b' = l then 1 else 0 := by
        simpa only [Matrix.mul_apply, Matrix.one_apply] using
          congrArg (fun M : Matrix ι ι ℝ ↦ M b' l) hmulR
      simp only [hdelta, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, T]
    simp_rw [hcontr]
    have hsplit : ∑ p, ∑ q, G⁻¹ p q *
          (2⁻¹ * (ddG a' p q b' + ddG a' q p b' - ddG a' b' p q)) =
        (∑ p, ∑ q, G⁻¹ p q * (2⁻¹ * ddG a' p q b')) +
        (∑ p, ∑ q, G⁻¹ p q * (2⁻¹ * ddG a' q p b')) -
        (∑ p, ∑ q, G⁻¹ p q * (2⁻¹ * ddG a' b' p q)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hsplit]
    have hswap2 : ∑ p, ∑ q, G⁻¹ p q * (2⁻¹ * ddG a' q p b') =
        ∑ p, ∑ q, G⁻¹ p q * (2⁻¹ * ddG a' p q b') := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by rw [hGinv_symm q p]
    rw [hswap2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [hdd_d a' p q b', hdd_m p a' q b']; ring
  rw [hpart1, hhalf j k, hhalf k j, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [hdd_d k j p q]; ring

/-- Explicit smooth lower-order part of the Ricci–DeTurck operator
`-2 Ric(g) + ℒ_{W(g, g₀)} g` in the chart at `x₀` with basis `b`. Depends **only** on the
chart coordinate `z : E`, the metric matrix `G : ι → ι → ℝ` (at invertible `Matrix.of G`),
and its first partial derivatives `dG : ι → ι → ι → ℝ` — with no second derivatives. -/
def deTurckLowerOrder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (b : Basis ι ℝ E) (x₀ : M) (z : E)
    (G : ι → ι → ℝ) (dG : ι → ι → ι → ℝ) (j k : ι) : ℝ :=
  let Gmat : Matrix ι ι ℝ := Matrix.of G
  let G₀mat : Matrix ι ι ℝ :=
    LinearMap.toMatrix₂ b b (g₀.toNondegenerateMetric.chartMetric x₀ z).toBilinForm
  let dG₀ : ι → ι → ι → ℝ := fun m a c ↦
    fderiv ℝ (fun z' ↦ g₀.toNondegenerateMetric.chartMetric x₀ z' (b a) (b c)) z (b m)
  let ddG₀ : ι → ι → ι → ι → ℝ := fun m r a c ↦
    fderiv ℝ (fun z' ↦ fderiv ℝ
      (fun z'' ↦ g₀.toNondegenerateMetric.chartMetric x₀ z'' (b a) (b c)) z' (b r)) z (b m)
  let Γ : ι → ι → ι → ℝ := christoffelOfJet Gmat dG
  let Γ₀ : ι → ι → ι → ℝ := christoffelOfJet G₀mat dG₀
  let dΓ₀ : ι → ι → ι → ι → ℝ := christoffelDerivOfJet G₀mat dG₀ ddG₀
  let DΓ_low : ι → ι → ι → ι → ℝ := fun m a c r ↦
    ∑ l, Gmat⁻¹ r l * ∑ q, dG m q l * Γ a c q
  let dGinv : ι → ι → ι → ℝ := fun m p q ↦
    -∑ a, ∑ c, Gmat⁻¹ p a * dG m a c * Gmat⁻¹ c q
  let Wc : ι → ℝ := fun r ↦ ∑ p, ∑ q, Gmat⁻¹ p q * (Γ p q r - Γ₀ p q r)
  let halfLow : ι → ι → ℝ := fun a' b' ↦
    ∑ r, G b' r *
      ((∑ p, ∑ q, dGinv a' p q * (Γ p q r - Γ₀ p q r)) -
        (∑ p, ∑ q, Gmat⁻¹ p q * (DΓ_low a' p q r + dΓ₀ a' p q r)) +
        ∑ s, Γ a' s r * Wc s)
  2 * ∑ i, (DΓ_low i j k i - DΓ_low j i k i) -
    2 * ∑ i, ∑ m, (Γ j k m * Γ i m i - Γ i k m * Γ j m i) +
    halfLow j k + halfLow k j

omit [FiniteDimensional ℝ E] in
theorem deTurckLowerOrder_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (b : Basis ι ℝ E) (x₀ : M) (z : E)
    (G : ι → ι → ℝ) (dG : ι → ι → ι → ℝ) (j k : ι) :
    deTurckLowerOrder g₀ b x₀ z G dG j k =
      let Gmat : Matrix ι ι ℝ := Matrix.of G
      let G₀mat : Matrix ι ι ℝ :=
        LinearMap.toMatrix₂ b b (g₀.toNondegenerateMetric.chartMetric x₀ z).toBilinForm
      let dG₀ : ι → ι → ι → ℝ := fun m a c ↦
        fderiv ℝ (fun z' ↦ g₀.toNondegenerateMetric.chartMetric x₀ z' (b a) (b c)) z (b m)
      let ddG₀ : ι → ι → ι → ι → ℝ := fun m r a c ↦
        fderiv ℝ (fun z' ↦ fderiv ℝ
          (fun z'' ↦ g₀.toNondegenerateMetric.chartMetric x₀ z'' (b a) (b c)) z' (b r)) z (b m)
      let Γ : ι → ι → ι → ℝ := christoffelOfJet Gmat dG
      let Γ₀ : ι → ι → ι → ℝ := christoffelOfJet G₀mat dG₀
      let dΓ₀ : ι → ι → ι → ι → ℝ := christoffelDerivOfJet G₀mat dG₀ ddG₀
      let DΓ_low : ι → ι → ι → ι → ℝ := fun m a c r ↦
        ∑ l, Gmat⁻¹ r l * ∑ q, dG m q l * Γ a c q
      let dGinv : ι → ι → ι → ℝ := fun m p q ↦
        -∑ a, ∑ c, Gmat⁻¹ p a * dG m a c * Gmat⁻¹ c q
      let Wc : ι → ℝ := fun r ↦ ∑ p, ∑ q, Gmat⁻¹ p q * (Γ p q r - Γ₀ p q r)
      let halfLow : ι → ι → ℝ := fun a' b' ↦
        ∑ r, G b' r *
          ((∑ p, ∑ q, dGinv a' p q * (Γ p q r - Γ₀ p q r)) -
            (∑ p, ∑ q, Gmat⁻¹ p q * (DΓ_low a' p q r + dΓ₀ a' p q r)) +
            ∑ s, Γ a' s r * Wc s)
      2 * ∑ i, (DΓ_low i j k i - DΓ_low j i k i) -
        2 * ∑ i, ∑ m, (Γ j k m * Γ i m i - Γ i k m * Γ j m i) +
        halfLow j k + halfLow k j := by rfl

omit [FiniteDimensional ℝ E] in
/-- **Smoothness of `deTurckLowerOrder`**: `(z, G, dG) ↦ deTurckLowerOrder g₀ b x₀ z G dG j k`
is `ContDiffOn ℝ ∞` on `(extChartAt I x₀).target ×ˢ {G | det G ≠ 0} ×ˢ univ`. -/
theorem contDiffOn_deTurckLowerOrder [I.Boundaryless] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (b : Basis ι ℝ E) (x₀ : M) (j k : ι) :
    ContDiffOn ℝ ∞
      (fun q : E × (ι → ι → ℝ) × (ι → ι → ι → ℝ) ↦
        deTurckLowerOrder g₀ b x₀ q.1 q.2.1 q.2.2 j k)
      ((extChartAt I x₀).target ×ˢ
        {G : ι → ι → ℝ | (Matrix.of G).det ≠ 0} ×ˢ Set.univ) := by
  let U := (extChartAt I x₀).target
  let Q := E × (ι → ι → ℝ) × (ι → ι → ι → ℝ)
  let S : Set Q := U ×ˢ ({G : ι → ι → ℝ | (Matrix.of G).det ≠ 0} ×ˢ Set.univ)
  have hU_open : IsOpen U := isOpen_extChartAt_target x₀
  have hG_cd (a c : ι) : ContDiffOn ℝ ∞ (fun q : Q ↦ q.2.1 a c) S :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) c).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ι → ℝ) a)).contDiff.comp
      (contDiff_fst.comp contDiff_snd)).contDiffOn
  have hdG_cd (m a c : ι) : ContDiffOn ℝ ∞ (fun q : Q ↦ q.2.2 m a c) S :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) c).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ι → ℝ) a).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : ι ↦ ι → ι → ℝ) m))).contDiff.comp
      (contDiff_snd.comp contDiff_snd)).contDiffOn
  have hGinv_cd (a c : ι) : ContDiffOn ℝ ∞ (fun q : Q ↦ (Matrix.of q.2.1)⁻¹ a c) S :=
    fun q hq ↦ contDiffWithinAt_matrix_inv_entry (fun p r ↦ hG_cd p r q hq) hq.2.1 a c
  let G₀mat : E → Matrix ι ι ℝ := fun z ↦
    LinearMap.toMatrix₂ b b (g₀.toNondegenerateMetric.chartMetric x₀ z).toBilinForm
  have hG₀_cd (a c : ι) : ContDiffOn ℝ ∞ (fun z : E ↦ G₀mat z a c) U :=
    ((g₀.toNondegenerateMetric.contDiffOn_chartMetric x₀).clm_apply
      contDiffOn_const).clm_apply contDiffOn_const
  have hG₀inv_cd (a c : ι) : ContDiffOn ℝ ∞ (fun z : E ↦ (G₀mat z)⁻¹ a c) U :=
    fun z hz ↦ contDiffWithinAt_matrix_inv_entry (fun p r ↦ hG₀_cd p r z hz)
      ((LinearMap.nondegenerate_iff_det_ne_zero b).1
        (g₀.toNondegenerateMetric.nondegenerate_chartMetric hz)) a c
  let dG₀ : E → ι → ι → ι → ℝ := fun z m a c ↦
    fderiv ℝ (fun z' ↦ g₀.toNondegenerateMetric.chartMetric x₀ z' (b a) (b c)) z (b m)
  have hdG₀_cd (m a c : ι) : ContDiffOn ℝ ∞ (fun z : E ↦ dG₀ z m a c) U := by
    refine (((hG₀_cd a c).fderivWithin hU_open.uniqueDiffOn (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := b m))).congr fun z hz ↦ ?_
    rw [fderivWithin_of_isOpen hU_open hz]
    simp only [dG₀, G₀mat, LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply]
  let ddG₀ : E → ι → ι → ι → ι → ℝ := fun z m r a c ↦
    fderiv ℝ (fun z' ↦ fderiv ℝ
      (fun z'' ↦ g₀.toNondegenerateMetric.chartMetric x₀ z'' (b a) (b c)) z' (b r)) z (b m)
  have hddG₀_cd (m r a c : ι) : ContDiffOn ℝ ∞ (fun z : E ↦ ddG₀ z m r a c) U := by
    refine (((hdG₀_cd r a c).fderivWithin hU_open.uniqueDiffOn (m := ∞) (by simp)).clm_apply
      (contDiffOn_const (c := b m))).congr fun z hz ↦ ?_
    rw [fderivWithin_of_isOpen hU_open hz]
  have hΓ_cd (a c r : ι) :
      ContDiffOn ℝ ∞ (fun q : Q ↦ christoffelOfJet (Matrix.of q.2.1) q.2.2 a c r) S := by
    simp only [christoffelOfJet_def]
    exact contDiffOn_const.mul (ContDiffOn.sum fun l _ ↦
      (hGinv_cd r l).mul (((hdG_cd a c l).add (hdG_cd c a l)).sub (hdG_cd l a c)))
  have hΓ₀_cd (a c r : ι) :
      ContDiffOn ℝ ∞ (fun q : Q ↦ christoffelOfJet (G₀mat q.1) (dG₀ q.1) a c r) S := by
    simp only [christoffelOfJet_def]
    exact (contDiffOn_const.mul (ContDiffOn.sum fun l _ ↦
      (hG₀inv_cd r l).mul (((hdG₀_cd a c l).add (hdG₀_cd c a l)).sub (hdG₀_cd l a c)))).comp
      contDiffOn_fst (fun _ hq ↦ hq.1)
  have hdΓ₀_cd (m a c r : ι) :
      ContDiffOn ℝ ∞ (fun q : Q ↦
        christoffelDerivOfJet (G₀mat q.1) (dG₀ q.1) (ddG₀ q.1) m a c r) S := by
    simp only [christoffelDerivOfJet_def, christoffelOfJet_def]
    exact (ContDiffOn.sum fun l _ ↦ (hG₀inv_cd r l).mul
      ((contDiffOn_const.mul (((hddG₀_cd m a c l).add (hddG₀_cd m c a l)).sub
          (hddG₀_cd m l a c))).sub
        (ContDiffOn.sum fun s _ ↦ (hdG₀_cd m s l).mul
          (contDiffOn_const.mul (ContDiffOn.sum fun t _ ↦
            (hG₀inv_cd s t).mul
              (((hdG₀_cd a c t).add (hdG₀_cd c a t)).sub (hdG₀_cd t a c))))))).comp
      contDiffOn_fst (fun _ hq ↦ hq.1)
  let DΓ_low (q : Q) (m a c r : ι) : ℝ := ∑ l, (Matrix.of q.2.1)⁻¹ r l *
    ∑ s, q.2.2 m s l * christoffelOfJet (Matrix.of q.2.1) q.2.2 a c s
  have hDΓ_low_cd (m a c r : ι) : ContDiffOn ℝ ∞ (fun q : Q ↦ DΓ_low q m a c r) S :=
    ContDiffOn.sum fun l _ ↦ (hGinv_cd r l).mul
      (ContDiffOn.sum fun s _ ↦ (hdG_cd m s l).mul (hΓ_cd a c s))
  let dGinv (q : Q) (m p r : ι) : ℝ :=
    -∑ a, ∑ c, (Matrix.of q.2.1)⁻¹ p a * q.2.2 m a c * (Matrix.of q.2.1)⁻¹ c r
  have hdGinv_cd (m p r : ι) : ContDiffOn ℝ ∞ (fun q : Q ↦ dGinv q m p r) S :=
    (ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun c _ ↦
      ((hGinv_cd p a).mul (hdG_cd m a c)).mul (hGinv_cd c r)).neg
  let Wc (q : Q) (r : ι) : ℝ := ∑ p, ∑ s, (Matrix.of q.2.1)⁻¹ p s *
    (christoffelOfJet (Matrix.of q.2.1) q.2.2 p s r -
      christoffelOfJet (G₀mat q.1) (dG₀ q.1) p s r)
  have hWc_cd (r : ι) : ContDiffOn ℝ ∞ (fun q : Q ↦ Wc q r) S :=
    ContDiffOn.sum fun p _ ↦ ContDiffOn.sum fun s _ ↦
      (hGinv_cd p s).mul ((hΓ_cd p s r).sub (hΓ₀_cd p s r))
  let halfLow (q : Q) (a' b' : ι) : ℝ := ∑ r, q.2.1 b' r *
    ((∑ p, ∑ s, dGinv q a' p s * (christoffelOfJet (Matrix.of q.2.1) q.2.2 p s r -
        christoffelOfJet (G₀mat q.1) (dG₀ q.1) p s r)) -
      (∑ p, ∑ s, (Matrix.of q.2.1)⁻¹ p s * (DΓ_low q a' p s r +
        christoffelDerivOfJet (G₀mat q.1) (dG₀ q.1) (ddG₀ q.1) a' p s r)) +
      ∑ s, christoffelOfJet (Matrix.of q.2.1) q.2.2 a' s r * Wc q s)
  have hhalf_cd (a' b' : ι) : ContDiffOn ℝ ∞ (fun q : Q ↦ halfLow q a' b') S :=
    ContDiffOn.sum fun r _ ↦ (hG_cd b' r).mul
      (((ContDiffOn.sum fun p _ ↦ ContDiffOn.sum fun s _ ↦
          (hdGinv_cd a' p s).mul ((hΓ_cd p s r).sub (hΓ₀_cd p s r))).sub
        (ContDiffOn.sum fun p _ ↦ ContDiffOn.sum fun s _ ↦
          (hGinv_cd p s).mul ((hDΓ_low_cd a' p s r).add (hdΓ₀_cd a' p s r)))).add
        (ContDiffOn.sum fun s _ ↦ (hΓ_cd a' s r).mul (hWc_cd s)))
  exact (((contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦
      (hDΓ_low_cd i j k i).sub (hDΓ_low_cd j i k i))).sub
    (contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun m _ ↦
      ((hΓ_cd j k m).mul (hΓ_cd i m i)).sub ((hΓ_cd i k m).mul (hΓ_cd j m i))))).add
    (hhalf_cd j k)).add (hhalf_cd k j)

/-- **Hamilton–DeTurck Coordinate Cancellation Identity**:
in any chart `extChartAt I x₀` with basis `b : Basis ι ℝ E` on a boundaryless manifold `M`,
the coordinate components of `-2 Ric(g) + ℒ_{W(g, g₀)} g` equal the strictly elliptic principal
term `+ ∑ p q, G⁻¹ p q * ∂_p ∂_q G_{jk}` plus the smooth lower-order expression
`deTurckLowerOrder g₀ b x₀ z G dG j k` (which depends only on `z`, `G`, and `dG`, with zero
second derivatives of `g`). -/
theorem deTurck_coord_formula [T2Space M] [I.Boundaryless] {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (g g₀ : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (b : Basis ι ℝ E) (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target) (j k : ι) :
    let y := (extChartAt I x₀).symm z
    let e := trivializationAt E (TangentSpace I) x₀
    let G : ι → ι → ℝ := fun a c ↦ g.toNondegenerateMetric.chartMetric x₀ z (b a) (b c)
    let dG : ι → ι → ι → ℝ := fun m a c ↦
      fderiv ℝ (fun z' ↦ g.toNondegenerateMetric.chartMetric x₀ z' (b a) (b c)) z (b m)
    let ddG : ι → ι → ι → ι → ℝ := fun m r a c ↦
      fderiv ℝ (fun z' ↦ fderiv ℝ
        (fun z'' ↦ g.toNondegenerateMetric.chartMetric x₀ z'' (b a) (b c)) z' (b r)) z (b m);
    (-2) * metricRicciCLM g y (e.localFrame b j y) (e.localFrame b k y) +
        metricLieDeriv g (deTurckField g g₀) y (e.localFrame b j y) (e.localFrame b k y) =
      (∑ p, ∑ q, (Matrix.of G)⁻¹ p q * ddG p q j k) +
        deTurckLowerOrder g₀ b x₀ z G dG j k := by
  intro y e G dG ddG
  have hy : y ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  have hzy : extChartAt I x₀ y = z := (extChartAt I x₀).right_inv hz
  have hbase : y ∈ e.baseSet := by simpa [e] using hy
  have hint : extChartAt I x₀ y ∈ interior (range I) := by
    rw [I.range_eq_univ, interior_univ]; exact mem_univ _
  have hU_open : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  let Gmat : Matrix ι ι ℝ := Matrix.of G
  have hGmat_eq : Gmat = LinearMap.toMatrix₂ b b
      (g.toNondegenerateMetric.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm := by
    rw [hzy]; ext a c; simp [Gmat, G]
  have hdet : Gmat.det ≠ 0 := by
    rw [hGmat_eq]
    exact (LinearMap.nondegenerate_iff_det_ne_zero b).1
      (g.toNondegenerateMetric.nondegenerate_chartMetric ((extChartAt I x₀).map_source hy))
  have hGs : ∀ a c, Gmat a c = Gmat c a := fun a c ↦
    (g.toNondegenerateMetric.isSymm_chartMetric hz).eq (b a) (b c)
  have hGmat_z : Gmat = LinearMap.toMatrix₂ b b
      (g.toNondegenerateMetric.chartMetric x₀ z).toBilinForm := by rwa [hzy] at hGmat_eq
  have hdd_d : ∀ m r a c, ddG m r a c = ddG r m a c := by
    intro m r a c
    have hcd : ContDiffAt ℝ 2
        (fun z' ↦ g.toNondegenerateMetric.chartMetric x₀ z' (b a) (b c)) z :=
      ((((g.toNondegenerateMetric.contDiffOn_chartMetric x₀).contDiffAt
        (hU_open.mem_nhds hz)).clm_apply contDiffAt_const).clm_apply contDiffAt_const).of_le
        (by simp)
    have h1 := (hcd.isSymmSndFDerivAt (by simp)) (b m) (b r)
    have h2 (u v : E) :
        fderiv ℝ (fun z' ↦ fderiv ℝ
            (fun z'' ↦ g.toNondegenerateMetric.chartMetric x₀ z'' (b a) (b c)) z' v) z u =
          fderiv ℝ (fderiv ℝ
            (fun z'' ↦ g.toNondegenerateMetric.chartMetric x₀ z'' (b a) (b c))) z u v :=
      fderiv_clm_apply_const_apply
        ((hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero) v u
    dsimp only [ddG]; rw [h2 (b m) (b r), h2 (b r) (b m), h1]
  have hdd_m : ∀ m r a c, ddG m r a c = ddG m r c a := by
    intro m r a c
    have hev : (fun z' ↦ g.toNondegenerateMetric.chartMetric x₀ z' (b a) (b c)) =ᶠ[𝓝 z]
        fun z' ↦ g.toNondegenerateMetric.chartMetric x₀ z' (b c) (b a) := by
      filter_upwards [hU_open.mem_nhds hz] with z' hz'
      exact (g.toNondegenerateMetric.isSymm_chartMetric hz').eq (b a) (b c)
    have hev1 : (fun z' ↦ fderiv ℝ (fun z'' ↦
          g.toNondegenerateMetric.chartMetric x₀ z'' (b a) (b c)) z' (b r)) =ᶠ[𝓝 z]
        fun z' ↦ fderiv ℝ (fun z'' ↦
          g.toNondegenerateMetric.chartMetric x₀ z'' (b c) (b a)) z' (b r) := by
      filter_upwards [hev.eventuallyEq_nhds] with z' hz'; rw [hz'.fderiv_eq]
    dsimp only [ddG]; rw [hev1.fderiv_eq]
  have hlc := g.toNondegenerateMetric.isLeviCivitaConnection_leviCivitaConnection
  have hlc₀ := g₀.toNondegenerateMetric.isLeviCivitaConnection_leviCivitaConnection
  have hRic : metricRicciCLM g y (e.localFrame b j y) (e.localFrame b k y) =
      ∑ i, riemannOfJet Gmat dG ddG i j k i := by
    let _ := contMDiffCovariantDerivative_toNondegenerateMetric g
    have : ContMDiffCovariantDerivativeOn E 1
        g.toNondegenerateMetric.leviCivitaConnection.toFun e.baseSet :=
      ⟨fun hY ↦ hlc.contMDiffOn (n := 1) (by simp) e.open_baseSet hY⟩
    let B := e.basisAt b hbase
    have hB (a : ι) : B a = e.localFrame b a y := (e.localFrame_apply_of_mem_baseSet b hbase).symm
    have hframe (a : ι) : CMDiff[e.baseSet] ∞ (T% (e.localFrame b a)) :=
      e.contMDiffOn_localFrame_baseSet ∞ b a
    rw [metricRicciCLM_eq_toNondegenerateMetric, CovariantDerivative.ricciTensor_eq_sum _ y B]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hB i, CovariantDerivative.curvatureTensor_apply_of_contMDiffOn _ y e.open_baseSet
      hbase (hframe i) (hframe j) (hframe k),
      ← e.localFrameCoeff_apply_of_mem_baseSet (I := I) b hbase,
      hlc.localFrameCoeff_curvatureOperator_eq_riemannOfJet b hy hint]
    simp only [hzy, ← hGmat_z]; rfl
  let G₀mat : Matrix ι ι ℝ :=
    LinearMap.toMatrix₂ b b (g₀.toNondegenerateMetric.chartMetric x₀ z).toBilinForm
  let dG₀ : ι → ι → ι → ℝ := fun m a c ↦
    fderiv ℝ (fun z' ↦ g₀.toNondegenerateMetric.chartMetric x₀ z' (b a) (b c)) z (b m)
  let ddG₀ : ι → ι → ι → ι → ℝ := fun m r a c ↦
    fderiv ℝ (fun z' ↦ fderiv ℝ
      (fun z'' ↦ g₀.toNondegenerateMetric.chartMetric x₀ z'' (b a) (b c)) z' (b r)) z (b m)
  let DΓ_top : ι → ι → ι → ι → ℝ := fun m a c r ↦
    2⁻¹ * ∑ l, Gmat⁻¹ r l * (ddG m a c l + ddG m c a l - ddG m l a c)
  let DΓ_low : ι → ι → ι → ι → ℝ := fun m a c r ↦
    ∑ l, Gmat⁻¹ r l * ∑ q, dG m q l * christoffelOfJet Gmat dG a c q
  have hDΓ_split (m a c r : ι) :
      christoffelDerivOfJet Gmat dG ddG m a c r = DΓ_top m a c r - DΓ_low m a c r := by
    rw [christoffelDerivOfJet_def]
    dsimp only [DΓ_top, DΓ_low]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hmvf_sum_aux (s : Finset ι) (F : ι → M → ℝ) (v : TangentSpace I y)
      (hF : ∀ a ∈ s, MDiffAt (F a) y) :
      mvfderiv I (fun y' ↦ ∑ a ∈ s, F a y') y v = ∑ a ∈ s, mvfderiv I (F a) y v := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, mvfderiv_const, zero_apply]
    | insert a t hat ih =>
      simp only [Finset.sum_insert hat]
      have hFa : MDiffAt (F a) y := hF a (Finset.mem_insert_self a t)
      have hFt : MDiffAt (fun y' ↦ ∑ c ∈ t, F c y') y := by
        have hfn : (fun y' ↦ ∑ c ∈ t, F c y') = ∑ c ∈ t, F c := by ext y'; simp
        rw [hfn]; exact MDifferentiableAt.sum fun c hc ↦ hF c (Finset.mem_insert_of_mem hc)
      have hadd : (fun y' ↦ F a y' + ∑ c ∈ t, F c y') =
          F a + (fun y' ↦ ∑ c ∈ t, F c y') := rfl
      rw [hadd, mvfderiv_add hFa hFt, add_apply, ih fun c hc ↦ hF c (Finset.mem_insert_of_mem hc)]
  have hΓ_md_aux (g' : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
      (p q r : ι) :
      MDiffAt (christoffelSymbol I b e g'.toNondegenerateMetric.leviCivitaConnection p q r) y := by
    have : ContMDiffCovariantDerivativeOn E 1
        g'.toNondegenerateMetric.leviCivitaConnection.toFun e.baseSet :=
      ⟨fun hY ↦ g'.toNondegenerateMetric.isLeviCivitaConnection_leviCivitaConnection.contMDiffOn
        (n := 1) (by simp) e.open_baseSet hY⟩
    have : ContMDiffVectorBundle (1 + 1) E (TangentSpace I) I :=
      ContMDiffVectorBundle.of_le (IB := I) (B := M) (F := E) (E := TangentSpace I) (n := ∞)
        (by simp : (1 : ℕ∞ω) + 1 ≤ ∞)
    exact ((contMDiffOn_christoffelSymbol (I := I) (e := e) (n := 1) b
      (cov := g'.toNondegenerateMetric.leviCivitaConnection.toFun) p q r).contMDiffAt
      (e.open_baseSet.mem_nhds hbase)).mdifferentiableAt one_ne_zero
  have hmvf_W (a' r : ι) :
      mvfderiv I (fun y' ↦ e.localFrameCoeff I b r y' (deTurckField g g₀ y')) y
          (e.localFrame b a' y) =
        (∑ p, ∑ q, (-∑ a, ∑ c, Gmat⁻¹ p a * dG a' a c * Gmat⁻¹ c q) *
          (christoffelOfJet Gmat dG p q r - christoffelOfJet G₀mat dG₀ p q r)) +
        ∑ p, ∑ q, Gmat⁻¹ p q *
          (christoffelDerivOfJet Gmat dG ddG a' p q r -
            christoffelDerivOfJet G₀mat dG₀ ddG₀ a' p q r) := by
    let Afn : E → Matrix ι ι ℝ := fun z' ↦
      LinearMap.toMatrix₂ b b (g.toNondegenerateMetric.chartMetric x₀ z').toBilinForm
    have hAfn_z : Afn z = Gmat := by ext a c; simp [Afn, Gmat, G]
    let Γfn (p q : ι) : M → ℝ :=
      christoffelSymbol I b e g.toNondegenerateMetric.leviCivitaConnection p q r
    let Γ₀fn (p q : ι) : M → ℝ :=
      christoffelSymbol I b e g₀.toNondegenerateMetric.leviCivitaConnection p q r
    let Ainv (p q : ι) (y' : M) : ℝ := (Afn (extChartAt I x₀ y'))⁻¹ p q
    have hA_cd (a c : ι) : ContDiffAt ℝ 1 (fun z' ↦ Afn z' a c) z :=
      ((((g.toNondegenerateMetric.contDiffOn_chartMetric x₀).contDiffAt
        (hU_open.mem_nhds hz)).clm_apply contDiffAt_const).clm_apply contDiffAt_const).of_le
        (by simp)
    have hAinv_cd (p q : ι) : ContDiffAt ℝ 1 (fun z' ↦ (Afn z')⁻¹ p q) z :=
      (contDiffWithinAt_matrix_inv_entry (s := Set.univ)
        (fun a c ↦ (hA_cd a c).contDiffWithinAt) (hAfn_z ▸ hdet) p q).contDiffAt Filter.univ_mem
    have hAinv_md (p q : ι) : MDiffAt (Ainv p q) y := by
      have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ)
          (fun z' ↦ (Afn z')⁻¹ p q) (extChartAt I x₀ y) := by
        rw [hzy]; exact ((hAinv_cd p q).differentiableAt one_ne_zero).mdifferentiableAt
      exact h1.comp y (mdifferentiableAt_extChartAt (by simpa using hy))
    have hΓ_md (p q : ι) : MDiffAt (Γfn p q) y := hΓ_md_aux g p q r
    have hΓ₀_md (p q : ι) : MDiffAt (Γ₀fn p q) y := hΓ_md_aux g₀ p q r
    have hev : (fun y' ↦ e.localFrameCoeff I b r y' (deTurckField g g₀ y')) =ᶠ[𝓝 y]
        fun y' ↦ ∑ p, ∑ q, Ainv p q y' * (Γfn p q y' - Γ₀fn p q y') := by
      filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hy] with y' hy'
      exact localFrameCoeff_deTurckField b g g₀ hy' r
    rw [hev.mvfderiv_eq]
    have hterm_md (p q : ι) :
        MDiffAt (fun y' ↦ Ainv p q y' * (Γfn p q y' - Γ₀fn p q y')) y :=
      (hAinv_md p q).mul ((hΓ_md p q).sub (hΓ₀_md p q))
    have hmvf_sum : mvfderiv I
          (fun y' ↦ ∑ p, ∑ q, Ainv p q y' * (Γfn p q y' - Γ₀fn p q y')) y
          (e.localFrame b a' y) =
        ∑ p, ∑ q, mvfderiv I (fun y' ↦ Ainv p q y' * (Γfn p q y' - Γ₀fn p q y')) y
          (e.localFrame b a' y) := by
      have h1 := hmvf_sum_aux Finset.univ
        (fun p y' ↦ ∑ q, Ainv p q y' * (Γfn p q y' - Γ₀fn p q y'))
        (e.localFrame b a' y) (fun p _ ↦ by
          have hfn : (fun y' ↦ ∑ q, Ainv p q y' * (Γfn p q y' - Γ₀fn p q y')) =
              ∑ q : ι, fun y' ↦ Ainv p q y' * (Γfn p q y' - Γ₀fn p q y') := by ext y'; simp
          rw [hfn]; exact MDifferentiableAt.sum fun q _ ↦ hterm_md p q)
      rw [h1]
      exact Finset.sum_congr rfl fun p _ ↦ hmvf_sum_aux Finset.univ
        (fun q y' ↦ Ainv p q y' * (Γfn p q y' - Γ₀fn p q y'))
        (e.localFrame b a' y) (fun q _ ↦ hterm_md p q)
    rw [hmvf_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hmul_eq : (fun y' ↦ Ainv p q y' * (Γfn p q y' - Γ₀fn p q y')) =
        Ainv p q * (Γfn p q - Γ₀fn p q) := rfl
    rw [hmul_eq, mvfderiv_mul (hAinv_md p q) ((hΓ_md p q).sub (hΓ₀_md p q)),
      mvfderiv_sub (hΓ_md p q) (hΓ₀_md p q)]
    have hΓy : Γfn p q y = christoffelOfJet Gmat dG p q r := by
      dsimp only [Γfn]; rw [hlc.christoffelSymbol_eq_christoffelOfJet b hy hint p q r]
      simp only [hzy, ← hGmat_z]; rfl
    have hΓ₀y : Γ₀fn p q y = christoffelOfJet G₀mat dG₀ p q r := by
      dsimp only [Γ₀fn]; rw [hlc₀.christoffelSymbol_eq_christoffelOfJet b hy hint p q r]
      simp only [hzy]; rfl
    have hdΓy : mvfderiv I (Γfn p q) y (e.localFrame b a' y) =
        christoffelDerivOfJet Gmat dG ddG a' p q r := by
      dsimp only [Γfn]
      rw [hlc.mvfderiv_christoffelSymbol_eq_christoffelDerivOfJet b hy hint]
      simp only [hzy, ← hGmat_z]; rfl
    have hdΓ₀y : mvfderiv I (Γ₀fn p q) y (e.localFrame b a' y) =
        christoffelDerivOfJet G₀mat dG₀ ddG₀ a' p q r := by
      dsimp only [Γ₀fn]
      rw [hlc₀.mvfderiv_christoffelSymbol_eq_christoffelDerivOfJet b hy hint]
      simp only [hzy]; rfl
    have hAinv_deriv : mvfderiv I (Ainv p q) y (e.localFrame b a' y) =
        -∑ a, ∑ c, Gmat⁻¹ p a * dG a' a c * Gmat⁻¹ c q := by
      have hloc : (Ainv p q ∘ (extChartAt I x₀).symm) =ᶠ[𝓝 z]
          fun z' ↦ (Afn z')⁻¹ p q := by
        filter_upwards [hU_open.mem_nhds hz] with z' hz'
        simp only [Function.comp_apply, Ainv, (extChartAt I x₀).right_inv hz']
      have hcomp := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt hy (f := Ainv p q) (by
        rw [hzy]
        exact ((hAinv_cd p q).differentiableAt one_ne_zero).congr_of_eventuallyEq hloc)
      rw [mvfderiv_apply_eq_mfderiv_apply, hcomp]
      change fderiv ℝ (Ainv p q ∘ (extChartAt I x₀).symm) (extChartAt I x₀ y)
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y (e.localFrame b a' y)) = _
      rw [mfderiv_extChartAt_localFrame_trivializationAt b x₀ hy a', hzy, hloc.fderiv_eq,
        fderiv_matrix_inv_entry hA_cd (hAfn_z ▸ hdet) p q (b a'), hAfn_z]
      simp only [Afn, dG, LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply]
    have hAinv_val : Ainv p q y = Gmat⁻¹ p q := by dsimp only [Ainv]; rw [hzy, hAfn_z]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, Pi.sub_apply]
    rw [hAinv_val, hAinv_deriv, hΓy, hΓ₀y, hdΓy, hdΓ₀y]; ring
  have hW_md : MDiffAt (T% (deTurckField g g₀)) y :=
    (contMDiff_deTurckField g g₀ y).mdifferentiableAt (by simp)
  have hhalf_eq (a' b' : ι) :
      g.inner y (g.toNondegenerateMetric.leviCivitaConnection (deTurckField g g₀) y
          (e.localFrame b a' y)) (e.localFrame b b' y) =
        (∑ r, Gmat b' r * ∑ p, ∑ q, Gmat⁻¹ p q * DΓ_top a' p q r) +
        ∑ r, G b' r *
          ((∑ p, ∑ q, (-∑ a, ∑ c, Gmat⁻¹ p a * dG a' a c * Gmat⁻¹ c q) *
            (christoffelOfJet Gmat dG p q r - christoffelOfJet G₀mat dG₀ p q r)) -
          (∑ p, ∑ q, Gmat⁻¹ p q *
            (DΓ_low a' p q r + christoffelDerivOfJet G₀mat dG₀ ddG₀ a' p q r)) +
          ∑ s, christoffelOfJet Gmat dG a' s r *
            ∑ p, ∑ q, Gmat⁻¹ p q *
              (christoffelOfJet Gmat dG p q s - christoffelOfJet G₀mat dG₀ p q s)) := by
    rw [inner_leviCivita_localFrame_eq_sum b g hy hint hW_md a' b']
    simp only [hzy, ← hGmat_z]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hGeq : Gmat b' r = G b' r := rfl
    rw [hGeq, ← mul_add]; congr 1; rw [hmvf_W a' r]
    have hWc (s : ι) : e.localFrameCoeff I b s y (deTurckField g g₀ y) =
        ∑ p, ∑ q, Gmat⁻¹ p q *
          (christoffelOfJet Gmat dG p q s - christoffelOfJet G₀mat dG₀ p q s) := by
      rw [localFrameCoeff_deTurckField_eq_christoffelOfJet b g g₀ hy hint s]
      simp only [hzy, ← hGmat_z]; rfl
    have hsum1 : ∑ s, christoffelOfJet Gmat dG a' s r *
          e.localFrameCoeff I b s y (deTurckField g g₀ y) =
        ∑ s, christoffelOfJet Gmat dG a' s r * ∑ p, ∑ q, Gmat⁻¹ p q *
          (christoffelOfJet Gmat dG p q s - christoffelOfJet G₀mat dG₀ p q s) :=
      Finset.sum_congr rfl fun s _ ↦ by rw [hWc s]
    have hsum2 : ∑ p, ∑ q, Gmat⁻¹ p q *
          (christoffelDerivOfJet Gmat dG ddG a' p q r -
            christoffelDerivOfJet G₀mat dG₀ ddG₀ a' p q r) =
        (∑ p, ∑ q, Gmat⁻¹ p q * DΓ_top a' p q r) - ∑ p, ∑ q, Gmat⁻¹ p q *
          (DΓ_low a' p q r + christoffelDerivOfJet G₀mat dG₀ ddG₀ a' p q r) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [hDΓ_split]; ring
    rw [hsum1, hsum2]; ring
  have hRic_split : -2 * metricRicciCLM g y (e.localFrame b j y) (e.localFrame b k y) =
      (-2 * ∑ i, (DΓ_top i j k i - DΓ_top j i k i)) +
      (2 * ∑ i, (DΓ_low i j k i - DΓ_low j i k i) -
        2 * ∑ i, ∑ m, (christoffelOfJet Gmat dG j k m * christoffelOfJet Gmat dG i m i -
          christoffelOfJet Gmat dG i k m * christoffelOfJet Gmat dG j m i)) := by
    rw [hRic]
    have hexp : ∑ i, riemannOfJet Gmat dG ddG i j k i =
        (∑ i, (DΓ_top i j k i - DΓ_top j i k i)) -
        (∑ i, (DΓ_low i j k i - DΓ_low j i k i)) +
        ∑ i, ∑ m, (christoffelOfJet Gmat dG j k m * christoffelOfJet Gmat dG i m i -
          christoffelOfJet Gmat dG i k m * christoffelOfJet Gmat dG j m i) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [riemannOfJet_def, hDΓ_split, hDΓ_split]; ring
    rw [hexp]; ring
  have hLie_eq : metricLieDeriv g (deTurckField g g₀) y
        (e.localFrame b j y) (e.localFrame b k y) =
      g.inner y (g.toNondegenerateMetric.leviCivitaConnection (deTurckField g g₀) y
          (e.localFrame b j y)) (e.localFrame b k y) +
      g.inner y (g.toNondegenerateMetric.leviCivitaConnection (deTurckField g g₀) y
          (e.localFrame b k y)) (e.localFrame b j y) := by simp only [metricLieDeriv, g.symm y]
  rw [hRic_split, hLie_eq, hhalf_eq j k, hhalf_eq k j]
  dsimp only [deTurckLowerOrder]
  linear_combination deTurck_principal_cancellation Gmat hdet hGs ddG hdd_d hdd_m j k

end LieDerivAndCancellation

end TauCeti.Manifold
