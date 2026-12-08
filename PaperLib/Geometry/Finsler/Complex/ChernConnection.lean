module

public import PaperLib.Geometry.Finsler.Complex.Metric
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Chern–Finsler Connection, Euler Identities, Geodesic Spray, and Holomorphic Curvature

Foundational coordinate theory of the Chern–Finsler nonlinear and linear connections, the Cartan
torsion tensor, Euler homogeneity identities for `G = F^2`, the complex geodesic spray,
Chern–Finsler curvature and holomorphic sectional curvature, and the hierarchy of special complex
Finsler metrics (complex Berwald, strongly Kähler, Kähler, and weakly Kähler, including automatic
strong Kählerianity in complex dimension `1`). All results are proved under standard Lean axioms.

## Main declarations

- **Chern–Finsler connection & Cartan torsion**: `ComplexFinsler.nonlinearConn`,
  `ComplexFinsler.contDiffAt_nonlinearConn_entry`, `ComplexFinsler.chernConnCoeff`,
  `ComplexFinsler.contDiffAt_chernConnCoeff`, `ComplexFinsler.cartanCoeff`,
  `ComplexFinsler.horizontalZ`, `ComplexFinsler.horizontalZBar`,
  `ComplexFinsler.sum_metricTensor_mul_nonlinearConn`,
  `ComplexFinsler.sum_metricTensor_mul_chernConnCoeff`,
  `ComplexFinsler.chernConnCoeff_eq_sum_invMetricTensor_mul_horizontalZ`,
  `ComplexFinsler.sum_metricTensor_mul_cartanCoeff`.
- **Euler homogeneity identities**: `ComplexFinsler.sum_repr_mul_partialW_coordSqNorm`,
  `ComplexFinsler.sum_conj_repr_mul_partialWBar_coordSqNorm`,
  `ComplexFinsler.sum_repr_mul_metricTensor`,
  `ComplexFinsler.sum_conj_repr_mul_metricTensor`,
  `ComplexFinsler.sum_repr_mul_partialW_partialW_coordSqNorm`,
  `ComplexFinsler.sum_repr_mul_partialW_metricTensor`,
  `ComplexFinsler.sum_conj_repr_mul_partialWBar_metricTensor`.
- **Complex geodesic spray & curvature**: `ComplexFinsler.sprayCoord`,
  `ComplexFinsler.complexSprayInChart`, `ComplexFinsler.complexSpray`,
  `ComplexFinsler.curvatureCoeff`, `ComplexFinsler.curvatureCoeff_eq_horizontal`,
  `ComplexFinsler.curvatureCoeff_eq_expanded`, `ComplexFinsler.conj_curvatureCoeff`,
  `ComplexFinsler.sum_repr_conj_repr_curvatureCoeff`,
  `ComplexFinsler.holomorphicSectionalCurvatureCoord`,
  `ComplexFinsler.holomorphicSectionalCurvatureCoord_eq_hermitian_contraction`,
  `ComplexFinsler.holomorphicSectionalCurvature`.
- **Special classes of complex Finsler metrics**: `ComplexFinsler.IsComplexBerwald`,
  `ComplexFinsler.IsStronglyKahler`, `ComplexFinsler.IsKahler`, `ComplexFinsler.IsWeaklyKahler`,
  `ComplexFinsler.IsStronglyKahler.isKahler`, `ComplexFinsler.IsKahler.isWeaklyKahler`,
  `ComplexFinsler.isStronglyKahler_of_finrank_eq_one`.

## Source correspondence

- M. Abate and G. Patrizio, *Finsler Metrics — A Global Approach*, Lecture Notes in Math. 1591,
  Springer, 1994, Chapter 2 (Sections 2.3–2.5).
-/

@[expose] public section

open Bundle Complex ComplexConjugate Filter Function Manifold Matrix Module Set Topology
open scoped ComplexOrder ContDiff Manifold TauCeti.ComplexManifold

namespace ComplexFinsler

/-! ### 1. Chern–Finsler Nonlinear and Linear Connections and Cartan Torsion -/

section Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Chern–Finsler nonlinear connection coefficients
`N^i_k = ∑ j, G^{\overline{j}i} ∂²G / ∂\bar w^j ∂z^k`. -/
noncomputable def nonlinearConn (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i k ↦
    ∑ j : Fin n, invMetricTensor F e he b z w j i *
      partialWBar b j (partialZ b k (coordSqNorm F e he)) z w

theorem nonlinearConn_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) :
    nonlinearConn F e he b z w = Matrix.of fun i k ↦
      ∑ j : Fin n, invMetricTensor F e he b z w j i *
        partialWBar b j (partialZ b k (coordSqNorm F e he)) z w := rfl

@[simp] theorem nonlinearConn_apply (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) (i k : Fin n) :
    nonlinearConn F e he b z w i k =
      ∑ j : Fin n, invMetricTensor F e he b z w j i *
        partialWBar b j (partialZ b k (coordSqNorm F e he)) z w := rfl

/-- Smoothness of each entry of `nonlinearConn` away from the zero section. -/
theorem contDiffAt_nonlinearConn_entry {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (i k : Fin n) :
    ContDiffAt ℝ ∞ (fun q : E × E ↦ nonlinearConn F e he b q.1 q.2 i k) (z, w) := by
  refine contDiffAt_sum (Finset.univ : Finset (Fin n)) fun j _ ↦ ?_
  exact (contDiffAt_invMetricTensor_entry hF e he b hz hw j i).mul
    ((contDiffAt_partialWBar b j (m := ∞)
      (contDiffAt_partialZ b k (m := ∞) (contDiffAt_coordSqNorm hF e he hz hw) (by simp))
      (by simp)) : ContDiffAt ℝ ∞
        (fun q : E × E ↦ partialWBar b j (partialZ b k (coordSqNorm F e he)) q.1 q.2) (z, w))

/-- Chern–Finsler linear connection coefficients `Γ^i_{j;k} = ∂N^i_k / ∂w^j`. -/
noncomputable def chernConnCoeff (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) (i j k : Fin n) : ℂ :=
  partialW b j (fun z' w' ↦ nonlinearConn F e he b z' w' i k) z w

theorem chernConnCoeff_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) (i j k : Fin n) :
    chernConnCoeff F e he b z w i j k =
      partialW b j (fun z' w' ↦ nonlinearConn F e he b z' w' i k) z w := rfl

@[simp] theorem chernConnCoeff_apply (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) (i j k : Fin n) :
    chernConnCoeff F e he b z w i j k =
      partialW b j (fun z' w' ↦ nonlinearConn F e he b z' w' i k) z w := rfl

/-- Smoothness of each entry of `chernConnCoeff` away from the zero section. -/
theorem contDiffAt_chernConnCoeff {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (i j k : Fin n) :
    ContDiffAt ℝ ∞ (fun q : E × E ↦ chernConnCoeff F e he b q.1 q.2 i j k) (z, w) :=
  contDiffAt_partialW b j (m := ∞) (contDiffAt_nonlinearConn_entry hF e he b hz hw i k) (by simp)

/-- Cartan torsion tensor coefficients
`C^i_{jk} = ∑ l, G^{\overline{l}i} ∂G_{j\overline{l}} / ∂w^k`. -/
noncomputable def cartanCoeff (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) (i j k : Fin n) : ℂ :=
  ∑ l : Fin n, invMetricTensor F e he b z w l i *
    partialW b k (fun z' w' ↦ metricTensor F e he b z' w' j l) z w

theorem cartanCoeff_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) (i j k : Fin n) :
    cartanCoeff F e he b z w i j k =
      ∑ l : Fin n, invMetricTensor F e he b z w l i *
        partialW b k (fun z' w' ↦ metricTensor F e he b z' w' j l) z w := rfl

@[simp] theorem cartanCoeff_apply (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) (i j k : Fin n) :
    cartanCoeff F e he b z w i j k =
      ∑ l : Fin n, invMetricTensor F e he b z w l i *
        partialW b k (fun z' w' ↦ metricTensor F e he b z' w' j l) z w := rfl

/-- Horizontal holomorphic derivative `δ_k f = ∂f / ∂z^k - ∑ r, N^r_k ∂f / ∂w^r`. -/
noncomputable def horizontalZ (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (k : Fin n) (f : E → E → ℂ) (z w : E) : ℂ :=
  partialZ b k f z w - ∑ r : Fin n, nonlinearConn F e he b z w r k * partialW b r f z w

theorem horizontalZ_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (k : Fin n) (f : E → E → ℂ) :
    horizontalZ F e he b k f = fun z w ↦
      partialZ b k f z w - ∑ r : Fin n, nonlinearConn F e he b z w r k * partialW b r f z w := rfl

@[simp] theorem horizontalZ_apply (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (k : Fin n) (f : E → E → ℂ) (z w : E) :
    horizontalZ F e he b k f z w =
      partialZ b k f z w - ∑ r : Fin n, nonlinearConn F e he b z w r k * partialW b r f z w := rfl

/-- Horizontal antiholomorphic derivative
`δ_{\bar l} f = ∂f / ∂\bar z^l - ∑ s, \overline{N^s_l} ∂f / ∂\bar w^s`. -/
noncomputable def horizontalZBar (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (l : Fin n) (f : E → E → ℂ) (z w : E) : ℂ :=
  partialZBar b l f z w -
    ∑ s : Fin n, conj (nonlinearConn F e he b z w s l) * partialWBar b s f z w

theorem horizontalZBar_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (l : Fin n) (f : E → E → ℂ) :
    horizontalZBar F e he b l f = fun z w ↦
      partialZBar b l f z w -
        ∑ s : Fin n, conj (nonlinearConn F e he b z w s l) * partialWBar b s f z w := rfl

@[simp] theorem horizontalZBar_apply (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (l : Fin n) (f : E → E → ℂ) (z w : E) :
    horizontalZBar F e he b l f z w =
      partialZBar b l f z w -
        ∑ s : Fin n, conj (nonlinearConn F e he b z w s l) * partialWBar b s f z w := rfl

private theorem diffAt_z {f : E × E → ℂ} {z w : E} (hf : ContDiffAt ℝ ∞ f (z, w)) :
    DifferentiableAt ℝ (fun z' ↦ f (z', w)) z :=
  (hf.differentiableAt (by simp)).comp z (differentiableAt_id.prodMk (differentiableAt_const w))

private theorem diffAt_w {f : E × E → ℂ} {z w : E} (hf : ContDiffAt ℝ ∞ f (z, w)) :
    DifferentiableAt ℝ (fun w' ↦ f (z, w')) w :=
  (hf.differentiableAt (by simp)).comp w ((differentiableAt_const z).prodMk differentiableAt_id)

private theorem partialZ_finset_sum {ι : Type*} (s : Finset ι) {n : ℕ}
    (b : Module.Basis (Fin n) ℂ E) (k : Fin n) {f : ι → E → E → ℂ} {z w : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (fun z' ↦ f i z' w) z) :
    partialZ b k (fun z' w' ↦ ∑ i ∈ s, f i z' w') z w =
      ∑ i ∈ s, partialZ b k (f i) z w := by
  simp only [partialZ_apply, TauCeti.wirtingerDeriv_apply, fderiv_fun_sum hf,
    FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]

private theorem partialZBar_finset_sum {ι : Type*} (s : Finset ι) {n : ℕ}
    (b : Module.Basis (Fin n) ℂ E) (k : Fin n) {f : ι → E → E → ℂ} {z w : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (fun z' ↦ f i z' w) z) :
    partialZBar b k (fun z' w' ↦ ∑ i ∈ s, f i z' w') z w =
      ∑ i ∈ s, partialZBar b k (f i) z w := by
  simp only [partialZBar_apply, TauCeti.conjWirtingerDeriv_apply, fderiv_fun_sum hf,
    FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]

private theorem partialW_finset_sum {ι : Type*} (s : Finset ι) {n : ℕ}
    (b : Module.Basis (Fin n) ℂ E) (k : Fin n) {f : ι → E → E → ℂ} {z w : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (fun w' ↦ f i z w') w) :
    partialW b k (fun z' w' ↦ ∑ i ∈ s, f i z' w') z w =
      ∑ i ∈ s, partialW b k (f i) z w := by
  simp only [partialW_apply, TauCeti.wirtingerDeriv_apply, fderiv_fun_sum hf,
    FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]

private theorem partialWBar_finset_sum {ι : Type*} (s : Finset ι) {n : ℕ}
    (b : Module.Basis (Fin n) ℂ E) (k : Fin n) {f : ι → E → E → ℂ} {z w : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (fun w' ↦ f i z w') w) :
    partialWBar b k (fun z' w' ↦ ∑ i ∈ s, f i z' w') z w =
      ∑ i ∈ s, partialWBar b k (f i) z w := by
  simp only [partialWBar_apply, TauCeti.conjWirtingerDeriv_apply, fderiv_fun_sum hf,
    FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]

private theorem partialZBar_sub {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (k : Fin n)
    {f g : E → E → ℂ} {z w : E} (hf : DifferentiableAt ℝ (fun z' ↦ f z' w) z)
    (hg : DifferentiableAt ℝ (fun z' ↦ g z' w) z) :
    partialZBar b k (fun z' w' ↦ f z' w' - g z' w') z w =
      partialZBar b k f z w - partialZBar b k g z w := by
  rw [partialZBar_apply, TauCeti.conjWirtingerDeriv_apply,
    show (fun z' ↦ f z' w - g z' w) = (fun z' ↦ f z' w) - (fun z' ↦ g z' w) from rfl,
    fderiv_sub hf hg]
  simp only [sub_apply, partialZBar_apply, TauCeti.conjWirtingerDeriv_apply, smul_eq_mul]
  ring

private theorem partialWBar_sub {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (k : Fin n)
    {f g : E → E → ℂ} {z w : E} (hf : DifferentiableAt ℝ (fun w' ↦ f z w') w)
    (hg : DifferentiableAt ℝ (fun w' ↦ g z w') w) :
    partialWBar b k (fun z' w' ↦ f z' w' - g z' w') z w =
      partialWBar b k f z w - partialWBar b k g z w := by
  rw [partialWBar_apply, TauCeti.conjWirtingerDeriv_apply,
    show (fun w' ↦ f z w' - g z w') = (fun w' ↦ f z w') - (fun w' ↦ g z w') from rfl,
    fderiv_sub hf hg]
  simp only [sub_apply, partialWBar_apply, TauCeti.conjWirtingerDeriv_apply, smul_eq_mul]
  ring

/-- Metric contraction with the nonlinear connection:
`∑ m, G_{m\overline{j}} N^m_k = ∂²G / ∂\bar w^j ∂z^k`. -/
theorem sum_metricTensor_mul_nonlinearConn {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (j k : Fin n) :
    ∑ m : Fin n, metricTensor F e he b z w m j * nonlinearConn F e he b z w m k =
      partialWBar b j (partialZ b k (coordSqNorm F e he)) z w := by
  have hIM (q : Fin n) :
      (∑ m : Fin n, invMetricTensor F e he b z w q m * metricTensor F e he b z w m j) =
        if q = j then 1 else 0 :=
    congrArg (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X q j)
      (invMetricTensor_mul_metricTensor hF e he b hz hw)
  simp_rw [nonlinearConn_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  have hswap (q : Fin n) :
      (∑ m : Fin n, metricTensor F e he b z w m j * (invMetricTensor F e he b z w q m *
          partialWBar b q (partialZ b k (coordSqNorm F e he)) z w)) =
        (∑ m : Fin n, invMetricTensor F e he b z w q m * metricTensor F e he b z w m j) *
          partialWBar b q (partialZ b k (coordSqNorm F e he)) z w := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [hswap, hIM, ite_mul, one_mul, zero_mul]; simp

/-- Metric contraction with the Chern–Finsler linear connection:
`∑ m, G_{m\overline{j}} Γ^m_{i;k} = δ_k G_{i\overline{j}}`. -/
theorem sum_metricTensor_mul_chernConnCoeff {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (i j k : Fin n) :
    ∑ m : Fin n, metricTensor F e he b z w m j * chernConnCoeff F e he b z w m i k =
      horizontalZ F e he b k (fun z' w' ↦ metricTensor F e he b z' w' i j) z w := by
  have hev : (fun w' ↦ ∑ m : Fin n,
        metricTensor F e he b z w' m j * nonlinearConn F e he b z w' m k) =ᶠ[𝓝 w]
      fun w' ↦ partialWBar b j (partialZ b k (coordSqNorm F e he)) z w' := by
    filter_upwards [isOpen_ne.mem_nhds hw] with w' hw'
    exact sum_metricTensor_mul_nonlinearConn hF e he b hz hw' j k
  have hd_lhs :
      partialW b i (fun z' w' ↦ ∑ m : Fin n,
          metricTensor F e he b z' w' m j * nonlinearConn F e he b z' w' m k) z w =
        partialW b i (partialWBar b j (partialZ b k (coordSqNorm F e he))) z w := by
    rw [partialW_apply, hev.wirtingerDeriv_eq, ← partialW_apply]
  have hdG (m : Fin n) := diffAt_w (contDiffAt_metricTensor_entry hF e he b hz hw m j)
  have hdN (m : Fin n) := diffAt_w (contDiffAt_nonlinearConn_entry hF e he b hz hw m k)
  have hlhs :
      partialW b i (fun z' w' ↦ ∑ m : Fin n,
          metricTensor F e he b z' w' m j * nonlinearConn F e he b z' w' m k) z w =
        ∑ m : Fin n, metricTensor F e he b z w m j * chernConnCoeff F e he b z w m i k +
          ∑ m : Fin n, nonlinearConn F e he b z w m k *
            partialW b m (fun z' w' ↦ metricTensor F e he b z' w' i j) z w := by
    rw [partialW_finset_sum Finset.univ b i fun m _ ↦ (hdG m).mul (hdN m),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hcomm : partialW b i (fun z' w' ↦ metricTensor F e he b z' w' m j) z w =
        partialW b m (fun z' w' ↦ metricTensor F e he b z' w' i j) z w :=
      partialW_comm b i m (contDiffAt_partialWBar b j (m := 2)
        (contDiffAt_coordSqNorm hF e he hz hw) (by simp))
    rw [partialW_mul b i (hdG m) (hdN m), chernConnCoeff_apply, hcomm]; ring
  have hrhs :
      partialW b i (partialWBar b j (partialZ b k (coordSqNorm F e he))) z w =
        partialZ b k (fun z' w' ↦ metricTensor F e he b z' w' i j) z w := by
    have hev2 : (fun w' ↦ partialWBar b j (partialZ b k (coordSqNorm F e he)) z w') =ᶠ[𝓝 w]
        fun w' ↦ partialZ b k (partialWBar b j (coordSqNorm F e he)) z w' := by
      filter_upwards [isOpen_ne.mem_nhds hw] with w' hw'
      exact (partialZ_partialWBar_comm b k j
        ((contDiffAt_coordSqNorm hF e he hz hw').of_le (m := 2) (by simp))).symm
    rw [partialW_apply, hev2.wirtingerDeriv_eq, ← partialW_apply,
      ← partialZ_partialW_comm b k i
        (contDiffAt_partialWBar b j (m := 2) (contDiffAt_coordSqNorm hF e he hz hw) (by simp))]
    rfl
  rw [hlhs, hrhs] at hd_lhs; rw [horizontalZ_apply]; exact eq_sub_of_add_eq hd_lhs

/-- Expression for the Chern–Finsler linear connection in terms of horizontal derivatives of the
metric tensor: `Γ^i_{j;k} = ∑ q, G^{\overline{q}i} δ_k G_{j\overline{q}}`. -/
theorem chernConnCoeff_eq_sum_invMetricTensor_mul_horizontalZ
    {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (i j k : Fin n) :
    chernConnCoeff F e he b z w i j k =
      ∑ q : Fin n, invMetricTensor F e he b z w q i *
        horizontalZ F e he b k (fun z' w' ↦ metricTensor F e he b z' w' j q) z w := by
  have hMI (m : Fin n) :
      (∑ q : Fin n, metricTensor F e he b z w m q * invMetricTensor F e he b z w q i) =
        if m = i then 1 else 0 :=
    congrArg (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X m i)
      (metricTensor_mul_invMetricTensor hF e he b hz hw)
  simp_rw [← sum_metricTensor_mul_chernConnCoeff hF e he b hz hw j _ k, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap (m : Fin n) :
      (∑ q : Fin n, invMetricTensor F e he b z w q i *
          (metricTensor F e he b z w m q * chernConnCoeff F e he b z w m j k)) =
        (∑ q : Fin n, metricTensor F e he b z w m q * invMetricTensor F e he b z w q i) *
          chernConnCoeff F e he b z w m j k := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hswap, hMI, ite_mul, one_mul, zero_mul]; simp

/-- Metric contraction with the Cartan torsion tensor:
`∑ m, G_{m\overline{j}} C^m_{ir} = ∂G_{i\overline{j}} / ∂w^r`. -/
theorem sum_metricTensor_mul_cartanCoeff {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (i j r : Fin n) :
    ∑ m : Fin n, metricTensor F e he b z w m j * cartanCoeff F e he b z w m i r =
      partialW b r (fun z' w' ↦ metricTensor F e he b z' w' i j) z w := by
  have hIM (q : Fin n) :
      (∑ m : Fin n, invMetricTensor F e he b z w q m * metricTensor F e he b z w m j) =
        if q = j then 1 else 0 :=
    congrArg (fun X : Matrix (Fin n) (Fin n) ℂ ↦ X q j)
      (invMetricTensor_mul_metricTensor hF e he b hz hw)
  simp_rw [cartanCoeff_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  have hswap (q : Fin n) :
      (∑ m : Fin n, metricTensor F e he b z w m j * (invMetricTensor F e he b z w q m *
          partialW b r (fun z' w' ↦ metricTensor F e he b z' w' i q) z w)) =
        (∑ m : Fin n, invMetricTensor F e he b z w q m * metricTensor F e he b z w m j) *
          partialW b r (fun z' w' ↦ metricTensor F e he b z' w' i q) z w := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [hswap, hIM, ite_mul, one_mul, zero_mul]; simp

end Connection

/-! ### 2. Euler Homogeneity Identities for `G = F^2` -/

section EulerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private theorem wirtingerDeriv_const_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : ℂ) (x v : V) : TauCeti.wirtingerDeriv (fun _ : V ↦ c) x v = 0 := by
  simp only [TauCeti.wirtingerDeriv_apply, fderiv_const_apply, zero_apply, smul_zero, sub_zero]

private theorem euler_wirtinger_homog {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {g : E → ℂ} {w : E} (p q : ℕ) (hg : DifferentiableAt ℝ g w)
    (hscale : ∀ᶠ t : ℂ in 𝓝 1, g (t • w) = t ^ p * conj t ^ q * g w) :
    (∑ i : Fin n, b.repr w i * TauCeti.wirtingerDeriv g w (b i) = (p : ℂ) * g w) ∧
    (∑ i : Fin n, conj (b.repr w i) * TauCeti.conjWirtingerDeriv g w (b i) = (q : ℂ) * g w) := by
  have hofR : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 0 := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have h1 : fderiv ℝ g w w = ((p : ℂ) + (q : ℂ)) * g w := by
    let γ₁ : ℝ → E := fun s ↦ (1 + (s : ℂ)) • w
    have hγ₁ : HasDerivAt γ₁ w 0 := by simpa using (hofR.const_add (1 : ℂ)).smul_const w
    have hgw0 : HasFDerivAt g (fderiv ℝ g w) (γ₁ 0) := by simpa [γ₁] using hg.hasFDerivAt
    have hd₁ : HasDerivAt (g ∘ γ₁) (fderiv ℝ g w w) 0 := hgw0.comp_hasDerivAt 0 hγ₁
    have ht₁ : Tendsto (fun s : ℝ ↦ (1 : ℂ) + (s : ℂ)) (𝓝 0) (𝓝 1) :=
      Continuous.tendsto (by continuity) 0 |>.mono_right (by simp)
    have hev₁ : (fun s : ℝ ↦ (1 + (s : ℂ)) ^ (p + q) * g w) =ᶠ[𝓝 0] (g ∘ γ₁) := by
      filter_upwards [ht₁.eventually hscale] with s hs
      have hconj : conj ((1 : ℂ) + (s : ℂ)) = (1 : ℂ) + (s : ℂ) := by simp
      simp only [Function.comp_apply, γ₁, hs, hconj, pow_add]
    have hd₁' : HasDerivAt (fun s : ℝ ↦ (1 + (s : ℂ)) ^ (p + q) * g w)
        (((p : ℂ) + (q : ℂ)) * g w) 0 := by
      simpa [Nat.cast_add] using (HasDerivAt.pow (hofR.const_add (1 : ℂ)) (p + q)).mul_const (g w)
    exact (hd₁.congr_of_eventuallyEq hev₁).unique hd₁'
  have hI : fderiv ℝ g w (I • w) = (I * ((p : ℂ) - (q : ℂ))) * g w := by
    let γ₂ : ℝ → E := fun s ↦ (1 + (s : ℂ) * I) • w
    have hγ₂ : HasDerivAt γ₂ (I • w) 0 := by
      simpa using ((hofR.mul_const I).const_add (1 : ℂ)).smul_const w
    have hgw0 : HasFDerivAt g (fderiv ℝ g w) (γ₂ 0) := by simpa [γ₂] using hg.hasFDerivAt
    have hd₂ : HasDerivAt (g ∘ γ₂) (fderiv ℝ g w (I • w)) 0 := hgw0.comp_hasDerivAt 0 hγ₂
    have ht₂ : Tendsto (fun s : ℝ ↦ (1 : ℂ) + (s : ℂ) * I) (𝓝 0) (𝓝 1) :=
      Continuous.tendsto (by continuity) 0 |>.mono_right (by simp)
    have hev₂ : (fun s : ℝ ↦ ((1 + (s : ℂ) * I) ^ p * (1 - (s : ℂ) * I) ^ q) * g w) =ᶠ[𝓝 0]
        (g ∘ γ₂) := by
      filter_upwards [ht₂.eventually hscale] with s hs
      have hconj : conj ((1 : ℂ) + (s : ℂ) * I) = (1 : ℂ) - (s : ℂ) * I := by
        simp [sub_eq_add_neg]
      simp only [Function.comp_apply, γ₂, hs, hconj]
    have hd₂' : HasDerivAt (fun s : ℝ ↦ ((1 + (s : ℂ) * I) ^ p * (1 - (s : ℂ) * I) ^ q) * g w)
        ((I * ((p : ℂ) - (q : ℂ))) * g w) 0 := by
      have ha : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) + (s : ℂ) * I) I 0 := by
        simpa using (hofR.mul_const I).const_add (1 : ℂ)
      have hb : HasDerivAt (fun s : ℝ ↦ (1 : ℂ) - (s : ℂ) * I) (-I) 0 := by
        simpa using (hofR.mul_const I).const_sub (1 : ℂ)
      have hp1 : HasDerivAt (fun s : ℝ ↦ ((1 : ℂ) + (s : ℂ) * I) ^ p)
          ((p : ℂ) * (1 + ((0 : ℝ) : ℂ) * I) ^ (p - 1) * I) 0 := HasDerivAt.pow ha p
      have hq1 : HasDerivAt (fun s : ℝ ↦ ((1 : ℂ) - (s : ℂ) * I) ^ q)
          ((q : ℂ) * (1 - ((0 : ℝ) : ℂ) * I) ^ (q - 1) * (-I)) 0 := HasDerivAt.pow hb q
      have hmul := (hp1.mul hq1).mul_const (g w)
      have halg : (((p : ℂ) * (1 + ((0 : ℝ) : ℂ) * I) ^ (p - 1) * I) *
            (1 - ((0 : ℝ) : ℂ) * I) ^ q + (1 + ((0 : ℝ) : ℂ) * I) ^ p *
            ((q : ℂ) * (1 - ((0 : ℝ) : ℂ) * I) ^ (q - 1) * (-I))) * g w =
          (I * ((p : ℂ) - (q : ℂ))) * g w := by
        simp only [Complex.ofReal_zero, zero_mul, sub_zero, add_zero, one_pow, mul_one]; ring
      rwa [halg] at hmul
    exact (hd₂.congr_of_eventuallyEq hev₂).unique hd₂'
  have hgw_w : TauCeti.wirtingerDeriv g w w = (p : ℂ) * g w := by
    rw [TauCeti.wirtingerDeriv_apply, h1, hI, smul_eq_mul, smul_eq_mul]
    calc (2 : ℂ)⁻¹ * (((p : ℂ) + (q : ℂ)) * g w - I * (I * ((p : ℂ) - (q : ℂ)) * g w))
      _ = (2 : ℂ)⁻¹ * (((p : ℂ) + (q : ℂ)) * g w - (I * I) * ((p : ℂ) - (q : ℂ)) * g w) := by ring
      _ = (p : ℂ) * g w := by rw [I_mul_I]; ring
  have hgw_cw : TauCeti.conjWirtingerDeriv g w w = (q : ℂ) * g w := by
    rw [TauCeti.conjWirtingerDeriv_apply, h1, hI, smul_eq_mul, smul_eq_mul]
    calc (2 : ℂ)⁻¹ * (((p : ℂ) + (q : ℂ)) * g w + I * (I * ((p : ℂ) - (q : ℂ)) * g w))
      _ = (2 : ℂ)⁻¹ * (((p : ℂ) + (q : ℂ)) * g w + (I * I) * ((p : ℂ) - (q : ℂ)) * g w) := by ring
      _ = (q : ℂ) * g w := by rw [I_mul_I]; ring
  refine ⟨?_, ?_⟩
  · rw [← hgw_w]; nth_rw 4 [← b.sum_repr w]; rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  · rw [← hgw_cw]; nth_rw 4 [← b.sum_repr w]; rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smulₛₗ, smul_eq_mul]

/-- **First holomorphic Euler homogeneity identity**: `∑ i, w^i * ∂G / ∂w^i = G`. -/
theorem sum_repr_mul_partialW_coordSqNorm {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) :
    ∑ i : Fin n, b.repr w i * partialW b i (coordSqNorm F e he) z w = coordSqNorm F e he z w := by
  have hg : DifferentiableAt ℝ (coordSqNorm F e he z) w :=
    (contDiffAt_coordSqNorm hF e he hz hw).differentiableAt (by simp) |>.comp w
      (differentiableAt_const z |>.prodMk differentiableAt_id)
  have hscale : ∀ᶠ t : ℂ in 𝓝 1,
      coordSqNorm F e he z (t • w) = t ^ 1 * conj t ^ 1 * coordSqNorm F e he z w :=
    Filter.Eventually.of_forall fun t ↦ by simpa using coordSqNorm_smul hF e he z t w
  have heul := (euler_wirtinger_homog b 1 1 hg hscale).1
  simpa [partialW_apply] using heul

/-- **First antiholomorphic Euler homogeneity identity**:
`∑ i, \overline{w}^i * ∂G / ∂\bar w^i = G`. -/
theorem sum_conj_repr_mul_partialWBar_coordSqNorm {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) :
    ∑ i : Fin n, conj (b.repr w i) * partialWBar b i (coordSqNorm F e he) z w =
      coordSqNorm F e he z w := by
  have hg : DifferentiableAt ℝ (coordSqNorm F e he z) w :=
    (contDiffAt_coordSqNorm hF e he hz hw).differentiableAt (by simp) |>.comp w
      (differentiableAt_const z |>.prodMk differentiableAt_id)
  have hscale : ∀ᶠ t : ℂ in 𝓝 1,
      coordSqNorm F e he z (t • w) = t ^ 1 * conj t ^ 1 * coordSqNorm F e he z w :=
    Filter.Eventually.of_forall fun t ↦ by simpa using coordSqNorm_smul hF e he z t w
  have heul := (euler_wirtinger_homog b 1 1 hg hscale).2
  simpa [partialWBar_apply] using heul

private theorem partialW_smul_of_homog {g : E → ℂ} {u : E} {n : ℕ}
    (b : Module.Basis (Fin n) ℂ E) (i : Fin n) {t c : ℂ} (ht : t ≠ 0)
    (hdtu : DifferentiableAt ℝ g (t • u)) (hdu : DifferentiableAt ℝ g u)
    (hscale : (fun u' ↦ g (t • u')) =ᶠ[𝓝 u] fun u' ↦ (t * c) * g u') :
    TauCeti.wirtingerDeriv g (t • u) (b i) = c * TauCeti.wirtingerDeriv g u (b i) := by
  have hφ : HasFDerivAt (fun u' : E ↦ t • u') (t • ContinuousLinearMap.id ℂ E) u :=
    (hasFDerivAt_id u).const_smul t
  have hw1 : TauCeti.wirtingerDeriv (g ∘ fun u' : E ↦ t • u') u (b i) =
      t * TauCeti.wirtingerDeriv g (t • u) (b i) := by
    rw [wirtingerDeriv_comp_holomorphic hdtu hφ.differentiableAt (b i), hφ.fderiv]
    simp [smul_eq_mul]
  have hw2 : TauCeti.wirtingerDeriv (g ∘ fun u' : E ↦ t • u') u (b i) =
      t * c * TauCeti.wirtingerDeriv g u (b i) := by
    have hcomp : (g ∘ fun u' : E ↦ t • u') =ᶠ[𝓝 u] fun u' ↦ (t * c) * g u' := hscale
    rw [hcomp.wirtingerDeriv_eq]
    have hsm := TauCeti.wirtingerDeriv_smul_apply (differentiableAt_const (t * c)) hdu (b i)
    simp only [smul_eq_mul, wirtingerDeriv_const_apply, zero_mul, add_zero] at hsm
    simpa [mul_assoc] using hsm
  exact mul_left_cancel₀ ht (hw1.symm.trans hw2 |>.trans (by ring))

private theorem partialW_coordSqNorm_smul {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (j : Fin n)
    {z u : E} (hz : z ∈ e.target) (hu : u ≠ 0) {t : ℂ} (ht : t ≠ 0) :
    partialW b j (coordSqNorm F e he) z (t • u) =
      conj t * partialW b j (coordSqNorm F e he) z u := by
  have hdtu : DifferentiableAt ℝ (coordSqNorm F e he z) (t • u) :=
    (contDiffAt_coordSqNorm hF e he hz (smul_ne_zero ht hu)).differentiableAt (by simp) |>.comp
      (t • u) (differentiableAt_const z |>.prodMk differentiableAt_id)
  have hdu : DifferentiableAt ℝ (coordSqNorm F e he z) u :=
    (contDiffAt_coordSqNorm hF e he hz hu).differentiableAt (by simp) |>.comp u
      (differentiableAt_const z |>.prodMk differentiableAt_id)
  exact partialW_smul_of_homog b j ht hdtu hdu
    (Filter.Eventually.of_forall fun u' ↦ coordSqNorm_smul hF e he z t u')

private theorem partialWBar_coordSqNorm_smul {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (j : Fin n)
    {z u : E} (hz : z ∈ e.target) (hu : u ≠ 0) {t : ℂ} (ht : t ≠ 0) :
    partialWBar b j (coordSqNorm F e he) z (t • u) =
      t * partialWBar b j (coordSqNorm F e he) z u := by
  have hconj := congrArg conj (partialW_coordSqNorm_smul hF e he b j hz hu ht)
  have hc1 := conj_partialW_ofReal b j
    (fun z' w' ↦ (F ((tangentHolomorphicChart e he).symm (z', w'))) ^ 2) z (t • u)
  have hc2 := conj_partialW_ofReal b j
    (fun z' w' ↦ (F ((tangentHolomorphicChart e he).symm (z', w'))) ^ 2) z u
  have hG_eq : coordSqNorm F e he =
      fun z' w' ↦ (((F ((tangentHolomorphicChart e he).symm (z', w'))) ^ 2 : ℝ) : ℂ) := by
    ext z' w'; simp [coordSqNorm_apply]
  rw [← hG_eq] at hc1 hc2; rw [hc1, map_mul, conj_conj, hc2] at hconj; exact hconj

/-- **Metric-tensor contraction with fiber coordinates**:
`∑ i, w^i * G_{i\overline{j}} = ∂G / ∂\bar w^j`. -/
theorem sum_repr_mul_metricTensor {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (j : Fin n) :
    ∑ i : Fin n, b.repr w i * metricTensor F e he b z w i j =
      partialWBar b j (coordSqNorm F e he) z w := by
  have hg : DifferentiableAt ℝ (partialWBar b j (coordSqNorm F e he) z) w :=
    (contDiffAt_partialWBar b j (m := ∞) (contDiffAt_coordSqNorm hF e he hz hw)
      (by simp)).differentiableAt (by simp) |>.comp w
      (differentiableAt_const z |>.prodMk differentiableAt_id)
  have hscale : ∀ᶠ t : ℂ in 𝓝 1,
      partialWBar b j (coordSqNorm F e he) z (t • w) =
        t ^ 1 * conj t ^ 0 * partialWBar b j (coordSqNorm F e he) z w := by
    filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with t ht
    simpa using partialWBar_coordSqNorm_smul hF e he b j hz hw ht
  have heul := (euler_wirtinger_homog b 1 0 hg hscale).1
  simpa [metricTensor_apply, partialW_apply] using heul

/-- **Metric-tensor contraction with conjugate fiber coordinates**:
`∑ j, \overline{w}^j * G_{i\overline{j}} = ∂G / ∂w^i`. -/
theorem sum_conj_repr_mul_metricTensor {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (i : Fin n) :
    ∑ j : Fin n, conj (b.repr w j) * metricTensor F e he b z w i j =
      partialW b i (coordSqNorm F e he) z w := by
  have hcomm (j : Fin n) :
      metricTensor F e he b z w i j = partialWBar b j (partialW b i (coordSqNorm F e he)) z w :=
    partialW_partialWBar_comm b i j
      ((contDiffAt_coordSqNorm hF e he hz hw).of_le (m := 2) (by simp))
  simp_rw [hcomm]
  have hg : DifferentiableAt ℝ (partialW b i (coordSqNorm F e he) z) w :=
    (contDiffAt_partialW b i (m := ∞) (contDiffAt_coordSqNorm hF e he hz hw)
      (by simp)).differentiableAt (by simp) |>.comp w
      (differentiableAt_const z |>.prodMk differentiableAt_id)
  have hscale : ∀ᶠ t : ℂ in 𝓝 1,
      partialW b i (coordSqNorm F e he) z (t • w) =
        t ^ 0 * conj t ^ 1 * partialW b i (coordSqNorm F e he) z w := by
    filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with t ht
    simpa using partialW_coordSqNorm_smul hF e he b i hz hw ht
  have heul := (euler_wirtinger_homog b 0 1 hg hscale).2
  simpa [partialWBar_apply] using heul

private theorem metricTensor_smul {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {z u : E} (hz : z ∈ e.target) (hu : u ≠ 0) {t : ℂ} (ht : t ≠ 0) (i j : Fin n) :
    metricTensor F e he b z (t • u) i j = metricTensor F e he b z u i j := by
  let f := partialWBar b j (coordSqNorm F e he)
  have hdtu : DifferentiableAt ℝ (f z) (t • u) :=
    (contDiffAt_partialWBar b j (m := ∞) (contDiffAt_coordSqNorm hF e he hz (smul_ne_zero ht hu))
      (by simp)).differentiableAt (by simp) |>.comp (t • u)
      (differentiableAt_const z |>.prodMk differentiableAt_id)
  have hdu : DifferentiableAt ℝ (f z) u :=
    (contDiffAt_partialWBar b j (m := ∞) (contDiffAt_coordSqNorm hF e he hz hu)
      (by simp)).differentiableAt (by simp) |>.comp u
      (differentiableAt_const z |>.prodMk differentiableAt_id)
  have hcomp : (fun u' ↦ f z (t • u')) =ᶠ[𝓝 u] fun u' ↦ (t * 1) * f z u' := by
    filter_upwards [isOpen_ne.mem_nhds hu] with u' hu'
    simpa using partialWBar_coordSqNorm_smul hF e he b j hz hu' ht
  have h := partialW_smul_of_homog b i ht hdtu hdu hcomp
  simp only [one_mul] at h; exact h

/-- **Second Euler homogeneity identity**: `∑ i, w^i * G_{ij} = 0`. -/
theorem sum_repr_mul_partialW_partialW_coordSqNorm {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (j : Fin n) :
    ∑ i : Fin n, b.repr w i * partialW b i (partialW b j (coordSqNorm F e he)) z w = 0 := by
  have hg : DifferentiableAt ℝ (partialW b j (coordSqNorm F e he) z) w :=
    (contDiffAt_partialW b j (m := ∞) (contDiffAt_coordSqNorm hF e he hz hw)
      (by simp)).differentiableAt (by simp) |>.comp w
      (differentiableAt_const z |>.prodMk differentiableAt_id)
  have hscale : ∀ᶠ t : ℂ in 𝓝 1,
      partialW b j (coordSqNorm F e he) z (t • w) =
        t ^ 0 * conj t ^ 1 * partialW b j (coordSqNorm F e he) z w := by
    filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with t ht
    simpa using partialW_coordSqNorm_smul hF e he b j hz hw ht
  have heul := (euler_wirtinger_homog b 0 1 hg hscale).1
  simp only [CharP.cast_eq_zero, zero_mul] at heul; exact heul

/-- **Holomorphic Cartan homogeneity identity**: `∑ i, w^i * G_{i\overline{j}k} = 0`. -/
theorem sum_repr_mul_partialW_metricTensor {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (j k : Fin n) :
    ∑ i : Fin n, b.repr w i *
      partialW b k (fun z' w' ↦ metricTensor F e he b z' w' i j) z w = 0 := by
  have hcomm (i : Fin n) :
      partialW b k (fun z' w' ↦ metricTensor F e he b z' w' i j) z w =
        partialW b i (fun z' w' ↦ metricTensor F e he b z' w' k j) z w :=
    partialW_comm b k i
      (contDiffAt_partialWBar b j (m := 2) (contDiffAt_coordSqNorm hF e he hz hw) (by simp))
  simp_rw [hcomm]
  have hg : DifferentiableAt ℝ (fun w' ↦ metricTensor F e he b z w' k j) w :=
    (contDiffAt_metricTensor_entry hF e he b hz hw k j).differentiableAt (by simp) |>.comp w
      (differentiableAt_const z |>.prodMk differentiableAt_id)
  have hscale : ∀ᶠ t : ℂ in 𝓝 1,
      metricTensor F e he b z (t • w) k j =
        t ^ 0 * conj t ^ 0 * metricTensor F e he b z w k j := by
    filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with t ht
    simpa using metricTensor_smul hF e he b hz hw ht k j
  have heul := (euler_wirtinger_homog b 0 0 hg hscale).1
  simp only [CharP.cast_eq_zero, zero_mul] at heul; exact heul

private theorem partialWBar_partialW_partialWBar_comm {n : ℕ}
    (b : Module.Basis (Fin n) ℂ E) (i j k : Fin n) {f : E → E → ℂ} {z w : E}
    (hf : ContDiffAt ℝ 3 (Function.uncurry f) (z, w)) :
    partialWBar b k (partialW b i (partialWBar b j f)) z w =
      partialWBar b j (partialW b i (partialWBar b k f)) z w := by
  have hev (a : Fin n) : (fun w' ↦ partialW b i (partialWBar b a f) z w') =ᶠ[𝓝 w]
      (fun w' ↦ partialWBar b a (partialW b i f) z w') := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      ((hf.of_le (m := 2) (by norm_num)).eventually (by norm_num))] with w' hw'
    exact partialW_partialWBar_comm b i a hw'
  rw [partialWBar_apply, (hev j).conjWirtingerDeriv_eq, ← partialWBar_apply,
    partialWBar_comm b k j (contDiffAt_partialW b i (m := 2) hf (by norm_num)),
    partialWBar_apply, ← (hev k).conjWirtingerDeriv_eq, ← partialWBar_apply]

/-- **Antiholomorphic Cartan homogeneity identity**:
`∑ j, \overline{w}^j * G_{i\overline{j}\overline{k}} = 0`. -/
theorem sum_conj_repr_mul_partialWBar_metricTensor {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (i k : Fin n) :
    ∑ j : Fin n, conj (b.repr w j) *
      partialWBar b k (fun z' w' ↦ metricTensor F e he b z' w' i j) z w = 0 := by
  have hcomm (j : Fin n) :
      partialWBar b k (fun z' w' ↦ metricTensor F e he b z' w' i j) z w =
        partialWBar b j (fun z' w' ↦ metricTensor F e he b z' w' i k) z w :=
    partialWBar_partialW_partialWBar_comm b i j k
      ((contDiffAt_coordSqNorm hF e he hz hw).of_le (m := 3) (by simp))
  simp_rw [hcomm]
  have hg : DifferentiableAt ℝ (fun w' ↦ metricTensor F e he b z w' i k) w :=
    (contDiffAt_metricTensor_entry hF e he b hz hw i k).differentiableAt (by simp) |>.comp w
      (differentiableAt_const z |>.prodMk differentiableAt_id)
  have hscale : ∀ᶠ t : ℂ in 𝓝 1,
      metricTensor F e he b z (t • w) i k =
        t ^ 0 * conj t ^ 0 * metricTensor F e he b z w i k := by
    filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with t ht
    simpa using metricTensor_smul hF e he b hz hw ht i k
  have heul := (euler_wirtinger_homog b 0 0 hg hscale).2
  simp only [CharP.cast_eq_zero, zero_mul] at heul; exact heul

end EulerIdentities

/-! ### 3. Complex Geodesic Spray, Curvature Tensor, and Holomorphic Sectional Curvature -/

section SprayAndCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Coordinate complex geodesic spray `(w, - ∑ i, (∑ k, N^i_k w^k) b_i)` on `E × E`. -/
noncomputable def sprayCoord (F : TangentBundle 𝓘(ℂ, E) M → ℝ) (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (z w : E) : E × E :=
  (w, - ∑ i : Fin n, (∑ k : Fin n, nonlinearConn F e he b z w i k * b.repr w k) • b i)

theorem sprayCoord_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ) (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (z w : E) :
    sprayCoord F e he b z w =
      (w, - ∑ i : Fin n, (∑ k : Fin n, nonlinearConn F e he b z w i k * b.repr w k) • b i) :=
  rfl

@[simp] theorem sprayCoord_fst (F : TangentBundle 𝓘(ℂ, E) M → ℝ) (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (z w : E) : (sprayCoord F e he b z w).1 = w := rfl

@[simp] theorem sprayCoord_snd (F : TangentBundle 𝓘(ℂ, E) M → ℝ) (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (z w : E) :
    (sprayCoord F e he b z w).2 =
      - ∑ i : Fin n, (∑ k : Fin n, nonlinearConn F e he b z w i k * b.repr w k) • b i := rfl

/-- Coordinate representative of the complex geodesic spray in chart `(e, he)` and basis `b`. -/
noncomputable def complexSprayInChart (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (p : SlitTangentBundle E M) :
    TangentSpace 𝓘(ℂ, E).tangent p :=
  let q := tangentHolomorphicChart e he p.1
  let dΦinv := (mfderiv 𝓘(ℂ, E).tangent 𝓘(ℂ, E).tangent
    (tangentHolomorphicChart e he).symm q).comp
    (tangentSpaceCastModel 𝓘(ℂ, E).tangent q).symm.toContinuousLinearMap
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℂ, E).tangent) p).symm
    (tangentSpaceCast 𝓘(ℂ, E).tangent ((tangentHolomorphicChart e he).symm q) p.1
      (dΦinv (sprayCoord F e he b q.1 q.2)))

theorem complexSprayInChart_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (p : SlitTangentBundle E M) :
    complexSprayInChart F e he b p =
      let q := tangentHolomorphicChart e he p.1
      let dΦinv := (mfderiv 𝓘(ℂ, E).tangent 𝓘(ℂ, E).tangent
        (tangentHolomorphicChart e he).symm q).comp
        (tangentSpaceCastModel 𝓘(ℂ, E).tangent q).symm.toContinuousLinearMap
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℂ, E).tangent) p).symm
        (tangentSpaceCast 𝓘(ℂ, E).tangent ((tangentHolomorphicChart e he).symm q) p.1
          (dΦinv (sprayCoord F e he b q.1 q.2))) := rfl

/-- The **complex geodesic spray** of a complex Finsler metric `F` on `SlitTangentBundle E M`. -/
noncomputable def complexSpray [FiniteDimensional ℂ E]
    (F : TangentBundle 𝓘(ℂ, E) M → ℝ) (p : SlitTangentBundle E M) :
    TangentSpace 𝓘(ℂ, E).tangent p :=
  complexSprayInChart F (chartAt E p.1.1) (IsManifold.chart_mem_maximalAtlas p.1.1)
    (Module.finBasis ℂ E) p

theorem complexSpray_def [FiniteDimensional ℂ E]
    (F : TangentBundle 𝓘(ℂ, E) M → ℝ) (p : SlitTangentBundle E M) :
    complexSpray F p =
      complexSprayInChart F (chartAt E p.1.1) (IsManifold.chart_mem_maximalAtlas p.1.1)
        (Module.finBasis ℂ E) p := rfl

/-- Chern–Finsler curvature tensor coefficients
`R_{i\overline{j}k\overline{l}} = ∑ m, G_{m\overline{j}} (- δ_{\bar l} Γ^m_{i;k} -
  ∑ r, C^m_{ir} δ_{\bar l} N^r_k)`. -/
noncomputable def curvatureCoeff (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) (i j k l : Fin n) : ℂ :=
  ∑ m : Fin n, metricTensor F e he b z w m j *
    (- horizontalZBar F e he b l
        (fun z' w' ↦ chernConnCoeff F e he b z' w' m i k) z w -
      ∑ r : Fin n, cartanCoeff F e he b z w m i r *
        horizontalZBar F e he b l
          (fun z' w' ↦ nonlinearConn F e he b z' w' r k) z w)

theorem curvatureCoeff_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) (i j k l : Fin n) :
    curvatureCoeff F e he b z w i j k l =
      ∑ m : Fin n, metricTensor F e he b z w m j *
        (- horizontalZBar F e he b l
            (fun z' w' ↦ chernConnCoeff F e he b z' w' m i k) z w -
          ∑ r : Fin n, cartanCoeff F e he b z w m i r *
            horizontalZBar F e he b l
              (fun z' w' ↦ nonlinearConn F e he b z' w' r k) z w) := rfl

private theorem horizontalZBar_congr_of_eventuallyEq {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (l : Fin n) {f g : E → E → ℂ} {z w : E}
    (hfg : Function.uncurry f =ᶠ[𝓝 (z, w)] Function.uncurry g) :
    horizontalZBar F e he b l f z w = horizontalZBar F e he b l g z w := by
  have hz : (fun z' ↦ f z' w) =ᶠ[𝓝 z] fun z' ↦ g z' w :=
    (continuousAt_id.prodMk continuousAt_const).eventually hfg
  have hw : (fun w' ↦ f z w') =ᶠ[𝓝 w] fun w' ↦ g z w' :=
    (continuousAt_const.prodMk continuousAt_id).eventually hfg
  simp only [horizontalZBar_apply, partialZBar_apply, partialWBar_apply,
    hz.conjWirtingerDeriv_eq, hw.conjWirtingerDeriv_eq]

private theorem horizontalZBar_mul {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (l : Fin n) {f g : E → E → ℂ} {z w : E}
    (hfz : DifferentiableAt ℝ (fun z' ↦ f z' w) z)
    (hgz : DifferentiableAt ℝ (fun z' ↦ g z' w) z)
    (hfw : DifferentiableAt ℝ (fun w' ↦ f z w') w)
    (hgw : DifferentiableAt ℝ (fun w' ↦ g z w') w) :
    horizontalZBar F e he b l (fun z' w' ↦ f z' w' * g z' w') z w =
      f z w * horizontalZBar F e he b l g z w +
        horizontalZBar F e he b l f z w * g z w := by
  simp only [horizontalZBar_apply, partialZBar_mul b l hfz hgz, partialWBar_mul b _ hfw hgw]
  have hsum :
      (∑ s : Fin n, conj (nonlinearConn F e he b z w s l) *
          (f z w * partialWBar b s g z w + partialWBar b s f z w * g z w)) =
        f z w * (∑ s : Fin n, conj (nonlinearConn F e he b z w s l) * partialWBar b s g z w) +
          (∑ s : Fin n, conj (nonlinearConn F e he b z w s l) * partialWBar b s f z w) * g z w := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hsum]; ring

private theorem horizontalZBar_finset_sum {ι : Type*} (s : Finset ι)
    {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (l : Fin n) {f : ι → E → E → ℂ} {z w : E}
    (hfz : ∀ a ∈ s, DifferentiableAt ℝ (fun z' ↦ f a z' w) z)
    (hfw : ∀ a ∈ s, DifferentiableAt ℝ (fun w' ↦ f a z w') w) :
    horizontalZBar F e he b l (fun z' w' ↦ ∑ a ∈ s, f a z' w') z w =
      ∑ a ∈ s, horizontalZBar F e he b l (f a) z w := by
  simp only [horizontalZBar_apply, partialZBar_finset_sum s b l hfz,
    partialWBar_finset_sum s b _ hfw, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_comm

private theorem horizontalZBar_sub {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (l : Fin n) {f g : E → E → ℂ} {z w : E}
    (hfz : DifferentiableAt ℝ (fun z' ↦ f z' w) z)
    (hgz : DifferentiableAt ℝ (fun z' ↦ g z' w) z)
    (hfw : DifferentiableAt ℝ (fun w' ↦ f z w') w)
    (hgw : DifferentiableAt ℝ (fun w' ↦ g z w') w) :
    horizontalZBar F e he b l (fun z' w' ↦ f z' w' - g z' w') z w =
      horizontalZBar F e he b l f z w - horizontalZBar F e he b l g z w := by
  simp only [horizontalZBar_apply, partialZBar_sub b l hfz hgz, partialWBar_sub b _ hfw hgw,
    mul_sub, Finset.sum_sub_distrib]
  ring

/-- Horizontal-derivative form of the Chern–Finsler curvature tensor:
`R_{i\overline{j}k\overline{l}} = - δ_{\bar l}(δ_k G_{i\overline{j}}) -
  ∑ r, (∂G_{i\overline{j}} / ∂w^r)(δ_{\bar l} N^r_k) +
  ∑ q p, G^{\overline{q}p} (δ_k G_{i\overline{q}})(δ_{\bar l} G_{p\overline{j}})`. -/
theorem curvatureCoeff_eq_horizontal {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (i j k l : Fin n) :
    curvatureCoeff F e he b z w i j k l =
      - horizontalZBar F e he b l
          (horizontalZ F e he b k (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w -
        ∑ r : Fin n, partialW b r (fun z' w' ↦ metricTensor F e he b z' w' i j) z w *
          horizontalZBar F e he b l (fun z' w' ↦ nonlinearConn F e he b z' w' r k) z w +
        ∑ q : Fin n, ∑ p : Fin n, invMetricTensor F e he b z w q p *
          horizontalZ F e he b k (fun z' w' ↦ metricTensor F e he b z' w' i q) z w *
          horizontalZBar F e he b l (fun z' w' ↦ metricTensor F e he b z' w' p j) z w := by
  have hev : Function.uncurry (fun z' w' ↦ ∑ m : Fin n,
        metricTensor F e he b z' w' m j * chernConnCoeff F e he b z' w' m i k) =ᶠ[𝓝 (z, w)]
      Function.uncurry
        (horizontalZ F e he b k (fun z' w' ↦ metricTensor F e he b z' w' i j)) := by
    filter_upwards [(e.open_target.prod isOpen_ne).mem_nhds ⟨hz, hw⟩] with q hq
    exact sum_metricTensor_mul_chernConnCoeff hF e he b hq.1 hq.2 i j k
  have hdl := horizontalZBar_congr_of_eventuallyEq (F := F) e he b l hev
  have hdGz (m : Fin n) := diffAt_z (contDiffAt_metricTensor_entry hF e he b hz hw m j)
  have hdGw (m : Fin n) := diffAt_w (contDiffAt_metricTensor_entry hF e he b hz hw m j)
  have hdΓz (m : Fin n) := diffAt_z (contDiffAt_chernConnCoeff hF e he b hz hw m i k)
  have hdΓw (m : Fin n) := diffAt_w (contDiffAt_chernConnCoeff hF e he b hz hw m i k)
  rw [horizontalZBar_finset_sum Finset.univ e he b l (fun m _ ↦ (hdGz m).mul (hdΓz m))
    (fun m _ ↦ (hdGw m).mul (hdΓw m))] at hdl
  have hdl' :
      ∑ m : Fin n, metricTensor F e he b z w m j *
          horizontalZBar F e he b l (fun z' w' ↦ chernConnCoeff F e he b z' w' m i k) z w +
        ∑ p : Fin n, horizontalZBar F e he b l
            (fun z' w' ↦ metricTensor F e he b z' w' p j) z w *
            chernConnCoeff F e he b z w p i k =
        horizontalZBar F e he b l
          (horizontalZ F e he b k (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w := by
    rw [← hdl, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ (horizontalZBar_mul e he b l
      (f := fun z' w' ↦ metricTensor F e he b z' w' m j)
      (g := fun z' w' ↦ chernConnCoeff F e he b z' w' m i k)
      (hdGz m) (hdΓz m) (hdGw m) (hdΓw m)).symm
  have hpart1 :
      ∑ m : Fin n, metricTensor F e he b z w m j *
          (- horizontalZBar F e he b l
            (fun z' w' ↦ chernConnCoeff F e he b z' w' m i k) z w) =
        - horizontalZBar F e he b l
            (horizontalZ F e he b k (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w +
          ∑ q : Fin n, ∑ p : Fin n, invMetricTensor F e he b z w q p *
            horizontalZ F e he b k (fun z' w' ↦ metricTensor F e he b z' w' i q) z w *
            horizontalZBar F e he b l (fun z' w' ↦ metricTensor F e he b z' w' p j) z w := by
    have hneg :
        ∑ m : Fin n, metricTensor F e he b z w m j *
            (- horizontalZBar F e he b l
              (fun z' w' ↦ chernConnCoeff F e he b z' w' m i k) z w) =
          - horizontalZBar F e he b l
              (horizontalZ F e he b k (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w +
            ∑ p : Fin n, horizontalZBar F e he b l
              (fun z' w' ↦ metricTensor F e he b z' w' p j) z w *
              chernConnCoeff F e he b z w p i k := by
      simp_rw [mul_neg, Finset.sum_neg_distrib]; linear_combination -hdl'
    rw [hneg]; congr 1
    simp_rw [chernConnCoeff_eq_sum_invMetricTensor_mul_horizontalZ hF e he b hz hw _ i k,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
  have hpart2 :
      ∑ m : Fin n, metricTensor F e he b z w m j *
          ∑ r : Fin n, cartanCoeff F e he b z w m i r *
            horizontalZBar F e he b l (fun z' w' ↦ nonlinearConn F e he b z' w' r k) z w =
        ∑ r : Fin n, partialW b r (fun z' w' ↦ metricTensor F e he b z' w' i j) z w *
          horizontalZBar F e he b l (fun z' w' ↦ nonlinearConn F e he b z' w' r k) z w := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← sum_metricTensor_mul_cartanCoeff hF e he b hz hw i j r, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [curvatureCoeff_def]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hpart1, hpart2]; ring

/-- Expanded coordinate formula for the Chern–Finsler curvature tensor
`R_{i\overline{j}k\overline{l}} = -(∂\bar{∂} G_{i\overline{j}})(δ_k, δ_{\bar l}) +
  ∑ q p, G^{\overline{q}p} (δ_k G_{i\overline{q}})(δ_{\bar l} G_{p\overline{j}})`. -/
theorem curvatureCoeff_eq_expanded {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (i j k l : Fin n) :
    curvatureCoeff F e he b z w i j k l =
      - partialZ b k (partialZBar b l (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w +
        ∑ r : Fin n, nonlinearConn F e he b z w r k *
          partialW b r (partialZBar b l (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w +
        ∑ s : Fin n, conj (nonlinearConn F e he b z w s l) *
          partialZ b k (partialWBar b s (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w -
        ∑ r : Fin n, ∑ s : Fin n,
          nonlinearConn F e he b z w r k * conj (nonlinearConn F e he b z w s l) *
            partialW b r (partialWBar b s (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w +
        ∑ q : Fin n, ∑ p : Fin n, invMetricTensor F e he b z w q p *
          horizontalZ F e he b k (fun z' w' ↦ metricTensor F e he b z' w' i q) z w *
          horizontalZBar F e he b l (fun z' w' ↦ metricTensor F e he b z' w' p j) z w := by
  rw [curvatureCoeff_eq_horizontal hF e he b hz hw i j k l]
  let g : E → E → ℂ := fun z' w' ↦ metricTensor F e he b z' w' i j
  have hg_cd : ContDiffAt ℝ ∞ (Function.uncurry g) (z, w) :=
    contDiffAt_metricTensor_entry hF e he b hz hw i j
  have hdgZ_z := diffAt_z (contDiffAt_partialZ b k (m := ∞) hg_cd (by simp))
  have hdgZ_w := diffAt_w (contDiffAt_partialZ b k (m := ∞) hg_cd (by simp))
  have hdgW_z (r : Fin n) := diffAt_z (contDiffAt_partialW b r (m := ∞) hg_cd (by simp))
  have hdgW_w (r : Fin n) := diffAt_w (contDiffAt_partialW b r (m := ∞) hg_cd (by simp))
  have hdN_z (r : Fin n) := diffAt_z (contDiffAt_nonlinearConn_entry hF e he b hz hw r k)
  have hdN_w (r : Fin n) := diffAt_w (contDiffAt_nonlinearConn_entry hF e he b hz hw r k)
  have hδ :
      horizontalZBar F e he b l (horizontalZ F e he b k g) z w =
        horizontalZBar F e he b l (partialZ b k g) z w -
          ∑ r : Fin n,
            (nonlinearConn F e he b z w r k * horizontalZBar F e he b l (partialW b r g) z w +
              horizontalZBar F e he b l (fun z' w' ↦ nonlinearConn F e he b z' w' r k) z w *
                partialW b r g z w) := by
    rw [horizontalZ_def,
      horizontalZBar_sub e he b l hdgZ_z
        (DifferentiableAt.fun_sum fun r _ ↦ (hdN_z r).mul (hdgW_z r)) hdgZ_w
        (DifferentiableAt.fun_sum fun r _ ↦ (hdN_w r).mul (hdgW_w r)),
      horizontalZBar_finset_sum Finset.univ e he b l
        (fun r _ ↦ (hdN_z r).mul (hdgW_z r)) (fun r _ ↦ (hdN_w r).mul (hdgW_w r))]
    congr 1; exact Finset.sum_congr rfl fun r _ ↦
      horizontalZBar_mul e he b l (hdN_z r) (hdgW_z r) (hdN_w r) (hdgW_w r)
  have hg_cd2 : ContDiffAt ℝ 2 (Function.uncurry g) (z, w) := hg_cd.of_le (by simp)
  have h1 := (partialZ_partialZBar_comm b k l hg_cd2).symm
  have h2 (s : Fin n) := (partialZ_partialWBar_comm b k s hg_cd2).symm
  have h3 (r : Fin n) := partialZBar_partialW_comm b l r hg_cd2
  have h4 (r s : Fin n) := (partialW_partialWBar_comm b r s hg_cd2).symm
  have hcancel :
      - horizontalZBar F e he b l (horizontalZ F e he b k g) z w -
          ∑ r : Fin n, partialW b r g z w *
            horizontalZBar F e he b l (fun z' w' ↦ nonlinearConn F e he b z' w' r k) z w =
        - partialZ b k (partialZBar b l g) z w +
          ∑ r : Fin n, nonlinearConn F e he b z w r k * partialW b r (partialZBar b l g) z w +
          ∑ s : Fin n, conj (nonlinearConn F e he b z w s l) *
            partialZ b k (partialWBar b s g) z w -
          ∑ r : Fin n, ∑ s : Fin n,
            nonlinearConn F e he b z w r k * conj (nonlinearConn F e he b z w s l) *
              partialW b r (partialWBar b s g) z w := by
    rw [hδ, Finset.sum_add_distrib]
    have hsw : (∑ r : Fin n,
          horizontalZBar F e he b l (fun z' w' ↦ nonlinearConn F e he b z' w' r k) z w *
            partialW b r g z w) =
        ∑ r : Fin n, partialW b r g z w *
          horizontalZBar F e he b l (fun z' w' ↦ nonlinearConn F e he b z' w' r k) z w :=
      Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hsw]
    have hrem :
        - horizontalZBar F e he b l (partialZ b k g) z w +
            ∑ r : Fin n, nonlinearConn F e he b z w r k *
              horizontalZBar F e he b l (partialW b r g) z w =
          - partialZ b k (partialZBar b l g) z w +
            ∑ r : Fin n, nonlinearConn F e he b z w r k * partialW b r (partialZBar b l g) z w +
            ∑ s : Fin n, conj (nonlinearConn F e he b z w s l) *
              partialZ b k (partialWBar b s g) z w -
            ∑ r : Fin n, ∑ s : Fin n,
              nonlinearConn F e he b z w r k * conj (nonlinearConn F e he b z w s l) *
                partialW b r (partialWBar b s g) z w := by
      simp only [horizontalZBar_apply, h1, h2, h3, h4, mul_sub, Finset.sum_sub_distrib,
        Finset.mul_sum, mul_assoc]; ring
    linear_combination hrem
  change - horizontalZBar F e he b l (horizontalZ F e he b k g) z w -
      ∑ r : Fin n, partialW b r g z w *
        horizontalZBar F e he b l (fun z' w' ↦ nonlinearConn F e he b z' w' r k) z w + _ = _
  rw [hcancel]

/-- Hermitian symmetry of the Chern–Finsler curvature tensor:
`\overline{R_{i\overline{j}k\overline{l}}} = R_{j\overline{i}l\overline{k}}`. -/
theorem conj_curvatureCoeff {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (i j k l : Fin n) :
    conj (curvatureCoeff F e he b z w i j k l) = curvatureCoeff F e he b z w j i l k := by
  rw [curvatureCoeff_eq_expanded hF e he b hz hw i j k l,
    curvatureCoeff_eq_expanded hF e he b hz hw j i l k]
  have hInvHerm (q p : Fin n) :
      conj (invMetricTensor F e he b z w q p) = invMetricTensor F e he b z w p q :=
    (invMetricTensor_posDef hF e he b hz hw).isHermitian.apply p q
  have hcZ {z' w' : E} (hz' : z' ∈ e.target) (hw' : w' ≠ 0) (a c m : Fin n) :
      conj (partialZ b m (fun u v ↦ metricTensor F e he b u v a c) z' w') =
        partialZBar b m (fun u v ↦ metricTensor F e he b u v c a) z' w' := by
    have hev : (fun u ↦ conj (metricTensor F e he b u w' a c)) =ᶠ[𝓝 z']
        fun u ↦ metricTensor F e he b u w' c a := by
      filter_upwards [e.open_target.mem_nhds hz'] with u hu
      exact (metricTensor_isHermitian hF e he b hu hw').apply c a
    rw [conj_partialZ, partialZBar_apply, hev.conjWirtingerDeriv_eq]; rfl
  have hcZBar {z' w' : E} (hz' : z' ∈ e.target) (hw' : w' ≠ 0) (a c m : Fin n) :
      conj (partialZBar b m (fun u v ↦ metricTensor F e he b u v a c) z' w') =
        partialZ b m (fun u v ↦ metricTensor F e he b u v c a) z' w' := by
    simpa using (congrArg conj (hcZ hz' hw' c a m)).symm
  have hcW {z' w' : E} (hz' : z' ∈ e.target) (hw' : w' ≠ 0) (a c m : Fin n) :
      conj (partialW b m (fun u v ↦ metricTensor F e he b u v a c) z' w') =
        partialWBar b m (fun u v ↦ metricTensor F e he b u v c a) z' w' := by
    have hev : (fun v ↦ conj (metricTensor F e he b z' v a c)) =ᶠ[𝓝 w']
        fun v ↦ metricTensor F e he b z' v c a := by
      filter_upwards [isOpen_ne.mem_nhds hw'] with v hv
      exact (metricTensor_isHermitian hF e he b hz' hv).apply c a
    rw [conj_partialW, partialWBar_apply, hev.conjWirtingerDeriv_eq]; rfl
  have hcWBar {z' w' : E} (hz' : z' ∈ e.target) (hw' : w' ≠ 0) (a c m : Fin n) :
      conj (partialWBar b m (fun u v ↦ metricTensor F e he b u v a c) z' w') =
        partialW b m (fun u v ↦ metricTensor F e he b u v c a) z' w' := by
    simpa using (congrArg conj (hcW hz' hw' c a m)).symm
  have hcd : ContDiffAt ℝ 2
      (Function.uncurry (fun z' w' ↦ metricTensor F e he b z' w' j i)) (z, w) :=
    (contDiffAt_metricTensor_entry hF e he b hz hw j i).of_le (by simp)
  have h1 :
      conj (partialZ b k (partialZBar b l (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w) =
        partialZ b l (partialZBar b k (fun z' w' ↦ metricTensor F e he b z' w' j i)) z w := by
    have hev : (fun z' ↦ conj (partialZBar b l
          (fun u v ↦ metricTensor F e he b u v i j) z' w)) =ᶠ[𝓝 z]
        fun z' ↦ partialZ b l (fun u v ↦ metricTensor F e he b u v j i) z' w := by
      filter_upwards [e.open_target.mem_nhds hz] with z' hz'; exact hcZBar hz' hw i j l
    rw [conj_partialZ, partialZBar_apply, hev.conjWirtingerDeriv_eq]
    exact (partialZ_partialZBar_comm b l k hcd).symm
  have h2 (r : Fin n) :
      conj (partialW b r (partialZBar b l (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w) =
        partialZ b l (partialWBar b r (fun z' w' ↦ metricTensor F e he b z' w' j i)) z w := by
    have hev : (fun w' ↦ conj (partialZBar b l
          (fun u v ↦ metricTensor F e he b u v i j) z w')) =ᶠ[𝓝 w]
        fun w' ↦ partialZ b l (fun u v ↦ metricTensor F e he b u v j i) z w' := by
      filter_upwards [isOpen_ne.mem_nhds hw] with w' hw'; exact hcZBar hz hw' i j l
    rw [conj_partialW, partialWBar_apply, hev.conjWirtingerDeriv_eq]
    exact (partialZ_partialWBar_comm b l r hcd).symm
  have h3 (s : Fin n) :
      conj (partialZ b k (partialWBar b s (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w) =
        partialW b s (partialZBar b k (fun z' w' ↦ metricTensor F e he b z' w' j i)) z w := by
    have hev : (fun z' ↦ conj (partialWBar b s
          (fun u v ↦ metricTensor F e he b u v i j) z' w)) =ᶠ[𝓝 z]
        fun z' ↦ partialW b s (fun u v ↦ metricTensor F e he b u v j i) z' w := by
      filter_upwards [e.open_target.mem_nhds hz] with z' hz'; exact hcWBar hz' hw i j s
    rw [conj_partialZ, partialZBar_apply, hev.conjWirtingerDeriv_eq]
    exact partialZBar_partialW_comm b k s hcd
  have h4 (r s : Fin n) :
      conj (partialW b r (partialWBar b s (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w) =
        partialW b s (partialWBar b r (fun z' w' ↦ metricTensor F e he b z' w' j i)) z w := by
    have hev : (fun w' ↦ conj (partialWBar b s
          (fun u v ↦ metricTensor F e he b u v i j) z w')) =ᶠ[𝓝 w]
        fun w' ↦ partialW b s (fun u v ↦ metricTensor F e he b u v j i) z w' := by
      filter_upwards [isOpen_ne.mem_nhds hw] with w' hw'; exact hcWBar hz hw' i j s
    rw [conj_partialW, partialWBar_apply, hev.conjWirtingerDeriv_eq]
    exact (partialW_partialWBar_comm b s r hcd).symm
  have h5 (q : Fin n) :
      conj (horizontalZ F e he b k (fun z' w' ↦ metricTensor F e he b z' w' i q) z w) =
        horizontalZBar F e he b k (fun z' w' ↦ metricTensor F e he b z' w' q i) z w := by
    simp only [horizontalZ_apply, horizontalZBar_apply, map_sub, map_sum, map_mul,
      hcZ hz hw, hcW hz hw]
  have h6 (p : Fin n) :
      conj (horizontalZBar F e he b l (fun z' w' ↦ metricTensor F e he b z' w' p j) z w) =
        horizontalZ F e he b l (fun z' w' ↦ metricTensor F e he b z' w' j p) z w := by
    simp only [horizontalZ_apply, horizontalZBar_apply, map_sub, map_sum, map_mul, conj_conj,
      hcZBar hz hw, hcWBar hz hw]
  simp only [map_add, map_sub, map_neg, map_sum, map_mul, conj_conj,
    h1, h2, h3, h4, h5, h6, hInvHerm]
  have hswap1 :
      (∑ r : Fin n, ∑ s : Fin n,
          conj (nonlinearConn F e he b z w r k) * nonlinearConn F e he b z w s l *
            partialW b s (partialWBar b r (fun z' w' ↦ metricTensor F e he b z' w' j i)) z w) =
        ∑ s : Fin n, ∑ r : Fin n,
          nonlinearConn F e he b z w s l * conj (nonlinearConn F e he b z w r k) *
            partialW b s (partialWBar b r (fun z' w' ↦ metricTensor F e he b z' w' j i)) z w :=
    Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hswap2 :
      (∑ q : Fin n, ∑ p : Fin n,
          invMetricTensor F e he b z w p q *
            horizontalZBar F e he b k (fun z' w' ↦ metricTensor F e he b z' w' q i) z w *
            horizontalZ F e he b l (fun z' w' ↦ metricTensor F e he b z' w' j p) z w) =
        ∑ p : Fin n, ∑ q : Fin n,
          invMetricTensor F e he b z w p q *
            horizontalZ F e he b l (fun z' w' ↦ metricTensor F e he b z' w' j p) z w *
            horizontalZBar F e he b k (fun z' w' ↦ metricTensor F e he b z' w' q i) z w :=
    Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap1, hswap2]; ring

/-- Contraction of `curvatureCoeff` against `w^i \overline{w}^j`: by Euler homogeneity all
nonlinear-connection and Cartan terms cancel, leaving the Hermitian-type contraction. -/
theorem sum_repr_conj_repr_curvatureCoeff {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0)
    (k l : Fin n) :
    ∑ i : Fin n, ∑ j : Fin n, b.repr w i * conj (b.repr w j) *
        curvatureCoeff F e he b z w i j k l =
      ∑ i : Fin n, ∑ j : Fin n, b.repr w i * conj (b.repr w j) *
        (- partialZ b k (partialZBar b l (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w +
          ∑ q : Fin n, ∑ p : Fin n, invMetricTensor F e he b z w q p *
            partialZ b k (fun z' w' ↦ metricTensor F e he b z' w' i q) z w *
            partialZBar b l (fun z' w' ↦ metricTensor F e he b z' w' p j) z w) := by
  have : FiniteDimensional ℂ E := b.finiteDimensional_of_finite
  have hvan1 (j r : Fin n) :
      ∑ i : Fin n, b.repr w i *
        partialW b r (partialZBar b l (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w = 0 := by
    have hev : (fun z' ↦ ∑ i : Fin n, b.repr w i *
          partialW b r (fun u v ↦ metricTensor F e he b u v i j) z' w) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [e.open_target.mem_nhds hz] with z' hz'
      exact sum_repr_mul_partialW_metricTensor hF e he b hz' hw j r
    have h0 : partialZBar b l (fun z' w' ↦ ∑ i : Fin n, b.repr w i *
          partialW b r (fun u v ↦ metricTensor F e he b u v i j) z' w') z w = 0 := by
      rw [partialZBar_apply, hev.conjWirtingerDeriv_eq]; exact partialZBar_zero b l z w
    have hd (i : Fin n) := diffAt_z
      (contDiffAt_partialW b r (f := fun u v ↦ metricTensor F e he b u v i j) (m := ∞)
        (contDiffAt_metricTensor_entry hF e he b hz hw i j) (by simp))
    rw [partialZBar_finset_sum Finset.univ b l fun i _ ↦ (hd i).const_mul (b.repr w i)] at h0
    rw [← h0]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialZBar_mul b l (differentiableAt_const _) (hd i),
      partialZBar_eq_zero_of_differentiableAt b l (f := fun _ _ ↦ b.repr w i)
        (differentiableAt_const _), zero_mul, add_zero, partialZBar_partialW_comm b l r
        ((contDiffAt_metricTensor_entry hF e he b hz hw i j).of_le (by simp))]
  have hvan2 (i s : Fin n) :
      ∑ j : Fin n, conj (b.repr w j) *
        partialZ b k (partialWBar b s (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w = 0 := by
    have hev : (fun z' ↦ ∑ j : Fin n, conj (b.repr w j) *
          partialWBar b s (fun u v ↦ metricTensor F e he b u v i j) z' w) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      filter_upwards [e.open_target.mem_nhds hz] with z' hz'
      exact sum_conj_repr_mul_partialWBar_metricTensor hF e he b hz' hw i s
    have h0 : partialZ b k (fun z' w' ↦ ∑ j : Fin n, conj (b.repr w j) *
          partialWBar b s (fun u v ↦ metricTensor F e he b u v i j) z' w') z w = 0 := by
      rw [partialZ_apply, hev.wirtingerDeriv_eq]; exact partialZ_zero b k z w
    have hd (j : Fin n) := diffAt_z
      (contDiffAt_partialWBar b s (f := fun u v ↦ metricTensor F e he b u v i j) (m := ∞)
        (contDiffAt_metricTensor_entry hF e he b hz hw i j) (by simp))
    rw [partialZ_finset_sum Finset.univ b k fun j _ ↦ (hd j).const_mul (conj (b.repr w j))] at h0
    rw [← h0]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [partialZ_mul b k (differentiableAt_const _) (hd j),
      show partialZ b k (fun _ _ ↦ conj (b.repr w j)) z w = 0 from wirtingerDeriv_const_apply ..,
      zero_mul, add_zero]
  have hvan3 (j r s : Fin n) :
      ∑ i : Fin n, b.repr w i *
        partialW b r (partialWBar b s (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w = 0 := by
    have hev : (fun w' ↦ ∑ i : Fin n, b.repr w' i *
          partialW b r (fun u v ↦ metricTensor F e he b u v i j) z w') =ᶠ[𝓝 w] fun _ ↦ 0 := by
      filter_upwards [isOpen_ne.mem_nhds hw] with w' hw'
      exact sum_repr_mul_partialW_metricTensor hF e he b hz hw' j r
    have h0 : partialWBar b s (fun z' w' ↦ ∑ i : Fin n, b.repr w' i *
          partialW b r (fun u v ↦ metricTensor F e he b u v i j) z' w') z w = 0 := by
      rw [partialWBar_apply, hev.conjWirtingerDeriv_eq]; exact partialWBar_zero b s z w
    have hlin (i : Fin n) : DifferentiableAt ℂ (fun w' ↦ b.repr w' i) w :=
      ContinuousLinearMap.differentiableAt (b.coord i).toContinuousLinearMap
    have hd (i : Fin n) := diffAt_w
      (contDiffAt_partialW b r (f := fun u v ↦ metricTensor F e he b u v i j) (m := ∞)
        (contDiffAt_metricTensor_entry hF e he b hz hw i j) (by simp))
    rw [partialWBar_finset_sum Finset.univ b s
      fun i _ ↦ ((hlin i).restrictScalars ℝ).mul (hd i)] at h0
    rw [← h0]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialWBar_mul b s ((hlin i).restrictScalars ℝ) (hd i),
      partialWBar_eq_zero_of_differentiableAt b s (f := fun _ w' ↦ b.repr w' i) (hlin i),
      zero_mul, add_zero, partialW_partialWBar_comm b r s
        ((contDiffAt_metricTensor_entry hF e he b hz hw i j).of_le (by simp))]
  have hhorZ (q : Fin n) :
      ∑ i : Fin n, b.repr w i *
          horizontalZ F e he b k (fun z' w' ↦ metricTensor F e he b z' w' i q) z w =
        ∑ i : Fin n, b.repr w i *
          partialZ b k (fun z' w' ↦ metricTensor F e he b z' w' i q) z w := by
    simp only [horizontalZ_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    suffices ∑ i : Fin n, ∑ r : Fin n, b.repr w i * (nonlinearConn F e he b z w r k *
          partialW b r (fun z' w' ↦ metricTensor F e he b z' w' i q) z w) = 0 by rw [this, sub_zero]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [← mul_zero (nonlinearConn F e he b z w r k),
      ← sum_repr_mul_partialW_metricTensor hF e he b hz hw q r, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hhorZBar (p : Fin n) :
      ∑ j : Fin n, conj (b.repr w j) *
          horizontalZBar F e he b l (fun z' w' ↦ metricTensor F e he b z' w' p j) z w =
        ∑ j : Fin n, conj (b.repr w j) *
          partialZBar b l (fun z' w' ↦ metricTensor F e he b z' w' p j) z w := by
    simp only [horizontalZBar_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    suffices ∑ j : Fin n, ∑ s : Fin n, conj (b.repr w j) *
          (conj (nonlinearConn F e he b z w s l) *
            partialWBar b s (fun z' w' ↦ metricTensor F e he b z' w' p j) z w) = 0 by
      rw [this, sub_zero]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [← mul_zero (conj (nonlinearConn F e he b z w s l)),
      ← sum_conj_repr_mul_partialWBar_metricTensor hF e he b hz hw p s, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [curvatureCoeff_eq_expanded hF e he b hz hw _ _ k l, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hS1 : (∑ i : Fin n, ∑ j : Fin n, b.repr w i * conj (b.repr w j) *
        ∑ r : Fin n, nonlinearConn F e he b z w r k *
          partialW b r (partialZBar b l (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w) =
      0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [← mul_zero (conj (b.repr w j) * nonlinearConn F e he b z w r k), ← hvan1 j r,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hS2 : (∑ i : Fin n, ∑ j : Fin n, b.repr w i * conj (b.repr w j) *
        ∑ s : Fin n, conj (nonlinearConn F e he b z w s l) *
          partialZ b k (partialWBar b s (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w) =
      0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [← mul_zero (b.repr w i * conj (nonlinearConn F e he b z w s l)), ← hvan2 i s,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hS3 : (∑ i : Fin n, ∑ j : Fin n, b.repr w i * conj (b.repr w j) *
        ∑ r : Fin n, ∑ s : Fin n,
          nonlinearConn F e he b z w r k * conj (nonlinearConn F e he b z w s l) *
            partialW b r (partialWBar b s (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w) =
      0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [← mul_zero (conj (b.repr w j) * nonlinearConn F e he b z w r k *
        conj (nonlinearConn F e he b z w s l)), ← hvan3 j r s, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hfac (A B : Fin n → Fin n → ℂ) :
      (∑ i : Fin n, ∑ j : Fin n, b.repr w i * conj (b.repr w j) *
          ∑ q : Fin n, ∑ p : Fin n, invMetricTensor F e he b z w q p * A i q * B p j) =
        ∑ q : Fin n, ∑ p : Fin n, invMetricTensor F e he b z w q p *
          (∑ i : Fin n, b.repr w i * A i q) * (∑ j : Fin n, conj (b.repr w j) * B p j) := by
    trans ∑ i : Fin n, ∑ q : Fin n, ∑ p : Fin n, ∑ j : Fin n,
        invMetricTensor F e he b z w q p * (b.repr w i * A i q) * (conj (b.repr w j) * B p j)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      symm; rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  have hS4 :
      (∑ i : Fin n, ∑ j : Fin n, b.repr w i * conj (b.repr w j) *
          ∑ q : Fin n, ∑ p : Fin n, invMetricTensor F e he b z w q p *
            horizontalZ F e he b k (fun z' w' ↦ metricTensor F e he b z' w' i q) z w *
            horizontalZBar F e he b l (fun z' w' ↦ metricTensor F e he b z' w' p j) z w) =
        ∑ i : Fin n, ∑ j : Fin n, b.repr w i * conj (b.repr w j) *
          ∑ q : Fin n, ∑ p : Fin n, invMetricTensor F e he b z w q p *
            partialZ b k (fun z' w' ↦ metricTensor F e he b z' w' i q) z w *
            partialZBar b l (fun z' w' ↦ metricTensor F e he b z' w' p j) z w := by
    rw [hfac, hfac]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by rw [hhorZ q, hhorZBar p]
  rw [hS1, hS2, hS3, hS4, add_zero, add_zero, sub_zero]

/-- Coordinate holomorphic sectional curvature
`K(z, w) = Re((2 / G(z, w)²) ∑ i j k l, w^i \overline{w}^j w^k \overline{w}^l
  R_{i\overline{j}k\overline{l}})`. -/
noncomputable def holomorphicSectionalCurvatureCoord (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) : ℝ :=
  ((2 / (coordSqNorm F e he z w) ^ 2) *
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      b.repr w i * conj (b.repr w j) * b.repr w k * conj (b.repr w l) *
        curvatureCoeff F e he b z w i j k l).re

theorem holomorphicSectionalCurvatureCoord_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (z w : E) :
    holomorphicSectionalCurvatureCoord F e he b z w =
      ((2 / (coordSqNorm F e he z w) ^ 2) *
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          b.repr w i * conj (b.repr w j) * b.repr w k * conj (b.repr w l) *
            curvatureCoeff F e he b z w i j k l).re := rfl

/-- Simplified Hermitian-contraction formula for `holomorphicSectionalCurvatureCoord`: all
nonlinear-connection and Cartan terms in `curvatureCoeff` cancel upon contracting with
`w^i \overline{w}^j`. -/
theorem holomorphicSectionalCurvatureCoord_eq_hermitian_contraction
    {F : TangentBundle 𝓘(ℂ, E) M → ℝ} (hF : IsComplexFinslerMetric F)
    (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E} (hz : z ∈ e.target) (hw : w ≠ 0) :
    holomorphicSectionalCurvatureCoord F e he b z w =
      ((2 / (coordSqNorm F e he z w) ^ 2) *
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          b.repr w i * conj (b.repr w j) * b.repr w k * conj (b.repr w l) *
            (- partialZ b k (partialZBar b l (fun z' w' ↦ metricTensor F e he b z' w' i j)) z w +
              ∑ q : Fin n, ∑ p : Fin n, invMetricTensor F e he b z w q p *
                partialZ b k (fun z' w' ↦ metricTensor F e he b z' w' i q) z w *
                partialZBar b l (fun z' w' ↦ metricTensor F e he b z' w' p j) z w)).re := by
  rw [holomorphicSectionalCurvatureCoord_def]; congr 2
  have hreord (R : Fin n → Fin n → Fin n → Fin n → ℂ) :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          b.repr w i * conj (b.repr w j) * b.repr w k * conj (b.repr w l) * R i j k l) =
        ∑ k : Fin n, ∑ l : Fin n, b.repr w k * conj (b.repr w l) *
          ∑ i : Fin n, ∑ j : Fin n, b.repr w i * conj (b.repr w j) * R i j k l := by
    trans ∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ j : Fin n,
        b.repr w i * conj (b.repr w j) * b.repr w k * conj (b.repr w l) * R i j k l
    · exact Finset.sum_congr rfl fun i _ ↦
        Finset.sum_comm.trans <| Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hreord, hreord]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
    rw [sum_repr_conj_repr_curvatureCoeff hF e he b hz hw k l]

/-- **Holomorphic sectional curvature** `K_F(p)` of a complex Finsler metric `F` at a slit tangent
vector `p : SlitTangentBundle E M`. -/
noncomputable def holomorphicSectionalCurvature [FiniteDimensional ℂ E]
    (F : TangentBundle 𝓘(ℂ, E) M → ℝ) (p : SlitTangentBundle E M) : ℝ :=
  let e := chartAt E p.1.1
  let he := IsManifold.chart_mem_maximalAtlas p.1.1
  let q := tangentHolomorphicChart e he p.1
  holomorphicSectionalCurvatureCoord F e he (Module.finBasis ℂ E) q.1 q.2

theorem holomorphicSectionalCurvature_def [FiniteDimensional ℂ E]
    (F : TangentBundle 𝓘(ℂ, E) M → ℝ) (p : SlitTangentBundle E M) :
    holomorphicSectionalCurvature F p =
      let e := chartAt E p.1.1
      let he := IsManifold.chart_mem_maximalAtlas p.1.1
      let q := tangentHolomorphicChart e he p.1
      holomorphicSectionalCurvatureCoord F e he (Module.finBasis ℂ E) q.1 q.2 := rfl

end SprayAndCurvature

/-! ### 4. Special Classes of Complex Finsler Metrics -/

section SpecialClasses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- A complex Finsler metric is **complex Berwald** if its Chern–Finsler linear connection
coefficients `Γ^i_{j;k}(z, w)` are independent of the nonzero fiber direction `w`. -/
def IsComplexBerwald (F : TangentBundle 𝓘(ℂ, E) M → ℝ) : Prop :=
  ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w₁ w₂ : E},
    z ∈ e.target → w₁ ≠ 0 → w₂ ≠ 0 → ∀ i j k : Fin n,
    chernConnCoeff F e he b z w₁ i j k = chernConnCoeff F e he b z w₂ i j k

theorem isComplexBerwald_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ) :
    IsComplexBerwald F =
      (∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
        {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w₁ w₂ : E},
        z ∈ e.target → w₁ ≠ 0 → w₂ ≠ 0 → ∀ i j k : Fin n,
        chernConnCoeff F e he b z w₁ i j k = chernConnCoeff F e he b z w₂ i j k) := rfl

@[simp, grind =] theorem isComplexBerwald_iff (F : TangentBundle 𝓘(ℂ, E) M → ℝ) :
    IsComplexBerwald F ↔
      ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
        {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w₁ w₂ : E},
        z ∈ e.target → w₁ ≠ 0 → w₂ ≠ 0 → ∀ i j k : Fin n,
        chernConnCoeff F e he b z w₁ i j k = chernConnCoeff F e he b z w₂ i j k := Iff.rfl

/-- A complex Finsler metric is **strongly Kähler** if its Chern–Finsler linear connection
coefficients are symmetric in the lower indices: `Γ^i_{j;k} - Γ^i_{k;j} = 0`. -/
def IsStronglyKahler (F : TangentBundle 𝓘(ℂ, E) M → ℝ) : Prop :=
  ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E},
    z ∈ e.target → w ≠ 0 → ∀ i j k : Fin n,
    chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j = 0

theorem isStronglyKahler_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ) :
    IsStronglyKahler F =
      (∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
        {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E},
        z ∈ e.target → w ≠ 0 → ∀ i j k : Fin n,
        chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j = 0) := rfl

@[simp, grind =] theorem isStronglyKahler_iff (F : TangentBundle 𝓘(ℂ, E) M → ℝ) :
    IsStronglyKahler F ↔
      ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
        {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E},
        z ∈ e.target → w ≠ 0 → ∀ i j k : Fin n,
        chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j = 0 := Iff.rfl

/-- A complex Finsler metric is **Kähler** if `∑ k, w^k (Γ^i_{j;k} - Γ^i_{k;j}) = 0`. -/
def IsKahler (F : TangentBundle 𝓘(ℂ, E) M → ℝ) : Prop :=
  ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E},
    z ∈ e.target → w ≠ 0 → ∀ i j : Fin n,
    ∑ k : Fin n, b.repr w k *
      (chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j) = 0

theorem isKahler_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ) :
    IsKahler F =
      (∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
        {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E},
        z ∈ e.target → w ≠ 0 → ∀ i j : Fin n,
        ∑ k : Fin n, b.repr w k *
          (chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j) = 0) := rfl

@[simp, grind =] theorem isKahler_iff (F : TangentBundle 𝓘(ℂ, E) M → ℝ) :
    IsKahler F ↔
      ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
        {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E},
        z ∈ e.target → w ≠ 0 → ∀ i j : Fin n,
        ∑ k : Fin n, b.repr w k *
          (chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j) = 0 := Iff.rfl

/-- A complex Finsler metric is **weakly Kähler** if
`∑ i k, w^k (Γ^i_{j;k} - Γ^i_{k;j}) ∂G / ∂w^i = 0`. -/
def IsWeaklyKahler (F : TangentBundle 𝓘(ℂ, E) M → ℝ) : Prop :=
  ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E},
    z ∈ e.target → w ≠ 0 → ∀ j : Fin n,
    ∑ i : Fin n, ∑ k : Fin n, b.repr w k *
      (chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j) *
      partialW b i (coordSqNorm F e he) z w = 0

theorem isWeaklyKahler_def (F : TangentBundle 𝓘(ℂ, E) M → ℝ) :
    IsWeaklyKahler F =
      (∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
        {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E},
        z ∈ e.target → w ≠ 0 → ∀ j : Fin n,
        ∑ i : Fin n, ∑ k : Fin n, b.repr w k *
          (chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j) *
          partialW b i (coordSqNorm F e he) z w = 0) := rfl

@[simp, grind =] theorem isWeaklyKahler_iff (F : TangentBundle 𝓘(ℂ, E) M → ℝ) :
    IsWeaklyKahler F ↔
      ∀ (e : OpenPartialHomeomorph M E) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M)
        {n : ℕ} (b : Module.Basis (Fin n) ℂ E) {z w : E},
        z ∈ e.target → w ≠ 0 → ∀ j : Fin n,
        ∑ i : Fin n, ∑ k : Fin n, b.repr w k *
          (chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j) *
          partialW b i (coordSqNorm F e he) z w = 0 := Iff.rfl

/-- Every strongly Kähler complex Finsler metric is Kähler. -/
theorem IsStronglyKahler.isKahler {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hSK : IsStronglyKahler F) : IsKahler F := by
  intro e he n b z w hz hw i j
  exact Finset.sum_eq_zero fun k _ ↦ by rw [hSK e he b hz hw i j k, mul_zero]

/-- Every Kähler complex Finsler metric is weakly Kähler. -/
theorem IsKahler.isWeaklyKahler {F : TangentBundle 𝓘(ℂ, E) M → ℝ}
    (hK : IsKahler F) : IsWeaklyKahler F := by
  intro e he n b z w hz hw j
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hsum : (∑ k : Fin n, b.repr w k *
      (chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j) *
      partialW b i (coordSqNorm F e he) z w) =
    (∑ k : Fin n, b.repr w k *
      (chernConnCoeff F e he b z w i j k - chernConnCoeff F e he b z w i k j)) *
      partialW b i (coordSqNorm F e he) z w :=
    (Finset.sum_mul ..).symm
  rw [hsum, hK e he b hz hw i j, zero_mul]

/-- Every complex Finsler metric on a `1`-dimensional complex manifold is strongly Kähler. -/
theorem isStronglyKahler_of_finrank_eq_one
    (hdim : Module.finrank ℂ E = 1) (F : TangentBundle 𝓘(ℂ, E) M → ℝ) :
    IsStronglyKahler F := by
  intro e he n b z w _ _ i j k
  have hn : n = 1 := by
    have hcard := Module.finrank_eq_card_basis b
    simp [Fintype.card_fin] at hcard
    omega
  have hsub : Subsingleton (Fin n) := by subst hn; infer_instance
  rw [hsub.elim j k, sub_self]

end SpecialClasses

end ComplexFinsler
