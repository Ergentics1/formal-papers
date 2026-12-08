/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerCharts
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Coordinates
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

/-!
# Kähler Christoffel Symbols and Global Ricci Formula

Under standard Lean axioms, coordinate formulas for the Levi-Civita connection and Ricci form of a
Kähler metric on a
finite-dimensional complex manifold, culminating in the global Ricci difference identity
`ρ_τ - ρ_σ = -i∂∂̄ log(τ^n / σ^n)`.

## Main declarations

- `TauCeti.SmoothTwoForm.IsKahler.realBasisOfComplex`:
  the real basis `(b α, i • b α)` of a complex basis `b`.
- `TauCeti.SmoothTwoForm.IsKahler.christoffelMap_smul_I`:
  `ℂ`-bilinearity of the Kähler Levi-Civita Christoffel map in holomorphic coordinates.
- `TauCeti.SmoothTwoForm.IsKahler.chartHerm_ricciForm`:
  `H_{ρ_σ}(z)_{γ δ} = -2 ∂_γ ∂_{\bar δ} log((det H_σ).re)` in any holomorphic chart.
- `TauCeti.SmoothTwoForm.IsKahler.ricciForm_sub_ricciForm`:
  `hτ.ricciForm - hσ.ricciForm = -realIDelDelBar E (logMongeAmpereRatio hσ hτ)`.
-/

public section
noncomputable section

open Bundle FiberBundle VectorField CovariantDerivative Manifold Module TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold Matrix
  ComplexOrder

namespace TauCeti
namespace SmoothTwoForm.IsKahler

/-! ### Part 1: Real basis of a complex basis and trace of `ℂ`-linear maps -/

section ComplexRealBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The real basis `(b α, i • b α)` of a finite-dimensional complex vector space `E` associated
to a complex basis `b : Basis ι ℂ E`. -/
def realBasisOfComplex {ι : Type*} [Fintype ι] (b : Basis ι ℂ E) : Basis (ι × Fin 2) ℝ E :=
  let e : E ≃ₗ[ℝ] (ι × Fin 2 → ℝ) :=
    { toFun := fun v p ↦ if p.2 = 0 then (b.repr v p.1).re else (b.repr v p.1).im
      map_add' := fun u v ↦ by
        ext p; by_cases hp : p.2 = 0 <;> simp [hp]
      map_smul' := fun r v ↦ by
        ext p; by_cases hp : p.2 = 0 <;> simp [hp, ← Complex.coe_smul]
      invFun := fun f ↦ b.repr.symm (Finsupp.equivFunOnFinite.symm fun α ↦
        ⟨f (α, 0), f (α, 1)⟩)
      left_inv := fun v ↦ by
        apply b.repr.injective
        ext α
        apply Complex.ext <;> simp
      right_inv := fun f ↦ by
        ext ⟨α, j⟩
        fin_cases j <;> simp }
  Basis.ofEquivFun e

@[simp]
theorem realBasisOfComplex_repr_zero {ι : Type*} [Fintype ι] (b : Basis ι ℂ E)
    (v : E) (α : ι) :
    (realBasisOfComplex b).repr v (α, 0) = (b.repr v α).re := by
  simp [realBasisOfComplex]

@[simp]
theorem realBasisOfComplex_repr_one {ι : Type*} [Fintype ι] (b : Basis ι ℂ E)
    (v : E) (α : ι) :
    (realBasisOfComplex b).repr v (α, 1) = (b.repr v α).im := by
  simp [realBasisOfComplex]

@[simp]
theorem realBasisOfComplex_apply_zero {ι : Type*} [Fintype ι] (b : Basis ι ℂ E) (α : ι) :
    realBasisOfComplex b (α, 0) = b α := by
  apply (realBasisOfComplex b).repr.injective
  ext ⟨β, j⟩
  by_cases hαβ : α = β <;> fin_cases j <;> simp [hαβ]

@[simp]
theorem realBasisOfComplex_apply_one {ι : Type*} [Fintype ι] (b : Basis ι ℂ E) (α : ι) :
    realBasisOfComplex b (α, 1) = Complex.I • b α := by
  apply (realBasisOfComplex b).repr.injective
  ext ⟨β, j⟩
  by_cases hαβ : α = β <;> fin_cases j <;> simp [hαβ]

/-- The real trace of an `ℝ`-linear endomorphism commuting with `Complex.I • ·` equals twice the
real part of its complex trace. -/
theorem realTrace_eq_two_mul_re_complexTrace {ι : Type*} [Fintype ι] (b : Basis ι ℂ E)
    (T : E →ₗ[ℝ] E) (hT : ∀ v, T (Complex.I • v) = Complex.I • T v) :
    ∑ p : ι × Fin 2, (realBasisOfComplex b).repr (T (realBasisOfComplex b p)) p =
      2 * (∑ α : ι, b.repr (T (b α)) α).re := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, realBasisOfComplex_apply_zero, realBasisOfComplex_apply_one,
    realBasisOfComplex_repr_zero, realBasisOfComplex_repr_one, hT, map_smul, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Complex.I_mul_im, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  ring

end ComplexRealBasis

/-! ### Part 2: Kähler Christoffel `ℂ`-bilinearity and chart Ricci formula -/

section KahlerCoordinateGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

omit [T2Space M] in
/-- Equipping `M` with a `RiemannianBundle` whose inner product is `σ(u, J_M v)` makes the
canonical complex structure `ofComplexManifold E M` a Kähler structure (`∇ J_M = 0`). -/
theorem isKahlerStructure_of_inner_eq
    [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v)) :
    (SmoothAlmostComplexStructure.ofComplexManifold E M).IsKahlerStructure := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hH : J.IsRiemannianHermitian := by
    intro x u v
    rw [hg, hg, SmoothTwoForm.invariant_iff.mp hσ.invariant x u (J x v)]
  rw [SmoothAlmostComplexStructure.isKahlerStructure_iff_isClosed_and_nijenhuis_eq_zero]
  refine ⟨hH, ?_, SmoothAlmostComplexStructure.nijenhuis_ofComplexManifold⟩
  have hfund : J.fundamentalTwoForm = σ := by
    refine SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
    rw [hH.fundamentalTwoForm_eval₂_eq, hg]
    exact SmoothTwoForm.invariant_iff.mp hσ.invariant x u v
  rw [hfund]
  exact hσ.isClosed

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- The tangent trivialization inverse at `x₀` applied to `(y, w)` equals `tangentCoordChange`. -/
theorem trivializationAt_symm_eq_tangentCoordChange (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (w : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y w =
      tangentCoordChange 𝓘(ℝ, E) x₀ y y w := by
  have hbase : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet := by
    simpa [TangentBundle.trivializationAt_baseSet] using hy
  rw [← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL_apply (R := ℝ) hbase,
    TangentBundle.symmL_trivializationAt_eq_core (by simpa using hy),
    tangentBundleCore_coordChange]
  rfl

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- On a complex manifold, the tangent trivialization inverse `e.symm y` intertwines `I • ·` with
`ofComplexManifold E M y`. -/
theorem trivializationAt_symm_smul_I (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (v : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y (Complex.I • v) =
      SmoothAlmostComplexStructure.ofComplexManifold E M y
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y v) := by
  rw [trivializationAt_symm_eq_tangentCoordChange x₀ hy (Complex.I • v),
    trivializationAt_symm_eq_tangentCoordChange x₀ hy v, tangentCoordChange_smul_I hy v]
  exact (SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) y _).symm

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- For a Kähler metric, the chart metric `G(z)` of `ofRiemannianBundle` equals
`inChartAt σ.1 x₀ z ![·, I • ·]`. -/
theorem chartMetric_eq_inChartAt_I
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v))
    (x₀ : M) {y : M} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (u v : E) :
    (ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, E) M).chartMetric x₀
        (extChartAt 𝓘(ℝ, E) x₀ y) u v =
      RoughForm.inChartAt (I := 𝓘(ℝ, E)) σ.1 x₀ (extChartAt 𝓘(ℝ, E) x₀ y) ![u, Complex.I • v] := by
  rw [ContMDiffNondegenerateMetric.chartMetric_extChartAt_apply _ hy,
    ContMDiffNondegenerateMetric.ofRiemannianBundle_apply, hg,
    ← trivializationAt_symm_smul_I x₀ hy v,
    SmoothBundleForm.eval₂_apply σ y,
    RoughForm.inChartAt_chart_apply _ x₀ hy]
  congr 1
  ext i; fin_cases i
  · exact trivializationAt_symm_eq_tangentCoordChange x₀ hy u
  · exact trivializationAt_symm_eq_tangentCoordChange x₀ hy (Complex.I • v)

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- For a Kähler metric, the Hermitian chart matrix `H_{α β}(z)` is expressed in terms of the
Riemannian chart metric `G(z)` as `G(z)(b α, b β) + I * G(z)(b α, I • b β)`. -/
theorem chartHerm_eq_chartMetric
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v))
    {ι : Type*} (b : Basis ι ℂ E) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (α β : ι) :
    chartHerm b σ x₀ z α β =
      ((ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, E) M).chartMetric x₀ z
          (b α) (b β) : ℂ) +
        Complex.I *
          ((ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, E) M).chartMetric x₀ z
            (b α) (Complex.I • b β) : ℂ) := by
  let y := (extChartAt 𝓘(ℝ, E) x₀).symm z
  have hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source := (extChartAt 𝓘(ℝ, E) x₀).map_target hz
  have hz_eq : extChartAt 𝓘(ℝ, E) x₀ y = z := (extChartAt 𝓘(ℝ, E) x₀).right_inv hz
  rw [← hz_eq, chartHerm_apply, chartMetric_eq_inChartAt_I hg x₀ hy (b α) (b β),
    chartMetric_eq_inChartAt_I hg x₀ hy (b α) (Complex.I • b β)]
  have hII : Complex.I • (Complex.I • b β) = -(b β) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hneg : RoughForm.inChartAt (I := 𝓘(ℝ, E)) σ.1 x₀ (extChartAt 𝓘(ℝ, E) x₀ y)
      ![b α, -(b β)] =
      -(RoughForm.inChartAt (I := 𝓘(ℝ, E)) σ.1 x₀ (extChartAt 𝓘(ℝ, E) x₀ y) ![b α, b β]) := by
    have h1 : (![b α, -(b β)] : Fin 2 → E) = Function.update ![b α, b β] 1 (-(b β)) := by
      ext i; fin_cases i <;> rfl
    have h2 : Function.update (![b α, b β] : Fin 2 → E) 1 (b β) = ![b α, b β] := by
      ext i; fin_cases i <;> rfl
    rw [h1]
    exact ((RoughForm.inChartAt (I := 𝓘(ℝ, E)) σ.1 x₀
      (extChartAt 𝓘(ℝ, E) x₀ y)).toAlternatingMap.map_update_neg ![b α, b β] 1 (b β)).trans
      (by rw [h2]; rfl)
  rw [hII, hneg]
  push_cast
  ring

omit [T2Space M] in
private lemma christoffelMap_smul_I_left
    [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v))
    {ι : Type*} [Fintype ι] (bℝ : Basis ι ℝ E) (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (v u : E) :
    let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
    let Γ := christoffelMap bℝ ((leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOn
      (s := e.baseSet))
    Γ y (Complex.I • v) u = Complex.I • Γ y v u := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  let cov := leviCivitaConnection 𝓘(ℝ, E) M
  let hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
  have hbase : y ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  have hJ := isKahlerStructure_of_inner_eq hσ hg
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hsymm_eq : (fun z ↦ J z (e.symm z v)) =ᶠ[𝓝 y] fun z ↦ e.symm z (Complex.I • v) := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hy] with z hz
    exact (trivializationAt_symm_smul_I x₀ hz v).symm
  have hV_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun z ↦ TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) z (e.symm z v)) y :=
    ((contMDiffOn_symm_baseSet (I := 𝓘(ℝ, E)) (e := e) (n := ∞) v).contMDiffAt
      (e.open_baseSet.mem_nhds hbase)).mdifferentiableAt (by simp)
  have hcovJ : cov (fun z ↦ J z (e.symm z v)) y (e.symm y u) =
      J y (cov (fun z ↦ e.symm z v) y (e.symm y u)) := by
    have h0 := hJ.leviCivita_hom_eq_zero y (e.symm y u) (e.symm y v)
    rw [cov.hom_apply cov (J.toEndomorphism.contMDiff.mdifferentiableAt (x := y) (by simp))
      hV_mdiff (e.symm y u)] at h0
    exact sub_eq_zero.mp h0
  have hVI_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun z ↦ TotalSpace.mk' E (E := TangentSpace 𝓘(ℝ, E)) z (e.symm z (Complex.I • v))) y :=
    ((contMDiffOn_symm_baseSet (I := 𝓘(ℝ, E)) (e := e) (n := ∞) (Complex.I • v)).contMDiffAt
      (e.open_baseSet.mem_nhds hbase)).mdifferentiableAt (by simp)
  have hJV_mdiff := hVI_mdiff.congr_of_eventuallyEq
    (hsymm_eq.mono fun z hz ↦ congrArg (TotalSpace.mk' E z) hz)
  have hcongr := congrArg (fun L ↦ L (e.symm y u))
    (hcov.congr_of_eventuallyEq hJV_mdiff hVI_mdiff (e.open_baseSet.mem_nhds hbase) hsymm_eq)
  rw [hcongr,
    covariantDerivative_symm_apply_symm bℝ hcov hbase,
    covariantDerivative_symm_apply_symm bℝ hcov hbase,
    ← trivializationAt_symm_smul_I x₀ hy] at hcovJ
  have h1 := congrArg (fun w : TangentSpace 𝓘(ℝ, E) y ↦ (e ⟨y, w⟩).2) hcovJ
  simpa only [e, (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).apply_mk_symm hbase] using h1

omit [T2Space M] in
/-- **Kähler Christoffel `ℂ`-bilinearity**: in any holomorphic chart, the Christoffel map
`Γ y : E →L[ℝ] E →L[ℝ] E` of the Levi-Civita connection commutes with `Complex.I • ·` in both
arguments. -/
theorem christoffelMap_smul_I
    [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v))
    {ι : Type*} [Fintype ι] (bℝ : Basis ι ℝ E) (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (v u : E) :
    let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
    let Γ := christoffelMap bℝ ((leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOn
      (s := e.baseSet))
    Γ y (Complex.I • v) u = Complex.I • Γ y v u ∧
      Γ y v (Complex.I • u) = Complex.I • Γ y v u := by
  refine ⟨christoffelMap_smul_I_left hσ hg bℝ x₀ hy v u, ?_⟩
  have : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have htf : (leviCivitaConnection 𝓘(ℝ, E) M).IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      (isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E)).torsion
  rw [christoffelMap_comm htf bℝ x₀ hy v (Complex.I • u),
    christoffelMap_smul_I_left hσ hg bℝ x₀ hy u v,
    christoffelMap_comm htf bℝ x₀ hy u v]

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- Directional derivative of `F : M → V` in direction `e.symm y u` equals the Euclidean Fréchet
derivative of `F ∘ (extChartAt x₀).symm` at `extChartAt x₀ y` in direction `u`. -/
theorem mvfderiv_symm_eq_fderiv_comp_symm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x₀ : M) {y : M} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) {F : M → V}
    (hF : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) F y) (u : E) :
    mvfderiv 𝓘(ℝ, E) F y ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y u) =
      fderiv ℝ (F ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (extChartAt 𝓘(ℝ, E) x₀ y) u := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  have hbase : y ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  have hz : extChartAt 𝓘(ℝ, E) x₀ y ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
    (extChartAt 𝓘(ℝ, E) x₀).map_source hy
  have hz_nhds : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E) x₀ y) :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hcomp_diff : DifferentiableAt ℝ (F ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
      (extChartAt 𝓘(ℝ, E) x₀ y) := by
    have hsymm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        (extChartAt 𝓘(ℝ, E) x₀ y) :=
      ((contMDiffOn_extChartAt_symm (n := (1 : ℕ∞)) x₀).contMDiffAt hz_nhds).mdifferentiableAt
        one_ne_zero
    have hFy : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) F
        ((extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ y)) := by
      rwa [(extChartAt 𝓘(ℝ, E) x₀).left_inv hy]
    exact mdifferentiableAt_iff_differentiableAt.mp (hFy.comp _ hsymm)
  have hloc : F =ᶠ[𝓝 y] (F ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) ∘ extChartAt 𝓘(ℝ, E) x₀ := by
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hy] with y' hy'
    dsimp only [Function.comp_apply]
    rw [(extChartAt 𝓘(ℝ, E) x₀).left_inv hy']
  have hchart : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y :=
    mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (by simpa using hy)
  have hmf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F y =
      (fderiv ℝ (F ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (extChartAt 𝓘(ℝ, E) x₀ y)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y) :=
    (((hcomp_diff.hasFDerivAt.hasMFDerivAt).comp y hchart.hasMFDerivAt).congr_of_eventuallyEq
      hloc).mfderiv
  have hφ : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y (e.symm y u) = u := by
    rw [← TangentBundle.continuousLinearMapAt_trivializationAt (by simpa using hy),
      ← e.symmL_apply (R := ℝ) hbase]
    exact e.continuousLinearMapAt_symmL hbase u
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) F y (e.symm y u) = _
  rw [hmf]
  change fderiv ℝ (F ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (extChartAt 𝓘(ℝ, E) x₀ y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y (e.symm y u)) = _
  rw [hφ]

omit [FiniteDimensional ℂ E] [T2Space M] in
/-- Pointwise `I`-invariance of a `J_M`-invariant smooth two-form on model space vectors. -/
theorem eval_I_smul_eq_of_invariant {η : SmoothTwoForm 𝓘(ℝ, E) M}
    (hinv : η.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (x : M) (u v : E) :
    (η.1 x) ![Complex.I • u, Complex.I • v] = (η.1 x) ![u, v] := by
  have h := SmoothTwoForm.invariant_iff.mp hinv x u v
  have hL : η.eval₂ x (SmoothAlmostComplexStructure.ofComplexManifold E M x u)
      (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
      (η.1 x) ![Complex.I • u, Complex.I • v] := by
    rw [SmoothBundleForm.eval₂_apply η x]
    congr 1; ext i; fin_cases i
    · exact SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x u
    · exact SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) x v
  exact hL.symm.trans (h.trans (SmoothBundleForm.eval₂_apply η x u v))

omit [T2Space M] in
/-- Smoothness (`C^2`) of `z ↦ (Real.log (chartHerm b η x₀ z).det.re : ℂ)` on the chart target. -/
theorem contDiffAt_log_det_chartHerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ E) {η : SmoothTwoForm 𝓘(ℝ, E) M} (hη : η.IsKahlerForm E)
    (x₀ : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    ContDiffAt ℝ 2 (fun w ↦ (Real.log (chartHerm b η x₀ w).det.re : ℂ)) z := by
  have hz_nhds : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hdet_c : ContDiffOn ℝ ∞ (fun w ↦ (chartHerm b η x₀ w).det)
      (extChartAt 𝓘(ℝ, E) x₀).target := by
    have hdet_fn : (fun w ↦ (chartHerm b η x₀ w).det) =
        fun w ↦ ∑ p : Equiv.Perm ι, (Equiv.Perm.sign p : ℂ) *
          ∏ i, chartHerm b η x₀ w (p i) i := by
      funext w; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun p _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
    rw [hdet_fn]
    refine ContDiffOn.sum fun p _ ↦ ContDiffOn.mul contDiffOn_const ?_
    have hprod : ∀ (s : Finset ι), ContDiffOn ℝ ∞
        (fun w ↦ ∏ i ∈ s, chartHerm b η x₀ w (p i) i) (extChartAt 𝓘(ℝ, E) x₀).target := by
      intro s; induction s using Finset.cons_induction with
      | empty => simpa using (contDiffOn_const (c := (1 : ℂ)))
      | cons a s' ha ih =>
        simpa only [Finset.prod_cons] using
          (contDiffOn_chartHerm_entry b η x₀ (p a) a).mul ih
    exact hprod Finset.univ
  have hre_c : ContDiffAt ℝ 2 (fun w ↦ (chartHerm b η x₀ w).det.re) z :=
    ((Complex.reCLM.contDiff.comp_contDiffOn hdet_c).contDiffAt hz_nhds).of_le (by simp)
  have hpos : 0 < (chartHerm b η x₀ z).det.re :=
    (Complex.pos_iff.mp (chartHerm_posDef b hη x₀ hz).det_pos).1
  have hlog : ContDiffAt ℝ 2 (fun w ↦ Real.log (chartHerm b η x₀ w).det.re) z :=
    hre_c.log hpos.ne'
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z hlog

/-- Sesquilinear pairing of the chart metric `G(z)`: `h_z(u, v) = G(z) u v + I * G(z) u (I • v)`. -/
private def chartSesq (G : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) : ℂ :=
  (G u v : ℂ) + Complex.I * (G u (Complex.I • v) : ℂ)

omit [FiniteDimensional ℂ E] in
private lemma chartSesq_I_smul_left {G : E →L[ℝ] E →L[ℝ] ℝ}
    (hG_inv : ∀ u v, G (Complex.I • u) (Complex.I • v) = G u v) (u v : E) :
    chartSesq G (Complex.I • u) v = Complex.I * chartSesq G u v := by
  have h1 : G (Complex.I • u) v = -(G u (Complex.I • v)) := by
    have h := hG_inv u (Complex.I • v)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg] at h
    linarith
  simp only [chartSesq, h1, hG_inv]; push_cast; ring_nf; simp [Complex.I_sq]

omit [FiniteDimensional ℂ E] in
private lemma chartSesq_I_smul_right {G : E →L[ℝ] E →L[ℝ] ℝ} (u v : E) :
    chartSesq G u (Complex.I • v) = -Complex.I * chartSesq G u v := by
  simp only [chartSesq, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  push_cast; ring_nf; simp [Complex.I_sq]

omit [FiniteDimensional ℂ E] in
private lemma chartSesq_sum_left {ι : Type*} [Fintype ι] {G : E →L[ℝ] E →L[ℝ] ℝ}
    (hG_inv : ∀ u v, G (Complex.I • u) (Complex.I • v) = G u v)
    (b : Basis ι ℂ E) (u v : E) :
    chartSesq G u v = ∑ k : ι, b.repr u k * chartSesq G (b k) v := by
  have hadd (u₁ u₂ : E) : chartSesq G (u₁ + u₂) v = chartSesq G u₁ v + chartSesq G u₂ v := by
    simp only [chartSesq, map_add, add_apply]; push_cast; ring
  have hsmul (c : ℂ) (w : E) : chartSesq G (c • w) v = c * chartSesq G w v := by
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    have hsm : c • w = c.re • w + c.im • (Complex.I • w) := by
      conv_lhs => rw [hc]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    have hreal (r : ℝ) (w' : E) : chartSesq G (r • w') v = (r : ℂ) * chartSesq G w' v := by
      simp only [chartSesq, map_smul, smul_apply, smul_eq_mul]; push_cast; ring
    rw [hsm, hadd, hreal, hreal, chartSesq_I_smul_left hG_inv]
    conv_rhs => rw [hc]
    ring
  let L : E →ₗ[ℂ] ℂ :=
    { toFun := fun w ↦ chartSesq G w v, map_add' := hadd, map_smul' := hsmul }
  change L u = ∑ k : ι, b.repr u k * L (b k)
  conv_lhs => rw [← b.sum_repr u]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]

omit [T2Space M] in
/-- **Complex metric compatibility**: for a Kähler metric,
`∂_γ H_{α β}(z) = ∑ k, Γ^k_{γ α}(z) * H_{k β}(z)`. -/
private lemma wirtingerDel_chartHerm_eq_sum_christoffel
    [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v))
    {ι : Type*} [Fintype ι] (b : Basis ι ℂ E) (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (γ α β : ι) :
    let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
    let Γ := christoffelMap (realBasisOfComplex b)
      ((leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOn (s := e.baseSet))
    wirtingerDel b γ (fun w ↦ chartHerm b σ x₀ w α β) (extChartAt 𝓘(ℝ, E) x₀ y) =
      ∑ k : ι, b.repr (Γ y (b α) (b γ)) k * chartHerm b σ x₀ (extChartAt 𝓘(ℝ, E) x₀ y) k β := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  let bℝ := realBasisOfComplex b
  let cov := leviCivitaConnection 𝓘(ℝ, E) M
  let hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
  let Γ := christoffelMap bℝ hcov
  let gnd := ContMDiffNondegenerateMetric.ofRiemannianBundle 𝓘(ℝ, E) M
  let z := extChartAt 𝓘(ℝ, E) x₀ y
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := (extChartAt 𝓘(ℝ, E) x₀).map_source hy
  have hz_nhds : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hint : z ∈ interior (Set.range (𝓘(ℝ, E))) := by simp [modelWithCornersSelf_coe]
  have hLC :=
    ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      𝓘(ℝ, E) M
  have hG_diff : DifferentiableAt ℝ (gnd.chartMetric x₀) z :=
    ((gnd.contDiffOn_chartMetric x₀).contDiffAt hz_nhds).differentiableAt (by simp)
  have hev_diff (u v : E) : DifferentiableAt ℝ (fun w ↦ gnd.chartMetric x₀ w u v) z :=
    ((ContinuousLinearMap.apply ℝ ℝ v).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u)).differentiableAt.comp z hG_diff
  have hev_fderiv (u v d : E) :
      fderiv ℝ (fun w ↦ gnd.chartMetric x₀ w u v) z d =
        fderiv ℝ (gnd.chartMetric x₀) z d u v := by
    let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ v).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) u)
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L d) (ev.hasFDerivAt.comp z hG_diff.hasFDerivAt).fderiv
  have hH_eq : (fun w ↦ chartHerm b σ x₀ w α β) =ᶠ[𝓝 z]
      fun w ↦ (gnd.chartMetric x₀ w (b α) (b β) : ℂ) +
        Complex.I * (gnd.chartMetric x₀ w (b α) (Complex.I • b β) : ℂ) := by
    filter_upwards [hz_nhds] with w hw
    exact chartHerm_eq_chartMetric hg b x₀ hw α β
  have hfderiv_H (d : E) :
      fderiv ℝ (fun w ↦ chartHerm b σ x₀ w α β) z d =
        chartSesq (gnd.chartMetric x₀ z) (Γ y (b α) d) (b β) +
          chartSesq (gnd.chartMetric x₀ z) (b α) (Γ y (b β) d) := by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp z (hev_diff (b α) (b β)).hasFDerivAt
    let mulI : ℝ →L[ℝ] ℂ :=
      (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp Complex.ofRealCLM
    have h2 := mulI.hasFDerivAt.comp z (hev_diff (b α) (Complex.I • b β)).hasFDerivAt
    have hd := congrArg (fun L : E →L[ℝ] ℂ ↦ L d) ((h1.add h2).congr_of_eventuallyEq hH_eq).fderiv
    simp only [add_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, mulI,
      ContinuousLinearMap.mul_apply', hev_fderiv] at hd
    rw [hd, hLC.isMetricCompatible.fderiv_chartMetric_apply bℝ hy hint d (b α) (b β),
      hLC.isMetricCompatible.fderiv_chartMetric_apply bℝ hy hint d (b α) (Complex.I • b β),
      (christoffelMap_smul_I hσ hg bℝ x₀ hy (b β) d).1]
    simp only [chartSesq]; push_cast; ring
  have hG_inv (u v : E) :
      gnd.chartMetric x₀ z (Complex.I • u) (Complex.I • v) = gnd.chartMetric x₀ z u v := by
    rw [chartMetric_eq_inChartAt_I hg x₀ hy, chartMetric_eq_inChartAt_I hg x₀ hy]
    exact inChartAt_invariant hσ.invariant x₀ hz u (Complex.I • v)
  rw [wirtingerDel_def, hfderiv_H (b γ), hfderiv_H (Complex.I • b γ),
    (christoffelMap_smul_I hσ hg bℝ x₀ hy (b α) (b γ)).2,
    (christoffelMap_smul_I hσ hg bℝ x₀ hy (b β) (b γ)).2,
    chartSesq_I_smul_left hG_inv, chartSesq_I_smul_right]
  have hcancel :
      (2 : ℂ)⁻¹ *
        (chartSesq (gnd.chartMetric x₀ z) (Γ y (b α) (b γ)) (b β) +
            chartSesq (gnd.chartMetric x₀ z) (b α) (Γ y (b β) (b γ)) -
          Complex.I *
            (Complex.I * chartSesq (gnd.chartMetric x₀ z) (Γ y (b α) (b γ)) (b β) +
              -Complex.I * chartSesq (gnd.chartMetric x₀ z) (b α) (Γ y (b β) (b γ)))) =
      chartSesq (gnd.chartMetric x₀ z) (Γ y (b α) (b γ)) (b β) := by
    ring_nf; simp [Complex.I_sq]; ring
  rw [hcancel, chartSesq_sum_left hG_inv b]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [chartHerm_eq_chartMetric hg b x₀ hz k β]
  rfl

omit [T2Space M] in
/-- **Jacobi trace identity for Kähler Christoffel symbols**:
`∑ α, Γ^α_{γ α}(z) = ∂_γ log((det H_σ).re)`. -/
private lemma sum_christoffel_diag_eq_wirtingerDel_log_det
    [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ E) (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (γ : ι) :
    let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
    let Γ := christoffelMap (realBasisOfComplex b)
      ((leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOn (s := e.baseSet))
    ∑ α : ι, b.repr (Γ y (b γ) (b α)) α =
      wirtingerDel b γ (fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ))
        (extChartAt 𝓘(ℝ, E) x₀ y) := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  let Γ := christoffelMap (realBasisOfComplex b)
    ((leviCivitaConnection 𝓘(ℝ, E) M).isCovariantDerivativeOn (s := e.baseSet))
  let z := extChartAt 𝓘(ℝ, E) x₀ y
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := (extChartAt 𝓘(ℝ, E) x₀).map_source hy
  have hz_nhds : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hH_diff (i j : ι) : DifferentiableAt ℝ (fun w ↦ chartHerm b σ x₀ w i j) z :=
    ((contDiffOn_chartHerm_entry b σ x₀ i j).contDiffAt hz_nhds).differentiableAt (by simp)
  have hdet_re : ∀ᶠ w in 𝓝 z, (chartHerm b σ x₀ w).det.im = 0 := by
    filter_upwards [hz_nhds] with w hw
    exact (Complex.pos_iff.mp (chartHerm_posDef b hσ x₀ hw).det_pos).2.symm
  have hdet_pos : 0 < (chartHerm b σ x₀ z).det.re :=
    (Complex.pos_iff.mp (chartHerm_posDef b hσ x₀ hz).det_pos).1
  rw [wirtingerDel_log_det_re b γ hH_diff hdet_re hdet_pos]
  have hH_unit : IsUnit (chartHerm b σ x₀ z).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.zero_re] at hre
    linarith
  have hH_mul_inv : chartHerm b σ x₀ z * (chartHerm b σ x₀ z)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hH_unit
  have : IsManifold 𝓘(ℝ, E) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have htf : (leviCivitaConnection 𝓘(ℝ, E) M).IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero (leviCivitaConnection 𝓘(ℝ, E) M)).2
      (isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E)).torsion
  calc
    ∑ α : ι, b.repr (Γ y (b γ) (b α)) α
        = ∑ α : ι, ∑ k : ι, b.repr (Γ y (b α) (b γ)) k *
            (chartHerm b σ x₀ z * (chartHerm b σ x₀ z)⁻¹) k α := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [hH_mul_inv]
          simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
          rw [christoffelMap_comm htf (realBasisOfComplex b) x₀ hy (b γ) (b α)]
    _ = ∑ α : ι, ∑ k : ι, b.repr (Γ y (b α) (b γ)) k *
          ∑ β : ι, chartHerm b σ x₀ z k β * (chartHerm b σ x₀ z)⁻¹ β α := by
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.mul_apply]
    _ = ∑ α : ι, ∑ β : ι, (chartHerm b σ x₀ z)⁻¹ β α *
          ∑ k : ι, b.repr (Γ y (b α) (b γ)) k * chartHerm b σ x₀ z k β := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ α : ι, ∑ β : ι, (chartHerm b σ x₀ z)⁻¹ β α *
          wirtingerDel b γ (fun w ↦ chartHerm b σ x₀ w α β) z := by
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
          rw [wirtingerDel_chartHerm_eq_sum_christoffel hσ hg b x₀ hy γ α β]

/-- **Chart Ricci tensor formula for a Kähler manifold**:
`Ric(e.symm y (b γ), e.symm y (b δ)) = (-2 ∂_γ ∂_{\bar δ} log((det H_σ).re)).re` and
`-Ric(e.symm y (I • b γ), e.symm y (b δ)) = (-2 ∂_γ ∂_{\bar δ} log((det H_σ).re)).im`. -/
private lemma ricciTensor_symm_eq_wirtinger
    [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ E) (x₀ : M) {y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (γ δ : ι) :
    let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
    let cov := leviCivitaConnection 𝓘(ℝ, E) M
    let Z : ℂ := -2 * wirtingerDel b γ
      (wirtingerDelBar b δ (fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ)))
      (extChartAt 𝓘(ℝ, E) x₀ y)
    cov.ricciTensor y (e.symm y (b γ)) (e.symm y (b δ)) = Z.re ∧
      -(cov.ricciTensor y (e.symm y (Complex.I • b γ)) (e.symm y (b δ))) = Z.im := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  let bℝ := realBasisOfComplex b
  let cov := leviCivitaConnection 𝓘(ℝ, E) M
  let hcov := cov.isCovariantDerivativeOn (s := e.baseSet)
  let Γ := christoffelMap bℝ hcov
  let Γc : E → E →L[ℝ] E →L[ℝ] E := Γ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm
  let z := extChartAt 𝓘(ℝ, E) x₀ y
  have hbase : y ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet, extChartAt_source] using hy
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := (extChartAt 𝓘(ℝ, E) x₀).map_source hy
  have hz_nhds : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hJ := isKahlerStructure_of_inner_eq hσ hg
  have hLC := isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E) (M := M)
  have hΓ_cont : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) ∞ Γ e.baseSet :=
    contMDiffOn_christoffelMap_leviCivitaConnection (I := 𝓘(ℝ, E)) (n := ∞) (m := ∞) (k := ∞)
      (e := e) bℝ (by simp) (by simp)
  have hΓ_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) Γ y :=
    (hΓ_cont.contMDiffAt (e.open_baseSet.mem_nhds hbase)).mdifferentiableAt (by simp)
  have hΓc_diff : DifferentiableAt ℝ Γc z := by
    have hsymm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z :=
      ((contMDiffOn_extChartAt_symm (n := (1 : ℕ∞)) x₀).contMDiffAt hz_nhds).mdifferentiableAt
        one_ne_zero
    have hΓy : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) Γ
        ((extChartAt 𝓘(ℝ, E) x₀).symm z) := by
      rwa [(extChartAt 𝓘(ℝ, E) x₀).left_inv hy]
    exact mdifferentiableAt_iff_differentiableAt.mp (hΓy.comp z hsymm)
  have hfd_eval (v a d : E) :
      fderiv ℝ (fun w ↦ Γc w v a) z d = fderiv ℝ Γc z d v a := by
    let ev : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] E :=
      (ContinuousLinearMap.apply ℝ E a).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) v)
    exact congrArg (fun L : E →L[ℝ] E ↦ L d) (ev.hasFDerivAt.comp z hΓc_diff.hasFDerivAt).fderiv
  have hfd_I_helper (v a v' a' d : E)
      (heq : (fun w ↦ Γc w v' a') =ᶠ[𝓝 z] fun w ↦ Complex.I • Γc w v a) :
      fderiv ℝ Γc z d v' a' = Complex.I • fderiv ℝ Γc z d v a := by
    rw [← hfd_eval v' a' d, ← hfd_eval v a d]
    let smI : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
    have hdiff : DifferentiableAt ℝ (fun w ↦ Γc w v a) z :=
      ((ContinuousLinearMap.apply ℝ E a).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) v)).differentiableAt.comp z hΓc_diff
    have h := (smI.hasFDerivAt.comp z hdiff.hasFDerivAt).congr_of_eventuallyEq heq
    simpa [smI] using congrArg (fun L : E →L[ℝ] E ↦ L d) h.fderiv
  have hfd_I_left (d v a : E) :
      fderiv ℝ Γc z d (Complex.I • v) a = Complex.I • fderiv ℝ Γc z d v a :=
    hfd_I_helper v a (Complex.I • v) a d (by
      filter_upwards [hz_nhds] with w hw
      exact (christoffelMap_smul_I hσ hg bℝ x₀ ((extChartAt 𝓘(ℝ, E) x₀).map_target hw) v a).1)
  have hfd_I_right (d v a : E) :
      fderiv ℝ Γc z d v (Complex.I • a) = Complex.I • fderiv ℝ Γc z d v a :=
    hfd_I_helper v a v (Complex.I • a) d (by
      filter_upwards [hz_nhds] with w hw
      exact (christoffelMap_smul_I hσ hg bℝ x₀ ((extChartAt 𝓘(ℝ, E) x₀).map_target hw) v a).2)
  let T (u v : E) : E →ₗ[ℝ] E :=
    { toFun := fun a ↦ -(fderiv ℝ Γc z u v a + Complex.I • fderiv ℝ Γc z (Complex.I • u) v a)
      map_add' := fun a₁ a₂ ↦ by simp [map_add, smul_add]; abel
      map_smul' := fun r a ↦ by
        simp only [map_smul, RingHom.id_apply, smul_add, smul_neg]; rw [smul_comm] }
  have hT_I (u v a : E) : T u v (Complex.I • a) = Complex.I • T u v a := by
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hfd_I_right, smul_neg, smul_add]
  have hRic_eq (u v : E) :
      cov.ricciTensor y (e.symm y u) (e.symm y v) =
        (∑ α : ι, b.repr (T u v (b α)) α).re := by
    have hinv : cov.ricciTensor y (e.symm y (Complex.I • u)) (e.symm y (Complex.I • v)) =
        cov.ricciTensor y (e.symm y u) (e.symm y v) := by
      rw [trivializationAt_symm_smul_I x₀ hy u, trivializationAt_symm_smul_I x₀ hy v]
      exact hJ.ricciTensor_apply_apply y _ _
    have h2 : 2 * cov.ricciTensor y (e.symm y u) (e.symm y v) =
        cov.ricciTensor y (e.symm y u) (e.symm y v) +
          cov.ricciTensor y (e.symm y (Complex.I • u)) (e.symm y (Complex.I • v)) := by linarith
    conv_rhs at h2 =>
      rw [cov.ricciTensor_eq_sum y (e.basisAt bℝ hbase),
        cov.ricciTensor_eq_sum y (e.basisAt bℝ hbase), ← Finset.sum_add_distrib]
    have hsum_eq : ∑ p : ι × Fin 2,
        ((e.basisAt bℝ hbase).repr
            (cov.curvatureTensor y (e.basisAt bℝ hbase p) (e.symm y u) (e.symm y v)) p +
          (e.basisAt bℝ hbase).repr
            (cov.curvatureTensor y (e.basisAt bℝ hbase p)
              (e.symm y (Complex.I • u)) (e.symm y (Complex.I • v))) p) =
        ∑ p : ι × Fin 2, bℝ.repr (T u v (bℝ p)) p := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hbp : e.basisAt bℝ hbase p = e.symm y (bℝ p) := by
        rw [TauCeti.Manifold.basisAt_apply, e.symmL_apply hbase]
      rw [hbp, curvatureTensor_symm_trivializationAt cov bℝ x₀ hy,
        curvatureTensor_symm_trivializationAt cov bℝ x₀ hy]
      have hrepr (w : E) : (e.basisAt bℝ hbase).repr (e.symm y w) p = bℝ.repr w p := by
        have h1 : e.symm y w = ∑ q, bℝ.repr w q • e.basisAt bℝ hbase q := by
          conv_lhs => rw [← bℝ.sum_repr w]
          rw [← e.symmL_apply (R := ℝ) hbase, map_sum]
          exact Finset.sum_congr rfl fun q _ ↦ by
            rw [map_smul, TauCeti.Manifold.basisAt_apply]
        change (e.basisAt bℝ hbase).coord p (e.symm y w) = bℝ.repr w p
        rw [h1, map_sum]
        simp [Basis.coord_apply, Finsupp.single_apply]
      rw [hrepr, hrepr, ← Finsupp.add_apply, ← map_add]
      congr 2
      have hmv (d : E) : mvfderiv 𝓘(ℝ, E) Γ y (e.symm y d) = fderiv ℝ Γc z d :=
        mvfderiv_symm_eq_fderiv_comp_symm x₀ hy hΓ_mdiff d
      have hmv' (d : E) :
          mvfderiv 𝓘(ℝ, E)
              (christoffelMap bℝ (cov.isCovariantDerivativeOn (s := e.baseSet))) y
              ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y d) =
            fderiv ℝ Γc z d := hmv d
      simp_rw [hmv']
      have hII_v (w : E) : Complex.I • (Complex.I • w) = -w := by
        rw [smul_smul, Complex.I_mul_I, neg_one_smul]
      have h1 : fderiv ℝ Γc z (bℝ p) (Complex.I • v) (Complex.I • u) =
          -(fderiv ℝ Γc z (bℝ p) v u) := by rw [hfd_I_left, hfd_I_right, hII_v]
      have h2' : fderiv ℝ Γc z (Complex.I • u) (Complex.I • v) (bℝ p) =
          Complex.I • fderiv ℝ Γc z (Complex.I • u) v (bℝ p) := hfd_I_left _ _ _
      have h3 : Γ y (Γ y (Complex.I • v) (Complex.I • u)) (bℝ p) =
          -(Γ y (Γ y v u) (bℝ p)) := by
        rw [(christoffelMap_smul_I hσ hg bℝ x₀ hy v (Complex.I • u)).1,
          (christoffelMap_smul_I hσ hg bℝ x₀ hy v u).2, hII_v, map_neg, neg_apply]
      have h4 : Γ y (Γ y (Complex.I • v) (bℝ p)) (Complex.I • u) =
          -(Γ y (Γ y v (bℝ p)) u) := by
        rw [(christoffelMap_smul_I hσ hg bℝ x₀ hy v (bℝ p)).1,
          (christoffelMap_smul_I hσ hg bℝ x₀ hy (Γ y v (bℝ p)) (Complex.I • u)).1,
          (christoffelMap_smul_I hσ hg bℝ x₀ hy (Γ y v (bℝ p)) u).2, hII_v]
      change (fderiv ℝ Γc z (bℝ p) v u - fderiv ℝ Γc z u v (bℝ p) +
          Γ y (Γ y v u) (bℝ p) - Γ y (Γ y v (bℝ p)) u) +
        (fderiv ℝ Γc z (bℝ p) (Complex.I • v) (Complex.I • u) -
          fderiv ℝ Γc z (Complex.I • u) (Complex.I • v) (bℝ p) +
          Γ y (Γ y (Complex.I • v) (Complex.I • u)) (bℝ p) -
          Γ y (Γ y (Complex.I • v) (bℝ p)) (Complex.I • u)) =
        -(fderiv ℝ Γc z u v (bℝ p) + Complex.I • fderiv ℝ Γc z (Complex.I • u) v (bℝ p))
      rw [h1, h2', h3, h4]; abel
    rw [hsum_eq, realTrace_eq_two_mul_re_complexTrace b (T u v) (hT_I u v)] at h2
    linarith
  have htrace : ∑ α : ι, b.repr (T (b δ) (b γ) (b α)) α =
      -2 * wirtingerDel b γ
        (wirtingerDelBar b δ (fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ))) z := by
    let g_fn (α : ι) (w : E) : ℂ := b.repr (Γc w (b γ) (b α)) α
    have hg_diff (α : ι) : DifferentiableAt ℝ (g_fn α) z := by
      let ev : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] E :=
        (ContinuousLinearMap.apply ℝ E (b α)).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) (b γ))
      let coord : E →L[ℝ] ℂ := ((b.coord α).restrictScalars ℝ).toContinuousLinearMap
      exact (coord.comp ev).differentiableAt.comp z hΓc_diff
    have hterm (α : ι) :
        b.repr (T (b δ) (b γ) (b α)) α = -2 * wirtingerDelBar b δ (g_fn α) z := by
      have hfd_g (d : E) : fderiv ℝ (g_fn α) z d = b.repr (fderiv ℝ Γc z d (b γ) (b α)) α := by
        let ev : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] E :=
          (ContinuousLinearMap.apply ℝ E (b α)).comp
            (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) (b γ))
        let coord : E →L[ℝ] ℂ := ((b.coord α).restrictScalars ℝ).toContinuousLinearMap
        exact congrArg (fun L : E →L[ℝ] ℂ ↦ L d)
          ((coord.comp ev).hasFDerivAt.comp z hΓc_diff.hasFDerivAt).fderiv
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, map_neg, map_add, map_smul,
        Finsupp.coe_neg, Finsupp.coe_add, Finsupp.coe_smul, Pi.neg_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, wirtingerDelBar_def, hfd_g]
      ring
    simp_rw [hterm, ← Finset.mul_sum,
      ← wirtingerDelBar_sum b δ Finset.univ (fun α _ ↦ hg_diff α)]
    have hsum_eq : (fun w ↦ ∑ α : ι, g_fn α w) =ᶠ[𝓝 z]
        wirtingerDel b γ (fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ)) := by
      filter_upwards [hz_nhds] with w hw
      have hyw := (extChartAt 𝓘(ℝ, E) x₀).map_target hw
      have hzw : extChartAt 𝓘(ℝ, E) x₀ ((extChartAt 𝓘(ℝ, E) x₀).symm w) = w :=
        (extChartAt 𝓘(ℝ, E) x₀).right_inv hw
      have h := sum_christoffel_diag_eq_wirtingerDel_log_det hσ hg b x₀ hyw γ
      simpa only [g_fn, Γc, Function.comp_apply, hzw] using h
    have hw_eq : wirtingerDelBar b δ (fun w ↦ ∑ α : ι, g_fn α w) z =
        wirtingerDelBar b δ
          (wirtingerDel b γ (fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ))) z := by
      simp only [wirtingerDelBar_def, hsum_eq.fderiv_eq]
    rw [hw_eq, wirtingerDel_wirtingerDelBar_comm b γ δ (contDiffAt_log_det_chartHerm b hσ x₀ hz)]
  have hT_I_v (a : E) : T (b δ) (Complex.I • b γ) a = Complex.I • T (b δ) (b γ) a := by
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, hfd_I_left, smul_neg, smul_add]
  refine ⟨?_, ?_⟩
  · rw [IsMetricCompatible.ricciTensor_comm _ hLC.isMetricCompatible hLC.torsion,
      hRic_eq (b δ) (b γ), htrace]
  · rw [IsMetricCompatible.ricciTensor_comm _ hLC.isMetricCompatible hLC.torsion,
      hRic_eq (b δ) (Complex.I • b γ)]
    have hsumI : ∑ α : ι, b.repr (T (b δ) (Complex.I • b γ) (b α)) α =
        Complex.I * ∑ α : ι, b.repr (T (b δ) (b γ) (b α)) α := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ ↦ by
        rw [hT_I_v, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsumI, htrace, Complex.I_mul_re, neg_neg]

/-- **The Kähler–Ricci coordinate formula**: in any holomorphic chart at `x₀`, the Hermitian matrix
of the Ricci form `hσ.ricciForm` is `-2 ∂_γ ∂_{\bar δ} log((det H_σ).re)`. -/
theorem chartHerm_ricciForm {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℂ E)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (γ δ : ι) :
    chartHerm b hσ.ricciForm x₀ z γ δ =
      -2 * wirtingerDel b γ
        (wirtingerDelBar b δ (fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ))) z := by
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let g := hσ.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have hg (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
      inner ℝ u v = σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v) :=
    hσ.toContMDiffRiemannianMetric_inner x u v
  let y := (extChartAt 𝓘(ℝ, E) x₀).symm z
  have hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source := (extChartAt 𝓘(ℝ, E) x₀).map_target hz
  have hz_eq : extChartAt 𝓘(ℝ, E) x₀ y = z := (extChartAt 𝓘(ℝ, E) x₀).right_inv hz
  have hinChart (u v : E) :
      RoughForm.inChartAt (I := 𝓘(ℝ, E)) hσ.ricciForm.1 x₀ z ![u, v] =
        (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor y
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y (Complex.I • u))
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y v) := by
    rw [← hz_eq, RoughForm.inChartAt_chart_apply _ x₀ hy]
    have hpair : (fun i : Fin 2 ↦ tangentCoordChange 𝓘(ℝ, E) x₀ y y (![u, v] i)) =
        ![(trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y u,
          (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y v] := by
      ext i; fin_cases i
      · exact (trivializationAt_symm_eq_tangentCoordChange x₀ hy u).symm
      · exact (trivializationAt_symm_eq_tangentCoordChange x₀ hy v).symm
    rw [hpair, ← SmoothBundleForm.eval₂_apply hσ.ricciForm y, hσ.ricciForm_eval₂,
      hσ.ricciTensor_eq_leviCivitaConnection, ← trivializationAt_symm_smul_I x₀ hy u]
  have hJ := isKahlerStructure_of_inner_eq hσ hg
  have ⟨hre, him⟩ := ricciTensor_symm_eq_wirtinger hσ hg b x₀ hy γ δ
  rw [hz_eq] at hre him
  rw [chartHerm_apply, hinChart (b γ) (Complex.I • b δ), hinChart (b γ) (b δ)]
  have hre' : (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor y
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y (Complex.I • b γ))
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y (Complex.I • b δ)) =
      (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor y
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y (b γ))
        ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y (b δ)) := by
    rw [trivializationAt_symm_smul_I x₀ hy (b γ), trivializationAt_symm_smul_I x₀ hy (b δ)]
    exact hJ.ricciTensor_apply_apply y _ _
  rw [hre']
  apply Complex.ext
  · simp [hre]
  · simp only [Complex.sub_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_sub]
    exact him

end KahlerCoordinateGeometry

/-! ### Part 3: Global Ricci difference formula -/

section GlobalRicciDifference

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  {σ τ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- Smooth log of the Monge–Ampère volume ratio `log(τ^n / σ^n)`. -/
@[expose] def logMongeAmpereRatio (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) :
    C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x ↦ Real.log (mongeAmpereRatio hσ hτ x), by
    intro x
    exact ((Real.contDiffAt_log.mpr (mongeAmpereRatio_pos hσ hτ x).ne').contMDiffAt).comp x
      (mongeAmpereRatio hσ hτ).contMDiff.contMDiffAt⟩

omit [T2Space M] in
@[simp]
theorem logMongeAmpereRatio_apply (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) (x : M) :
    logMongeAmpereRatio hσ hτ x = Real.log (mongeAmpereRatio hσ hτ x) := rfl

/-- **Global Kähler–Ricci difference formula**:
`ρ_τ - ρ_σ = -i∂∂̄ log(τ^n / σ^n)`. -/
theorem ricciForm_sub_ricciForm (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E) :
    hτ.ricciForm - hσ.ricciForm = -(realIDelDelBar E (logMongeAmpereRatio hσ hτ)) := by
  let b := Module.finBasis ℂ E
  let u := logMongeAmpereRatio hσ hτ
  refine SmoothBundleForm.ext fun x₀ v ↦ ?_
  have hsub_val : (hτ.ricciForm - hσ.ricciForm).1 x₀ = hτ.ricciForm.1 x₀ - hσ.ricciForm.1 x₀ := by
    rw [sub_eq_add_neg, SmoothForm.add_toRoughForm, SmoothForm.neg_toRoughForm]
    exact (sub_eq_add_neg _ _).symm
  have hinv_L (v₁ v₂ : E) :
      ((hτ.ricciForm - hσ.ricciForm).1 x₀) ![Complex.I • v₁, Complex.I • v₂] =
        ((hτ.ricciForm - hσ.ricciForm).1 x₀) ![v₁, v₂] := by
    rw [hsub_val, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sub_apply,
      eval_I_smul_eq_of_invariant hτ.invariant_ricciForm,
      eval_I_smul_eq_of_invariant hσ.invariant_ricciForm]
  have hinv_R (v₁ v₂ : E) :
      ((-(realIDelDelBar E u)).1 x₀) ![Complex.I • v₁, Complex.I • v₂] =
        ((-(realIDelDelBar E u)).1 x₀) ![v₁, v₂] := by
    rw [SmoothForm.neg_toRoughForm]
    change -((realIDelDelBar E u).1 x₀ ![Complex.I • v₁, Complex.I • v₂]) =
      -((realIDelDelBar E u).1 x₀ ![v₁, v₂])
    rw [eval_I_smul_eq_of_invariant (invariant_realIDelDelBar u)]
  refine congrFun (congrArg DFunLike.coe (eq_of_hermMatrixOfForm_eq b hinv_L hinv_R ?_)) v
  ext γ δ
  let z := extChartAt 𝓘(ℝ, E) x₀ x₀
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := mem_extChartAt_target x₀
  have hz_nhds : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hch (η : SmoothTwoForm 𝓘(ℝ, E) M) :
      hermMatrixOfForm b (η.1 x₀) γ δ = chartHerm b η x₀ z γ δ := by
    rw [chartHerm_self]
  have hch_neg (η : SmoothTwoForm 𝓘(ℝ, E) M) :
      chartHerm b (-η) x₀ z γ δ = -(chartHerm b η x₀ z γ δ) := by
    have h0 : chartHerm b (0 : SmoothTwoForm 𝓘(ℝ, E) M) x₀ z = 0 := by
      have h := chartHerm_sub b (0 : SmoothTwoForm 𝓘(ℝ, E) M) 0 x₀ z
      simpa using h
    have h := congrArg (fun M : Matrix _ _ ℂ ↦ M γ δ)
      (chartHerm_sub b (0 : SmoothTwoForm 𝓘(ℝ, E) M) η x₀ z)
    simpa only [zero_sub, h0, Matrix.sub_apply, Matrix.zero_apply] using h
  rw [hch (hτ.ricciForm - hσ.ricciForm), hch (-(realIDelDelBar E u)),
    chartHerm_sub, Matrix.sub_apply, hch_neg, chartHerm_ricciForm b hτ x₀ hz,
    chartHerm_ricciForm b hσ x₀ hz, chartHerm_realIDelDelBar b u x₀ hz]
  have hu_eq : (fun w ↦ (u ((extChartAt 𝓘(ℝ, E) x₀).symm w) : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ (Real.log (chartHerm b τ x₀ w).det.re : ℂ) -
        (Real.log (chartHerm b σ x₀ w).det.re : ℂ) := by
    filter_upwards [hz_nhds] with w hw
    have hratio := mongeAmpereRatio_inChart b hσ hτ x₀ hw
    have hσ_pos := Complex.pos_iff.mp (chartHerm_posDef b hσ x₀ hw).det_pos
    have hτ_pos := Complex.pos_iff.mp (chartHerm_posDef b hτ x₀ hw).det_pos
    have hσ_eq : (chartHerm b σ x₀ w).det = ((chartHerm b σ x₀ w).det.re : ℂ) :=
      Complex.ext rfl (by simp [hσ_pos.2.symm])
    have hτ_eq : (chartHerm b τ x₀ w).det = ((chartHerm b τ x₀ w).det.re : ℂ) :=
      Complex.ext rfl (by simp [hτ_pos.2.symm])
    have hdet : (((chartHerm b σ x₀ w)⁻¹ * chartHerm b τ x₀ w).det).re =
        (chartHerm b τ x₀ w).det.re / (chartHerm b σ x₀ w).det.re := by
      have hmul : ((chartHerm b σ x₀ w)⁻¹ * chartHerm b τ x₀ w).det =
          (((chartHerm b τ x₀ w).det.re / (chartHerm b σ x₀ w).det.re : ℝ) : ℂ) := by
        rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hσ_eq, hτ_eq]
        simp only [Complex.ofReal_re]
        push_cast; ring
      rw [hmul, Complex.ofReal_re]
    rw [logMongeAmpereRatio_apply, hratio, hdet, Real.log_div hτ_pos.1.ne' hσ_pos.1.ne']
    push_cast; rfl
  have hlog_c2 (η : SmoothTwoForm 𝓘(ℝ, E) M) (hη : η.IsKahlerForm E) :
      ContDiffAt ℝ 2 (fun w ↦ (Real.log (chartHerm b η x₀ w).det.re : ℂ)) z :=
    contDiffAt_log_det_chartHerm b hη x₀ hz
  have hbar_eq : wirtingerDelBar b δ (fun w ↦ (u ((extChartAt 𝓘(ℝ, E) x₀).symm w) : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ wirtingerDelBar b δ (fun w' ↦ (Real.log (chartHerm b τ x₀ w').det.re : ℂ)) w -
        wirtingerDelBar b δ (fun w' ↦ (Real.log (chartHerm b σ x₀ w').det.re : ℂ)) w := by
    have hτ_nhds : ∀ᶠ w in 𝓝 z,
        DifferentiableAt ℝ (fun w' ↦ (Real.log (chartHerm b τ x₀ w').det.re : ℂ)) w :=
      ((hlog_c2 τ hτ).eventually (by simp : (2 : ℕ∞) ≠ ∞)).mono fun _ hw ↦
        hw.differentiableAt (by simp)
    have hσ_nhds : ∀ᶠ w in 𝓝 z,
        DifferentiableAt ℝ (fun w' ↦ (Real.log (chartHerm b σ x₀ w').det.re : ℂ)) w :=
      ((hlog_c2 σ hσ).eventually (by simp : (2 : ℕ∞) ≠ ∞)).mono fun _ hw ↦
        hw.differentiableAt (by simp)
    filter_upwards [hu_eq.eventuallyEq_nhds, hτ_nhds, hσ_nhds] with w hw hτd hσd
    have h1 : wirtingerDelBar b δ (fun w' ↦ (u ((extChartAt 𝓘(ℝ, E) x₀).symm w') : ℂ)) w =
        wirtingerDelBar b δ (fun w' ↦ (Real.log (chartHerm b τ x₀ w').det.re : ℂ) +
          (-1 : ℂ) * (Real.log (chartHerm b σ x₀ w').det.re : ℂ)) w := by
      have hsub : (fun w' ↦ (u ((extChartAt 𝓘(ℝ, E) x₀).symm w') : ℂ)) =ᶠ[𝓝 w]
          fun w' ↦ (Real.log (chartHerm b τ x₀ w').det.re : ℂ) +
            (-1 : ℂ) * (Real.log (chartHerm b σ x₀ w').det.re : ℂ) := by
        filter_upwards [hw] with w' hw'; rw [hw']; ring
      simp only [wirtingerDelBar_def, hsub.fderiv_eq]
    rw [h1, wirtingerDelBar_add b δ hτd (hσd.const_mul (-1 : ℂ)),
      wirtingerDelBar_const_mul b δ (-1 : ℂ) hσd]
    ring
  have hdel_diff (η : SmoothTwoForm 𝓘(ℝ, E) M) (hη : η.IsKahlerForm E) :
      DifferentiableAt ℝ
        (wirtingerDelBar b δ (fun w ↦ (Real.log (chartHerm b η x₀ w).det.re : ℂ))) z := by
    have hf1 : DifferentiableAt ℝ
        (fderiv ℝ (fun w ↦ (Real.log (chartHerm b η x₀ w).det.re : ℂ))) z :=
      ((hlog_c2 η hη).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    let ev1 : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (b δ)
    let ev2 : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Complex.I • b δ)
    have hfn : wirtingerDelBar b δ (fun w ↦ (Real.log (chartHerm b η x₀ w).det.re : ℂ)) =
        fun w ↦ (2 : ℂ)⁻¹ *
          (ev1 (fderiv ℝ (fun w' ↦ (Real.log (chartHerm b η x₀ w').det.re : ℂ)) w) +
          Complex.I * ev2 (fderiv ℝ (fun w' ↦ (Real.log (chartHerm b η x₀ w').det.re : ℂ)) w)) :=
      funext fun w ↦ wirtingerDelBar_def b δ _ w
    rw [hfn]
    exact ((ev1.differentiableAt.comp z hf1).add
      ((ev2.differentiableAt.comp z hf1).const_mul Complex.I)).const_mul (2 : ℂ)⁻¹
  have hdel_eq : wirtingerDel b γ
      (wirtingerDelBar b δ (fun w ↦ (u ((extChartAt 𝓘(ℝ, E) x₀).symm w) : ℂ))) z =
      wirtingerDel b γ
        (wirtingerDelBar b δ (fun w ↦ (Real.log (chartHerm b τ x₀ w).det.re : ℂ))) z -
      wirtingerDel b γ
        (wirtingerDelBar b δ (fun w ↦ (Real.log (chartHerm b σ x₀ w).det.re : ℂ))) z := by
    have h1 : wirtingerDel b γ
        (wirtingerDelBar b δ (fun w ↦ (u ((extChartAt 𝓘(ℝ, E) x₀).symm w) : ℂ))) z =
        wirtingerDel b γ
          (fun w ↦ wirtingerDelBar b δ (fun w' ↦ (Real.log (chartHerm b τ x₀ w').det.re : ℂ)) w +
            (-1 : ℂ) *
              wirtingerDelBar b δ (fun w' ↦ (Real.log (chartHerm b σ x₀ w').det.re : ℂ)) w) z := by
      have hsub : wirtingerDelBar b δ (fun w ↦ (u ((extChartAt 𝓘(ℝ, E) x₀).symm w) : ℂ)) =ᶠ[𝓝 z]
          fun w ↦ wirtingerDelBar b δ (fun w' ↦ (Real.log (chartHerm b τ x₀ w').det.re : ℂ)) w +
            (-1 : ℂ) *
              wirtingerDelBar b δ (fun w' ↦ (Real.log (chartHerm b σ x₀ w').det.re : ℂ)) w := by
        filter_upwards [hbar_eq] with w hw; rw [hw]; ring
      simp only [wirtingerDel_def, hsub.fderiv_eq]
    rw [h1, wirtingerDel_add b γ (hdel_diff τ hτ) ((hdel_diff σ hσ).const_mul (-1 : ℂ)),
      wirtingerDel_const_mul b γ (-1 : ℂ) (hdel_diff σ hσ)]
    ring
  rw [hdel_eq]
  ring

end GlobalRicciDifference

end SmoothTwoForm.IsKahler
end TauCeti
