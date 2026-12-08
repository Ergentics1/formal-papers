module

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.OperatorIdeal.PartialTrace
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import TauCeti.Analysis.Normed.Module.ApproximationProperty.Basic
public import TauCeti.Analysis.Normed.Module.ApproximationProperty.TensorProduct
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt

import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.Normed.Module.ApproximationProperty.SequenceSpace
import TauCeti.Analysis.Normed.Module.ApproximationProperty.Transport

/-!
# Hilbert–Schmidt Operator Hilbert Space and Banach Algebra Structure

For complete Hilbert spaces `E` and `F` over `𝕜` (`ℝ` or `ℂ`), `TauCeti` models the Banach space
of Hilbert–Schmidt operators as the gauge carrier
`((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge E F).Carrier`. This module upgrades
that canonical carrier (`HilbertSchmidtOp 𝕜 E F`) to:

1. a complete **Hilbert space** (`InnerProductSpace 𝕜`, `CompleteSpace`) with inner product
   `⟪S, T⟫_𝕜 = S.toContinuousLinearMap.hilbertSchmidtInner T.toContinuousLinearMap = Tr(S† ∘L T)`,
2. a **Banach $*$-algebra** (`NonUnitalNormedRing`, `IsScalarTower`, `SMulCommClass`, `StarRing`)
   on `HilbertSchmidtOp 𝕜 H H` under operator composition and Hilbert-space adjoint, with
   `‖S * T‖ ≤ ‖S‖ * ‖T‖`, `‖star S‖ = ‖S‖`, and the Hilbert–Schmidt adjoint identities,
3. the **orthonormal matrix-unit Hilbert basis** `{e_{ij} = |e_i⟩⟨e_j|}` of `HilbertSchmidtOp 𝕜 H H`
   attached to any `HilbertBasis ι 𝕜 H`, satisfying `e_{ij} * e_{kl} = δ_{j,k} e_{il}` and
   `star e_{ij} = e_{ji}`,
4. the **metric approximation property** for every complete Hilbert space `H`, and
5. the **isometric projective-tensor / trace-class identifications** for complete Hilbert spaces
   `H₁, H₂`:
   - `CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 H₁) H₂ ≃ₗᵢ[𝕜] TraceClassOp 𝕜 H₁ H₂` (linear),
   - `CompletedProjectiveTensor 𝕜 H₁ H₂ ≃ₗᵢ⋆[𝕜] TraceClassOp 𝕜 H₁ (HilbertDual 𝕜 H₂)`
     (conjugate-linear, sending `x ⊗ₜ y` to `z ↦ ⟪x, z⟫ • ⟪y, ·⟫`, i.e.
     `θ(x ⊗ y)(z)(w) = ⟪x, z⟫ * ⟪y, w⟫` in Mathlib's conjugate-linear-first inner product).

## Main declarations

- `PaperLib.OperatorIdeal.HilbertSchmidtOp`, `PaperLib.OperatorIdeal.TraceClassOp`: canonical
  abbreviations for the `TauCeti` Hilbert–Schmidt and trace-class Banach carriers.
- `PaperLib.OperatorIdeal.HilbertSchmidtOp.instInner`,
  `PaperLib.OperatorIdeal.HilbertSchmidtOp.instInnerProductSpace`,
  `PaperLib.OperatorIdeal.HilbertSchmidtOp.instNonUnitalNormedRing`,
  `PaperLib.OperatorIdeal.HilbertSchmidtOp.instStarRing`: Hilbert space and Banach $*$-algebra
  structures on `HilbertSchmidtOp 𝕜 H H`.
- `PaperLib.OperatorIdeal.HilbertSchmidtOp.rankOne`,
  `PaperLib.OperatorIdeal.HilbertSchmidtOp.matrixUnit`,
  `PaperLib.OperatorIdeal.HilbertSchmidtOp.matrixUnit_mul`,
  `PaperLib.OperatorIdeal.HilbertSchmidtOp.matrixUnit_star`,
  `PaperLib.OperatorIdeal.HilbertSchmidtOp.matrixUnitHilbertBasis`: rank-one operators and
  matrix-unit Hilbert basis of `HilbertSchmidtOp 𝕜 H H`.
- `PaperLib.OperatorIdeal.ConjSpace`: conjugate normed vector space $\overline{V}$ of a normed
  `𝕜`-space.
- `PaperLib.OperatorIdeal.hasMetricApproximationProperty_hilbertSpace`: every complete Hilbert
  space has the metric approximation property.
- `PaperLib.OperatorIdeal.projectiveTensorDualEquivTraceClass`: canonical `𝕜`-linear isometric
  equivalence
  `CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 H₁) H₂ ≃ₗᵢ[𝕜] TraceClassOp 𝕜 H₁ H₂`.
- `PaperLib.OperatorIdeal.completedProjectiveTensorConjEquiv`: conjugate-linear isometric
  equivalence
  `CompletedProjectiveTensor 𝕜 E F ≃ₗᵢ⋆[𝕜] CompletedProjectiveTensor 𝕜 E' F'` induced by
  conjugate-linear isometries `E ≃ₗᵢ⋆[𝕜] E'` and `F ≃ₗᵢ⋆[𝕜] F'`.
- `PaperLib.OperatorIdeal.projectiveTensorConjEquivTraceClassDual`: canonical conjugate-linear
  isometric equivalence
  `CompletedProjectiveTensor 𝕜 H₁ H₂ ≃ₗᵢ⋆[𝕜] TraceClassOp 𝕜 H₁ (HilbertDual 𝕜 H₂)`.

## References

- B. Simon, *Trace Ideals and Their Applications*, Amer. Math. Soc. (2010),
  doi:10.1090/surv/120.
- J. B. Conway, *A Course in Functional Analysis*, Springer (1985),
  doi:10.1007/978-1-4757-3828-5.
- I. Gohberg and M. Kreĭn, *Introduction to the Theory of Linear Nonselfadjoint Operators in
  Hilbert Space*, Amer. Math. Soc. (1969), doi:10.1090/mmono/018.
- A. Pełczyński, *A characterization of Hilbert-Schmidt operators*, Studia Mathematica (1967),
  doi:10.4064/sm-28-3-355-360.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter Topology ContinuousLinearMap InnerProductSpace UniformSpace
open scoped ENNReal NNReal InnerProductSpace TensorProduct lp ComplexConjugate

namespace PaperLib.OperatorIdeal

universe u v w

/-- Canonical Banach space of Hilbert–Schmidt operators `E →L[𝕜] F`, given by the `TauCeti`
Hilbert–Schmidt operator-ideal carrier. -/
abbrev HilbertSchmidtOp (𝕜 : Type u) [RCLike 𝕜] (E : Type v) (F : Type w)
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] :=
  ((TauCeti.OperatorIdealFamily.hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).Carrier

/-- Canonical Banach space of trace-class operators `E →L[𝕜] F`, given by the `TauCeti`
trace-class operator-ideal carrier. -/
abbrev TraceClassOp (𝕜 : Type u) [RCLike 𝕜] (E : Type v) (F : Type w)
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] :=
  ((TauCeti.OperatorIdealFamily.traceClass.{u, v, w} 𝕜).operatorGauge E F).Carrier

/-! ### Hilbert Space Structure on `HilbertSchmidtOp 𝕜 E F` -/

namespace HilbertSchmidtOp

section HilbertStructure

variable {𝕜 : Type u} [RCLike 𝕜]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Every element of `HilbertSchmidtOp 𝕜 E F` satisfies `ContinuousLinearMap.IsHilbertSchmidt`. -/
theorem isHilbertSchmidt (T : HilbertSchmidtOp 𝕜 E F) :
    T.toContinuousLinearMap.IsHilbertSchmidt := by
  have hmem := T.mem_finiteSubmodule
  rw [TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _
    (exists_hilbertBasis 𝕜 E).choose_spec.choose] at hmem
  exact hmem

/-- Construct an element of `HilbertSchmidtOp 𝕜 E F` from a Hilbert–Schmidt operator. -/
@[expose] def mk' {T : E →L[𝕜] F} (hT : T.IsHilbertSchmidt) : HilbertSchmidtOp 𝕜 E F :=
  ⟨T, (TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff T
    (exists_hilbertBasis 𝕜 E).choose_spec.choose).mpr hT⟩

@[simp, grind =]
theorem toContinuousLinearMap_mk' {T : E →L[𝕜] F} (hT : T.IsHilbertSchmidt) :
    (mk' hT).toContinuousLinearMap = T := rfl

/-- The norm of `T : HilbertSchmidtOp 𝕜 E F` equals `T.toContinuousLinearMap.hilbertSchmidtNorm`.
-/
@[simp, grind =]
theorem norm_eq_hilbertSchmidtNorm (T : HilbertSchmidtOp 𝕜 E F) :
    ‖T‖ = T.toContinuousLinearMap.hilbertSchmidtNorm := by
  rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.toReal_gauge_hilbertSchmidt]

/-- The Hilbert–Schmidt inner product on `HilbertSchmidtOp 𝕜 E F`. -/
instance instInner : Inner 𝕜 (HilbertSchmidtOp 𝕜 E F) where
  inner S T :=
    PaperLib.ContinuousLinearMap.hilbertSchmidtInner
      S.toContinuousLinearMap T.toContinuousLinearMap

theorem inner_def (S T : HilbertSchmidtOp 𝕜 E F) :
    ⟪S, T⟫_𝕜 =
      PaperLib.ContinuousLinearMap.hilbertSchmidtInner
        S.toContinuousLinearMap T.toContinuousLinearMap := rfl

/-- Evaluation of the Hilbert–Schmidt inner product in any Hilbert basis of `E`. -/
theorem inner_eq_tsum {ι : Type*} (S T : HilbertSchmidtOp 𝕜 E F) (b : HilbertBasis ι 𝕜 E) :
    ⟪S, T⟫_𝕜 = ∑' i, ⟪S.toContinuousLinearMap (b i), T.toContinuousLinearMap (b i)⟫_𝕜 :=
  ContinuousLinearMap.hilbertSchmidtInner_eq_tsum S.isHilbertSchmidt T.isHilbertSchmidt b

/-- `HilbertSchmidtOp 𝕜 E F` is a Hilbert space over `𝕜`. -/
instance instInnerProductSpace : InnerProductSpace 𝕜 (HilbertSchmidtOp 𝕜 E F) where
  norm_sq_eq_re_inner S := by
    rw [norm_eq_hilbertSchmidtNorm, inner_def,
      PaperLib.ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm]
    simp [RCLike.re_ofReal_pow]
  conj_inner_symm S T := by
    obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
    rw [inner_eq_tsum S T b, inner_eq_tsum T S b]
    have hsum : HasSum (fun i ↦ ⟪T.toContinuousLinearMap (b i),
        S.toContinuousLinearMap (b i)⟫_𝕜)
        (∑' i, ⟪T.toContinuousLinearMap (b i), S.toContinuousLinearMap (b i)⟫_𝕜) :=
      (T.isHilbertSchmidt.summable_inner_apply S.isHilbertSchmidt b).hasSum
    have hconj := hsum.star
    simpa only [RCLike.star_def, inner_conj_symm] using hconj.tsum_eq.symm
  add_left S₁ S₂ T := by
    obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
    rw [inner_eq_tsum (S₁ + S₂) T b, inner_eq_tsum S₁ T b, inner_eq_tsum S₂ T b,
      ← (S₁.isHilbertSchmidt.summable_inner_apply T.isHilbertSchmidt b).tsum_add
        (S₂.isHilbertSchmidt.summable_inner_apply T.isHilbertSchmidt b)]
    exact tsum_congr fun i ↦ by
      simp [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add, inner_add_left]
  smul_left S T c := by
    obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
    rw [inner_eq_tsum (c • S) T b, inner_eq_tsum S T b, ← tsum_mul_left]
    exact tsum_congr fun i ↦ by
      simp [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, inner_smul_left]

/-- Rank-one operator `x ↦ ⟪u, x⟫ • v` as an element of `HilbertSchmidtOp 𝕜 E F`. -/
def rankOne (v : F) (u : E) : HilbertSchmidtOp 𝕜 E F :=
  mk' (T := InnerProductSpace.rankOne 𝕜 v u) <| by
    obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
    have hmem : InnerProductSpace.rankOne 𝕜 v u ∈
        ((TauCeti.OperatorIdealFamily.hilbertSchmidt.{u, v, w} 𝕜).operatorGauge
          E F).finiteSubmodule := by
      rw [← TauCeti.OperatorIdealFamily.schatten_two]
      exact TauCeti.OperatorIdealFamily.finiteSubmodule_schatten_le_of_le E F le_rfl one_le_two
        one_le_two <| by
          rw [TauCeti.OperatorIdealFamily.schatten_one]
          exact ContinuousLinearMap.rankOne_mem_traceClass v u
    exact (ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b).mpr <|
      (TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b).mp hmem

@[simp, grind =]
theorem toContinuousLinearMap_rankOne (v : F) (u : E) :
    (rankOne (𝕜 := 𝕜) v u).toContinuousLinearMap = InnerProductSpace.rankOne 𝕜 v u := by
  rw [rankOne, toContinuousLinearMap_mk']

@[grind =]
theorem rankOne_apply (v : F) (u x : E) :
    (rankOne (𝕜 := 𝕜) v u).toContinuousLinearMap x = ⟪u, x⟫_𝕜 • v := by
  simp [toContinuousLinearMap_rankOne, InnerProductSpace.rankOne_apply]

/-- Inner product of a rank-one operator `|v⟩⟨u|` against any Hilbert–Schmidt operator `T`:
`⟪|v⟩⟨u|, T⟫_HS = ⟪v, T u⟫`. -/
@[simp, grind =]
theorem inner_rankOne_left (v : F) (u : E) (T : HilbertSchmidtOp 𝕜 E F) :
    ⟪rankOne (𝕜 := 𝕜) v u, T⟫_𝕜 = ⟪v, T.toContinuousLinearMap u⟫_𝕜 := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [inner_eq_tsum _ T b]
  have h1 : ∀ i, ⟪(rankOne (𝕜 := 𝕜) v u).toContinuousLinearMap (b i),
      T.toContinuousLinearMap (b i)⟫_𝕜 =
      ⟪b i, u⟫_𝕜 * ⟪v, T.toContinuousLinearMap (b i)⟫_𝕜 := fun i ↦ by
    rw [rankOne_apply, inner_smul_left, inner_conj_symm]
  simp_rw [h1]
  have h2 : ∀ i, ⟪b i, u⟫_𝕜 * ⟪v, T.toContinuousLinearMap (b i)⟫_𝕜 =
      ⟪T.toContinuousLinearMap.adjoint v, b i⟫_𝕜 * ⟪b i, u⟫_𝕜 := fun i ↦ by
    rw [mul_comm, ContinuousLinearMap.adjoint_inner_left]
  simp_rw [h2]
  rw [b.tsum_inner_mul_inner (T.toContinuousLinearMap.adjoint v) u,
    ContinuousLinearMap.adjoint_inner_left]

/-- Inner product of any Hilbert–Schmidt operator `T` against a rank-one operator `|v⟩⟨u|`:
`⟪T, |v⟩⟨u|⟫_HS = ⟪T u, v⟫`. -/
@[simp, grind =]
theorem inner_rankOne_right (T : HilbertSchmidtOp 𝕜 E F) (v : F) (u : E) :
    ⟪T, rankOne (𝕜 := 𝕜) v u⟫_𝕜 = ⟪T.toContinuousLinearMap u, v⟫_𝕜 := by
  rw [← inner_conj_symm, inner_rankOne_left, inner_conj_symm]

/-- Inner product of two rank-one operators: `⟪|v₁⟩⟨u₁|, |v₂⟩⟨u₂|⟫ = ⟪u₂, u₁⟫ * ⟪v₁, v₂⟫`. -/
@[grind =]
theorem inner_rankOne_rankOne (v₁ v₂ : F) (u₁ u₂ : E) :
    ⟪rankOne (𝕜 := 𝕜) v₁ u₁, rankOne (𝕜 := 𝕜) v₂ u₂⟫_𝕜 = ⟪u₂, u₁⟫_𝕜 * ⟪v₁, v₂⟫_𝕜 := by
  rw [inner_rankOne_left, rankOne_apply, inner_smul_right]

/-- Norm of a rank-one operator in `HilbertSchmidtOp 𝕜 E F`: `‖|v⟩⟨u|‖_HS = ‖v‖ * ‖u‖`. -/
@[grind =]
theorem norm_rankOne (v : F) (u : E) :
    ‖rankOne (𝕜 := 𝕜) v u‖ = ‖v‖ * ‖u‖ := by
  have hsq : ‖rankOne (𝕜 := 𝕜) v u‖ ^ 2 = (‖v‖ * ‖u‖) ^ 2 := by
    have hre := norm_sq_eq_re_inner (𝕜 := 𝕜) (rankOne (𝕜 := 𝕜) v u)
    rw [inner_rankOne_rankOne, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hre
    rw [hre]
    norm_cast
    ring
  have h1 : 0 ≤ ‖rankOne (𝕜 := 𝕜) v u‖ := norm_nonneg _
  have h2 : 0 ≤ ‖v‖ * ‖u‖ := mul_nonneg (norm_nonneg v) (norm_nonneg u)
  nlinarith [sq_nonneg (‖rankOne (𝕜 := 𝕜) v u‖ - ‖v‖ * ‖u‖)]

/-- Matrix-unit rank-one operator `e_{ij} = |c i⟩⟨b j|` in `HilbertSchmidtOp 𝕜 E F`. -/
@[expose] def matrixUnit {ι κ : Type*} (c : HilbertBasis κ 𝕜 F) (b : HilbertBasis ι 𝕜 E)
    (i : κ) (j : ι) : HilbertSchmidtOp 𝕜 E F :=
  rankOne (c i) (b j)

@[simp, grind =]
theorem matrixUnit_apply {ι κ : Type*} (c : HilbertBasis κ 𝕜 F) (b : HilbertBasis ι 𝕜 E)
    (i : κ) (j : ι) (x : E) :
    (matrixUnit c b i j).toContinuousLinearMap x = ⟪b j, x⟫_𝕜 • c i :=
  rankOne_apply (c i) (b j) x

/-- The matrix units `{|c i⟩⟨b j|}` form an orthonormal family in `HilbertSchmidtOp 𝕜 E F`. -/
theorem orthonormal_matrixUnit {ι κ : Type*} (c : HilbertBasis κ 𝕜 F) (b : HilbertBasis ι 𝕜 E) :
    Orthonormal 𝕜 (fun p : κ × ι ↦ matrixUnit c b p.1 p.2) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  change ⟪rankOne (𝕜 := 𝕜) (c i₁) (b j₁), rankOne (𝕜 := 𝕜) (c i₂) (b j₂)⟫_𝕜 = _
  rw [inner_rankOne_rankOne, orthonormal_iff_ite.mp b.orthonormal j₂ j₁,
    orthonormal_iff_ite.mp c.orthonormal i₁ i₂]
  by_cases h : (i₁, j₁) = (i₂, j₂)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    simp
  · simp only [h, ↓reduceIte]
    by_cases hi : i₁ = i₂
    · have hj : j₂ ≠ j₁ := fun hjeq ↦ h (Prod.ext hi hjeq.symm)
      simp [hi, hj]
    · simp [hi]

/-- The orthonormal family of matrix units `{|c i⟩⟨b j|}` is a `HilbertBasis` of
`HilbertSchmidtOp 𝕜 E F`. -/
def matrixUnitHilbertBasis {ι κ : Type*} (c : HilbertBasis κ 𝕜 F) (b : HilbertBasis ι 𝕜 E) :
    HilbertBasis (κ × ι) 𝕜 (HilbertSchmidtOp 𝕜 E F) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_matrixUnit c b) <| by
    rw [Submodule.eq_bot_iff]
    intro T hT
    rw [Submodule.mem_orthogonal] at hT
    apply TauCeti.OperatorGauge.Carrier.ext
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hcoeff : ∀ i j, ⟪c i, T.toContinuousLinearMap (b j)⟫_𝕜 = 0 := fun i j ↦ by
      have h0 := hT (matrixUnit c b i j) (Submodule.subset_span ⟨(i, j), rfl⟩)
      simpa [matrixUnit] using h0
    have hTb : ∀ j, T.toContinuousLinearMap (b j) = 0 := fun j ↦ by
      apply c.repr.injective
      ext i
      simpa [c.repr_apply_apply] using hcoeff i j
    have hsum : HasSum (fun j ↦ ⟪b j, x⟫_𝕜 • T.toContinuousLinearMap (b j))
        (T.toContinuousLinearMap x) := by
      have h := (b.hasSum_repr x).map T.toContinuousLinearMap T.toContinuousLinearMap.continuous
      simpa [Function.comp_def, map_smul, b.repr_apply_apply] using h
    have hzero : HasSum (fun j ↦ ⟪b j, x⟫_𝕜 • T.toContinuousLinearMap (b j)) 0 := by
      simp [hTb]
    exact hsum.unique hzero

@[simp, grind =]
theorem matrixUnitHilbertBasis_apply {ι κ : Type*} (c : HilbertBasis κ 𝕜 F)
    (b : HilbertBasis ι 𝕜 E) (p : κ × ι) :
    matrixUnitHilbertBasis c b p = matrixUnit c b p.1 p.2 := by
  simp [matrixUnitHilbertBasis]

end HilbertStructure

/-! ### Banach $*$-Algebra Structure on `HilbertSchmidtOp 𝕜 H H` -/

section BanachStarAlgebra

variable {𝕜 : Type u} [RCLike 𝕜]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Composition of two Hilbert–Schmidt operators on `H` is Hilbert–Schmidt. -/
instance instMul : Mul (HilbertSchmidtOp 𝕜 H H) where
  mul S T :=
    ⟨S.toContinuousLinearMap ∘L T.toContinuousLinearMap,
      TauCeti.OperatorIdealFamily.comp_left_mem_finiteSubmodule S.toContinuousLinearMap
        T.mem_finiteSubmodule⟩

@[simp, grind =]
theorem toContinuousLinearMap_mul (S T : HilbertSchmidtOp 𝕜 H H) :
    (S * T).toContinuousLinearMap = S.toContinuousLinearMap ∘L T.toContinuousLinearMap := rfl

/-- Adjoint involution on `HilbertSchmidtOp 𝕜 H H`. -/
instance instStar : Star (HilbertSchmidtOp 𝕜 H H) where
  star S :=
    ⟨S.toContinuousLinearMap.adjoint, by
      have hmem := S.mem_finiteSubmodule
      rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply] at hmem ⊢
      rw [TauCeti.OperatorIdealFamily.gauge_adjoint
        (TauCeti.OperatorIdealFamily.hilbertSchmidt.{u, v, v} 𝕜) S.toContinuousLinearMap]
      exact hmem⟩

@[simp, grind =]
theorem toContinuousLinearMap_star (S : HilbertSchmidtOp 𝕜 H H) :
    (star S).toContinuousLinearMap = S.toContinuousLinearMap.adjoint := rfl

instance instNonUnitalRing : NonUnitalRing (HilbertSchmidtOp 𝕜 H H) where
  mul_assoc _ _ _ := TauCeti.OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_assoc _ _ _)
  left_distrib _ _ _ := TauCeti.OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_add _ _ _)
  right_distrib _ _ _ := TauCeti.OperatorGauge.Carrier.ext (ContinuousLinearMap.add_comp _ _ _)
  zero_mul _ := TauCeti.OperatorGauge.Carrier.ext (ContinuousLinearMap.zero_comp _)
  mul_zero _ := TauCeti.OperatorGauge.Carrier.ext (ContinuousLinearMap.comp_zero _)

instance instIsScalarTower :
    IsScalarTower 𝕜 (HilbertSchmidtOp 𝕜 H H) (HilbertSchmidtOp 𝕜 H H) where
  smul_assoc _ _ _ := TauCeti.OperatorGauge.Carrier.ext (ContinuousLinearMap.smul_comp _ _ _)

instance instSMulCommClass :
    SMulCommClass 𝕜 (HilbertSchmidtOp 𝕜 H H) (HilbertSchmidtOp 𝕜 H H) where
  smul_comm c S T := TauCeti.OperatorGauge.Carrier.ext <| by
    change c • (S * T).toContinuousLinearMap = (S * (c • T)).toContinuousLinearMap
    rw [toContinuousLinearMap_mul, toContinuousLinearMap_mul,
      TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, ContinuousLinearMap.comp_smul]

/-- Submultiplicativity of the Hilbert–Schmidt norm: `‖S * T‖ ≤ ‖S‖ * ‖T‖`. -/
theorem norm_mul_le (S T : HilbertSchmidtOp 𝕜 H H) : ‖S * T‖ ≤ ‖S‖ * ‖T‖ := by
  let b := (exists_hilbertBasis 𝕜 H).choose_spec.choose
  have hop : ‖S.toContinuousLinearMap‖ ≤ ‖S‖ := by
    rw [norm_eq_hilbertSchmidtNorm]
    exact ContinuousLinearMap.norm_le_hilbertSchmidtNorm S.toContinuousLinearMap b
      (S.isHilbertSchmidt.hilbertSchmidtEnergy_ne_top b)
  have hcomp :
      ((TauCeti.OperatorIdealFamily.hilbertSchmidt.{u, v, v} 𝕜).gauge
        (S.toContinuousLinearMap ∘L T.toContinuousLinearMap)) ≤
      ‖S.toContinuousLinearMap‖ₑ *
        (TauCeti.OperatorIdealFamily.hilbertSchmidt.{u, v, v} 𝕜).gauge T.toContinuousLinearMap :=
    (TauCeti.OperatorIdealFamily.hilbertSchmidt.{u, v, v} 𝕜).gauge_comp_left_le
      S.toContinuousLinearMap T.toContinuousLinearMap
  have hfin : (TauCeti.OperatorIdealFamily.hilbertSchmidt.{u, v, v} 𝕜).gauge
      T.toContinuousLinearMap ≠ ∞ := by
    have hlt := TauCeti.OperatorGauge.mem_finiteSubmodule.mp T.mem_finiteSubmodule
    rw [TauCeti.OperatorIdealFamily.operatorGauge_apply] at hlt
    exact ne_of_lt hlt
  calc
    ‖S * T‖ = ((TauCeti.OperatorIdealFamily.hilbertSchmidt.{u, v, v} 𝕜).gauge
        (S.toContinuousLinearMap ∘L T.toContinuousLinearMap)).toReal := by
      rw [TauCeti.OperatorGauge.Carrier.norm_def, TauCeti.OperatorIdealFamily.operatorGauge_apply,
        toContinuousLinearMap_mul]
    _ ≤ (‖S.toContinuousLinearMap‖ₑ *
        (TauCeti.OperatorIdealFamily.hilbertSchmidt.{u, v, v} 𝕜).gauge
          T.toContinuousLinearMap).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top hfin) hcomp
    _ = ‖S.toContinuousLinearMap‖ * ‖T‖ := by
      rw [ENNReal.toReal_mul, toReal_eNorm, TauCeti.OperatorGauge.Carrier.norm_def,
        TauCeti.OperatorIdealFamily.operatorGauge_apply]
    _ ≤ ‖S‖ * ‖T‖ := by gcongr

instance instNonUnitalNormedRing : NonUnitalNormedRing (HilbertSchmidtOp 𝕜 H H) where
  dist_eq x y := by rw [dist_eq_norm_sub, norm_sub_rev, sub_eq_add_neg, add_comm]
  norm_mul_le := norm_mul_le

instance instStarRing : StarRing (HilbertSchmidtOp 𝕜 H H) where
  star_involutive _ := TauCeti.OperatorGauge.Carrier.ext (ContinuousLinearMap.adjoint_adjoint _)
  star_mul _ _ := TauCeti.OperatorGauge.Carrier.ext (ContinuousLinearMap.adjoint_comp _ _)
  star_add _ _ := TauCeti.OperatorGauge.Carrier.ext (map_add _ _ _)

instance instStarModule : StarModule 𝕜 (HilbertSchmidtOp 𝕜 H H) where
  star_smul _ _ := TauCeti.OperatorGauge.Carrier.ext (map_smulₛₗ _ _ _)

theorem norm_star (S : HilbertSchmidtOp 𝕜 H H) : ‖star S‖ = ‖S‖ := by
  rw [norm_eq_hilbertSchmidtNorm, norm_eq_hilbertSchmidtNorm, toContinuousLinearMap_star,
    ContinuousLinearMap.hilbertSchmidtNorm_adjoint]

/-- Adjoint identity for the Hilbert–Schmidt inner product: `⟪X, Y * Z⟫ = ⟪star Y * X, Z⟫`. -/
theorem inner_mul_right (X Y Z : HilbertSchmidtOp 𝕜 H H) :
    ⟪X, Y * Z⟫_𝕜 = ⟪star Y * X, Z⟫_𝕜 := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 H
  rw [inner_eq_tsum X (Y * Z) b, inner_eq_tsum (star Y * X) Z b]
  exact tsum_congr fun i ↦ by
    simp [toContinuousLinearMap_mul, toContinuousLinearMap_star,
      ContinuousLinearMap.adjoint_inner_left]

/-- Adjoint identity on the right: `⟪X, Z * Y⟫ = ⟪X * star Y, Z⟫`. -/
theorem inner_mul_left (X Y Z : HilbertSchmidtOp 𝕜 H H) :
    ⟪X, Z * Y⟫_𝕜 = ⟪X * star Y, Z⟫_𝕜 := by
  have h1 : ⟪X, Z * Y⟫_𝕜 =
      (X.toContinuousLinearMap.adjoint ∘L (Z * Y).toContinuousLinearMap).operatorTrace := by
    rw [inner_def]
    exact (ContinuousLinearMap.operatorTrace_adjoint_comp X.toContinuousLinearMap
      (Z * Y).toContinuousLinearMap).symm
  have h2 : ⟪X * star Y, Z⟫_𝕜 =
      ((X * star Y).toContinuousLinearMap.adjoint ∘L Z.toContinuousLinearMap).operatorTrace := by
    rw [inner_def]
    exact (ContinuousLinearMap.operatorTrace_adjoint_comp (X * star Y).toContinuousLinearMap
      Z.toContinuousLinearMap).symm
  rw [h1, h2]
  have hL : X.toContinuousLinearMap.adjoint ∘L (Z * Y).toContinuousLinearMap =
      (star X * Z).toContinuousLinearMap ∘L Y.toContinuousLinearMap := by
    simp only [toContinuousLinearMap_mul, toContinuousLinearMap_star,
      ContinuousLinearMap.comp_assoc]
  have hR : (X * star Y).toContinuousLinearMap.adjoint ∘L Z.toContinuousLinearMap =
      Y.toContinuousLinearMap ∘L (star X * Z).toContinuousLinearMap := by
    simp only [toContinuousLinearMap_mul, toContinuousLinearMap_star,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.comp_assoc]
  rw [hL, hR]
  exact ContinuousLinearMap.IsHilbertSchmidt.operatorTrace_comp_comm
    (star X * Z).isHilbertSchmidt Y.isHilbertSchmidt

/-- Matrix-unit multiplication relation: `e_{ij} * e_{kl} = δ_{j,k} e_{il}`. -/
@[simp, grind =]
theorem matrixUnit_mul {ι : Type*} [DecidableEq ι] (b : HilbertBasis ι 𝕜 H) (i j k l : ι) :
    matrixUnit b b i j * matrixUnit b b k l = if j = k then matrixUnit b b i l else 0 := by
  apply TauCeti.OperatorGauge.Carrier.ext
  ext x
  simp only [toContinuousLinearMap_mul, comp_apply, matrixUnit_apply, inner_smul_right]
  have horth : ⟪b j, b k⟫_𝕜 = if j = k then 1 else 0 := orthonormal_iff_ite.mp b.orthonormal j k
  rw [horth]
  split_ifs with h
  · simp
  · simp

/-- Matrix-unit adjoint relation: `star e_{ij} = e_{ji}`. -/
@[simp, grind =]
theorem matrixUnit_star {ι : Type*} (b : HilbertBasis ι 𝕜 H) (i j : ι) :
    star (matrixUnit b b i j) = matrixUnit b b j i := by
  apply TauCeti.OperatorGauge.Carrier.ext
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left 𝕜 fun y ↦ ?_
  rw [toContinuousLinearMap_star, ContinuousLinearMap.adjoint_inner_right,
    matrixUnit_apply, matrixUnit_apply, inner_smul_left, inner_smul_right,
    inner_conj_symm y (b j), mul_comm]

end BanachStarAlgebra

end HilbertSchmidtOp

/-! ### Conjugate Normed Space $\overline{V}$ -/

section ConjSpaceDef

/-- The **conjugate normed vector space** $\overline{V}$ of a normed `𝕜`-vector space `V`,
having the same underlying additive group and norm as `V` but conjugated scalar multiplication
`c • ⟨v⟩ = ⟨(conj c) • v⟩`. -/
@[ext]
structure ConjSpace (𝕜 : Type u) (V : Type v) where
  /-- The underlying vector in `V`. -/
  ofConj : V

end ConjSpaceDef

namespace ConjSpace

section Basic

variable {𝕜 : Type u} {V : Type v}

theorem ofConj_injective : Function.Injective (ofConj : ConjSpace 𝕜 V → V) :=
  fun _ _ ↦ ConjSpace.ext

instance instZero [Zero V] : Zero (ConjSpace 𝕜 V) := ⟨⟨0⟩⟩

instance instAdd [Add V] : Add (ConjSpace 𝕜 V) :=
  ⟨fun x y ↦ ⟨x.ofConj + y.ofConj⟩⟩

instance instNeg [Neg V] : Neg (ConjSpace 𝕜 V) := ⟨fun x ↦ ⟨-x.ofConj⟩⟩

instance instSub [Sub V] : Sub (ConjSpace 𝕜 V) :=
  ⟨fun x y ↦ ⟨x.ofConj - y.ofConj⟩⟩

instance instNSMul [SMul ℕ V] : SMul ℕ (ConjSpace 𝕜 V) :=
  ⟨fun n x ↦ ⟨n • x.ofConj⟩⟩

instance instZSMul [SMul ℤ V] : SMul ℤ (ConjSpace 𝕜 V) :=
  ⟨fun n x ↦ ⟨n • x.ofConj⟩⟩

@[simp, grind =] theorem ofConj_zero [Zero V] : (0 : ConjSpace 𝕜 V).ofConj = 0 := rfl

@[simp, grind =] theorem ofConj_add [Add V] (x y : ConjSpace 𝕜 V) :
    (x + y).ofConj = x.ofConj + y.ofConj := rfl

@[simp, grind =] theorem ofConj_neg [Neg V] (x : ConjSpace 𝕜 V) : (-x).ofConj = -x.ofConj := rfl

@[simp, grind =] theorem ofConj_sub [Sub V] (x y : ConjSpace 𝕜 V) :
    (x - y).ofConj = x.ofConj - y.ofConj := rfl

@[simp, grind =] theorem ofConj_nsmul [SMul ℕ V] (n : ℕ) (x : ConjSpace 𝕜 V) :
    (n • x).ofConj = n • x.ofConj := rfl

@[simp, grind =] theorem ofConj_zsmul [SMul ℤ V] (n : ℤ) (x : ConjSpace 𝕜 V) :
    (n • x).ofConj = n • x.ofConj := rfl

end Basic

section NormedGroup

variable {𝕜 : Type u} {V : Type v} [NormedAddCommGroup V]

instance instAddCommGroup : AddCommGroup (ConjSpace 𝕜 V) :=
  ofConj_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The norm on `ConjSpace 𝕜 V` as an `AddGroupNorm`. -/
@[expose] def addGroupNorm : AddGroupNorm (ConjSpace 𝕜 V) where
  toFun x := ‖x.ofConj‖
  map_zero' := by simp
  add_le' x y := norm_add_le x.ofConj y.ofConj
  neg' x := norm_neg x.ofConj
  eq_zero_of_map_eq_zero' x hx := ConjSpace.ext <| by
    rw [ofConj_zero]
    exact norm_eq_zero.mp hx

instance instNormedAddCommGroup : NormedAddCommGroup (ConjSpace 𝕜 V) :=
  addGroupNorm.toNormedAddCommGroup

@[simp, grind =] theorem norm_eq (x : ConjSpace 𝕜 V) : ‖x‖ = ‖x.ofConj‖ := rfl

end NormedGroup

section Normed

variable {𝕜 : Type u} [RCLike 𝕜] {V : Type v} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Conjugated scalar multiplication on `ConjSpace 𝕜 V`. -/
instance instSMulConj : SMul 𝕜 (ConjSpace 𝕜 V) :=
  ⟨fun c x ↦ ⟨(starRingEnd 𝕜 c) • x.ofConj⟩⟩

@[simp, grind =] theorem ofConj_smul (c : 𝕜) (x : ConjSpace 𝕜 V) :
    (c • x).ofConj = (starRingEnd 𝕜 c) • x.ofConj := rfl

instance instModule : Module 𝕜 (ConjSpace 𝕜 V) where
  one_smul x := ConjSpace.ext (by simp)
  mul_smul a b x := ConjSpace.ext (by simp [mul_smul])
  smul_zero a := ConjSpace.ext (by simp)
  smul_add a x y := ConjSpace.ext (by simp)
  add_smul a b x := ConjSpace.ext (by simp [add_smul])
  zero_smul x := ConjSpace.ext (by simp)

instance instNormedSpace : NormedSpace 𝕜 (ConjSpace 𝕜 V) where
  norm_smul_le c x := by
    rw [norm_eq, norm_eq, ofConj_smul, norm_smul, RCLike.norm_conj]

variable (𝕜 V) in
/-- Canonical conjugate-linear isometric equivalence `V ≃ₗᵢ⋆[𝕜] ConjSpace 𝕜 V`. -/
@[expose] def toConjEquiv : V ≃ₗᵢ⋆[𝕜] ConjSpace 𝕜 V where
  toFun := ConjSpace.mk
  invFun := ConjSpace.ofConj
  map_add' _ _ := rfl
  map_smul' c x := ConjSpace.ext (by simp)
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

@[simp, grind =] theorem toConjEquiv_apply (v : V) : toConjEquiv 𝕜 V v = ⟨v⟩ := rfl

@[simp, grind =] theorem toConjEquiv_symm_apply (x : ConjSpace 𝕜 V) :
    (toConjEquiv 𝕜 V).symm x = x.ofConj := rfl

instance instCompleteSpace [CompleteSpace V] : CompleteSpace (ConjSpace 𝕜 V) :=
  (completeSpace_congr (e := (toConjEquiv 𝕜 V).toEquiv)
    (toConjEquiv 𝕜 V).isometry.isUniformEmbedding).mp inferInstance

end Normed

end ConjSpace

/-! ### Metric Approximation Property of Hilbert Spaces and Projective–Trace-Class Duality -/

section ProjectiveTraceClass

variable {𝕜 : Type u} [RCLike 𝕜]

/-- Every complete Hilbert space over `ℝ` or `ℂ` has the metric approximation property. -/
theorem hasMetricApproximationProperty_hilbertSpace
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    TauCeti.HasMetricApproximationProperty 𝕜 H := by
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis 𝕜 H
  exact (b.repr.hasMetricApproximationProperty_iff).mpr
    (TauCeti.hasMetricApproximationProperty_lp (ι := ι) (𝕜 := 𝕜) (p := 2) ENNReal.ofNat_ne_top)

/-- Every complete Hilbert space over `ℝ` or `ℂ` has the approximation property. -/
theorem hasApproximationProperty_hilbertSpace
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    TauCeti.HasApproximationProperty 𝕜 H :=
  (hasMetricApproximationProperty_hilbertSpace (𝕜 := 𝕜) H).hasBoundedApproximationProperty
    |>.hasApproximationProperty

variable (𝕜) in
/-- **Canonical `𝕜`-linear isometric equivalence**
`H₁* ⊗̂π H₂ ≃ₗᵢ[𝕜] S₁(H₁, H₂)` for complete Hilbert spaces `H₁, H₂` over `ℝ` or `ℂ`, sending
`f ⊗ₜ y` to the rank-one operator `x ↦ f x • y`. -/
def projectiveTensorDualEquivTraceClass
    (H₁ : Type v) [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    (H₂ : Type w) [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] :
    TauCeti.CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 H₁) H₂ ≃ₗᵢ[𝕜] TraceClassOp 𝕜 H₁ H₂ := by
  have hinj : Function.Injective
      (TauCeti.CompletedProjectiveTensor.toContinuousLinearMap 𝕜 H₁ H₂) :=
    TauCeti.CompletedProjectiveTensor.injective_toContinuousLinearMap_of_hasApproximationProperty
      (hasApproximationProperty_hilbertSpace (𝕜 := 𝕜) H₂)
  have hker : (TauCeti.CompletedProjectiveTensor.toContinuousLinearMap 𝕜 H₁ H₂).ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr hinj
  let qEquiv : TauCeti.CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 H₁) H₂ ≃ₗᵢ[𝕜]
      (TauCeti.CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 H₁) H₂ ⧸
        (TauCeti.CompletedProjectiveTensor.toContinuousLinearMap 𝕜 H₁ H₂).ker) :=
    { toLinearEquiv := (Submodule.quotEquivOfEqBot _ hker).symm
      norm_map' u := by
        have h1 : ‖Submodule.Quotient.mk (p :=
            (TauCeti.CompletedProjectiveTensor.toContinuousLinearMap 𝕜 H₁ H₂).ker) u‖ = ‖u‖ := by
          refine le_antisymm (Submodule.Quotient.norm_mk_le _ u) ?_
          change ‖u‖ ≤ ‖(u : TauCeti.CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 H₁) H₂ ⧸
            (TauCeti.CompletedProjectiveTensor.toContinuousLinearMap 𝕜 H₁ H₂).ker.toAddSubgroup)‖
          rw [QuotientAddGroup.norm_mk]
          have hset : (((TauCeti.CompletedProjectiveTensor.toContinuousLinearMap 𝕜
              H₁ H₂).ker.toAddSubgroup) :
                Set (TauCeti.CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 H₁) H₂)) = {0} := by
            ext x
            change x ∈ (TauCeti.CompletedProjectiveTensor.toContinuousLinearMap 𝕜 H₁ H₂).ker ↔
              x = 0
            rw [hker, Submodule.mem_bot]
          rw [hset, Metric.infDist_singleton, dist_zero_right]
        simpa [Submodule.quotEquivOfEqBot] using h1 }
  exact (qEquiv.trans (TauCeti.NuclearOperator.quotKerEquiv 𝕜 H₁ H₂)).trans
    (TauCeti.NuclearOperator.traceClassEquiv 𝕜 H₁ H₂)

@[simp, grind =]
theorem toContinuousLinearMap_projectiveTensorDualEquivTraceClass
    {H₁ : Type v} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    {H₂ : Type w} [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (u : TauCeti.CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 H₁) H₂) :
    (projectiveTensorDualEquivTraceClass 𝕜 H₁ H₂ u).toContinuousLinearMap =
      TauCeti.CompletedProjectiveTensor.toContinuousLinearMap 𝕜 H₁ H₂ u := by
  simp [projectiveTensorDualEquivTraceClass, Submodule.quotEquivOfEqBot]

@[grind =]
theorem projectiveTensorDualEquivTraceClass_coe_tmul
    {H₁ : Type v} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    {H₂ : Type w} [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (f : StrongDual 𝕜 H₁) (y : H₂) (x : H₁) :
    (projectiveTensorDualEquivTraceClass 𝕜 H₁ H₂
      ((⟨f ⊗ₜ y⟩ : TauCeti.ProjectiveTensor 𝕜 (StrongDual 𝕜 H₁) H₂) :
        TauCeti.CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 H₁) H₂)).toContinuousLinearMap x =
      f x • y := by
  simp [toContinuousLinearMap_projectiveTensorDualEquivTraceClass]

private def conjTensorBilin
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    (e₁ : E ≃ₗᵢ⋆[𝕜] E') (e₂ : F ≃ₗᵢ⋆[𝕜] F') :
    E →L[𝕜] F →L[𝕜] ConjSpace 𝕜 (TauCeti.CompletedProjectiveTensor 𝕜 E' F') :=
  LinearMap.mkContinuous
    { toFun x :=
        LinearMap.mkContinuous
          { toFun y :=
              ⟨((⟨e₁ x ⊗ₜ e₂ y⟩ : TauCeti.ProjectiveTensor 𝕜 E' F') :
                TauCeti.CompletedProjectiveTensor 𝕜 E' F')⟩
            map_add' y₁ y₂ := ConjSpace.ext <| by
              simp [map_add, TensorProduct.tmul_add, TauCeti.ProjectiveTensor.mk_add,
                Completion.coe_add]
            map_smul' c y := ConjSpace.ext <| by
              simp only [RingHom.id_apply, ConjSpace.ofConj_smul, map_smulₛₗ,
                TensorProduct.tmul_smul, TauCeti.ProjectiveTensor.mk_smul, Completion.coe_smul] }
          ‖x‖ fun y ↦ by
            rw [ConjSpace.norm_eq]
            calc
              ‖((⟨e₁ x ⊗ₜ e₂ y⟩ : TauCeti.ProjectiveTensor 𝕜 E' F') :
                  TauCeti.CompletedProjectiveTensor 𝕜 E' F')‖
                  ≤ ‖e₁ x‖ * ‖e₂ y‖ := TauCeti.CompletedProjectiveTensor.norm_coe_tmul_le _ _
              _ = ‖x‖ * ‖y‖ := by rw [e₁.norm_map, e₂.norm_map]
      map_add' x₁ x₂ := by
        ext y
        simp [map_add, TensorProduct.add_tmul, TauCeti.ProjectiveTensor.mk_add,
          Completion.coe_add]
      map_smul' c x := by
        ext y
        change ((⟨e₁ (c • x) ⊗ₜ e₂ y⟩ : TauCeti.ProjectiveTensor 𝕜 E' F') :
            TauCeti.CompletedProjectiveTensor 𝕜 E' F') =
          (starRingEnd 𝕜 c) • ((⟨e₁ x ⊗ₜ e₂ y⟩ : TauCeti.ProjectiveTensor 𝕜 E' F') :
            TauCeti.CompletedProjectiveTensor 𝕜 E' F')
        rw [map_smulₛₗ, ← TensorProduct.smul_tmul', TauCeti.ProjectiveTensor.mk_smul,
          Completion.coe_smul] }
    1 fun x ↦ by
      rw [one_mul]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg x) fun y ↦ by
        rw [ConjSpace.norm_eq]
        calc
          ‖((⟨e₁ x ⊗ₜ e₂ y⟩ : TauCeti.ProjectiveTensor 𝕜 E' F') :
              TauCeti.CompletedProjectiveTensor 𝕜 E' F')‖
              ≤ ‖e₁ x‖ * ‖e₂ y‖ := TauCeti.CompletedProjectiveTensor.norm_coe_tmul_le _ _
          _ = ‖x‖ * ‖y‖ := by rw [e₁.norm_map, e₂.norm_map]

private theorem conjTensorBilin_apply_tmul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    (e₁ : E ≃ₗᵢ⋆[𝕜] E') (e₂ : F ≃ₗᵢ⋆[𝕜] F') (x : E) (y : F) :
    (conjTensorBilin e₁ e₂ x y).ofConj =
      ((⟨e₁ x ⊗ₜ e₂ y⟩ : TauCeti.ProjectiveTensor 𝕜 E' F') :
        TauCeti.CompletedProjectiveTensor 𝕜 E' F') := rfl

/-- Canonical conjugate-linear isometric equivalence between `E ⊗̂π F` and `E' ⊗̂π F'` induced by
conjugate-linear isometric equivalences `e₁ : E ≃ₗᵢ⋆[𝕜] E'` and `e₂ : F ≃ₗᵢ⋆[𝕜] F'`. -/
def completedProjectiveTensorConjEquiv
    {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    (e₁ : E ≃ₗᵢ⋆[𝕜] E') (e₂ : F ≃ₗᵢ⋆[𝕜] F') :
    TauCeti.CompletedProjectiveTensor 𝕜 E F ≃ₗᵢ⋆[𝕜] TauCeti.CompletedProjectiveTensor 𝕜 E' F' := by
  let fwdBilin := conjTensorBilin e₁ e₂
  let invBilin := conjTensorBilin e₁.symm e₂.symm
  let fwdL : TauCeti.CompletedProjectiveTensor 𝕜 E F →L[𝕜]
      ConjSpace 𝕜 (TauCeti.CompletedProjectiveTensor 𝕜 E' F') :=
    TauCeti.CompletedProjectiveTensor.liftIsometry 𝕜 E F _ fwdBilin
  let invL : TauCeti.CompletedProjectiveTensor 𝕜 E' F' →L[𝕜]
      ConjSpace 𝕜 (TauCeti.CompletedProjectiveTensor 𝕜 E F) :=
    TauCeti.CompletedProjectiveTensor.liftIsometry 𝕜 E' F' _ invBilin
  have hfwd_norm : ∀ u, ‖(fwdL u).ofConj‖ ≤ ‖u‖ := fun u ↦ by
    have hnorm : ‖fwdL‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    simpa [ConjSpace.norm_eq] using fwdL.le_of_opNorm_le hnorm u
  have hinv_norm : ∀ v, ‖(invL v).ofConj‖ ≤ ‖v‖ := fun v ↦ by
    have hnorm : ‖invL‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map]
      exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    simpa [ConjSpace.norm_eq] using invL.le_of_opNorm_le hnorm v
  have hfwd_tmul (x : E) (y : F) :
      (fwdL ((⟨x ⊗ₜ y⟩ : TauCeti.ProjectiveTensor 𝕜 E F) :
        TauCeti.CompletedProjectiveTensor 𝕜 E F)).ofConj =
        ((⟨e₁ x ⊗ₜ e₂ y⟩ : TauCeti.ProjectiveTensor 𝕜 E' F') :
          TauCeti.CompletedProjectiveTensor 𝕜 E' F') := by
    simp [fwdL, fwdBilin, TauCeti.ProjectiveTensor.liftIsometry_apply_tmul,
      conjTensorBilin_apply_tmul]
  have hinv_tmul (x : E') (y : F') :
      (invL ((⟨x ⊗ₜ y⟩ : TauCeti.ProjectiveTensor 𝕜 E' F') :
        TauCeti.CompletedProjectiveTensor 𝕜 E' F')).ofConj =
        ((⟨e₁.symm x ⊗ₜ e₂.symm y⟩ : TauCeti.ProjectiveTensor 𝕜 E F) :
          TauCeti.CompletedProjectiveTensor 𝕜 E F) := by
    simp [invL, invBilin, TauCeti.ProjectiveTensor.liftIsometry_apply_tmul,
      conjTensorBilin_apply_tmul]
  let fwdSL : TauCeti.CompletedProjectiveTensor 𝕜 E F →L⋆[𝕜]
      TauCeti.CompletedProjectiveTensor 𝕜 E' F' :=
    ((ConjSpace.toConjEquiv 𝕜 _).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp fwdL
  let invSL : TauCeti.CompletedProjectiveTensor 𝕜 E' F' →L⋆[𝕜]
      TauCeti.CompletedProjectiveTensor 𝕜 E F :=
    ((ConjSpace.toConjEquiv 𝕜 _).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp invL
  have hleft : invSL.comp fwdSL = ContinuousLinearMap.id 𝕜 _ := by
    refine TauCeti.CompletedProjectiveTensor.continuousLinearMap_ext fun x y ↦ ?_
    change (invL (fwdL _).ofConj).ofConj = _
    rw [hfwd_tmul, hinv_tmul, e₁.symm_apply_apply, e₂.symm_apply_apply]
    rfl
  have hright : fwdSL.comp invSL = ContinuousLinearMap.id 𝕜 _ := by
    refine TauCeti.CompletedProjectiveTensor.continuousLinearMap_ext fun x y ↦ ?_
    change (fwdL (invL _).ofConj).ofConj = _
    rw [hinv_tmul, hfwd_tmul, e₁.apply_symm_apply, e₂.apply_symm_apply]
    rfl
  exact
    { toFun := fwdSL
      invFun := invSL
      map_add' := map_add fwdSL
      map_smul' := map_smulₛₗ fwdSL
      left_inv u := by simpa using congr($hleft u)
      right_inv v := by simpa using congr($hright v)
      norm_map' u := le_antisymm (hfwd_norm u) <| by
        have h1 := hinv_norm (fwdSL u)
        have h2 : (invL (fwdSL u)).ofConj = u := by
          change invSL (fwdSL u) = u
          simpa using congr($hleft u)
        rwa [h2] at h1 }

@[simp, grind =]
theorem completedProjectiveTensorConjEquiv_coe_tmul
    {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    (e₁ : E ≃ₗᵢ⋆[𝕜] E') (e₂ : F ≃ₗᵢ⋆[𝕜] F') (x : E) (y : F) :
    completedProjectiveTensorConjEquiv e₁ e₂
      ((⟨x ⊗ₜ y⟩ : TauCeti.ProjectiveTensor 𝕜 E F) : TauCeti.CompletedProjectiveTensor 𝕜 E F) =
      ((⟨e₁ x ⊗ₜ e₂ y⟩ : TauCeti.ProjectiveTensor 𝕜 E' F') :
        TauCeti.CompletedProjectiveTensor 𝕜 E' F') := by
  simp [completedProjectiveTensorConjEquiv, TauCeti.ProjectiveTensor.liftIsometry_apply_tmul,
    conjTensorBilin_apply_tmul]

variable (𝕜) in
/-- **Conjugate-linear isometric equivalence**
`H₁ ⊗̂π H₂ ≃ₗᵢ⋆[𝕜] S₁(H₁, HilbertDual 𝕜 H₂)`, sending a pure tensor `x ⊗ₜ y` to the rank-one
trace-class operator `z ↦ ⟪x, z⟫ • (HilbertDual.toDualEquiv y)`, so that
`(θ (x ⊗ₜ y) z).toStrongDual w = ⟪x, z⟫ * ⟪y, w⟫`. -/
def projectiveTensorConjEquivTraceClassDual
    (H₁ : Type v) [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    (H₂ : Type w) [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂] :
    TauCeti.CompletedProjectiveTensor 𝕜 H₁ H₂ ≃ₗᵢ⋆[𝕜]
      TraceClassOp 𝕜 H₁ (ContinuousLinearMap.HilbertDual 𝕜 H₂) :=
  (completedProjectiveTensorConjEquiv
      (InnerProductSpace.toDual 𝕜 H₁)
      (ContinuousLinearMap.HilbertDual.toDualEquiv 𝕜 H₂)).trans
    (projectiveTensorDualEquivTraceClass 𝕜 H₁ (ContinuousLinearMap.HilbertDual 𝕜 H₂))

@[simp, grind =]
theorem projectiveTensorConjEquivTraceClassDual_coe_tmul_apply
    {H₁ : Type v} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    {H₂ : Type w} [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    (x z : H₁) (y w : H₂) :
    ((projectiveTensorConjEquivTraceClassDual 𝕜 H₁ H₂
      ((⟨x ⊗ₜ y⟩ : TauCeti.ProjectiveTensor 𝕜 H₁ H₂) :
        TauCeti.CompletedProjectiveTensor 𝕜 H₁ H₂)).toContinuousLinearMap z).toStrongDual w =
      ⟪x, z⟫_𝕜 * ⟪y, w⟫_𝕜 := by
  simp [projectiveTensorConjEquivTraceClassDual]

end ProjectiveTraceClass

end PaperLib.OperatorIdeal
