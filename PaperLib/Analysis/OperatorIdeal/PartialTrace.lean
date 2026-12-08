module

public import PaperLib.Analysis.OperatorIdeal.MultilinearHilbertSchmidt
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Partial Trace, Hilbert–Schmidt Bipartite Representation, and Reduced Density Bounds

This module develops the basis-independent partial trace and Hilbert–Schmidt representation of
bipartite states on the completed Hilbert tensor product
`UniformSpace.Completion (TensorProduct 𝕜 H₁ H₂)` of complete inner product spaces `H₁` and `H₂`
over `𝕜` (`[RCLike 𝕜]`, covering both `ℝ` and `ℂ`), together with trace-norm perturbation estimates
for reduced density operators and exact trace-norm evaluation for positive trace-class operators.

## Main declarations

- `ContinuousLinearMap.nuclearENorm_eq_ofReal_re_operatorTrace_of_isPositive`: for any positive
  trace-class endomorphism `T : H →L[𝕜] H`,
  `T.nuclearENorm = ENNReal.ofReal (RCLike.re T.operatorTrace)`.
- `ContinuousLinearMap.nuclearENorm_sub_rankOne_le_of_decomp`: abstract reduced one-body density
  trace-norm estimate for operators decomposed as
  `γ = |φ⟩⟨φ| + |φ⟩⟨w| + |w⟩⟨φ| + γ_rem` with `γ_rem` positive and trace-class.
- `ContinuousLinearMap.HilbertDual`, `ContinuousLinearMap.HilbertDual.toDualEquiv`: canonical
  Hilbert-space structure on the continuous dual `StrongDual 𝕜 H` obtained via the conjugate-linear
  Riesz isometry, used to realize bipartite states as Hilbert–Schmidt operators.
- `ContinuousLinearMap.bipartiteToHS`: canonical `𝕜`-linear isometry mapping a bipartite state
  `Ψ ∈ UniformSpace.Completion (TensorProduct 𝕜 H₁ H₂)` to a Hilbert–Schmidt operator
  `K_Ψ : HilbertDual 𝕜 H₂ →L[𝕜] H₁` satisfying `K_{u ⊗ v}(f) = f(v) • u`,
  `(bipartiteToHS Ψ).IsHilbertSchmidt`, and `(bipartiteToHS Ψ).hilbertSchmidtNorm = ‖Ψ‖`.
- `ContinuousLinearMap.partialTraceSnd`, `ContinuousLinearMap.partialTraceFst`: partial traces
  `Tr_{H₂}(|Ψ⟩⟨Φ|) : H₁ →L[𝕜] H₁` and `Tr_{H₁}(|Ψ⟩⟨Φ|) : H₂ →L[𝕜] H₂` constructed via
  `K_Ψ ∘L K_Φ†`, with exact pure-tensor formulas, trace-class membership, trace-norm bound
  `nuclearENorm (partialTraceSnd Ψ Φ) ≤ ENNReal.ofReal (‖Ψ‖ * ‖Φ‖)`, perturbation bound
  `nuclearENorm (partialTraceSnd Ψ Ψ - partialTraceSnd Φ Φ)`
  `≤ ENNReal.ofReal ((‖Ψ‖ + ‖Φ‖) * ‖Ψ - Φ‖)`, positivity and self-adjointness on the diagonal,
  and expectation duality
  `operatorTrace (A ∘L partialTraceSnd Ψ Φ) = ⟪Φ, (A.rTensor H₂).completion Ψ⟫_𝕜`.
- Non-vacuity witnesses on `EuclideanSpace ℂ (Fin 2)`: product state (rank-one partial trace) and
  entangled Bell-type state `(e₀ ⊗ e₀ + e₁ ⊗ e₁) / √2` whose partial trace is `(1/2) • id` and
  is not rank-one.
-/

public section

open Filter Topology InnerProductSpace UniformSpace
open scoped ENNReal NNReal InnerProductSpace TensorProduct

namespace ContinuousLinearMap

/-! ### Positive trace-class operators and reduced density decomposition bound -/

section PositiveTraceClass

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- For a positive trace-class endomorphism `T : H →L[𝕜] H`, its nuclear gauge equals
`ENNReal.ofReal (RCLike.re T.operatorTrace)`. -/
theorem nuclearENorm_eq_ofReal_re_operatorTrace_of_isPositive {T : H →L[𝕜] H}
    (hpos : T.IsPositive)
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    T.nuclearENorm = ENNReal.ofReal (RCLike.re T.operatorTrace) := by
  have hfin : T.nuclearENorm ≠ ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule, lt_top_iff_ne_top] using hT
  have hcomp : IsCompactOperator T := T.isCompactOperator_of_nuclearENorm_ne_top hfin
  obtain ⟨s, b, nu, hb, hev⟩ :=
    exists_hilbertBasis_forall_hasEigenvector hcomp hpos.isSymmetric
  have hTb (i : s) : T (b i) = nu i • b i := by
    rw [hb]; exact (hev i).apply_eq_smul
  have hpair : Pairwise fun i j : s ↦ ⟪T (b i), T (b j)⟫_𝕜 = 0 := by
    intro i j hij
    rw [hTb i, hTb j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij, mul_zero, mul_zero]
  have hdiag (i : s) : ⟪b i, T (b i)⟫_𝕜 = nu i := by
    rw [hTb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  have hnu_re_nonneg (i : s) : 0 ≤ RCLike.re (nu i) := by
    rw [← hdiag i]; exact hpos.re_inner_nonneg_right (b i)
  have hnu_eq_re (i : s) : ((RCLike.re (nu i) : ℝ) : 𝕜) = nu i := by
    have hconj : starRingEnd 𝕜 (nu i) = nu i :=
      hpos.isSymmetric.conj_eigenvalue_eq_self
        (Module.End.hasEigenvalue_of_hasEigenvector (hev i))
    exact RCLike.conj_eq_iff_re.mp hconj
  have hnorm_Tb (i : s) : ‖T (b i)‖ = RCLike.re (nu i) := by
    rw [hTb i, norm_smul, b.orthonormal.1 i, mul_one, ← hnu_eq_re i, RCLike.norm_ofReal,
      abs_of_nonneg (hnu_re_nonneg i), RCLike.ofReal_re]
  have hnull : Tendsto (fun i : s ↦ ‖T (b i)‖) cofinite (𝓝 0) :=
    b.orthonormal.tendsto_norm_apply_cofinite hcomp
  have hsum_norm : Summable fun i : s ↦ ‖T (b i)‖ := by
    have h1 := summable_norm_inner_apply_of_mem_traceClass hT b
    refine h1.congr fun i ↦ ?_
    rw [hdiag i, ← hnu_eq_re i, RCLike.norm_ofReal, abs_of_nonneg (hnu_re_nonneg i), hnorm_Tb i]
  have hre_tr : RCLike.re T.operatorTrace = ∑' i : s, ‖T (b i)‖ := by
    rw [← tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hT b]
    have hsum_diag : Summable fun i : s ↦ ⟪b i, T (b i)⟫_𝕜 :=
      hasSummableDiagonalTrace_of_mem_traceClass hT b
    change RCLike.reCLM (∑' i : s, ⟪b i, T (b i)⟫_𝕜) = ∑' i : s, ‖T (b i)‖
    rw [RCLike.reCLM.map_tsum hsum_diag]
    exact tsum_congr fun i ↦ by rw [RCLike.reCLM_apply, hdiag i, hnorm_Tb i]
  have hsing_ofReal (n : ℕ) :
      (T.singularValue n : ℝ≥0∞) =
        ENNReal.ofReal (TauCeti.decreasingRearrangement (fun i : s ↦ ‖T (b i)‖) n) := by
    rw [← ENNReal.ofReal_coe_nnreal, b.singularValue_eq_decreasingRearrangement hpair n]
  calc
    T.nuclearENorm = ∑' n, (T.singularValue n : ℝ≥0∞) := T.nuclearENorm_def
    _ = ∑' n, ENNReal.ofReal (TauCeti.decreasingRearrangement (fun i : s ↦ ‖T (b i)‖) n) := by
        simp_rw [hsing_ofReal]
    _ = ∑' i : s, ENNReal.ofReal ‖T (b i)‖ :=
        TauCeti.tsum_ofReal_decreasingRearrangement (fun _ ↦ norm_nonneg _) hnull
    _ = ENNReal.ofReal (∑' i : s, ‖T (b i)‖) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum_norm).symm
    _ = ENNReal.ofReal (RCLike.re T.operatorTrace) := by rw [hre_tr]

/-- The real part of the canonical operator trace of a positive trace-class endomorphism is
nonnegative. -/
theorem re_operatorTrace_nonneg_of_isPositive {T : H →L[𝕜] H} (hpos : T.IsPositive)
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    0 ≤ RCLike.re T.operatorTrace := by
  let b := (exists_hilbertBasis 𝕜 H).choose_spec.choose
  rw [operatorTrace_def]
  change 0 ≤ RCLike.reCLM (∑' i, ⟪b i, T (b i)⟫_𝕜)
  rw [RCLike.reCLM.map_tsum (hasSummableDiagonalTrace_of_mem_traceClass hT b)]
  exact tsum_nonneg fun i ↦ hpos.re_inner_nonneg_right (b i)

/-- **Abstract reduced one-body density trace-norm bound.** If a trace-class operator
`γ : H →L[𝕜] H` decomposes as `γ = |φ⟩⟨φ| + |φ⟩⟨w| + |w⟩⟨φ| + γ_rem` with `γ_rem` positive and
trace-class, then
`‖γ - |φ⟩⟨φ|‖₁ ≤ 2 ‖φ‖ ‖w‖ + Re tr(γ_rem)` in `ℝ≥0∞`. -/
theorem nuclearENorm_sub_rankOne_le_of_decomp {γ γ_rem : H →L[𝕜] H} {φ w : H}
    (hdecomp : γ = rankOne 𝕜 φ φ + rankOne 𝕜 φ w + rankOne 𝕜 w φ + γ_rem)
    (hpos : γ_rem.IsPositive)
    (hrem : γ_rem ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule) :
    (γ - rankOne 𝕜 φ φ).nuclearENorm ≤
      ENNReal.ofReal (2 * ‖φ‖ * ‖w‖) + ENNReal.ofReal (RCLike.re γ_rem.operatorTrace) := by
  have hsub : γ - rankOne 𝕜 φ φ = rankOne 𝕜 φ w + rankOne 𝕜 w φ + γ_rem := by
    rw [hdecomp]; abel
  rw [hsub]
  have h1 : (rankOne 𝕜 φ w).nuclearENorm = ENNReal.ofReal (‖φ‖ * ‖w‖) := by
    rw [nuclearENorm_rankOne, ← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)]
  have h2 : (rankOne 𝕜 w φ).nuclearENorm = ENNReal.ofReal (‖φ‖ * ‖w‖) := by
    rw [nuclearENorm_rankOne, ← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _),
      mul_comm]
  have h3 : γ_rem.nuclearENorm = ENNReal.ofReal (RCLike.re γ_rem.operatorTrace) :=
    nuclearENorm_eq_ofReal_re_operatorTrace_of_isPositive hpos hrem
  calc
    (rankOne 𝕜 φ w + rankOne 𝕜 w φ + γ_rem).nuclearENorm
        ≤ (rankOne 𝕜 φ w + rankOne 𝕜 w φ).nuclearENorm + γ_rem.nuclearENorm :=
          nuclearENorm_add_le _ _
    _ ≤ (rankOne 𝕜 φ w).nuclearENorm + (rankOne 𝕜 w φ).nuclearENorm + γ_rem.nuclearENorm :=
          add_le_add_left (nuclearENorm_add_le _ _) _
    _ = ENNReal.ofReal (‖φ‖ * ‖w‖) + ENNReal.ofReal (‖φ‖ * ‖w‖) +
          ENNReal.ofReal (RCLike.re γ_rem.operatorTrace) := by rw [h1, h2, h3]
    _ = ENNReal.ofReal (2 * ‖φ‖ * ‖w‖) + ENNReal.ofReal (RCLike.re γ_rem.operatorTrace) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring

end PositiveTraceClass

/-! ### Canonical Hilbert-space structure on the continuous dual -/

section HilbertDualDef

variable (𝕜 H : Type*) [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The continuous dual `StrongDual 𝕜 H` of an inner product space `H`, wrapped as a structure to
carry its canonical Riesz-transported `InnerProductSpace 𝕜` structure when `H` is complete without
colliding with normed-space instances on general `ContinuousLinearMap` types. -/
@[ext]
structure HilbertDual where
  /-- The underlying continuous linear functional on `H`. -/
  toStrongDual : StrongDual 𝕜 H

end HilbertDualDef

namespace HilbertDual

section Basic

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

theorem toStrongDual_injective :
    Function.Injective (toStrongDual : HilbertDual 𝕜 H → StrongDual 𝕜 H) :=
  fun _ _ ↦ HilbertDual.ext

instance instZero : Zero (HilbertDual 𝕜 H) := ⟨⟨0⟩⟩

instance instAdd : Add (HilbertDual 𝕜 H) := ⟨fun f g ↦ ⟨f.toStrongDual + g.toStrongDual⟩⟩

instance instNeg : Neg (HilbertDual 𝕜 H) := ⟨fun f ↦ ⟨-f.toStrongDual⟩⟩

instance instSub : Sub (HilbertDual 𝕜 H) := ⟨fun f g ↦ ⟨f.toStrongDual - g.toStrongDual⟩⟩

instance instSMul {R : Type*} [SMul R (StrongDual 𝕜 H)] :
    SMul R (HilbertDual 𝕜 H) :=
  ⟨fun c f ↦ ⟨c • f.toStrongDual⟩⟩

@[simp, grind =] theorem toStrongDual_zero : (0 : HilbertDual 𝕜 H).toStrongDual = 0 := rfl

@[simp, grind =] theorem toStrongDual_add (f g : HilbertDual 𝕜 H) :
    (f + g).toStrongDual = f.toStrongDual + g.toStrongDual := rfl

@[simp, grind =] theorem toStrongDual_neg (f : HilbertDual 𝕜 H) :
    (-f).toStrongDual = -f.toStrongDual := rfl

@[simp, grind =] theorem toStrongDual_sub (f g : HilbertDual 𝕜 H) :
    (f - g).toStrongDual = f.toStrongDual - g.toStrongDual := rfl

@[simp, grind =] theorem toStrongDual_smul {R : Type*} [SMul R (StrongDual 𝕜 H)]
    (c : R) (f : HilbertDual 𝕜 H) :
    (c • f).toStrongDual = c • f.toStrongDual := rfl

instance instAddCommGroup : AddCommGroup (HilbertDual 𝕜 H) :=
  toStrongDual_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module 𝕜 (HilbertDual 𝕜 H) :=
  toStrongDual_injective.module 𝕜
    { toFun := toStrongDual, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

/-- The dual operator norm as an `AddGroupNorm` on `HilbertDual 𝕜 H`. -/
noncomputable def addGroupNorm : AddGroupNorm (HilbertDual 𝕜 H) where
  toFun f := ‖f.toStrongDual‖
  map_zero' := by simp
  add_le' f g := norm_add_le f.toStrongDual g.toStrongDual
  neg' f := norm_neg f.toStrongDual
  eq_zero_of_map_eq_zero' f hf := HilbertDual.ext (norm_eq_zero.mp hf)

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (HilbertDual 𝕜 H) :=
  addGroupNorm.toNormedAddCommGroup

@[simp, grind =] theorem norm_eq (f : HilbertDual 𝕜 H) : ‖f‖ = ‖f.toStrongDual‖ := (rfl)

noncomputable instance instNormedSpace : NormedSpace 𝕜 (HilbertDual 𝕜 H) where
  norm_smul_le c f := by rw [norm_eq, norm_eq, toStrongDual_smul]; exact norm_smul_le c _

/-- The canonical `𝕜`-linear isometric equivalence between `HilbertDual 𝕜 H` and `StrongDual 𝕜 H`.
-/
noncomputable def toStrongDualEquiv : HilbertDual 𝕜 H ≃ₗᵢ[𝕜] StrongDual 𝕜 H where
  toFun := HilbertDual.toStrongDual
  invFun := HilbertDual.mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' _ := rfl

@[simp, grind =] theorem toStrongDualEquiv_apply (f : HilbertDual 𝕜 H) :
    toStrongDualEquiv f = f.toStrongDual := (rfl)

@[simp, grind =] theorem toStrongDualEquiv_symm_apply (f : StrongDual 𝕜 H) :
    toStrongDualEquiv.symm f = ⟨f⟩ := (rfl)

noncomputable instance instCompleteSpace : CompleteSpace (HilbertDual 𝕜 H) :=
  (completeSpace_congr (e := toStrongDualEquiv.toEquiv)
    toStrongDualEquiv.isometry.isUniformEmbedding).mpr inferInstance

end Basic

section Complete

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Canonical inner product on `HilbertDual 𝕜 H`:
`⟪f, g⟫_𝕜 = ⟪(toDual 𝕜 H).symm g.toStrongDual, (toDual 𝕜 H).symm f.toStrongDual⟫_𝕜`,
whose induced norm equals the dual operator norm `‖f.toStrongDual‖`. -/
noncomputable instance instInner : Inner 𝕜 (HilbertDual 𝕜 H) where
  inner f g :=
    ⟪(InnerProductSpace.toDual 𝕜 H).symm g.toStrongDual,
      (InnerProductSpace.toDual 𝕜 H).symm f.toStrongDual⟫_𝕜

theorem inner_def (f g : HilbertDual 𝕜 H) :
    ⟪f, g⟫_𝕜 =
      ⟪(InnerProductSpace.toDual 𝕜 H).symm g.toStrongDual,
        (InnerProductSpace.toDual 𝕜 H).symm f.toStrongDual⟫_𝕜 := (rfl)

noncomputable instance instInnerProductSpace : InnerProductSpace 𝕜 (HilbertDual 𝕜 H) where
  norm_sq_eq_re_inner f := by
    rw [norm_eq, inner_def, ← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual 𝕜 H).symm,
      inner_self_eq_norm_sq]
  conj_inner_symm f g := by rw [inner_def, inner_def, inner_conj_symm]
  add_left f₁ f₂ g := by
    rw [inner_def, inner_def, inner_def, toStrongDual_add, map_add, inner_add_right]
  smul_left f g c := by
    rw [inner_def, inner_def, toStrongDual_smul, map_smulₛₗ, inner_smul_right]

end Complete

/-- The canonical conjugate-linear Riesz isometric equivalence `H ≃ₗᵢ⋆[𝕜] HilbertDual 𝕜 H`. -/
noncomputable def toDualEquiv (𝕜 H : Type*) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] :
    H ≃ₗᵢ⋆[𝕜] HilbertDual 𝕜 H :=
  (InnerProductSpace.toDual 𝕜 H).trans toStrongDualEquiv.symm

section CompleteAPI

variable {𝕜 H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

theorem toDualEquiv_def (v : H) :
    toDualEquiv 𝕜 H v = ⟨InnerProductSpace.toDual 𝕜 H v⟩ := by simp [toDualEquiv]

@[simp, grind =] theorem toStrongDual_toDualEquiv (v : H) :
    (toDualEquiv 𝕜 H v).toStrongDual = InnerProductSpace.toDual 𝕜 H v := by simp [toDualEquiv]

@[grind =] theorem toDualEquiv_apply_eval (v w : H) :
    (toDualEquiv 𝕜 H v).toStrongDual w = ⟪v, w⟫_𝕜 := by simp [toDualEquiv]

@[simp, grind =] theorem toDualEquiv_symm_apply (f : HilbertDual 𝕜 H) :
    (toDualEquiv 𝕜 H).symm f = (InnerProductSpace.toDual 𝕜 H).symm f.toStrongDual := by
  simp [toDualEquiv]

/-- Evaluation of a dual vector `f : HilbertDual 𝕜 H` at `v : H` equals the Hilbert-dual inner
product `⟪toDualEquiv 𝕜 H v, f⟫_𝕜`. -/
@[simp] theorem inner_toDualEquiv_left (v : H) (f : HilbertDual 𝕜 H) :
    ⟪toDualEquiv 𝕜 H v, f⟫_𝕜 = f.toStrongDual v := by
  rw [inner_def, toStrongDual_toDualEquiv, LinearIsometryEquiv.symm_apply_apply,
    InnerProductSpace.toDual_symm_apply]

/-- Evaluation of `f : HilbertDual 𝕜 H` at `v : H` is the conjugate of `⟪f, toDualEquiv 𝕜 H v⟫_𝕜`.
-/
@[simp] theorem inner_toDualEquiv_right (f : HilbertDual 𝕜 H) (v : H) :
    ⟪f, toDualEquiv 𝕜 H v⟫_𝕜 = starRingEnd 𝕜 (f.toStrongDual v) := by
  rw [← inner_conj_symm, inner_toDualEquiv_left]

/-- Evaluation of `f : HilbertDual 𝕜 H` at `v : H` as a continuous linear functional of `f`. -/
noncomputable def evalCLM (v : H) : HilbertDual 𝕜 H →L[𝕜] 𝕜 :=
  innerSL 𝕜 (toDualEquiv 𝕜 H v)

@[simp, grind =] theorem evalCLM_apply (v : H) (f : HilbertDual 𝕜 H) :
    evalCLM v f = f.toStrongDual v := by simp [evalCLM]

/-- For a Hilbert basis `b` of `H`, the Riesz-dualized basis `i ↦ toDualEquiv 𝕜 H (b i)` is a
Hilbert basis of `HilbertDual 𝕜 H`. -/
noncomputable def hilbertBasis {ι : Type*} (b : HilbertBasis ι 𝕜 H) :
    HilbertBasis ι 𝕜 (HilbertDual 𝕜 H) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := fun i ↦ toDualEquiv 𝕜 H (b i))
    (by
      classical
      refine orthonormal_iff_ite.mpr fun i j ↦ ?_
      rw [inner_toDualEquiv_left, toDualEquiv_apply_eval]
      exact (orthonormal_iff_ite.mp b.orthonormal j i).trans (by
        by_cases h : i = j <;> simp [h, eq_comm]))
    (by
      rw [Submodule.eq_bot_iff]
      intro f hf
      have hf0 : ∀ i, ⟪b i, (toDualEquiv 𝕜 H).symm f⟫_𝕜 = 0 := fun i ↦ by
        have h1 : ⟪toDualEquiv 𝕜 H (b i), f⟫_𝕜 = 0 :=
          (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨i, rfl⟩)
        rw [inner_toDualEquiv_left, ← InnerProductSpace.toDual_symm_apply] at h1
        rw [← inner_conj_symm, toDualEquiv_symm_apply, h1, map_zero]
      have hsymm0 : (toDualEquiv 𝕜 H).symm f = 0 :=
        b.repr.injective (lp.ext <| funext fun i ↦ by
          rw [b.repr_apply_apply, hf0 i, map_zero, lp.coeFn_zero, Pi.zero_apply])
      exact (toDualEquiv 𝕜 H).symm.injective (hsymm0.trans (map_zero _).symm))

@[simp, grind =]
theorem hilbertBasis_apply {ι : Type*} (b : HilbertBasis ι 𝕜 H) (i : ι) :
    hilbertBasis b i = toDualEquiv 𝕜 H (b i) := by
  simp [hilbertBasis]

end CompleteAPI

end HilbertDual

/-! ### Hilbert–Schmidt representation of bipartite states -/

section BipartiteToHS

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]
  {H₁ : Type v} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  {H₂ : Type w} [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- Pure-tensor Hilbert–Schmidt operator `f ↦ f(v) • u` in
`HilbertSchmidtOp 𝕜 (HilbertDual 𝕜 H₂) H₁`. -/
private noncomputable def pureTensorHS (u : H₁) (v : H₂) :
    TauCeti.HilbertSchmidtOp 𝕜 (HilbertDual 𝕜 H₂) H₁ :=
  TauCeti.HilbertSchmidtOp.rankOne (HilbertDual.toDualEquiv 𝕜 H₂ v) u

private theorem pureTensorHS_toCLM (u : H₁) (v : H₂) :
    (pureTensorHS (𝕜 := 𝕜) u v).toContinuousLinearMap =
      (HilbertDual.evalCLM v).smulRight u := rfl

private theorem pureTensorHS_apply (u : H₁) (v : H₂) (f : HilbertDual 𝕜 H₂) :
    (pureTensorHS (𝕜 := 𝕜) u v).toContinuousLinearMap f = f.toStrongDual v • u := by
  simp [pureTensorHS_toCLM]

private theorem inner_pureTensorHS (u₁ u₂ : H₁) (v₁ v₂ : H₂) :
    ⟪pureTensorHS (𝕜 := 𝕜) u₁ v₁, pureTensorHS (𝕜 := 𝕜) u₂ v₂⟫_𝕜 =
      ⟪u₁, u₂⟫_𝕜 * ⟪v₁, v₂⟫_𝕜 := by
  rw [pureTensorHS, pureTensorHS, TauCeti.HilbertSchmidtOp.inner_rankOne,
    HilbertDual.inner_toDualEquiv_left, HilbertDual.toDualEquiv_apply_eval, mul_comm]

/-- Algebraic `𝕜`-linear map from `H₁ ⊗[𝕜] H₂` to `HilbertSchmidtOp 𝕜 (HilbertDual 𝕜 H₂) H₁`
sending `u ⊗ₜ v` to `f ↦ f(v) • u`. -/
private noncomputable def algBipartiteToHS :
    (H₁ ⊗[𝕜] H₂) →ₗ[𝕜] TauCeti.HilbertSchmidtOp 𝕜 (HilbertDual 𝕜 H₂) H₁ :=
  TensorProduct.lift
    { toFun u :=
        { toFun v := pureTensorHS (𝕜 := 𝕜) u v
          map_add' v₁ v₂ := by ext f; simp [pureTensorHS_apply, add_smul]
          map_smul' c v := by ext f; simp [pureTensorHS_apply, smul_smul] }
      map_add' u₁ u₂ := by ext v f; simp [pureTensorHS_apply, smul_add]
      map_smul' c u := by ext v f; simp [pureTensorHS_apply, smul_comm _ c] }

private theorem algBipartiteToHS_tmul (u : H₁) (v : H₂) :
    algBipartiteToHS (𝕜 := 𝕜) (u ⊗ₜ[𝕜] v) = pureTensorHS (𝕜 := 𝕜) u v := rfl

private theorem inner_algBipartiteToHS (x y : H₁ ⊗[𝕜] H₂) :
    ⟪algBipartiteToHS (𝕜 := 𝕜) x, algBipartiteToHS (𝕜 := 𝕜) y⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  induction x with
  | tmul u₁ v₁ =>
    induction y with
    | tmul u₂ v₂ =>
      rw [algBipartiteToHS_tmul, algBipartiteToHS_tmul, inner_pureTensorHS,
        TensorProduct.inner_tmul]
    | add y₁ y₂ hy₁ hy₂ =>
      rw [map_add, inner_add_right, inner_add_right, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
    rw [map_add, inner_add_left, inner_add_left, hx₁, hx₂]

/-- Continuous `𝕜`-linear isometry from `H₁ ⊗[𝕜] H₂` to
`HilbertSchmidtOp 𝕜 (HilbertDual 𝕜 H₂) H₁`. -/
private noncomputable def algBipartiteToHSIsometry :
    (H₁ ⊗[𝕜] H₂) →ₗᵢ[𝕜] TauCeti.HilbertSchmidtOp 𝕜 (HilbertDual 𝕜 H₂) H₁ :=
  (algBipartiteToHS (𝕜 := 𝕜)).isometryOfInner (inner_algBipartiteToHS (𝕜 := 𝕜))

/-- **Hilbert–Schmidt representation of bipartite states (carrier-valued).**
The canonical `𝕜`-linear isometry mapping a bipartite state
`Ψ ∈ UniformSpace.Completion (H₁ ⊗[𝕜] H₂)` to the Hilbert–Schmidt operator
`bipartiteToHSCarrier Ψ : HilbertSchmidtOp 𝕜 (HilbertDual 𝕜 H₂) H₁` determined on pure tensors by
`(u ⊗ v) ↦ (f ↦ f(v) • u)`. -/
noncomputable def bipartiteToHSCarrier :
    UniformSpace.Completion (H₁ ⊗[𝕜] H₂) →ₗᵢ[𝕜]
      TauCeti.HilbertSchmidtOp 𝕜 (HilbertDual 𝕜 H₂) H₁ where
  toLinearMap :=
    (algBipartiteToHSIsometry (𝕜 := 𝕜)).toContinuousLinearMap.fromCompletion.toLinearMap
  norm_map' Ψ := by
    induction Ψ using UniformSpace.Completion.induction_on with
    | hp =>
      refine isClosed_eq ?_ continuous_norm
      exact continuous_norm.comp
        (algBipartiteToHSIsometry (𝕜 := 𝕜)).toContinuousLinearMap.fromCompletion.continuous
    | ih x =>
      change ‖(algBipartiteToHSIsometry (𝕜 := 𝕜)).toContinuousLinearMap.fromCompletion
        (x : UniformSpace.Completion (H₁ ⊗[𝕜] H₂))‖ =
        ‖(x : UniformSpace.Completion (H₁ ⊗[𝕜] H₂))‖
      rw [fromCompletion_apply_coe, Completion.norm_coe]
      exact (algBipartiteToHSIsometry (𝕜 := 𝕜)).norm_map x

@[simp, grind =]
theorem bipartiteToHSCarrier_coe_tmul (u : H₁) (v : H₂) :
    (bipartiteToHSCarrier (𝕜 := 𝕜) ((u ⊗ₜ[𝕜] v : H₁ ⊗[𝕜] H₂) :
        UniformSpace.Completion (H₁ ⊗[𝕜] H₂))).toContinuousLinearMap =
      (HilbertDual.evalCLM v).smulRight u := by
  change ((algBipartiteToHSIsometry (𝕜 := 𝕜)).toContinuousLinearMap.fromCompletion
    ((u ⊗ₜ[𝕜] v : H₁ ⊗[𝕜] H₂) : UniformSpace.Completion (H₁ ⊗[𝕜] H₂))).toContinuousLinearMap = _
  rw [fromCompletion_apply_coe]
  rfl

/-- **Hilbert–Schmidt representation of bipartite states (bounded-operator valued).**
Maps `Ψ ∈ UniformSpace.Completion (H₁ ⊗[𝕜] H₂)` linearly to the Hilbert–Schmidt operator
`bipartiteToHS Ψ : HilbertDual 𝕜 H₂ →L[𝕜] H₁` determined on pure tensors by
`bipartiteToHS (u ⊗ v) f = f(v) • u`. -/
noncomputable def bipartiteToHS :
    UniformSpace.Completion (H₁ ⊗[𝕜] H₂) →L[𝕜] (HilbertDual 𝕜 H₂ →L[𝕜] H₁) :=
  LinearMap.mkContinuous
    { toFun Ψ := (bipartiteToHSCarrier (𝕜 := 𝕜) Ψ).toContinuousLinearMap
      map_add' Ψ₁ Ψ₂ := by simp
      map_smul' c Ψ := by simp }
    1 fun Ψ ↦ by
      rw [one_mul]
      change ‖(bipartiteToHSCarrier (𝕜 := 𝕜) Ψ).toContinuousLinearMap‖ ≤ ‖Ψ‖
      have hhs := (bipartiteToHSCarrier (𝕜 := 𝕜) Ψ).isHilbertSchmidt_toContinuousLinearMap
      have hnorm : (bipartiteToHSCarrier (𝕜 := 𝕜) Ψ).toContinuousLinearMap.hilbertSchmidtNorm =
          ‖Ψ‖ := by
        rw [← TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
          (bipartiteToHSCarrier (𝕜 := 𝕜)).norm_map]
      rw [← hnorm]
      obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 (HilbertDual 𝕜 H₂)
      exact norm_le_hilbertSchmidtNorm _ b (hhs.hilbertSchmidtEnergy_ne_top b)

/-- Definitional formula for `ContinuousLinearMap.bipartiteToHS`. -/
theorem bipartiteToHS_def (Ψ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    bipartiteToHS (𝕜 := 𝕜) Ψ = (bipartiteToHSCarrier (𝕜 := 𝕜) Ψ).toContinuousLinearMap := (rfl)

/-- On pure tensors, `bipartiteToHS (u ⊗ₜ v) f = f(v) • u`. -/
@[simp, grind =]
theorem bipartiteToHS_coe_tmul (u : H₁) (v : H₂) :
    bipartiteToHS (𝕜 := 𝕜) ((u ⊗ₜ[𝕜] v : H₁ ⊗[𝕜] H₂) : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) =
      (HilbertDual.evalCLM v).smulRight u :=
  bipartiteToHSCarrier_coe_tmul u v

/-- Pointwise evaluation of `bipartiteToHS` on a pure tensor. -/
@[grind =]
theorem bipartiteToHS_coe_tmul_apply (u : H₁) (v : H₂) (f : HilbertDual 𝕜 H₂) :
    bipartiteToHS (𝕜 := 𝕜) ((u ⊗ₜ[𝕜] v : H₁ ⊗[𝕜] H₂) : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) f =
      f.toStrongDual v • u := by
  simp [bipartiteToHS_coe_tmul]

/-- For every bipartite state `Ψ`, `bipartiteToHS Ψ` is a Hilbert–Schmidt operator. -/
theorem isHilbertSchmidt_bipartiteToHS (Ψ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    (bipartiteToHS (𝕜 := 𝕜) Ψ).IsHilbertSchmidt :=
  (bipartiteToHSCarrier (𝕜 := 𝕜) Ψ).isHilbertSchmidt_toContinuousLinearMap

/-- **Hilbert–Schmidt isometry of `bipartiteToHS`.** For every bipartite state `Ψ`,
`‖bipartiteToHS Ψ‖_HS = ‖Ψ‖`. -/
@[simp]
theorem hilbertSchmidtNorm_bipartiteToHS (Ψ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    (bipartiteToHS (𝕜 := 𝕜) Ψ).hilbertSchmidtNorm = ‖Ψ‖ := by
  rw [bipartiteToHS_def, ← TauCeti.HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm,
    (bipartiteToHSCarrier (𝕜 := 𝕜)).norm_map]

/-- **Hilbert–Schmidt inner product identity for `bipartiteToHS`.** For all bipartite states
`Φ, Ψ`, `⟪bipartiteToHS Φ, bipartiteToHS Ψ⟫_HS = ⟪Φ, Ψ⟫_𝕜`. -/
@[simp]
theorem hilbertSchmidtInner_bipartiteToHS (Φ Ψ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    PaperLib.ContinuousLinearMap.hilbertSchmidtInner
        (bipartiteToHS (𝕜 := 𝕜) Φ) (bipartiteToHS (𝕜 := 𝕜) Ψ) = ⟪Φ, Ψ⟫_𝕜 := by
  rw [bipartiteToHS_def, bipartiteToHS_def, ← TauCeti.HilbertSchmidtOp.inner_def,
    (bipartiteToHSCarrier (𝕜 := 𝕜)).inner_map_map]

/-- Intertwining of `bipartiteToHS` with a left tensor operator `A ⊗ 1`:
`A ∘L bipartiteToHS Ψ = bipartiteToHS ((A.rTensor H₂).completion Ψ)`. -/
theorem comp_bipartiteToHS (A : H₁ →L[𝕜] H₁) (Ψ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    A ∘L bipartiteToHS (𝕜 := 𝕜) Ψ = bipartiteToHS (𝕜 := 𝕜) ((A.rTensor H₂).completion Ψ) := by
  have hcont₁ : Continuous fun x : UniformSpace.Completion (H₁ ⊗[𝕜] H₂) ↦
      A ∘L bipartiteToHS (𝕜 := 𝕜) x :=
    (ContinuousLinearMap.compL 𝕜 (HilbertDual 𝕜 H₂) H₁ H₁ A).continuous.comp
      (bipartiteToHS (𝕜 := 𝕜)).continuous
  have hcont₂ : Continuous fun x : UniformSpace.Completion (H₁ ⊗[𝕜] H₂) ↦
      bipartiteToHS (𝕜 := 𝕜) ((A.rTensor H₂).completion x) :=
    (bipartiteToHS (𝕜 := 𝕜)).continuous.comp (A.rTensor H₂).completion.continuous
  induction Ψ using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq hcont₁ hcont₂
  | ih x =>
    rw [completion_apply_coe]
    induction x with
    | tmul u v =>
      ext f
      simp
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [Completion.coe_add, map_add, comp_add, hx₁, hx₂]

/-- Adjoint of `bipartiteToHS` on a pure tensor:
`(bipartiteToHS (u ⊗ₜ v))† x = ⟪u, x⟫_𝕜 • toDualEquiv 𝕜 H₂ v`. -/
theorem adjoint_bipartiteToHS_coe_tmul (u : H₁) (v : H₂) :
    adjoint (bipartiteToHS (𝕜 := 𝕜) ((u ⊗ₜ[𝕜] v : H₁ ⊗[𝕜] H₂) :
        UniformSpace.Completion (H₁ ⊗[𝕜] H₂))) =
      rankOne 𝕜 (HilbertDual.toDualEquiv 𝕜 H₂ v) u := by
  refine ((eq_adjoint_iff _ _).mpr fun f x ↦ ?_).symm
  rw [rankOne_apply, bipartiteToHS_coe_tmul_apply, inner_smul_right, inner_smul_left,
    inner_conj_symm, HilbertDual.inner_toDualEquiv_left, mul_comm]

end BipartiteToHS

/-! ### Partial trace `Tr_{H₂}(|Ψ⟩⟨Φ|)` and `Tr_{H₁}(|Ψ⟩⟨Φ|)` -/

section PartialTraceSnd

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]
  {H₁ : Type v} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  {H₂ : Type w} [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- **Partial trace over the second factor `H₂`.**
For bipartite states `Ψ, Φ ∈ UniformSpace.Completion (H₁ ⊗[𝕜] H₂)`,
`partialTraceSnd Ψ Φ : H₁ →L[𝕜] H₁` represents `Tr_{H₂}(|Ψ⟩⟨Φ|)`, defined basis-independently as
`bipartiteToHS Ψ ∘L (bipartiteToHS Φ)†`. -/
noncomputable def partialTraceSnd (Ψ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    H₁ →L[𝕜] H₁ :=
  bipartiteToHS (𝕜 := 𝕜) Ψ ∘L adjoint (bipartiteToHS (𝕜 := 𝕜) Φ)

/-- Definitional formula for `ContinuousLinearMap.partialTraceSnd`. -/
theorem partialTraceSnd_def (Ψ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    partialTraceSnd Ψ Φ =
      bipartiteToHS (𝕜 := 𝕜) Ψ ∘L adjoint (bipartiteToHS (𝕜 := 𝕜) Φ) := (rfl)

@[simp, grind =] theorem partialTraceSnd_zero_left (Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    partialTraceSnd (0 : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) Φ = 0 := by
  simp [partialTraceSnd_def]

@[simp, grind =] theorem partialTraceSnd_zero_right (Ψ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    partialTraceSnd Ψ (0 : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) = 0 := by
  simp [partialTraceSnd_def]

theorem partialTraceSnd_add_left (Ψ₁ Ψ₂ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    partialTraceSnd (Ψ₁ + Ψ₂) Φ = partialTraceSnd Ψ₁ Φ + partialTraceSnd Ψ₂ Φ := by
  simp [partialTraceSnd_def, add_comp]

theorem partialTraceSnd_add_right (Ψ Φ₁ Φ₂ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    partialTraceSnd Ψ (Φ₁ + Φ₂) = partialTraceSnd Ψ Φ₁ + partialTraceSnd Ψ Φ₂ := by
  simp [partialTraceSnd_def, comp_add]

theorem partialTraceSnd_sub_left (Ψ₁ Ψ₂ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    partialTraceSnd (Ψ₁ - Ψ₂) Φ = partialTraceSnd Ψ₁ Φ - partialTraceSnd Ψ₂ Φ := by
  simp [partialTraceSnd_def, sub_comp]

theorem partialTraceSnd_sub_right (Ψ Φ₁ Φ₂ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    partialTraceSnd Ψ (Φ₁ - Φ₂) = partialTraceSnd Ψ Φ₁ - partialTraceSnd Ψ Φ₂ := by
  simp [partialTraceSnd_def, comp_sub]

@[simp] theorem partialTraceSnd_smul_left (c : 𝕜) (Ψ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    partialTraceSnd (c • Ψ) Φ = c • partialTraceSnd Ψ Φ := by
  simp [partialTraceSnd_def]

@[simp] theorem partialTraceSnd_smul_right (c : 𝕜) (Ψ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    partialTraceSnd Ψ (c • Φ) = starRingEnd 𝕜 c • partialTraceSnd Ψ Φ := by
  rw [partialTraceSnd_def, partialTraceSnd_def, map_smul, map_smulₛₗ, comp_smul]

/-- Adjoint of the partial trace swaps its two state arguments:
`(partialTraceSnd Ψ Φ)† = partialTraceSnd Φ Ψ`. -/
@[simp] theorem adjoint_partialTraceSnd (Ψ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    adjoint (partialTraceSnd Ψ Φ) = partialTraceSnd Φ Ψ := by
  simp [partialTraceSnd_def, adjoint_comp]

/-- On pure tensors `u₁ ⊗ v₁` and `u₂ ⊗ v₂`,
`Tr_{H₂}(|u₁ ⊗ v₁⟩⟨u₂ ⊗ v₂|) = ⟪v₂, v₁⟫_𝕜 • |u₁⟩⟨u₂|`. -/
@[simp, grind =]
theorem partialTraceSnd_coe_tmul (u₁ u₂ : H₁) (v₁ v₂ : H₂) :
    partialTraceSnd
        ((u₁ ⊗ₜ[𝕜] v₁ : H₁ ⊗[𝕜] H₂) : UniformSpace.Completion (H₁ ⊗[𝕜] H₂))
        ((u₂ ⊗ₜ[𝕜] v₂ : H₁ ⊗[𝕜] H₂) : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) =
      ⟪v₂, v₁⟫_𝕜 • rankOne 𝕜 u₁ u₂ := by
  ext x
  rw [partialTraceSnd_def, comp_apply, adjoint_bipartiteToHS_coe_tmul, rankOne_apply,
    bipartiteToHS_coe_tmul_apply, HilbertDual.toStrongDual_smul, smul_apply,
    HilbertDual.toDualEquiv_apply_eval, smul_apply, rankOne_apply, smul_smul, smul_eq_mul,
    mul_comm]

/-- For a product state `u ⊗ v` with unit vector `‖v‖ = 1`, the reduced state on `H₁` is the
rank-one operator `|u⟩⟨u|`. -/
theorem partialTraceSnd_coe_tmul_self_of_norm_eq_one (u : H₁) {v : H₂} (hv : ‖v‖ = 1) :
    partialTraceSnd
        ((u ⊗ₜ[𝕜] v : H₁ ⊗[𝕜] H₂) : UniformSpace.Completion (H₁ ⊗[𝕜] H₂))
        ((u ⊗ₜ[𝕜] v : H₁ ⊗[𝕜] H₂) : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) =
      rankOne 𝕜 u u := by
  rw [partialTraceSnd_coe_tmul, inner_self_eq_norm_sq_to_K, hv]; simp

/-- **Nuclear gauge bound for the partial trace.**
`‖Tr_{H₂}(|Ψ⟩⟨Φ|)‖₁ ≤ ‖Ψ‖ * ‖Φ‖` in `ℝ≥0∞`. -/
theorem nuclearENorm_partialTraceSnd_le (Ψ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    (partialTraceSnd Ψ Φ).nuclearENorm ≤ ENNReal.ofReal (‖Ψ‖ * ‖Φ‖) := by
  rw [partialTraceSnd_def]
  have h := (isHilbertSchmidt_bipartiteToHS (𝕜 := 𝕜) Ψ).nuclearENorm_comp_le_ofReal
    (isHilbertSchmidt_bipartiteToHS (𝕜 := 𝕜) Φ).adjoint
  simpa only [hilbertSchmidtNorm_adjoint, hilbertSchmidtNorm_bipartiteToHS] using h

/-- The partial trace `partialTraceSnd Ψ Φ` has finite nuclear gauge. -/
theorem nuclearENorm_partialTraceSnd_lt_top (Ψ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    (partialTraceSnd Ψ Φ).nuclearENorm < ∞ :=
  (nuclearENorm_partialTraceSnd_le Ψ Φ).trans_lt ENNReal.ofReal_lt_top

/-- The partial trace `partialTraceSnd Ψ Φ` belongs to the trace-class ideal on `H₁`. -/
theorem partialTraceSnd_mem_traceClass (Ψ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    partialTraceSnd Ψ Φ ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H₁ H₁).finiteSubmodule := by
  simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using nuclearENorm_partialTraceSnd_lt_top Ψ Φ

/-- **Trace-norm perturbation bound for reduced states.**
For all bipartite states `Ψ, Φ`,
`‖Tr_{H₂}(|Ψ⟩⟨Ψ|) - Tr_{H₂}(|Φ⟩⟨Φ|)‖₁ ≤ (‖Ψ‖ + ‖Φ‖) * ‖Ψ - Φ‖` in `ℝ≥0∞`. -/
theorem nuclearENorm_partialTraceSnd_self_sub_le (Ψ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    (partialTraceSnd Ψ Ψ - partialTraceSnd Φ Φ).nuclearENorm ≤
      ENNReal.ofReal ((‖Ψ‖ + ‖Φ‖) * ‖Ψ - Φ‖) := by
  have hsplit : partialTraceSnd Ψ Ψ - partialTraceSnd Φ Φ =
      partialTraceSnd (Ψ - Φ) Ψ + partialTraceSnd Φ (Ψ - Φ) := by
    rw [partialTraceSnd_sub_left, partialTraceSnd_sub_right]; abel
  rw [hsplit]
  calc
    (partialTraceSnd (Ψ - Φ) Ψ + partialTraceSnd Φ (Ψ - Φ)).nuclearENorm
        ≤ (partialTraceSnd (Ψ - Φ) Ψ).nuclearENorm + (partialTraceSnd Φ (Ψ - Φ)).nuclearENorm :=
          nuclearENorm_add_le _ _
    _ ≤ ENNReal.ofReal (‖Ψ - Φ‖ * ‖Ψ‖) + ENNReal.ofReal (‖Φ‖ * ‖Ψ - Φ‖) :=
          add_le_add (nuclearENorm_partialTraceSnd_le _ _) (nuclearENorm_partialTraceSnd_le _ _)
    _ = ENNReal.ofReal ((‖Ψ‖ + ‖Φ‖) * ‖Ψ - Φ‖) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring

/-- **Unit-vector trace-norm perturbation bound for reduced states.**
If `‖Ψ‖ = 1` and `‖Φ‖ = 1`, then
`‖Tr_{H₂}(|Ψ⟩⟨Ψ|) - Tr_{H₂}(|Φ⟩⟨Φ|)‖₁ ≤ 2 * ‖Ψ - Φ‖` in `ℝ≥0∞`. -/
theorem nuclearENorm_partialTraceSnd_self_sub_le_of_norm_eq_one
    {Ψ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)} (hΨ : ‖Ψ‖ = 1) (hΦ : ‖Φ‖ = 1) :
    (partialTraceSnd Ψ Ψ - partialTraceSnd Φ Φ).nuclearENorm ≤
      ENNReal.ofReal (2 * ‖Ψ - Φ‖) := by
  simpa [hΨ, hΦ, one_add_one_eq_two] using nuclearENorm_partialTraceSnd_self_sub_le Ψ Φ

/-- The diagonal partial trace `Tr_{H₂}(|Ψ⟩⟨Ψ|)` is self-adjoint. -/
theorem isSelfAdjoint_partialTraceSnd_self (Ψ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    IsSelfAdjoint (partialTraceSnd Ψ Ψ) := by
  rw [isSelfAdjoint_iff', adjoint_partialTraceSnd]

/-- The diagonal partial trace `Tr_{H₂}(|Ψ⟩⟨Ψ|)` is a positive operator on `H₁`. -/
theorem isPositive_partialTraceSnd_self (Ψ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    (partialTraceSnd Ψ Ψ).IsPositive :=
  isPositive_self_comp_adjoint (bipartiteToHS (𝕜 := 𝕜) Ψ)

/-- **Expectation / trace duality identity for the partial trace.**
For every bounded operator `A : H₁ →L[𝕜] H₁` and bipartite states `Ψ, Φ`,
`Tr_{H₁}(A ∘ Tr_{H₂}(|Ψ⟩⟨Φ|)) = ⟪Φ, (A ⊗ 1) Ψ⟫_𝕜`. -/
theorem operatorTrace_comp_partialTraceSnd (A : H₁ →L[𝕜] H₁)
    (Ψ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    (A ∘L partialTraceSnd Ψ Φ).operatorTrace = ⟪Φ, (A.rTensor H₂).completion Ψ⟫_𝕜 := by
  rw [partialTraceSnd_def, ← comp_assoc, comp_bipartiteToHS A Ψ]
  have htr := (isHilbertSchmidt_bipartiteToHS (𝕜 := 𝕜)
    ((A.rTensor H₂).completion Ψ)).operatorTrace_comp_comm
    (isHilbertSchmidt_bipartiteToHS (𝕜 := 𝕜) Φ).adjoint
  rw [htr, ← hilbertSchmidtInner_bipartiteToHS]
  simp only [operatorTrace_def, comp_apply, adjoint_inner_right,
    PaperLib.ContinuousLinearMap.hilbertSchmidtInner_def]

/-- **Total trace identity for the partial trace.**
`Tr_{H₁}(Tr_{H₂}(|Ψ⟩⟨Φ|)) = ⟪Φ, Ψ⟫_𝕜`. -/
@[simp]
theorem operatorTrace_partialTraceSnd (Ψ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    (partialTraceSnd Ψ Φ).operatorTrace = ⟪Φ, Ψ⟫_𝕜 := by
  have hid : ((ContinuousLinearMap.id 𝕜 H₁).rTensor H₂).completion Ψ = Ψ := by
    induction Ψ using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq ((ContinuousLinearMap.id 𝕜 H₁).rTensor H₂).completion.continuous
        continuous_id
    | ih x => rw [completion_apply_coe, rTensor_id, id_apply]
  have h := operatorTrace_comp_partialTraceSnd (ContinuousLinearMap.id 𝕜 H₁) Ψ Φ
  rwa [id_comp, hid] at h

end PartialTraceSnd

/-! ### Partial trace over the first factor `Tr_{H₁}(|Ψ⟩⟨Φ|)` -/

section CompletionComm

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]
  {H₁ : Type v} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  {H₂ : Type w} [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- The swap linear isometric equivalence on the completed Hilbert tensor product
`UniformSpace.Completion (H₁ ⊗[𝕜] H₂) ≃ₗᵢ[𝕜] UniformSpace.Completion (H₂ ⊗[𝕜] H₁)`. -/
noncomputable def completionCommIsometry :
    UniformSpace.Completion (H₁ ⊗[𝕜] H₂) ≃ₗᵢ[𝕜] UniformSpace.Completion (H₂ ⊗[𝕜] H₁) where
  toFun := (TensorProduct.commIsometry 𝕜 H₁ H₂).toLinearIsometry.toContinuousLinearMap.completion
  invFun := (TensorProduct.commIsometry 𝕜 H₂ H₁).toLinearIsometry.toContinuousLinearMap.completion
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv Ψ := by
    let f := (TensorProduct.commIsometry 𝕜 H₁ H₂).toLinearIsometry.toContinuousLinearMap.completion
    let g := (TensorProduct.commIsometry 𝕜 H₂ H₁).toLinearIsometry.toContinuousLinearMap.completion
    change g (f Ψ) = Ψ
    induction Ψ using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (g.continuous.comp f.continuous) continuous_id
    | ih x =>
      simp only [f, g, completion_apply_coe]
      exact congrArg ((↑) : (H₁ ⊗[𝕜] H₂) → UniformSpace.Completion (H₁ ⊗[𝕜] H₂))
        ((TensorProduct.commIsometry 𝕜 H₁ H₂).symm_apply_apply x)
  right_inv Ψ := by
    let f := (TensorProduct.commIsometry 𝕜 H₁ H₂).toLinearIsometry.toContinuousLinearMap.completion
    let g := (TensorProduct.commIsometry 𝕜 H₂ H₁).toLinearIsometry.toContinuousLinearMap.completion
    change f (g Ψ) = Ψ
    induction Ψ using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (f.continuous.comp g.continuous) continuous_id
    | ih x =>
      simp only [f, g, completion_apply_coe]
      exact congrArg ((↑) : (H₂ ⊗[𝕜] H₁) → UniformSpace.Completion (H₂ ⊗[𝕜] H₁))
        ((TensorProduct.commIsometry 𝕜 H₂ H₁).symm_apply_apply x)
  norm_map' Ψ := by
    let f := (TensorProduct.commIsometry 𝕜 H₁ H₂).toLinearIsometry.toContinuousLinearMap.completion
    change ‖f Ψ‖ = ‖Ψ‖
    induction Ψ using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (continuous_norm.comp f.continuous) continuous_norm
    | ih x =>
      simp only [f, completion_apply_coe, Completion.norm_coe]
      exact (TensorProduct.commIsometry 𝕜 H₁ H₂).norm_map x

/-- Definitional formula for `ContinuousLinearMap.completionCommIsometry`. -/
theorem completionCommIsometry_def (Ψ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    completionCommIsometry (𝕜 := 𝕜) Ψ =
      (TensorProduct.commIsometry 𝕜 H₁ H₂).toLinearIsometry.toContinuousLinearMap.completion Ψ :=
  (rfl)

@[simp, grind =]
theorem completionCommIsometry_coe_tmul (u : H₁) (v : H₂) :
    completionCommIsometry (𝕜 := 𝕜)
        ((u ⊗ₜ[𝕜] v : H₁ ⊗[𝕜] H₂) : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) =
      ((v ⊗ₜ[𝕜] u : H₂ ⊗[𝕜] H₁) : UniformSpace.Completion (H₂ ⊗[𝕜] H₁)) := by
  rw [completionCommIsometry_def, completion_apply_coe]; rfl

end CompletionComm

section PartialTraceFst

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜]
  {H₁ : Type v} [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  {H₂ : Type w} [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- **Partial trace over the first factor `H₁`.**
For bipartite states `Ψ, Φ ∈ UniformSpace.Completion (H₁ ⊗[𝕜] H₂)`,
`partialTraceFst Ψ Φ : H₂ →L[𝕜] H₂` represents `Tr_{H₁}(|Ψ⟩⟨Φ|)`, defined via the swap isometry
as `partialTraceSnd (completionCommIsometry Ψ) (completionCommIsometry Φ)`. -/
noncomputable def partialTraceFst (Ψ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    H₂ →L[𝕜] H₂ :=
  partialTraceSnd (completionCommIsometry (𝕜 := 𝕜) Ψ) (completionCommIsometry (𝕜 := 𝕜) Φ)

/-- Definitional formula for `ContinuousLinearMap.partialTraceFst`. -/
theorem partialTraceFst_def (Ψ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    partialTraceFst Ψ Φ =
      partialTraceSnd (completionCommIsometry (𝕜 := 𝕜) Ψ)
        (completionCommIsometry (𝕜 := 𝕜) Φ) := (rfl)

@[simp, grind =]
theorem partialTraceFst_coe_tmul (u₁ u₂ : H₁) (v₁ v₂ : H₂) :
    partialTraceFst
        ((u₁ ⊗ₜ[𝕜] v₁ : H₁ ⊗[𝕜] H₂) : UniformSpace.Completion (H₁ ⊗[𝕜] H₂))
        ((u₂ ⊗ₜ[𝕜] v₂ : H₁ ⊗[𝕜] H₂) : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) =
      ⟪u₂, u₁⟫_𝕜 • rankOne 𝕜 v₁ v₂ := by
  simp [partialTraceFst_def]

theorem partialTraceFst_coe_tmul_self_of_norm_eq_one {u : H₁} (hu : ‖u‖ = 1) (v : H₂) :
    partialTraceFst
        ((u ⊗ₜ[𝕜] v : H₁ ⊗[𝕜] H₂) : UniformSpace.Completion (H₁ ⊗[𝕜] H₂))
        ((u ⊗ₜ[𝕜] v : H₁ ⊗[𝕜] H₂) : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) =
      rankOne 𝕜 v v := by
  rw [partialTraceFst_coe_tmul, inner_self_eq_norm_sq_to_K, hu]; simp

theorem nuclearENorm_partialTraceFst_le (Ψ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    (partialTraceFst Ψ Φ).nuclearENorm ≤ ENNReal.ofReal (‖Ψ‖ * ‖Φ‖) := by
  simpa only [partialTraceFst_def, LinearIsometryEquiv.norm_map] using
    nuclearENorm_partialTraceSnd_le (completionCommIsometry (𝕜 := 𝕜) Ψ)
      (completionCommIsometry (𝕜 := 𝕜) Φ)

theorem partialTraceFst_mem_traceClass (Ψ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    partialTraceFst Ψ Φ ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H₂ H₂).finiteSubmodule :=
  partialTraceSnd_mem_traceClass _ _

theorem nuclearENorm_partialTraceFst_self_sub_le (Ψ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    (partialTraceFst Ψ Ψ - partialTraceFst Φ Φ).nuclearENorm ≤
      ENNReal.ofReal ((‖Ψ‖ + ‖Φ‖) * ‖Ψ - Φ‖) := by
  simpa only [partialTraceFst_def, ← map_sub, LinearIsometryEquiv.norm_map] using
    nuclearENorm_partialTraceSnd_self_sub_le (completionCommIsometry (𝕜 := 𝕜) Ψ)
      (completionCommIsometry (𝕜 := 𝕜) Φ)

theorem nuclearENorm_partialTraceFst_self_sub_le_of_norm_eq_one
    {Ψ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)} (hΨ : ‖Ψ‖ = 1) (hΦ : ‖Φ‖ = 1) :
    (partialTraceFst Ψ Ψ - partialTraceFst Φ Φ).nuclearENorm ≤
      ENNReal.ofReal (2 * ‖Ψ - Φ‖) := by
  simpa [hΨ, hΦ, one_add_one_eq_two] using nuclearENorm_partialTraceFst_self_sub_le Ψ Φ

theorem isSelfAdjoint_partialTraceFst_self (Ψ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    IsSelfAdjoint (partialTraceFst Ψ Ψ) :=
  isSelfAdjoint_partialTraceSnd_self _

theorem isPositive_partialTraceFst_self (Ψ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    (partialTraceFst Ψ Ψ).IsPositive :=
  isPositive_partialTraceSnd_self _

/-- **Expectation / trace duality identity for `partialTraceFst`.**
For every bounded operator `B : H₂ →L[𝕜] H₂` and bipartite states `Ψ, Φ`,
`Tr_{H₂}(B ∘ Tr_{H₁}(|Ψ⟩⟨Φ|)) = ⟪Φ, (1 ⊗ B) Ψ⟫_𝕜`. -/
theorem operatorTrace_comp_partialTraceFst (B : H₂ →L[𝕜] H₂)
    (Ψ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    (B ∘L partialTraceFst Ψ Φ).operatorTrace = ⟪Φ, (B.lTensor H₁).completion Ψ⟫_𝕜 := by
  rw [partialTraceFst_def, operatorTrace_comp_partialTraceSnd]
  have hcomm : (B.rTensor H₁).completion (completionCommIsometry (𝕜 := 𝕜) Ψ) =
      completionCommIsometry (𝕜 := 𝕜) ((B.lTensor H₁).completion Ψ) := by
    induction Ψ using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq
        ((B.rTensor H₁).completion.continuous.comp (completionCommIsometry (𝕜 := 𝕜)).continuous)
        ((completionCommIsometry (𝕜 := 𝕜)).continuous.comp (B.lTensor H₁).completion.continuous)
    | ih x =>
      simp only [completionCommIsometry_def, completion_apply_coe]
      exact congrArg ((↑) : (H₂ ⊗[𝕜] H₁) → UniformSpace.Completion (H₂ ⊗[𝕜] H₁))
        (DFunLike.congr_fun (rTensor_comp_commIsometry (G := H₁) B) x)
  rw [hcomm, (completionCommIsometry (𝕜 := 𝕜)).inner_map_map]

@[simp]
theorem operatorTrace_partialTraceFst (Ψ Φ : UniformSpace.Completion (H₁ ⊗[𝕜] H₂)) :
    (partialTraceFst Ψ Φ).operatorTrace = ⟪Φ, Ψ⟫_𝕜 := by
  rw [partialTraceFst_def, operatorTrace_partialTraceSnd,
    (completionCommIsometry (𝕜 := 𝕜)).inner_map_map]

end PartialTraceFst

/-! ### Non-vacuity witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- **Concrete `[Nontrivial]` witnesses on `ℂ² ⊗ ℂ²`.**
Exhibits two unit states `Ψ_prod` and `Ψ_bell` in
`UniformSpace.Completion (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2))`:
1. the product state `e₀ ⊗ e₀`, whose partial trace is the rank-one projection `|e₀⟩⟨e₀|`, and
2. the maximally entangled Bell state `(e₀ ⊗ e₀ + e₁ ⊗ e₁) / √2`, whose partial trace is
   `(1/2) • id`, which has trace `1`, is positive, and is not of the form `rankOne ℂ u v`. -/
theorem exists_product_and_bell_partialTraceSnd_witness :
    let H := EuclideanSpace ℂ (Fin 2)
    let e := EuclideanSpace.basisFun (Fin 2) ℂ
    ∃ Ψ_prod Ψ_bell : UniformSpace.Completion (H ⊗[ℂ] H),
      ‖Ψ_prod‖ = 1 ∧
      partialTraceSnd Ψ_prod Ψ_prod = rankOne ℂ (e 0) (e 0) ∧
      ‖Ψ_bell‖ = 1 ∧
      partialTraceSnd Ψ_bell Ψ_bell = ((2 : ℂ)⁻¹) • ContinuousLinearMap.id ℂ H ∧
      (partialTraceSnd Ψ_bell Ψ_bell).operatorTrace = 1 ∧
      ∀ u v : H, partialTraceSnd Ψ_bell Ψ_bell ≠ rankOne ℂ u v := by
  intro H e
  let e0 : H := e 0; let e1 : H := e 1
  have he0_norm : ‖e0‖ = 1 := e.orthonormal.1 0
  have he1_norm : ‖e1‖ = 1 := e.orthonormal.1 1
  have he01 : ⟪e0, e1⟫_ℂ = 0 := e.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  have he10 : ⟪e1, e0⟫_ℂ = 0 := e.orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)
  let t00 : UniformSpace.Completion (H ⊗[ℂ] H) := ((e0 ⊗ₜ[ℂ] e0 : H ⊗[ℂ] H) : _)
  let t11 : UniformSpace.Completion (H ⊗[ℂ] H) := ((e1 ⊗ₜ[ℂ] e1 : H ⊗[ℂ] H) : _)
  let c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let Ψ_bell : UniformSpace.Completion (H ⊗[ℂ] H) := c • (t00 + t11)
  have hprod_norm : ‖t00‖ = 1 := by
    simp [t00, Completion.norm_coe, TensorProduct.norm_tmul, he0_norm]
  have hinner_00 : ⟪t00, t00⟫_ℂ = 1 := by simp [t00, inner_self_eq_norm_sq_to_K, he0_norm]
  have hinner_11 : ⟪t11, t11⟫_ℂ = 1 := by simp [t11, inner_self_eq_norm_sq_to_K, he1_norm]
  have hinner_01 : ⟪t00, t11⟫_ℂ = 0 := by
    simp [t00, t11, Completion.inner_coe, TensorProduct.inner_tmul, he01]
  have hinner_10 : ⟪t11, t00⟫_ℂ = 0 := by
    simp [t00, t11, Completion.inner_coe, TensorProduct.inner_tmul, he10]
  have hc_mul : starRingEnd ℂ c * c = (2 : ℂ)⁻¹ := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      norm_cast; exact Real.mul_self_sqrt (by norm_num)
    simp only [c, map_inv₀, Complex.conj_ofReal, ← mul_inv, hsq]
  have hbell_inner : ⟪Ψ_bell, Ψ_bell⟫_ℂ = 1 := by
    simp only [Ψ_bell, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      hinner_00, hinner_11, hinner_01, hinner_10, add_zero, zero_add]
    have hrew : c * ((starRingEnd ℂ) c * 1 + (starRingEnd ℂ) c * 1) =
        2 * ((starRingEnd ℂ) c * c) := by ring
    rw [hrew, hc_mul]; norm_num
  have hbell_norm : ‖Ψ_bell‖ = 1 := by
    have hsq : ‖Ψ_bell‖ ^ 2 = 1 := by
      have hre := congrArg RCLike.re hbell_inner
      rwa [inner_self_eq_norm_sq, RCLike.one_re] at hre
    nlinarith [norm_nonneg Ψ_bell]
  have hbell_pt : partialTraceSnd Ψ_bell Ψ_bell = ((2 : ℂ)⁻¹) • ContinuousLinearMap.id ℂ H := by
    have h1 : partialTraceSnd Ψ_bell Ψ_bell =
        ((2 : ℂ)⁻¹) • (rankOne ℂ e0 e0 + rankOne ℂ e1 e1) := by
      simp only [Ψ_bell, partialTraceSnd_smul_left, partialTraceSnd_smul_right,
        partialTraceSnd_add_left, partialTraceSnd_add_right]
      rw [← smul_add, smul_smul, hc_mul]
      simp [t00, t11, he01, he10, inner_self_eq_norm_sq_to_K, he0_norm, he1_norm]
    rw [h1]; congr 1
    refine ContinuousLinearMap.ext fun x ↦ ?_
    have hx := e.sum_repr' x; rw [Fin.sum_univ_two] at hx
    simpa [e0, e1, rankOne_apply] using hx
  refine ⟨t00, Ψ_bell, hprod_norm, partialTraceSnd_coe_tmul_self_of_norm_eq_one e0 he0_norm,
    hbell_norm, hbell_pt, by rw [operatorTrace_partialTraceSnd, hbell_inner], fun u v hEq ↦ ?_⟩
  have h0 : ((2 : ℂ)⁻¹) • e0 = ⟪v, e0⟫_ℂ • u := by
    simpa [hbell_pt, rankOne_apply] using DFunLike.congr_fun hEq e0
  have h1 : ((2 : ℂ)⁻¹) • e1 = ⟪v, e1⟫_ℂ • u := by
    simpa [hbell_pt, rankOne_apply] using DFunLike.congr_fun hEq e1
  have hu0 : ⟪v, e0⟫_ℂ ≠ 0 := fun hz ↦ by
    rw [hz, zero_smul] at h0
    exact smul_ne_zero (by norm_num) (e.orthonormal.ne_zero 0) h0
  let α : ℂ := ⟪v, e0⟫_ℂ; let β : ℂ := ⟪v, e1⟫_ℂ
  have h2u : u = (α⁻¹ * (2 : ℂ)⁻¹) • e0 := by
    calc u = α⁻¹ • (α • u) := by rw [smul_smul, inv_mul_cancel₀ hu0, one_smul]
      _ = (α⁻¹ * (2 : ℂ)⁻¹) • e0 := by rw [← h0, smul_smul]
  have he1_eq : e1 = (2 * β * (α⁻¹ * (2 : ℂ)⁻¹)) • e0 := by
    calc e1 = (2 : ℂ) • (((2 : ℂ)⁻¹) • e1) := by rw [smul_smul]; norm_num
      _ = (2 * β * (α⁻¹ * (2 : ℂ)⁻¹)) • e0 := by rw [h1, h2u, smul_smul, smul_smul]
  have hcontr : ⟪e1, e1⟫_ℂ = 0 := by
    conv_rhs => rw [← mul_zero (2 * β * (α⁻¹ * (2 : ℂ)⁻¹))]
    rw [← he10, ← inner_smul_right, ← he1_eq]
  exact one_ne_zero ((by simp [inner_self_eq_norm_sq_to_K, he1_norm] : ⟪e1, e1⟫_ℂ = 1).symm.trans
    hcontr)

end Witnesses

end ContinuousLinearMap
