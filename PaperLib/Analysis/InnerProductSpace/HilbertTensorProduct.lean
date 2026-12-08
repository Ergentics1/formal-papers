module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.LinearMapCompletion
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic

import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Basic
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Hilbert Space Tensor Products, Tensor Operators, and Separability

This file constructs the completed tensor product `HilbertTensorProduct 𝕜 E F` of two real or
complex inner product spaces, its elementary pure tensors `tmulH 𝕜 x y`, functorial tensor maps
`HilbertTensorProduct.map f g` of continuous linear maps together with their adjoints and unitary
invariance, tensor products of arbitrary (possibly infinite) Hilbert bases
`HilbertBasis.hilbertTensorProduct`, separability and index-countability theorems for orthonormal
families and `ℓ^p` spaces, iterated Hilbert tensor powers `HilbertTensorPower 𝕜 E n`, and
concrete non-vacuity witnesses on `lp (fun _ : ℕ ↦ ℂ) 2` and `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `InnerProductSpace.HilbertTensorProduct`, `InnerProductSpace.tmulH`,
  `InnerProductSpace.tmulH_def`, `InnerProductSpace.inner_tmulH`, `InnerProductSpace.norm_tmulH`,
  `InnerProductSpace.tmulH_zero_left`, `InnerProductSpace.tmulH_zero_right`,
  `InnerProductSpace.tmulH_add_left`, `InnerProductSpace.tmulH_add_right`,
  `InnerProductSpace.tmulH_smul_left`, `InnerProductSpace.tmulH_smul_right`,
  `InnerProductSpace.continuous_tmulH`: the Hilbert space tensor product
  `UniformSpace.Completion (E ⊗[𝕜] F)` and elementary pure tensors.
* `Orthonormal.tmulH`, `InnerProductSpace.HilbertTensorProduct.dense_span_tmulH`,
  `InnerProductSpace.HilbertTensorProduct.ext`,
  `InnerProductSpace.HilbertTensorProduct.ext_inner_left`,
  `InnerProductSpace.HilbertTensorProduct.ext_inner_right`,
  `InnerProductSpace.HilbertTensorProduct.finiteDimensionalEquiv`,
  `InnerProductSpace.HilbertTensorProduct.finiteDimensionalEquiv_tmul`: orthonormality of pure
  tensors, density of their linear span, inner-product extensionality, and finite-dimensional
  identification.
* `InnerProductSpace.HilbertTensorProduct.map`, `InnerProductSpace.HilbertTensorProduct.map_def`,
  `InnerProductSpace.HilbertTensorProduct.map_tmulH`,
  `InnerProductSpace.HilbertTensorProduct.map_id`,
  `InnerProductSpace.HilbertTensorProduct.map_comp`,
  `InnerProductSpace.HilbertTensorProduct.map_mul`,
  `InnerProductSpace.HilbertTensorProduct.map_smul_left`,
  `InnerProductSpace.HilbertTensorProduct.map_smul_right`,
  `InnerProductSpace.HilbertTensorProduct.norm_map_le`,
  `InnerProductSpace.HilbertTensorProduct.adjoint_map`,
  `InnerProductSpace.HilbertTensorProduct.unitary_map`: continuous linear tensor maps, operator
  norm bound, adjoints, and preservation of unitary operators.
* `InnerProductSpace.HilbertTensorProduct.orthogonal_span_range_tmulH_eq_bot`,
  `HilbertBasis.hilbertTensorProduct`, `HilbertBasis.hilbertTensorProduct_apply`,
  `HilbertBasis.hilbertTensorProduct_apply'`, `HilbertBasis.hilbertTensorProduct_repr_tmulH`,
  `HilbertBasis.tsum_norm_sq_inner_hilbertTensorProduct`,
  `InnerProductSpace.HilbertTensorProduct.ext_inner_apply_hilbertBasis`: product Hilbert bases
  without finiteness assumptions, coordinate factorization, Parseval identity, and matrix-entry
  extensionality.
* `HilbertBasis.countable_of_separableSpace`,
  `lp.not_separableSpace_of_not_countable`, `HilbertBasis.separableSpace_of_countable`,
  `InnerProductSpace.HilbertTensorProduct.separableSpace`: countability of Hilbert bases in
  separable spaces, non-separability of uncountable `ℓ^p` spaces, and separability of Hilbert
  tensor products.
* `InnerProductSpace.HilbertTensorPowerSpace`, `InnerProductSpace.hilbertTensorPowerBundle`,
  `InnerProductSpace.HilbertTensorPower`,
  `InnerProductSpace.HilbertTensorPower.instNormedAddCommGroup`,
  `InnerProductSpace.HilbertTensorPower.instInnerProductSpace`,
  `InnerProductSpace.HilbertTensorPower.instCompleteSpace`,
  `InnerProductSpace.HilbertTensorPower.zeroEquiv`,
  `InnerProductSpace.HilbertTensorPower.zeroEquiv_apply`,
  `InnerProductSpace.HilbertTensorPower.zeroEquiv_symm_apply`,
  `InnerProductSpace.HilbertTensorPower.succEquiv`,
  `InnerProductSpace.HilbertTensorPower.succEquiv_apply`,
  `InnerProductSpace.HilbertTensorPower.succEquiv_symm_apply`,
  `InnerProductSpace.HilbertTensorPower.instSeparableSpace`,
  `InnerProductSpace.HilbertTensorPower.separableSpace_lp`: iterated Hilbert tensor powers, their
  Hilbert-space and separability instances, and separability of the completed Fock space.
* `InnerProductSpace.HilbertTensorProduct.exists_nontrivial_witness`: concrete non-vacuity witness
  on `lp (fun _ : ℕ ↦ ℂ) 2` and `EuclideanSpace ℂ (Fin 2)`.
-/

@[expose] public section
noncomputable section

open scoped ENNReal InnerProductSpace TensorProduct

namespace InnerProductSpace

section ElementaryTensor

/-- The Hilbert space tensor product of two inner product spaces over `𝕜`, defined as the uniform
completion of the algebraic tensor product `E ⊗[𝕜] F`. -/
abbrev HilbertTensorProduct (𝕜 E F : Type*) [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] :=
  UniformSpace.Completion (E ⊗[𝕜] F)

/-- The elementary pure tensor `tmulH 𝕜 x y` in `HilbertTensorProduct 𝕜 E F`. -/
def tmulH (𝕜 : Type*) {E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (x : E) (y : F) : HilbertTensorProduct 𝕜 E F :=
  ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : UniformSpace.Completion (E ⊗[𝕜] F))

/-- Definitional unfolding of `tmulH`. -/
theorem tmulH_def (𝕜 : Type*) {E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (x : E) (y : F) :
    tmulH 𝕜 x y = ((x ⊗ₜ[𝕜] y : E ⊗[𝕜] F) : UniformSpace.Completion (E ⊗[𝕜] F)) :=
  rfl

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Inner product of two elementary pure tensors in `HilbertTensorProduct 𝕜 E F`. -/
@[simp]
theorem inner_tmulH (x x' : E) (y y' : F) :
    inner 𝕜 (tmulH 𝕜 x y) (tmulH 𝕜 x' y') = inner 𝕜 x x' * inner 𝕜 y y' := by
  simp only [tmulH_def, UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]

/-- Norm of an elementary pure tensor in `HilbertTensorProduct 𝕜 E F`. -/
@[simp]
theorem norm_tmulH (x : E) (y : F) : ‖tmulH 𝕜 x y‖ = ‖x‖ * ‖y‖ := by
  simp only [tmulH_def, UniformSpace.Completion.norm_coe, TensorProduct.norm_tmul]

/-- Left zero absorption for `tmulH`. -/
@[simp]
theorem tmulH_zero_left (y : F) : tmulH 𝕜 (0 : E) y = 0 := by
  simp only [tmulH_def, TensorProduct.zero_tmul, UniformSpace.Completion.coe_zero]

/-- Right zero absorption for `tmulH`. -/
@[simp]
theorem tmulH_zero_right (x : E) : tmulH 𝕜 x (0 : F) = 0 := by
  simp only [tmulH_def, TensorProduct.tmul_zero, UniformSpace.Completion.coe_zero]

/-- Left additivity of `tmulH`. -/
theorem tmulH_add_left (x₁ x₂ : E) (y : F) :
    tmulH 𝕜 (x₁ + x₂) y = tmulH 𝕜 x₁ y + tmulH 𝕜 x₂ y := by
  simp only [tmulH_def, TensorProduct.add_tmul, UniformSpace.Completion.coe_add]

/-- Right additivity of `tmulH`. -/
theorem tmulH_add_right (x : E) (y₁ y₂ : F) :
    tmulH 𝕜 x (y₁ + y₂) = tmulH 𝕜 x y₁ + tmulH 𝕜 x y₂ := by
  simp only [tmulH_def, TensorProduct.tmul_add, UniformSpace.Completion.coe_add]

/-- Left scalar homogeneity of `tmulH`. -/
theorem tmulH_smul_left (c : 𝕜) (x : E) (y : F) :
    tmulH 𝕜 (c • x) y = c • tmulH 𝕜 x y := by
  rw [tmulH_def, ← TensorProduct.smul_tmul', UniformSpace.Completion.coe_smul, ← tmulH_def]

/-- Right scalar homogeneity of `tmulH`. -/
theorem tmulH_smul_right (c : 𝕜) (x : E) (y : F) :
    tmulH 𝕜 x (c • y) = c • tmulH 𝕜 x y := by
  simp only [tmulH_def, TensorProduct.tmul_smul, UniformSpace.Completion.coe_smul]

/-- Continuity of the elementary tensor map `(x, y) ↦ tmulH 𝕜 x y`. -/
@[fun_prop]
theorem continuous_tmulH : Continuous fun p : E × F ↦ tmulH 𝕜 p.1 p.2 := by
  change Continuous fun p : E × F ↦
    ((p.1 ⊗ₜ[𝕜] p.2 : E ⊗[𝕜] F) : UniformSpace.Completion (E ⊗[𝕜] F))
  exact (UniformSpace.Completion.continuous_coe (α := E ⊗[𝕜] F)).comp
    (TensorProduct.continuous_tmul (𝕜 := 𝕜) (E := E) (F := F))

end ElementaryTensor

end InnerProductSpace

section OrthonormalElementaryTensor

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The Hilbert tensor product of two orthonormal families is orthonormal. -/
theorem Orthonormal.tmulH {ι₁ ι₂ : Type*} {v₁ : ι₁ → E} {v₂ : ι₂ → F}
    (hv₁ : Orthonormal 𝕜 v₁) (hv₂ : Orthonormal 𝕜 v₂) :
    Orthonormal 𝕜 fun i : ι₁ × ι₂ ↦ InnerProductSpace.tmulH 𝕜 (v₁ i.1) (v₂ i.2) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [orthonormal_iff_ite.mp, hv₁, hv₂, ← ite_and, and_comm]

end OrthonormalElementaryTensor

namespace InnerProductSpace

namespace HilbertTensorProduct

section ExtAndDensity

variable (𝕜 E F : Type*) [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The linear span of elementary pure tensors is dense in `HilbertTensorProduct 𝕜 E F`. -/
theorem dense_span_tmulH :
    Dense (Submodule.span 𝕜 (Set.range fun p : E × F ↦ tmulH 𝕜 p.1 p.2) :
      Set (HilbertTensorProduct 𝕜 E F)) := by
  refine UniformSpace.Completion.denseRange_coe.mono ?_
  rintro _ ⟨x, rfl⟩
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact Submodule.subset_span ⟨(a, b), rfl⟩
  | add x y hx hy =>
    change ((x + y : E ⊗[𝕜] F) : HilbertTensorProduct 𝕜 E F) ∈
      Submodule.span 𝕜 (Set.range fun p : E × F ↦ tmulH 𝕜 p.1 p.2)
    rw [UniformSpace.Completion.coe_add]
    exact Submodule.add_mem _ hx hy

variable {𝕜 E F}

/-- Continuous linear maps out of `HilbertTensorProduct 𝕜 E F` into a Hausdorff topological
`𝕜`-module are determined by their values on elementary pure tensors. -/
theorem ext {M : Type*} [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M] [T2Space M]
    {φ ψ : HilbertTensorProduct 𝕜 E F →L[𝕜] M}
    (h : ∀ x y, φ (tmulH 𝕜 x y) = ψ (tmulH 𝕜 x y)) : φ = ψ :=
  ContinuousLinearMap.ext_on (dense_span_tmulH 𝕜 E F)
    (by rintro _ ⟨⟨x, y⟩, rfl⟩; exact h x y)

/-- Two elements of `HilbertTensorProduct 𝕜 E F` agree if their right inner products with every
elementary pure tensor agree. -/
theorem ext_inner_right {x y : HilbertTensorProduct 𝕜 E F}
    (h : ∀ a b, inner 𝕜 x (tmulH 𝕜 a b) = inner 𝕜 y (tmulH 𝕜 a b)) : x = y :=
  innerSL_inj.mp <| ContinuousLinearMap.ext_on (dense_span_tmulH 𝕜 E F)
    (by rintro _ ⟨⟨a, b⟩, rfl⟩; exact h a b)

/-- Two elements of `HilbertTensorProduct 𝕜 E F` agree if their left inner products with every
elementary pure tensor agree. -/
theorem ext_inner_left {x y : HilbertTensorProduct 𝕜 E F}
    (h : ∀ a b, inner 𝕜 (tmulH 𝕜 a b) x = inner 𝕜 (tmulH 𝕜 a b) y) : x = y :=
  ext_inner_right fun a b ↦ by
    rw [← inner_conj_symm x (tmulH 𝕜 a b), ← inner_conj_symm y (tmulH 𝕜 a b), h a b]

/-- For finite-dimensional inner product spaces, the algebraic tensor product is canonically
unitarily equivalent to the Hilbert tensor product. -/
def finiteDimensionalEquiv [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] :
    (E ⊗[𝕜] F) ≃ₗᵢ[𝕜] HilbertTensorProduct 𝕜 E F :=
  LinearIsometryEquiv.ofSurjective UniformSpace.Completion.toComplₗᵢ <| by
    have hcomp : CompleteSpace (E ⊗[𝕜] F) := TensorProduct.instCompleteSpaceOfFiniteDimensional
    rw [← Set.range_eq_univ, UniformSpace.Completion.coe_toComplₗᵢ,
      ← UniformSpace.Completion.denseRange_coe.closure_eq, IsClosed.closure_eq]
    exact (UniformSpace.Completion.isUniformInducing_coe (E ⊗[𝕜] F)).isComplete_range.isClosed

/-- On pure tensors, `finiteDimensionalEquiv` agrees with `tmulH`. -/
@[simp]
theorem finiteDimensionalEquiv_tmul [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (x : E) (y : F) :
    finiteDimensionalEquiv (x ⊗ₜ[𝕜] y) = tmulH 𝕜 x y :=
  rfl

end ExtAndDensity

section Map

variable {𝕜 : Type*} [RCLike 𝕜]
  {E₁ E₂ E₃ F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
  [NormedAddCommGroup E₃] [InnerProductSpace 𝕜 E₃]
  [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]
  [NormedAddCommGroup F₃] [InnerProductSpace 𝕜 F₃]

/-- The continuous linear tensor product map `HilbertTensorProduct 𝕜 E₁ F₁ →L[𝕜]
HilbertTensorProduct 𝕜 E₂ F₂` induced by continuous linear maps `f` and `g`. -/
def map (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    HilbertTensorProduct 𝕜 E₁ F₁ →L[𝕜] HilbertTensorProduct 𝕜 E₂ F₂ :=
  (TensorProduct.mapL f g).completion

/-- Definitional unfolding of `HilbertTensorProduct.map`. -/
theorem map_def (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    HilbertTensorProduct.map f g = (TensorProduct.mapL f g).completion :=
  rfl

/-- Action of `HilbertTensorProduct.map` on elementary pure tensors. -/
@[simp]
theorem map_tmulH (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) (x : E₁) (y : F₁) :
    HilbertTensorProduct.map f g (tmulH 𝕜 x y) = tmulH 𝕜 (f x) (g y) := by
  rw [map_def, tmulH_def, ContinuousLinearMap.completion_apply_coe, TensorProduct.mapL_tmul,
    ← tmulH_def]

/-- Functoriality of `HilbertTensorProduct.map` on identity maps. -/
@[simp]
theorem map_id :
    HilbertTensorProduct.map (ContinuousLinearMap.id 𝕜 E₁) (ContinuousLinearMap.id 𝕜 F₁) =
      ContinuousLinearMap.id 𝕜 (HilbertTensorProduct 𝕜 E₁ F₁) := by
  refine HilbertTensorProduct.ext fun x y ↦ ?_
  simp

/-- Functoriality of `HilbertTensorProduct.map` under composition. -/
theorem map_comp (f₁ : E₂ →L[𝕜] E₃) (f₂ : E₁ →L[𝕜] E₂)
    (g₁ : F₂ →L[𝕜] F₃) (g₂ : F₁ →L[𝕜] F₂) :
    HilbertTensorProduct.map (f₁ ∘L f₂) (g₁ ∘L g₂) =
      HilbertTensorProduct.map f₁ g₁ ∘L HilbertTensorProduct.map f₂ g₂ := by
  refine HilbertTensorProduct.ext fun x y ↦ ?_
  simp

/-- Multiplicativity of `HilbertTensorProduct.map` on endomorphisms. -/
theorem map_mul (f₁ f₂ : E₁ →L[𝕜] E₁) (g₁ g₂ : F₁ →L[𝕜] F₁) :
    HilbertTensorProduct.map (f₁ * f₂) (g₁ * g₂) =
      HilbertTensorProduct.map f₁ g₁ * HilbertTensorProduct.map f₂ g₂ :=
  map_comp f₁ f₂ g₁ g₂

/-- Left scalar linearity of `HilbertTensorProduct.map`. -/
theorem map_smul_left (c : 𝕜) (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    HilbertTensorProduct.map (c • f) g = c • HilbertTensorProduct.map f g := by
  refine HilbertTensorProduct.ext fun x y ↦ ?_
  simp [tmulH_smul_left]

/-- Right scalar linearity of `HilbertTensorProduct.map`. -/
theorem map_smul_right (c : 𝕜) (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    HilbertTensorProduct.map f (c • g) = c • HilbertTensorProduct.map f g := by
  refine HilbertTensorProduct.ext fun x y ↦ ?_
  simp [tmulH_smul_right]

/-- Operator norm bound for `HilbertTensorProduct.map`. -/
theorem norm_map_le (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    ‖HilbertTensorProduct.map f g‖ ≤ ‖f‖ * ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  refine UniformSpace.Completion.denseRange_coe.induction_on z
    (isClosed_le (map f g).continuous.norm (continuous_const.mul continuous_norm)) fun w ↦ ?_
  rw [map_def, ContinuousLinearMap.completion_apply_coe, UniformSpace.Completion.norm_coe,
    UniformSpace.Completion.norm_coe]
  exact (TensorProduct.mapL f g).le_opNorm w |>.trans
    (mul_le_mul_of_nonneg_right (TensorProduct.norm_mapL_le f g) (norm_nonneg w))

/-- Adjoint of `HilbertTensorProduct.map f g`. -/
@[simp]
theorem adjoint_map [CompleteSpace E₁] [CompleteSpace E₂]
    [CompleteSpace F₁] [CompleteSpace F₂]
    (f : E₁ →L[𝕜] E₂) (g : F₁ →L[𝕜] F₂) :
    ContinuousLinearMap.adjoint (HilbertTensorProduct.map f g) =
      HilbertTensorProduct.map
        (ContinuousLinearMap.adjoint f) (ContinuousLinearMap.adjoint g) := by
  refine HilbertTensorProduct.ext fun x₂ y₂ ↦ ?_
  refine ext_inner_right fun x₁ y₁ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, map_tmulH, map_tmulH,
    inner_tmulH, inner_tmulH, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]

/-- The Hilbert tensor product of two unitary operators is unitary. -/
theorem unitary_map [CompleteSpace E₁] [CompleteSpace F₁]
    {u : E₁ →L[𝕜] E₁} {v : F₁ →L[𝕜] F₁}
    (hu : u ∈ unitary (E₁ →L[𝕜] E₁)) (hv : v ∈ unitary (F₁ →L[𝕜] F₁)) :
    HilbertTensorProduct.map u v ∈
      unitary (HilbertTensorProduct 𝕜 E₁ F₁ →L[𝕜] HilbertTensorProduct 𝕜 E₁ F₁) := by
  rw [Unitary.mem_iff] at hu hv ⊢
  simp only [ContinuousLinearMap.star_eq_adjoint] at hu hv ⊢
  rw [adjoint_map, ← map_mul, ← map_mul, hu.1, hu.2, hv.1, hv.2]
  simp [ContinuousLinearMap.one_def]

end Map

end HilbertTensorProduct

end InnerProductSpace

section ProductHilbertBasis

variable {ι₁ ι₂ 𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The family of elementary pure tensors built from two Hilbert bases has trivial orthogonal
complement in `HilbertTensorProduct 𝕜 E F`. -/
theorem InnerProductSpace.HilbertTensorProduct.orthogonal_span_range_tmulH_eq_bot
    (b₁ : HilbertBasis ι₁ 𝕜 E) (b₂ : HilbertBasis ι₂ 𝕜 F) :
    (Submodule.span 𝕜 (Set.range fun ij : ι₁ × ι₂ ↦
      InnerProductSpace.tmulH 𝕜 (b₁ ij.1) (b₂ ij.2)))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun z hz ↦ ?_
  rw [Submodule.mem_orthogonal] at hz
  refine InnerProductSpace.HilbertTensorProduct.ext_inner_right fun x y ↦ ?_
  rw [inner_zero_left]
  have hleft : ∀ i : ι₁, inner 𝕜 z (InnerProductSpace.tmulH 𝕜 (b₁ i) y) = 0 := by
    intro i
    have hclm : (innerSL 𝕜 z).comp
        (UniformSpace.Completion.toComplL.comp (TensorProduct.mkL 𝕜 E F (b₁ i))) = 0 := by
      refine ContinuousLinearMap.ext_on
        (Submodule.dense_iff_topologicalClosure_eq_top.mpr b₂.dense_span) ?_
      rintro _ ⟨j, rfl⟩
      simpa [InnerProductSpace.tmulH_def] using
        inner_eq_zero_symm.mp (hz _ (Submodule.subset_span ⟨(i, j), rfl⟩))
    simpa [InnerProductSpace.tmulH_def] using DFunLike.congr_fun hclm y
  have hright : (innerSL 𝕜 z).comp
      (UniformSpace.Completion.toComplL.comp ((TensorProduct.mkL 𝕜 E F).flip y)) = 0 := by
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr b₁.dense_span) ?_
    rintro _ ⟨i, rfl⟩
    simpa [InnerProductSpace.tmulH_def] using hleft i
  simpa [InnerProductSpace.tmulH_def] using DFunLike.congr_fun hright x

/-- The product Hilbert basis `b₁.hilbertTensorProduct b₂` of
`InnerProductSpace.HilbertTensorProduct 𝕜 E F` indexed by `ι₁ × ι₂`, without finiteness
assumptions on the index types. -/
def HilbertBasis.hilbertTensorProduct (b₁ : HilbertBasis ι₁ 𝕜 E) (b₂ : HilbertBasis ι₂ 𝕜 F) :
    HilbertBasis (ι₁ × ι₂) 𝕜 (InnerProductSpace.HilbertTensorProduct 𝕜 E F) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (b₁.orthonormal.tmulH b₂.orthonormal)
    (InnerProductSpace.HilbertTensorProduct.orthogonal_span_range_tmulH_eq_bot b₁ b₂)

/-- The `(i, j)` basis vector of `b₁.hilbertTensorProduct b₂` is
`InnerProductSpace.tmulH 𝕜 (b₁ i) (b₂ j)`. -/
@[simp]
theorem HilbertBasis.hilbertTensorProduct_apply
    (b₁ : HilbertBasis ι₁ 𝕜 E) (b₂ : HilbertBasis ι₂ 𝕜 F) (i : ι₁) (j : ι₂) :
    b₁.hilbertTensorProduct b₂ (i, j) = InnerProductSpace.tmulH 𝕜 (b₁ i) (b₂ j) := by
  rw [HilbertBasis.hilbertTensorProduct, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Uncurried evaluation of `b₁.hilbertTensorProduct b₂` on `ij : ι₁ × ι₂`. -/
theorem HilbertBasis.hilbertTensorProduct_apply'
    (b₁ : HilbertBasis ι₁ 𝕜 E) (b₂ : HilbertBasis ι₂ 𝕜 F) (ij : ι₁ × ι₂) :
    b₁.hilbertTensorProduct b₂ ij = InnerProductSpace.tmulH 𝕜 (b₁ ij.1) (b₂ ij.2) :=
  HilbertBasis.hilbertTensorProduct_apply b₁ b₂ ij.1 ij.2

/-- Coordinates of an elementary pure tensor in `b₁.hilbertTensorProduct b₂`. -/
theorem HilbertBasis.hilbertTensorProduct_repr_tmulH
    (b₁ : HilbertBasis ι₁ 𝕜 E) (b₂ : HilbertBasis ι₂ 𝕜 F)
    (x : E) (y : F) (i : ι₁) (j : ι₂) :
    (b₁.hilbertTensorProduct b₂).repr (InnerProductSpace.tmulH 𝕜 x y) (i, j) =
      b₁.repr x i * b₂.repr y j := by
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.hilbertTensorProduct_apply,
    InnerProductSpace.inner_tmulH, ← HilbertBasis.repr_apply_apply,
    ← HilbertBasis.repr_apply_apply]

/-- Parseval's identity on an elementary pure tensor in `b₁.hilbertTensorProduct b₂`. -/
theorem HilbertBasis.tsum_norm_sq_inner_hilbertTensorProduct
    (b₁ : HilbertBasis ι₁ 𝕜 E) (b₂ : HilbertBasis ι₂ 𝕜 F) (x : E) (y : F) :
    ∑' ij : ι₁ × ι₂,
        ‖inner 𝕜 (InnerProductSpace.tmulH 𝕜 (b₁ ij.1) (b₂ ij.2))
          (InnerProductSpace.tmulH 𝕜 x y)‖ ^ 2 =
      ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have h := (b₁.hilbertTensorProduct b₂).tsum_norm_sq_inner (InnerProductSpace.tmulH 𝕜 x y)
  simpa only [HilbertBasis.hilbertTensorProduct_apply', InnerProductSpace.norm_tmulH, mul_pow]
    using h

/-- Continuous linear maps between Hilbert tensor products are determined by their matrix
entries on product Hilbert bases. -/
theorem InnerProductSpace.HilbertTensorProduct.ext_inner_apply_hilbertBasis
    {κ₁ κ₂ G H : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (b₁ : HilbertBasis ι₁ 𝕜 E) (b₂ : HilbertBasis ι₂ 𝕜 F)
    (c₁ : HilbertBasis κ₁ 𝕜 G) (c₂ : HilbertBasis κ₂ 𝕜 H)
    {A B : InnerProductSpace.HilbertTensorProduct 𝕜 E F →L[𝕜]
      InnerProductSpace.HilbertTensorProduct 𝕜 G H}
    (h : ∀ i₁ j₁ i₂ j₂,
      inner 𝕜 (InnerProductSpace.tmulH 𝕜 (c₁ i₂) (c₂ j₂))
          (A (InnerProductSpace.tmulH 𝕜 (b₁ i₁) (b₂ j₁))) =
        inner 𝕜 (InnerProductSpace.tmulH 𝕜 (c₁ i₂) (c₂ j₂))
          (B (InnerProductSpace.tmulH 𝕜 (b₁ i₁) (b₂ j₁)))) :
    A = B := by
  refine HilbertBasis.ext_inner_apply (b₁.hilbertTensorProduct b₂) (c₁.hilbertTensorProduct c₂) ?_
  rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩
  simpa only [HilbertBasis.hilbertTensorProduct_apply] using h i₁ j₁ i₂ j₂

end ProductHilbertBasis

section Separability

/-- Every Hilbert basis of a separable inner product space has a countable index type. -/
theorem HilbertBasis.countable_of_separableSpace {ι 𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [TopologicalSpace.SeparableSpace E]
    (b : HilbertBasis ι 𝕜 E) : Countable ι :=
  b.orthonormal.countable_of_separableSpace

/-- An `ℓ^p` space over an uncountable index type with nontrivial fibers is not separable. -/
theorem lp.not_separableSpace_of_not_countable {α : Type*} {E : α → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, Nontrivial (E i)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hα : ¬ Countable α) :
    ¬ TopologicalSpace.SeparableSpace (lp E p) := by
  classical
  intro hsep
  choose y hy using fun i : α ↦ exists_ne (0 : E i)
  have hy_pos : ∀ i, 0 < ‖y i‖ := fun i ↦ norm_pos_iff.mpr (hy i)
  let S : ℕ → Set α := fun n ↦ { i : α | (1 : ℝ) / (n + 1) ≤ ‖y i‖ }
  have huniv : (Set.univ : Set α) = ⋃ n : ℕ, S n := by
    ext i
    simp only [Set.mem_univ, Set.mem_iUnion, S, Set.mem_ofPred_eq, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hy_pos i)
    exact ⟨n, hn.le⟩
  have hex : ∃ n : ℕ, ¬ (S n).Countable := by
    by_contra hcnt
    push Not at hcnt
    exact hα (Set.countable_univ_iff.mp (huniv ▸ Set.countable_iUnion hcnt))
  obtain ⟨n, hn⟩ := hex
  have hpos : (0 : ℝ) < 1 / (2 * (n + 1)) := by positivity
  have hsub : Countable (S n) := by
    refine Pairwise.countable_of_isOpen_disjoint
      (s := fun i : S n ↦ Metric.ball (lp.single p i.1 (y i.1)) (1 / (2 * (n + 1)))) ?_
      (fun _ ↦ Metric.isOpen_ball) (fun i ↦ ⟨_, Metric.mem_ball_self hpos⟩)
    intro i j hij
    have hij' : i.1 ≠ j.1 := Subtype.coe_ne_coe.mpr hij
    rw [Function.onFun]
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm]
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    have hnorm : (1 : ℝ) / (n + 1) ≤ ‖lp.single p i.1 (y i.1) - lp.single p j.1 (y j.1)‖ := by
      calc (1 : ℝ) / (n + 1)
          ≤ ‖y i.1‖ := i.2
        _ = ‖(lp.single p i.1 (y i.1) - lp.single p j.1 (y j.1)) i.1‖ := by
            rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self,
              lp.single_apply_ne p j.1 (y j.1) hij', sub_zero]
        _ ≤ ‖lp.single p i.1 (y i.1) - lp.single p j.1 (y j.1)‖ :=
            lp.norm_apply_le_norm hp0 _ i.1
    have hhalf : (1 : ℝ) / (2 * (n + 1)) + 1 / (2 * (n + 1)) = 1 / (n + 1) := by
      field_simp
      ring
    linarith
  exact hn hsub

/-- An inner product space admitting a countable Hilbert basis is separable. -/
theorem HilbertBasis.separableSpace_of_countable {ι 𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Countable ι]
    (b : HilbertBasis ι 𝕜 E) : TopologicalSpace.SeparableSpace E := by
  have hprop : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hsep : TopologicalSpace.SeparableSpace (lp (fun _ : ι ↦ 𝕜) 2) :=
    lp.separableSpace ENNReal.ofNat_ne_top
  exact b.repr.symm.surjective.denseRange.separableSpace b.repr.symm.continuous

/-- The Hilbert tensor product of two separable inner product spaces is separable. -/
theorem InnerProductSpace.HilbertTensorProduct.separableSpace {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [TopologicalSpace.SeparableSpace E] [TopologicalSpace.SeparableSpace F] :
    TopologicalSpace.SeparableSpace (InnerProductSpace.HilbertTensorProduct 𝕜 E F) := by
  have hprop : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨q, hq_cnt, hq_dense⟩ := TopologicalSpace.exists_countable_dense 𝕜
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense E
  obtain ⟨t, ht_cnt, ht_dense⟩ := TopologicalSpace.exists_countable_dense F
  have hcq : Countable q := hq_cnt.to_subtype
  have hcs : Countable s := hs_cnt.to_subtype
  have hct : Countable t := ht_cnt.to_subtype
  let φ : 𝕜 × E × F → InnerProductSpace.HilbertTensorProduct 𝕜 E F :=
    fun p ↦ p.1 • InnerProductSpace.tmulH 𝕜 p.2.1 p.2.2
  let f : List (q × s × t) → InnerProductSpace.HilbertTensorProduct 𝕜 E F :=
    fun l ↦ (l.map fun p ↦ φ (p.1, p.2.1, p.2.2)).sum
  let D : Set (InnerProductSpace.HilbertTensorProduct 𝕜 E F) := Set.range f
  refine ⟨D, Set.countable_range f, ?_⟩
  have h0 : (0 : InnerProductSpace.HilbertTensorProduct 𝕜 E F) ∈ closure D :=
    subset_closure ⟨[], rfl⟩
  have hadd : ∀ u ∈ closure D, ∀ v ∈ closure D, u + v ∈ closure D := by
    intro u hu v hv
    have huv : (u, v) ∈ closure (D ×ˢ D) := (closure_prod_eq (s := D) (t := D)).symm ▸ ⟨hu, hv⟩
    let addFn : InnerProductSpace.HilbertTensorProduct 𝕜 E F ×
        InnerProductSpace.HilbertTensorProduct 𝕜 E F →
        InnerProductSpace.HilbertTensorProduct 𝕜 E F := fun p ↦ p.1 + p.2
    have himg : u + v ∈ closure (addFn '' (D ×ˢ D)) :=
      image_closure_subset_closure_image (f := addFn) continuous_add ⟨(u, v), huv, rfl⟩
    refine closure_mono ?_ himg
    rintro _ ⟨⟨_, _⟩, ⟨⟨l₁, rfl⟩, ⟨l₂, rfl⟩⟩, rfl⟩
    exact ⟨l₁ ++ l₂, by simp [f, addFn]⟩
  have hcont_φ : Continuous φ :=
    Continuous.smul continuous_fst (InnerProductSpace.continuous_tmulH.comp continuous_snd)
  have hdense_prod : Dense (q ×ˢ (s ×ˢ t)) := hq_dense.prod (hs_dense.prod ht_dense)
  have hbase : ∀ (c : 𝕜) (x : E) (y : F), φ (c, x, y) ∈ closure D := by
    intro c x y
    have hmem : (c, x, y) ∈ closure (q ×ˢ (s ×ˢ t)) := hdense_prod.closure_eq ▸ Set.mem_univ _
    refine closure_mono ?_ (image_closure_subset_closure_image hcont_φ ⟨(c, x, y), hmem, rfl⟩)
    rintro _ ⟨⟨c₀, x₀, y₀⟩, ⟨hc₀, hx₀, hy₀⟩, rfl⟩
    exact ⟨[⟨⟨c₀, hc₀⟩, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩], by simp [f]⟩
  have hspan : ∀ w ∈ Submodule.span 𝕜
        (Set.range fun p : E × F ↦ InnerProductSpace.tmulH 𝕜 p.1 p.2),
      ∀ c : 𝕜, c • w ∈ closure D := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨⟨x, y⟩, rfl⟩ := h
      intro c
      exact hbase c x y
    | zero =>
      intro c
      simpa only [smul_zero] using h0
    | add u v _ _ hu hv =>
      intro c
      simpa only [smul_add] using hadd _ (hu c) _ (hv c)
    | smul a u _ hu =>
      intro c
      simpa only [smul_smul] using hu (c * a)
  rw [dense_iff_closure_eq]
  apply Set.eq_univ_of_univ_subset
  rw [← (InnerProductSpace.HilbertTensorProduct.dense_span_tmulH 𝕜 E F).closure_eq]
  exact closure_minimal (fun w hw ↦ by simpa only [one_smul] using hspan w hw 1)
    isClosed_closure

end Separability

namespace InnerProductSpace

section TensorPower

universe u v

/-- Bundled Hilbert space in universe `max u v` used to define iterated Hilbert tensor powers by
structural recursion on `ℕ`. -/
structure HilbertTensorPowerSpace (𝕜 : Type u) [RCLike 𝕜] : Type (max u v + 1) where
  /-- Underlying carrier type. -/
  carrier : Type (max u v)
  /-- Normed additive commutative group structure on `carrier`. -/
  instNACG : NormedAddCommGroup carrier
  /-- Inner product space structure on `carrier`. -/
  instIPS : @InnerProductSpace 𝕜 carrier _ instNACG.toSeminormedAddCommGroup
  /-- Completeness of `carrier`. -/
  instCS : @CompleteSpace carrier instNACG.toUniformSpace

/-- Recursive construction of iterated Hilbert tensor power spaces. -/
@[reducible]
def hilbertTensorPowerBundle (𝕜 : Type u) (E : Type v) [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    ℕ → HilbertTensorPowerSpace.{u, v} 𝕜
  | 0 =>
    let instULiftIPS : InnerProductSpace 𝕜 (ULift.{v} 𝕜) :=
      { __ := ULift.normedSpace (𝕜 := 𝕜) (E := 𝕜)
        inner := fun x y ↦ inner 𝕜 x.down y.down
        norm_sq_eq_re_inner := fun x ↦ (inner_self_eq_norm_sq (𝕜 := 𝕜) x.down).symm
        conj_inner_symm := fun x y ↦ inner_conj_symm x.down y.down
        add_left := fun x y z ↦ inner_add_left x.down y.down z.down
        smul_left := fun x y c ↦ inner_smul_left x.down y.down c }
    ⟨ULift.{v} 𝕜, inferInstance, instULiftIPS, inferInstance⟩
  | n + 1 =>
    let P := hilbertTensorPowerBundle 𝕜 E n
    let _instNACG : NormedAddCommGroup P.carrier := P.instNACG
    let _instIPS : InnerProductSpace 𝕜 P.carrier := P.instIPS
    ⟨HilbertTensorProduct 𝕜 P.carrier E, inferInstance, inferInstance, inferInstance⟩

/-- The `n`-th iterated Hilbert space tensor power of an inner product space `E` over `𝕜`,
with `HilbertTensorPower 𝕜 E 0 = ULift 𝕜` and
`HilbertTensorPower 𝕜 E (n + 1) = HilbertTensorProduct 𝕜 (HilbertTensorPower 𝕜 E n) E`. -/
def HilbertTensorPower (𝕜 : Type u) (E : Type v) [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (n : ℕ) : Type (max u v) :=
  (hilbertTensorPowerBundle 𝕜 E n).carrier

namespace HilbertTensorPower

variable (𝕜 : Type u) (E : Type v) [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Normed additive commutative group structure on `HilbertTensorPower 𝕜 E n`. -/
@[reducible]
instance instNormedAddCommGroup (n : ℕ) :
    NormedAddCommGroup (HilbertTensorPower 𝕜 E n) :=
  (hilbertTensorPowerBundle 𝕜 E n).instNACG

/-- Inner product space structure on `HilbertTensorPower 𝕜 E n`. -/
@[reducible]
instance instInnerProductSpace (n : ℕ) :
    InnerProductSpace 𝕜 (HilbertTensorPower 𝕜 E n) :=
  (hilbertTensorPowerBundle 𝕜 E n).instIPS

/-- Completeness of `HilbertTensorPower 𝕜 E n`. -/
instance instCompleteSpace (n : ℕ) :
    CompleteSpace (HilbertTensorPower 𝕜 E n) :=
  (hilbertTensorPowerBundle 𝕜 E n).instCS

/-- Canonical unitary equivalence identifying `HilbertTensorPower 𝕜 E 0` with `𝕜`. -/
def zeroEquiv : HilbertTensorPower 𝕜 E 0 ≃ₗᵢ[𝕜] 𝕜 where
  toFun x := ULift.down x
  invFun x := ULift.up x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- Evaluation of `zeroEquiv 𝕜 E` on `x : HilbertTensorPower 𝕜 E 0`. -/
@[simp]
theorem zeroEquiv_apply (x : HilbertTensorPower 𝕜 E 0) :
    zeroEquiv 𝕜 E x = ULift.down x :=
  rfl

/-- Evaluation of `(zeroEquiv 𝕜 E).symm` on `c : 𝕜`. -/
@[simp]
theorem zeroEquiv_symm_apply (c : 𝕜) :
    (zeroEquiv 𝕜 E).symm c = ULift.up c :=
  rfl

/-- Canonical unitary equivalence identifying `HilbertTensorPower 𝕜 E (n + 1)` with
`HilbertTensorProduct 𝕜 (HilbertTensorPower 𝕜 E n) E`. -/
def succEquiv (n : ℕ) :
    HilbertTensorPower 𝕜 E (n + 1) ≃ₗᵢ[𝕜]
      HilbertTensorProduct 𝕜 (HilbertTensorPower 𝕜 E n) E :=
  LinearIsometryEquiv.refl 𝕜 _

/-- Evaluation of `succEquiv 𝕜 E n` on `x : HilbertTensorPower 𝕜 E (n + 1)`. -/
@[simp]
theorem succEquiv_apply (n : ℕ) (x : HilbertTensorPower 𝕜 E (n + 1)) :
    succEquiv 𝕜 E n x = x :=
  rfl

/-- Evaluation of `(succEquiv 𝕜 E n).symm` on
`x : HilbertTensorProduct 𝕜 (HilbertTensorPower 𝕜 E n) E`. -/
@[simp]
theorem succEquiv_symm_apply (n : ℕ)
    (x : HilbertTensorProduct 𝕜 (HilbertTensorPower 𝕜 E n) E) :
    (succEquiv 𝕜 E n).symm x = x :=
  rfl

/-- Separability of `HilbertTensorPower 𝕜 E n` when `E` is separable. -/
instance instSeparableSpace [TopologicalSpace.SeparableSpace E] (n : ℕ) :
    TopologicalSpace.SeparableSpace (HilbertTensorPower 𝕜 E n) := by
  induction n with
  | zero =>
    have hprop : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
    exact (zeroEquiv 𝕜 E).symm.surjective.denseRange.separableSpace
      (zeroEquiv 𝕜 E).symm.continuous
  | succ n ih =>
    change TopologicalSpace.SeparableSpace
      (HilbertTensorProduct 𝕜 (HilbertTensorPower 𝕜 E n) E)
    exact HilbertTensorProduct.separableSpace

/-- The completed Hilbert Fock space `lp (fun n : ℕ ↦ HilbertTensorPower 𝕜 E n) 2` is separable
whenever `E` is separable. -/
theorem separableSpace_lp [TopologicalSpace.SeparableSpace E] :
    TopologicalSpace.SeparableSpace (lp (fun n : ℕ ↦ HilbertTensorPower 𝕜 E n) 2) :=
  lp.separableSpace ENNReal.ofNat_ne_top

end HilbertTensorPower

end TensorPower

namespace HilbertTensorProduct

/-- Concrete non-vacuity witness on `lp (fun _ : ℕ ↦ ℂ) 2` and `EuclideanSpace ℂ (Fin 2)`
exercising separability, product Hilbert bases, unitary tensor maps, and iterated Hilbert tensor
powers. -/
theorem exists_nontrivial_witness :
    TopologicalSpace.SeparableSpace
        (HilbertTensorProduct ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (EuclideanSpace ℂ (Fin 2))) ∧
      TopologicalSpace.SeparableSpace
        (HilbertTensorPower ℂ (lp (fun _ : ℕ ↦ ℂ) 2) 2) ∧
      ∃ (b : HilbertBasis (ℕ × Fin 2) ℂ
          (HilbertTensorProduct ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (EuclideanSpace ℂ (Fin 2))))
        (W : HilbertTensorProduct ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (EuclideanSpace ℂ (Fin 2)) →L[ℂ]
          HilbertTensorProduct ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (EuclideanSpace ℂ (Fin 2)))
        (x : HilbertTensorPower ℂ (lp (fun _ : ℕ ↦ ℂ) 2) 2)
        (y : HilbertTensorPower ℂ (EuclideanSpace ℂ (Fin 2)) 2),
        W ∈ unitary
            (HilbertTensorProduct ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (EuclideanSpace ℂ (Fin 2)) →L[ℂ]
              HilbertTensorProduct ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (EuclideanSpace ℂ (Fin 2))) ∧
          ‖b (0, 0)‖ = 1 ∧
          inner ℂ (b (0, 0)) (b (1, 1)) = 0 ∧
          W (b (0, 0)) = b (0, 1) ∧
          W (b (0, 0)) ≠ b (0, 0) ∧
          ‖x‖ = 1 ∧
          ‖y‖ = 1 := by
  have hsep_l2 : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
    lp.separableSpace ENNReal.ofNat_ne_top
  have hsep_prod : TopologicalSpace.SeparableSpace
      (HilbertTensorProduct ℂ (lp (fun _ : ℕ ↦ ℂ) 2) (EuclideanSpace ℂ (Fin 2))) :=
    HilbertTensorProduct.separableSpace
  let b₁ : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := default
  let f₂ := EuclideanSpace.basisFun (Fin 2) ℂ
  let b₂ : HilbertBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) := f₂.toHilbertBasis
  let b := b₁.hilbertTensorProduct b₂
  let U : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := ContinuousLinearMap.id ℂ _
  let V₀ : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1)
  let V : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (Unitary.linearIsometryEquiv.symm V₀ :
      unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))
  have hU : U ∈ unitary (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
    (unitary _).one_mem
  have hV : V ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    (Unitary.linearIsometryEquiv.symm V₀).property
  let W := HilbertTensorProduct.map U V
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := b₁ 0
  let x₁ : HilbertTensorPower ℂ (lp (fun _ : ℕ ↦ ℂ) 2) 1 :=
    (HilbertTensorPower.succEquiv ℂ _ 0).symm
      (tmulH ℂ ((HilbertTensorPower.zeroEquiv ℂ _).symm (1 : ℂ)) e₀)
  let x₂ : HilbertTensorPower ℂ (lp (fun _ : ℕ ↦ ℂ) 2) 2 :=
    (HilbertTensorPower.succEquiv ℂ _ 1).symm (tmulH ℂ x₁ e₀)
  let g₀ : EuclideanSpace ℂ (Fin 2) := b₂ 0
  let y₁ : HilbertTensorPower ℂ (EuclideanSpace ℂ (Fin 2)) 1 :=
    (HilbertTensorPower.succEquiv ℂ _ 0).symm
      (tmulH ℂ ((HilbertTensorPower.zeroEquiv ℂ _).symm (1 : ℂ)) g₀)
  let y₂ : HilbertTensorPower ℂ (EuclideanSpace ℂ (Fin 2)) 2 :=
    (HilbertTensorPower.succEquiv ℂ _ 1).symm (tmulH ℂ y₁ g₀)
  refine ⟨hsep_prod, inferInstance, b, W, x₂, y₂, unitary_map hU hV, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact b.orthonormal.norm_eq_one (0, 0)
  · exact b.orthonormal.inner_eq_zero (by decide)
  · have hV0 : V (b₂ 0) = b₂ 1 := by
      simp [V, V₀, b₂, f₂, EuclideanSpace.basisFun_apply]
    simp [W, b, U, hV0]
  · intro heq
    have h1 : ‖b (0, 0)‖ = 1 := b.orthonormal.norm_eq_one (0, 0)
    have h0 : inner ℂ (b (0, 0)) (b (0, 1)) = 0 := b.orthonormal.inner_eq_zero (by decide)
    have hV0 : V (b₂ 0) = b₂ 1 := by
      simp [V, V₀, b₂, f₂, EuclideanSpace.basisFun_apply]
    have hW : W (b (0, 0)) = b (0, 1) := by simp [W, b, U, hV0]
    rw [hW] at heq
    rw [heq, inner_self_eq_norm_sq_to_K, h1] at h0
    norm_num at h0
  · dsimp only [x₂, x₁, e₀]
    rw [LinearIsometryEquiv.norm_map, norm_tmulH, LinearIsometryEquiv.norm_map, norm_tmulH,
      LinearIsometryEquiv.norm_map, b₁.orthonormal.norm_eq_one 0]
    norm_num
  · dsimp only [y₂, y₁, g₀]
    rw [LinearIsometryEquiv.norm_map, norm_tmulH, LinearIsometryEquiv.norm_map, norm_tmulH,
      LinearIsometryEquiv.norm_map, b₂.orthonormal.norm_eq_one 0]
    norm_num

end HilbertTensorProduct

end InnerProductSpace
