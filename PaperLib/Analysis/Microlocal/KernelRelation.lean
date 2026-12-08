module

public import PaperLib.Analysis.Microlocal.SingularSupport
public import TauCeti.Analysis.Distribution.TensorProduct
public import TauCeti.Analysis.Distribution.WaveFrontSet.TensorProduct

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.TensorDensity
import TauCeti.Analysis.Distribution.WaveFrontSet.Localization
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Schwartz Kernels and Hörmander's Twisted Wave Front Relation

Let $\Omega \subseteq E$ and $O \subseteq D$ be open subsets of finite-dimensional real inner
product spaces, and let $W \subseteq \mathrm{WithLp}\;2\;(E \times D)$ be their $L^2$-product open
domain $\{p \mid p.\mathrm{fst} \in \Omega \land p.\mathrm{snd} \in O\}$. This module formalizes:

1. **Schwartz kernels of linear operators** (Hörmander I, §5.2): the complex-bilinear tensor test
   pairing $\varphi \otimes \psi \in \mathcal{D}(W, \mathbb{C})$, the canonical induced operator
   `Distribution.kernelOperatorLp` mapping $\mathcal{D}(O, \mathbb{C}) \to_{\mathbb{C}}
   \mathcal{D}'(\Omega, \mathbb{C})$, the predicate `Distribution.IsSchwartzKernel` relating a
   distribution $K \in \mathcal{D}'(W, \mathbb{C})$ to an operator $A : \mathcal{D}(O, \mathbb{C})
   \to \mathcal{D}'(\Omega, \mathbb{C})$, uniqueness of the Schwartz kernel by density of tensor
   products (`TestFunction.ext_prodSMulCLM`), and closure under vector-space operations.
2. **Hörmander's twisted wave front relation** $\mathrm{WF}'(K)$ and its endpoint projections
   $\mathrm{WF}'_X(K)$, $\mathrm{WF}'_Y(K)$ (Hörmander I, (8.2.12)–(8.2.13)):
   $$((x, \xi), (y, \eta)) \in \mathrm{WF}'(K) \iff
     ((x, y), (\xi, -\eta)) \in \mathrm{WF}(K),$$
   together with conic invariance, support projection bounds, and subadditivity.
3. **Canonical benchmark kernels and exact $\mathrm{WF}'(K)$ computations**:
   - **Rank-one tensor-product operators** $\psi \mapsto \langle S, \psi \rangle T$, with kernel
     $T \otimes S$ and microlocal bounds $\mathrm{WF}'_X(T \otimes S) \subseteq \mathrm{WF}(T)$
     and $\mathrm{WF}'_Y(T \otimes S) \subseteq \{(y, \eta) \mid (y, -\eta) \in \mathrm{WF}(S)\}$;
   - **The identity inclusion** $\psi \mapsto T_\psi$ on $\Omega$, with diagonal surface kernel
     $K_{\mathrm{id}}$, exact conormal wave front set
     $\mathrm{WF}(K_{\mathrm{id}}) = \{((x, x), (\xi, -\xi)) \mid x \in \Omega,\; \xi \neq 0\}$,
     exact cotangent identity relation
     $\mathrm{WF}'(K_{\mathrm{id}}) = \{((x, \xi), (x, \xi)) \mid x \in \Omega,\; \xi \neq 0\}$,
     and vanishing boundary projections $\mathrm{WF}'_X(K_{\mathrm{id}}) = \emptyset =
     \mathrm{WF}'_Y(K_{\mathrm{id}})$;
   - **Smooth integral operators** $(A\psi)(x) = \int_O k(x, y)\psi(y)\,dy$ for
     $k \in C^\infty(W, \mathbb{C})$, with kernel $T_k$, $\mathrm{WF}'(T_k) = \emptyset$, and
     smooth outputs $\mathrm{WF}(A\psi) = \emptyset$.

## Main declarations

* `TopologicalSpace.Opens.prodLp`: the $L^2$-product open set in `WithLp 2 (E × D)` over
  `Ω` and `O`.
* `TestFunction.prodLpMul`: the tensor-product test function $(x, y) \mapsto \varphi(x)\psi(y)$ in
  $\mathcal{D}(W, \mathbb{C})$.
* `Distribution.kernelOperatorLp`: the $\mathbb{C}$-linear operator
  $\mathcal{D}(O, \mathbb{C}) \to_{\mathbb{C}} \mathcal{D}'(\Omega, \mathbb{C})$ induced by a
  distribution $K \in \mathcal{D}'(W, \mathbb{C})$.
* `Distribution.IsSchwartzKernel`, `Distribution.IsSchwartzKernel.unique`: Schwartz kernel
  relation and uniqueness of the Schwartz kernel.
* `Distribution.twistedWaveFrontRelation`, `Distribution.leftWaveFrontProjection`,
  `Distribution.rightWaveFrontProjection`: Hörmander's $\mathrm{WF}'(K)$, $\mathrm{WF}'_X(K)$,
  and $\mathrm{WF}'_Y(K)$.
* `Distribution.isSchwartzKernel_tensorProduct`,
  `Distribution.twistedWaveFrontRelation_tensorProduct_subset`,
  `Distribution.leftWaveFrontProjection_tensorProduct_subset`,
  `Distribution.rightWaveFrontProjection_tensorProduct_subset`: rank-one tensor-product kernel and
  its twisted wave front bounds.
* `Distribution.identityKernel`, `Distribution.isSchwartzKernel_identityKernel`,
  `Distribution.waveFrontSet_identityKernel`,
  `Distribution.twistedWaveFrontRelation_identityKernel`,
  `Distribution.leftWaveFrontProjection_identityKernel`,
  `Distribution.rightWaveFrontProjection_identityKernel`: diagonal identity kernel and its exact
  cotangent relation.
* `Distribution.smoothIntegralOp`, `Distribution.isSchwartzKernel_ofFun_smooth`,
  `Distribution.twistedWaveFrontRelation_ofFun_eq_empty`,
  `Distribution.waveFrontSet_smoothIntegralOp_eq_empty`: smoothing integral operators.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace TestFunction
open scoped ContDiff Distributions InnerProduct RealInnerProductSpace Topology

/-! ### `L²`-Product Open Domains and Tensor Test Functions -/

namespace TopologicalSpace.Opens

variable {E D : Type*} [NormedAddCommGroup E] [NormedAddCommGroup D]

/-- The `L²`-product open domain `{p : WithLp 2 (E × D) | p.fst ∈ Ω ∧ p.snd ∈ O}` of two open sets
`Ω : Opens E` and `O : Opens D`. -/
@[expose] def prodLp (Ω : Opens E) (O : Opens D) : Opens (WithLp 2 (E × D)) :=
  ⟨{p | p.fst ∈ Ω ∧ p.snd ∈ O},
    (Ω.isOpen.preimage (WithLp.continuous_fst 2 E D)).inter
      (O.isOpen.preimage (WithLp.continuous_snd 2 E D))⟩

/-- Definitional expansion of `Opens.prodLp`. -/
theorem prodLp_def (Ω : Opens E) (O : Opens D) :
    prodLp Ω O = ⟨{p | p.fst ∈ Ω ∧ p.snd ∈ O},
      (Ω.isOpen.preimage (WithLp.continuous_fst 2 E D)).inter
        (O.isOpen.preimage (WithLp.continuous_snd 2 E D))⟩ := rfl

/-- Membership in `Opens.prodLp Ω O` holds if and only if the factors lie in `Ω` and `O`. -/
@[simp, grind =]
theorem mem_prodLp {Ω : Opens E} {O : Opens D} {p : WithLp 2 (E × D)} :
    p ∈ prodLp Ω O ↔ p.fst ∈ Ω ∧ p.snd ∈ O := Iff.rfl

/-- Carrier set of `Opens.prodLp Ω O`. -/
@[simp]
theorem coe_prodLp (Ω : Opens E) (O : Opens D) :
    ((prodLp Ω O : Opens (WithLp 2 (E × D))) : Set (WithLp 2 (E × D))) =
      {p | p.fst ∈ Ω ∧ p.snd ∈ O} := rfl

end TopologicalSpace.Opens

namespace TestFunction

section ProdLpMul

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {Ω : Opens E} {O : Opens D} {W : Opens (WithLp 2 (E × D))}

/-- Mapping property `(Ω × O) → W` under `(prodContinuousLinearEquiv 2 ℝ E D).symm`. -/
theorem mapsTo_symm_prodLp (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O) :
    MapsTo (WithLp.prodContinuousLinearEquiv 2 ℝ E D).symm
      (⟨(Ω : Set E) ×ˢ (O : Set D), Ω.isOpen.prod O.isOpen⟩ : Opens (E × D)) W := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact (hW _).2 ⟨hx, hy⟩

/-- Continuous `ℝ`-linear map in `φ : 𝓓(Ω, ℂ)` forming the `L²`-product tensor test function
`p ↦ φ p.fst * ψ p.snd` on `W`. -/
@[expose] def prodLpMulLeftCLM (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (ψ : 𝓓(O, ℂ)) : 𝓓(Ω, ℂ) →L[ℝ] 𝓓(W, ℂ) :=
  let V : Opens (E × D) := ⟨(Ω : Set E) ×ˢ (O : Set D), Ω.isOpen.prod O.isOpen⟩
  (WithLp.prodContinuousLinearEquiv 2 ℝ E D).symm.transportTestFunction
      (mapsTo_symm_prodLp hW) ∘L
    (prodSMulCLM (V := V) (postcompCLM (𝕜 := ℝ) reCLM ψ) subset_rfl +
      (postcompCLM (𝕜 := ℝ) (ContinuousLinearMap.lsmul ℝ ℂ Complex.I) ∘L
        prodSMulCLM (V := V) (postcompCLM (𝕜 := ℝ) imCLM ψ) subset_rfl))

/-- The tensor-product test function `p ↦ φ p.fst * ψ p.snd` in `𝓓(W, ℂ)` associated with
`φ : 𝓓(Ω, ℂ)` and `ψ : 𝓓(O, ℂ)` on an `L²`-product open set `W`. -/
@[expose] def prodLpMul (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (φ : 𝓓(Ω, ℂ)) (ψ : 𝓓(O, ℂ)) : 𝓓(W, ℂ) :=
  prodLpMulLeftCLM hW ψ φ

/-- Definitional expansion of `TestFunction.prodLpMul`. -/
theorem prodLpMul_def (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (φ : 𝓓(Ω, ℂ)) (ψ : 𝓓(O, ℂ)) :
    prodLpMul hW φ ψ = prodLpMulLeftCLM hW ψ φ := rfl

/-- Pointwise evaluation of `TestFunction.prodLpMul`: at `p : WithLp 2 (E × D)` it equals
`φ p.fst * ψ p.snd`. -/
@[simp, grind =]
theorem prodLpMul_apply (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (φ : 𝓓(Ω, ℂ)) (ψ : 𝓓(O, ℂ)) (p : WithLp 2 (E × D)) :
    prodLpMul hW φ ψ p = φ p.fst * ψ p.snd := by
  simp only [prodLpMul, prodLpMulLeftCLM, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearEquiv.transportTestFunction_apply, postcompCLM_apply, Function.comp_apply,
    ContinuousLinearMap.lsmul_apply]
  have hp : (WithLp.prodContinuousLinearEquiv 2 ℝ E D).symm.symm p = (p.fst, p.snd) := rfl
  rw [hp, prodSMulCLM_apply, prodSMulCLM_apply, postcompCLM_apply, postcompCLM_apply,
    Function.comp_apply, Function.comp_apply, reCLM_apply, imCLM_apply,
    Complex.real_smul, Complex.real_smul]
  have hψ : ((ψ p.snd).re : ℂ) + Complex.I * ((ψ p.snd).im : ℂ) = ψ p.snd := by
    simp [mul_comm Complex.I]
  linear_combination φ p.fst * hψ

/-- Pointwise evaluation of `prodLpMulLeftCLM`. -/
@[simp]
theorem prodLpMulLeftCLM_apply (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (ψ : 𝓓(O, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    prodLpMulLeftCLM hW ψ φ = prodLpMul hW φ ψ := rfl

@[simp]
theorem prodLpMul_zero_left (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (ψ : 𝓓(O, ℂ)) : prodLpMul hW 0 ψ = 0 :=
  map_zero (prodLpMulLeftCLM hW ψ)

@[simp]
theorem prodLpMul_zero_right (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (φ : 𝓓(Ω, ℂ)) : prodLpMul hW φ 0 = 0 := by
  ext p; simp

theorem prodLpMul_add_left (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (φ₁ φ₂ : 𝓓(Ω, ℂ)) (ψ : 𝓓(O, ℂ)) :
    prodLpMul hW (φ₁ + φ₂) ψ = prodLpMul hW φ₁ ψ + prodLpMul hW φ₂ ψ :=
  map_add (prodLpMulLeftCLM hW ψ) φ₁ φ₂

theorem prodLpMul_add_right (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (φ : 𝓓(Ω, ℂ)) (ψ₁ ψ₂ : 𝓓(O, ℂ)) :
    prodLpMul hW φ (ψ₁ + ψ₂) = prodLpMul hW φ ψ₁ + prodLpMul hW φ ψ₂ := by
  ext p; simp [mul_add]

theorem prodLpMul_smul_left (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (c : ℂ) (φ : 𝓓(Ω, ℂ)) (ψ : 𝓓(O, ℂ)) :
    prodLpMul hW (c • φ) ψ = c • prodLpMul hW φ ψ := by
  ext p; simp [mul_assoc]

theorem prodLpMul_smul_right (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (c : ℂ) (φ : 𝓓(Ω, ℂ)) (ψ : 𝓓(O, ℂ)) :
    prodLpMul hW φ (c • ψ) = c • prodLpMul hW φ ψ := by
  ext p; simp [mul_left_comm]

/-- For real test functions coerced via `ofRealCLM`, `prodLpMul` agrees with `prodSMulCLM`
transported to `W`. -/
theorem prodLpMul_postcomp_ofRealCLM
    (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (φ : 𝓓(Ω, ℝ)) (ψ : 𝓓(O, ℝ)) :
    prodLpMul hW (postcompCLM (𝕜 := ℝ) ofRealCLM φ) (postcompCLM (𝕜 := ℝ) ofRealCLM ψ) =
      postcompCLM (𝕜 := ℝ) ofRealCLM
        ((WithLp.prodContinuousLinearEquiv 2 ℝ E D).symm.transportTestFunction
          (mapsTo_symm_prodLp hW)
          (prodSMulCLM (V := ⟨(Ω : Set E) ×ˢ (O : Set D), Ω.isOpen.prod O.isOpen⟩)
            ψ subset_rfl φ)) := by
  ext p
  simp only [prodLpMul_apply, postcompCLM_apply, Function.comp_apply, ofRealCLM_apply,
    ContinuousLinearEquiv.transportTestFunction_apply]
  have hp : (WithLp.prodContinuousLinearEquiv 2 ℝ E D).symm.symm p = (p.fst, p.snd) := rfl
  rw [hp, prodSMulCLM_apply]
  simp [mul_comm]

end ProdLpMul

end TestFunction

/-! ### Schwartz Kernels of Linear Operators -/

namespace Distribution

section SchwartzKernel

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {Ω : Opens E} {O : Opens D} {W : Opens (WithLp 2 (E × D))}

/-- The `ℂ`-linear operator `𝓓(O, ℂ) →ₗ[ℂ] 𝓓'(Ω, ℂ)` canonically induced by a distribution
`K : 𝓓'(W, ℂ)` on the `L²`-product open set `W`, defined by
`(K.kernelOperatorLp hW ψ) φ_ℝ = K.complexPairing (prodLpMul hW φ_ℝ ψ)`. -/
@[expose] def kernelOperatorLp (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (K : 𝓓'(W, ℂ)) : 𝓓(O, ℂ) →ₗ[ℂ] 𝓓'(Ω, ℂ) where
  toFun ψ := K.complexPairing.restrictScalars ℝ ∘L
    TestFunction.prodLpMulLeftCLM hW ψ ∘L TestFunction.postcompCLM (𝕜 := ℝ) ofRealCLM
  map_add' ψ₁ ψ₂ := by
    ext φ
    change K.complexPairing (prodLpMul hW (postcompCLM (𝕜 := ℝ) ofRealCLM φ) (ψ₁ + ψ₂)) =
      K.complexPairing (prodLpMul hW (postcompCLM (𝕜 := ℝ) ofRealCLM φ) ψ₁) +
        K.complexPairing (prodLpMul hW (postcompCLM (𝕜 := ℝ) ofRealCLM φ) ψ₂)
    rw [TestFunction.prodLpMul_add_right, map_add]
  map_smul' c ψ := by
    ext φ
    change K.complexPairing (prodLpMul hW (postcompCLM (𝕜 := ℝ) ofRealCLM φ) (c • ψ)) =
      c * K.complexPairing (prodLpMul hW (postcompCLM (𝕜 := ℝ) ofRealCLM φ) ψ)
    rw [TestFunction.prodLpMul_smul_right, map_smul, smul_eq_mul]

/-- Definitional evaluation of `kernelOperatorLp` on a real test function `φ : 𝓓(Ω, ℝ)`. -/
@[simp, grind =]
theorem kernelOperatorLp_apply (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (K : 𝓓'(W, ℂ)) (ψ : 𝓓(O, ℂ)) (φ : 𝓓(Ω, ℝ)) :
    K.kernelOperatorLp hW ψ φ =
      K.complexPairing (TestFunction.prodLpMul hW (postcompCLM (𝕜 := ℝ) ofRealCLM φ) ψ) := rfl

/-- Complex pairing of `K.kernelOperatorLp hW ψ` with `φ : 𝓓(Ω, ℂ)` equals `K.complexPairing`
on the tensor-product test function `prodLpMul hW φ ψ`. -/
@[simp, grind =]
theorem complexPairing_kernelOperator
    (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (K : 𝓓'(W, ℂ)) (ψ : 𝓓(O, ℂ)) (φ : 𝓓(Ω, ℂ)) :
    (K.kernelOperatorLp hW ψ).complexPairing φ =
      K.complexPairing (TestFunction.prodLpMul hW φ ψ) := by
  rw [complexPairing_apply, kernelOperatorLp_apply, kernelOperatorLp_apply, ← smul_eq_mul,
    ← map_smul, ← map_add, ← TestFunction.prodLpMul_smul_left, ← TestFunction.prodLpMul_add_left]
  have hφ : postcompCLM (𝕜 := ℝ) ofRealCLM (postcompCLM (𝕜 := ℝ) reCLM φ) +
      Complex.I • postcompCLM (𝕜 := ℝ) ofRealCLM (postcompCLM (𝕜 := ℝ) imCLM φ) = φ := by
    ext x
    change ((φ x).re : ℂ) + Complex.I * ((φ x).im : ℂ) = φ x
    simp [mul_comm Complex.I]
  rw [hφ]

/-- A distribution `K : 𝓓'(W, ℂ)` on the `L²`-product open set `W` is the **Schwartz kernel** of an
operator `A : 𝓓(O, ℂ) → 𝓓'(Ω, ℂ)` if for all complex test functions `φ : 𝓓(Ω, ℂ)` and
`ψ : 𝓓(O, ℂ)`, `(A ψ).complexPairing φ = K.complexPairing (TestFunction.prodLpMul hW φ ψ)`. -/
@[expose] def IsSchwartzKernel (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (K : 𝓓'(W, ℂ)) (A : 𝓓(O, ℂ) → 𝓓'(Ω, ℂ)) : Prop :=
  ∀ (φ : 𝓓(Ω, ℂ)) (ψ : 𝓓(O, ℂ)),
    (A ψ).complexPairing φ = K.complexPairing (TestFunction.prodLpMul hW φ ψ)

/-- Definitional expansion of `IsSchwartzKernel`. -/
theorem isSchwartzKernel_def (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (K : 𝓓'(W, ℂ)) (A : 𝓓(O, ℂ) → 𝓓'(Ω, ℂ)) :
    K.IsSchwartzKernel hW A ↔
      ∀ (φ : 𝓓(Ω, ℂ)) (ψ : 𝓓(O, ℂ)),
        (A ψ).complexPairing φ = K.complexPairing (TestFunction.prodLpMul hW φ ψ) := Iff.rfl

/-- `K` is always the Schwartz kernel of its induced operator `K.kernelOperatorLp hW`. -/
theorem isSchwartzKernel_kernelOperator
    (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O) (K : 𝓓'(W, ℂ)) :
    K.IsSchwartzKernel hW (K.kernelOperatorLp hW) :=
  fun φ ψ ↦ complexPairing_kernelOperator hW K ψ φ

/-- An operator having Schwartz kernel `K` agrees everywhere with `K.kernelOperatorLp hW`. -/
theorem IsSchwartzKernel.eq_kernelOperator
    {hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O}
    {K : 𝓓'(W, ℂ)} {A : 𝓓(O, ℂ) → 𝓓'(Ω, ℂ)} (hK : K.IsSchwartzKernel hW A) (ψ : 𝓓(O, ℂ)) :
    A ψ = K.kernelOperatorLp hW ψ := by
  ext φ
  have h := hK (postcompCLM (𝕜 := ℝ) ofRealCLM φ) ψ
  rwa [complexPairing_postcompCLM_ofRealCLM] at h

/-- `IsSchwartzKernel` for the zero distribution and zero operator. -/
theorem IsSchwartzKernel.zero (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O) :
    (0 : 𝓓'(W, ℂ)).IsSchwartzKernel hW (0 : 𝓓(O, ℂ) → 𝓓'(Ω, ℂ)) := by
  intro φ ψ
  simp [complexPairing_apply]

/-- Closure of `IsSchwartzKernel` under addition. -/
theorem IsSchwartzKernel.add {hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O}
    {K₁ K₂ : 𝓓'(W, ℂ)} {A₁ A₂ : 𝓓(O, ℂ) → 𝓓'(Ω, ℂ)}
    (h₁ : K₁.IsSchwartzKernel hW A₁) (h₂ : K₂.IsSchwartzKernel hW A₂) :
    (K₁ + K₂).IsSchwartzKernel hW (A₁ + A₂) := by
  intro φ ψ
  have hadd {U : Opens E} (T₁ T₂ : 𝓓'(U, ℂ)) (χ : 𝓓(U, ℂ)) :
      (T₁ + T₂).complexPairing χ = T₁.complexPairing χ + T₂.complexPairing χ := by
    simp only [complexPairing_apply, add_apply]; ring
  have haddW (T₁ T₂ : 𝓓'(W, ℂ)) (χ : 𝓓(W, ℂ)) :
      (T₁ + T₂).complexPairing χ = T₁.complexPairing χ + T₂.complexPairing χ := by
    simp only [complexPairing_apply, add_apply]; ring
  rw [Pi.add_apply, hadd, haddW, h₁ φ ψ, h₂ φ ψ]

/-- Closure of `IsSchwartzKernel` under scalar multiplication. -/
theorem IsSchwartzKernel.smul {hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O}
    (c : ℂ) {K : 𝓓'(W, ℂ)} {A : 𝓓(O, ℂ) → 𝓓'(Ω, ℂ)} (h : K.IsSchwartzKernel hW A) :
    (c • K).IsSchwartzKernel hW (c • A) := by
  intro φ ψ
  have hsmulΩ (T : 𝓓'(Ω, ℂ)) (χ : 𝓓(Ω, ℂ)) :
      (c • T).complexPairing χ = c * T.complexPairing χ := by
    rw [complexPairing_apply, complexPairing_apply]
    change c * T (postcompCLM (𝕜 := ℝ) reCLM χ) +
      Complex.I * (c * T (postcompCLM (𝕜 := ℝ) imCLM χ)) = _
    ring
  have hsmulW (T : 𝓓'(W, ℂ)) (χ : 𝓓(W, ℂ)) :
      (c • T).complexPairing χ = c * T.complexPairing χ := by
    rw [complexPairing_apply, complexPairing_apply]
    change c * T (postcompCLM (𝕜 := ℝ) reCLM χ) +
      Complex.I * (c * T (postcompCLM (𝕜 := ℝ) imCLM χ)) = _
    ring
  rw [Pi.smul_apply, hsmulΩ, hsmulW, h φ ψ]

/-- Closure of `IsSchwartzKernel` under negation. -/
theorem IsSchwartzKernel.neg {hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O}
    {K : 𝓓'(W, ℂ)} {A : 𝓓(O, ℂ) → 𝓓'(Ω, ℂ)} (h : K.IsSchwartzKernel hW A) :
    (-K).IsSchwartzKernel hW (-A) := by
  simpa using h.smul (-1 : ℂ)

/-- Closure of `IsSchwartzKernel` under subtraction. -/
theorem IsSchwartzKernel.sub {hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O}
    {K₁ K₂ : 𝓓'(W, ℂ)} {A₁ A₂ : 𝓓(O, ℂ) → 𝓓'(Ω, ℂ)}
    (h₁ : K₁.IsSchwartzKernel hW A₁) (h₂ : K₂.IsSchwartzKernel hW A₂) :
    (K₁ - K₂).IsSchwartzKernel hW (A₁ - A₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- **Uniqueness of the Schwartz kernel**: in finite dimensions, at most one distribution
`K : 𝓓'(W, ℂ)` can be the Schwartz kernel of a given operator `A : 𝓓(O, ℂ) → 𝓓'(Ω, ℂ)`. -/
theorem IsSchwartzKernel.unique [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
    {hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O}
    {K₁ K₂ : 𝓓'(W, ℂ)} {A : 𝓓(O, ℂ) → 𝓓'(Ω, ℂ)}
    (h₁ : K₁.IsSchwartzKernel hW A) (h₂ : K₂.IsSchwartzKernel hW A) :
    K₁ = K₂ := by
  let V : Opens (E × D) := ⟨(Ω : Set E) ×ˢ (O : Set D), Ω.isOpen.prod O.isOpen⟩
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ E D
  have hWV : MapsTo e W V := fun p hp ↦ (hW p).1 hp
  have hVW : MapsTo e.symm V W := fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ (hW _).2 ⟨hx, hy⟩
  have htrans : transportCLM e.symm hVW K₁ = transportCLM e.symm hVW K₂ := by
    refine TestFunction.ext_prodSMulCLM (V := V) rfl fun ψ φ ↦ ?_
    have hK₁ := h₁ (postcompCLM (𝕜 := ℝ) ofRealCLM φ) (postcompCLM (𝕜 := ℝ) ofRealCLM ψ)
    have hK₂ := h₂ (postcompCLM (𝕜 := ℝ) ofRealCLM φ) (postcompCLM (𝕜 := ℝ) ofRealCLM ψ)
    rw [TestFunction.prodLpMul_postcomp_ofRealCLM hW φ ψ,
      complexPairing_postcompCLM_ofRealCLM] at hK₁ hK₂
    simpa [transportCLM_apply] using hK₁.symm.trans hK₂
  calc K₁ = transportCLM e hWV (transportCLM e.symm hVW K₁) :=
        (transportCLM_transportCLM_symm e hWV hVW K₁).symm
    _ = transportCLM e hWV (transportCLM e.symm hVW K₂) := by rw [htrans]
    _ = K₂ := transportCLM_transportCLM_symm e hWV hVW K₂

end SchwartzKernel

/-! ### Hörmander's Twisted Wave Front Relation `WF'(K)` and Endpoint Projections -/

section TwistedWaveFront

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {Ω : Opens E} {O : Opens D} {W : Opens (WithLp 2 (E × D))}

/-- **Hörmander's twisted wave front relation** `WF'(K)` of a kernel distribution `K : 𝓓'(W, ℂ)`
(Hörmander I, (8.2.12)):
`((x, ξ), (y, η)) ∈ K.twistedWaveFrontRelation ↔ (toLp 2 (x, y), toLp 2 (ξ, -η)) ∈ K.waveFrontSet`.
The sign twist `-η` in the source covector ensures that identity and composition of operators match
identity and relational composition on `T^* X × T^* Y`. -/
@[expose] def twistedWaveFrontRelation (K : 𝓓'(W, ℂ)) : Set ((E × E) × (D × D)) :=
  {r | (WithLp.toLp 2 (r.1.1, r.2.1), WithLp.toLp 2 (r.1.2, -r.2.2)) ∈ K.waveFrontSet}

/-- Definitional expansion of `Distribution.twistedWaveFrontRelation`. -/
theorem twistedWaveFrontRelation_def (K : 𝓓'(W, ℂ)) :
    K.twistedWaveFrontRelation =
      {r | (WithLp.toLp 2 (r.1.1, r.2.1), WithLp.toLp 2 (r.1.2, -r.2.2)) ∈ K.waveFrontSet} := rfl

/-- Membership characterization for `Distribution.twistedWaveFrontRelation`. -/
@[simp, grind =]
theorem mem_twistedWaveFrontRelation_iff {K : 𝓓'(W, ℂ)} {x ξ : E} {y η : D} :
    ((x, ξ), (y, η)) ∈ K.twistedWaveFrontRelation ↔
      (WithLp.toLp 2 (x, y), WithLp.toLp 2 (ξ, -η)) ∈ K.waveFrontSet := Iff.rfl

/-- At least one of `ξ` and `η` is nonzero at every element of `K.twistedWaveFrontRelation`. -/
theorem twistedWaveFrontRelation_covector_ne_zero {K : 𝓓'(W, ℂ)} {x ξ : E} {y η : D}
    (h : ((x, ξ), (y, η)) ∈ K.twistedWaveFrontRelation) :
    ξ ≠ 0 ∨ η ≠ 0 := by
  have hne := (mem_waveFrontSet_iff.1 h).2.1
  by_contra! h0
  exact hne ((WithLp.ext_iff 2).2 (Prod.ext (by simp [h0.1]) (by simp [h0.2])))

/-- The zero-zero covector pair never belongs to `K.twistedWaveFrontRelation`. -/
theorem notMem_twistedWaveFrontRelation_zero_zero (K : 𝓓'(W, ℂ)) (x : E) (y : D) :
    ((x, 0), (y, 0)) ∉ K.twistedWaveFrontRelation := fun h ↦ by
  rcases twistedWaveFrontRelation_covector_ne_zero h with h0 | h0 <;> exact h0 rfl

/-- Base-point support bound for `K.twistedWaveFrontRelation`. -/
theorem twistedWaveFrontRelation_mem_dsupport [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
    {K : 𝓓'(W, ℂ)} {x ξ : E} {y η : D}
    (h : ((x, ξ), (y, η)) ∈ K.twistedWaveFrontRelation) :
    WithLp.toLp 2 (x, y) ∈ (W : Set (WithLp 2 (E × D))) ∩ dsupport K :=
  ⟨(mem_waveFrontSet_iff.1 h).1, (waveFrontSet_subset_dsupport K h).1⟩

/-- Conic invariance of `K.twistedWaveFrontRelation` under positive simultaneous rescaling of both
covectors. -/
theorem smul_mem_twistedWaveFrontRelation {K : 𝓓'(W, ℂ)} {x ξ : E} {y η : D}
    (h : ((x, ξ), (y, η)) ∈ K.twistedWaveFrontRelation) {t : ℝ} (ht : 0 < t) :
    ((x, t • ξ), (y, t • η)) ∈ K.twistedWaveFrontRelation := by
  rw [mem_twistedWaveFrontRelation_iff]
  have hsmul : WithLp.toLp 2 (t • ξ, -(t • η)) = t • WithLp.toLp 2 (ξ, -η) :=
    (WithLp.ext_iff 2).2 (Prod.ext (by simp) (by simp))
  rw [hsmul, smul_mem_waveFrontSet_iff ht]
  exact h

@[grind =]
theorem smul_mem_twistedWaveFrontRelation_iff {K : 𝓓'(W, ℂ)} {x ξ : E} {y η : D}
    {t : ℝ} (ht : 0 < t) :
    ((x, t • ξ), (y, t • η)) ∈ K.twistedWaveFrontRelation ↔
      ((x, ξ), (y, η)) ∈ K.twistedWaveFrontRelation :=
  ⟨fun h ↦ by
    simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using
      smul_mem_twistedWaveFrontRelation h (inv_pos.2 ht),
    fun h ↦ smul_mem_twistedWaveFrontRelation h ht⟩

@[simp, grind =]
theorem twistedWaveFrontRelation_zero [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] :
    (0 : 𝓓'(W, ℂ)).twistedWaveFrontRelation = ∅ := by
  ext ⟨⟨x, ξ⟩, ⟨y, η⟩⟩
  simp [waveFrontSet_zero]

@[simp, grind =]
theorem twistedWaveFrontRelation_neg (K : 𝓓'(W, ℂ)) :
    (-K).twistedWaveFrontRelation = K.twistedWaveFrontRelation := by
  ext ⟨⟨x, ξ⟩, ⟨y, η⟩⟩
  simp [waveFrontSet_neg]

theorem twistedWaveFrontRelation_smul_of_ne_zero (K : 𝓓'(W, ℂ)) {c : ℂ} (hc : c ≠ 0) :
    (c • K).twistedWaveFrontRelation = K.twistedWaveFrontRelation := by
  ext ⟨⟨x, ξ⟩, ⟨y, η⟩⟩
  simp [waveFrontSet_smul hc]

theorem twistedWaveFrontRelation_add_subset [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
    (K₁ K₂ : 𝓓'(W, ℂ)) :
    (K₁ + K₂).twistedWaveFrontRelation ⊆
      K₁.twistedWaveFrontRelation ∪ K₂.twistedWaveFrontRelation := by
  rintro ⟨⟨x, ξ⟩, ⟨y, η⟩⟩ h
  exact waveFrontSet_add_subset K₁ K₂ h

theorem twistedWaveFrontRelation_sub_subset [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
    (K₁ K₂ : 𝓓'(W, ℂ)) :
    (K₁ - K₂).twistedWaveFrontRelation ⊆
      K₁.twistedWaveFrontRelation ∪ K₂.twistedWaveFrontRelation := by
  simpa [sub_eq_add_neg] using twistedWaveFrontRelation_add_subset K₁ (-K₂)

/-- **Target endpoint wave front projection** `WF'_X(K)` (Hörmander I, (8.2.13)):
`(x, ξ) ∈ K.leftWaveFrontProjection` iff `((x, ξ), (y, 0)) ∈ K.twistedWaveFrontRelation` for some
`y : D`. -/
@[expose] def leftWaveFrontProjection (K : 𝓓'(W, ℂ)) : Set (E × E) :=
  {q | ∃ y : D, (q, (y, 0)) ∈ K.twistedWaveFrontRelation}

/-- **Source endpoint wave front projection** `WF'_Y(K)` (Hörmander I, (8.2.13)):
`(y, η) ∈ K.rightWaveFrontProjection` iff `((x, 0), (y, η)) ∈ K.twistedWaveFrontRelation` for some
`x : E`. -/
@[expose] def rightWaveFrontProjection (K : 𝓓'(W, ℂ)) : Set (D × D) :=
  {q | ∃ x : E, ((x, 0), q) ∈ K.twistedWaveFrontRelation}

theorem leftWaveFrontProjection_def (K : 𝓓'(W, ℂ)) :
    K.leftWaveFrontProjection = {q | ∃ y : D, (q, (y, 0)) ∈ K.twistedWaveFrontRelation} := rfl

theorem rightWaveFrontProjection_def (K : 𝓓'(W, ℂ)) :
    K.rightWaveFrontProjection = {q | ∃ x : E, ((x, 0), q) ∈ K.twistedWaveFrontRelation} := rfl

@[simp, grind =]
theorem mem_leftWaveFrontProjection_iff {K : 𝓓'(W, ℂ)} {x ξ : E} :
    (x, ξ) ∈ K.leftWaveFrontProjection ↔
      ∃ y : D, ((x, ξ), (y, 0)) ∈ K.twistedWaveFrontRelation := Iff.rfl

@[simp, grind =]
theorem mem_rightWaveFrontProjection_iff {K : 𝓓'(W, ℂ)} {y η : D} :
    (y, η) ∈ K.rightWaveFrontProjection ↔
      ∃ x : E, ((x, 0), (y, η)) ∈ K.twistedWaveFrontRelation := Iff.rfl

/-- On an `L²`-product domain `W`, membership in `WF'_X(K)` is equivalent to `ξ ≠ 0` together with
existence of `y ∈ O` such that `((x, ξ), (y, 0)) ∈ WF'(K)` (Hörmander I, (8.2.13)). -/
theorem mem_leftWaveFrontProjection_iff_of_prodLp
    (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O) {K : 𝓓'(W, ℂ)} {x ξ : E} :
    (x, ξ) ∈ K.leftWaveFrontProjection ↔
      ξ ≠ 0 ∧ ∃ y ∈ O, ((x, ξ), (y, 0)) ∈ K.twistedWaveFrontRelation := by
  constructor
  · rintro ⟨y, hy⟩
    have hne : ξ ≠ 0 :=
      (twistedWaveFrontRelation_covector_ne_zero hy).resolve_right (not_not.2 rfl)
    have hyO : y ∈ O := ((hW _).1 (mem_waveFrontSet_iff.1 hy).1).2
    exact ⟨hne, y, hyO, hy⟩
  · rintro ⟨-, y, -, hy⟩
    exact ⟨y, hy⟩

/-- On an `L²`-product domain `W`, membership in `WF'_Y(K)` is equivalent to `η ≠ 0` together with
existence of `x ∈ Ω` such that `((x, 0), (y, η)) ∈ WF'(K)` (Hörmander I, (8.2.13)). -/
theorem mem_rightWaveFrontProjection_iff_of_prodLp
    (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O) {K : 𝓓'(W, ℂ)} {y η : D} :
    (y, η) ∈ K.rightWaveFrontProjection ↔
      η ≠ 0 ∧ ∃ x ∈ Ω, ((x, 0), (y, η)) ∈ K.twistedWaveFrontRelation := by
  constructor
  · rintro ⟨x, hx⟩
    have hne : η ≠ 0 :=
      (twistedWaveFrontRelation_covector_ne_zero hx).resolve_left (not_not.2 rfl)
    have hxΩ : x ∈ Ω := ((hW _).1 (mem_waveFrontSet_iff.1 hx).1).1
    exact ⟨hne, x, hxΩ, hx⟩
  · rintro ⟨-, x, -, hx⟩
    exact ⟨x, hx⟩

theorem leftWaveFrontProjection_subset_prod
    (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O) (K : 𝓓'(W, ℂ)) :
    K.leftWaveFrontProjection ⊆ (Ω : Set E) ×ˢ ({0}ᶜ : Set E) := by
  rintro ⟨x, ξ⟩ ⟨y, hy⟩
  exact ⟨((hW _).1 (mem_waveFrontSet_iff.1 hy).1).1,
    (twistedWaveFrontRelation_covector_ne_zero hy).resolve_right (not_not.2 rfl)⟩

theorem rightWaveFrontProjection_subset_prod
    (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O) (K : 𝓓'(W, ℂ)) :
    K.rightWaveFrontProjection ⊆ (O : Set D) ×ˢ ({0}ᶜ : Set D) := by
  rintro ⟨y, η⟩ ⟨x, hx⟩
  exact ⟨((hW _).1 (mem_waveFrontSet_iff.1 hx).1).2,
    (twistedWaveFrontRelation_covector_ne_zero hx).resolve_left (not_not.2 rfl)⟩

theorem smul_mem_leftWaveFrontProjection {K : 𝓓'(W, ℂ)} {x ξ : E}
    (h : (x, ξ) ∈ K.leftWaveFrontProjection) {t : ℝ} (ht : 0 < t) :
    (x, t • ξ) ∈ K.leftWaveFrontProjection := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, by simpa using smul_mem_twistedWaveFrontRelation hy ht⟩

theorem smul_mem_rightWaveFrontProjection {K : 𝓓'(W, ℂ)} {y η : D}
    (h : (y, η) ∈ K.rightWaveFrontProjection) {t : ℝ} (ht : 0 < t) :
    (y, t • η) ∈ K.rightWaveFrontProjection := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, by simpa using smul_mem_twistedWaveFrontRelation hx ht⟩

@[simp, grind =]
theorem leftWaveFrontProjection_zero [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] :
    (0 : 𝓓'(W, ℂ)).leftWaveFrontProjection = ∅ := by
  ext ⟨x, ξ⟩; simp

@[simp, grind =]
theorem rightWaveFrontProjection_zero [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] :
    (0 : 𝓓'(W, ℂ)).rightWaveFrontProjection = ∅ := by
  ext ⟨y, η⟩; simp

@[simp, grind =]
theorem leftWaveFrontProjection_neg (K : 𝓓'(W, ℂ)) :
    (-K).leftWaveFrontProjection = K.leftWaveFrontProjection := by
  ext ⟨x, ξ⟩; simp

@[simp, grind =]
theorem rightWaveFrontProjection_neg (K : 𝓓'(W, ℂ)) :
    (-K).rightWaveFrontProjection = K.rightWaveFrontProjection := by
  ext ⟨y, η⟩; simp

theorem leftWaveFrontProjection_smul_of_ne_zero (K : 𝓓'(W, ℂ)) {c : ℂ} (hc : c ≠ 0) :
    (c • K).leftWaveFrontProjection = K.leftWaveFrontProjection := by
  ext ⟨x, ξ⟩; simp [twistedWaveFrontRelation_smul_of_ne_zero K hc]

theorem rightWaveFrontProjection_smul_of_ne_zero (K : 𝓓'(W, ℂ)) {c : ℂ} (hc : c ≠ 0) :
    (c • K).rightWaveFrontProjection = K.rightWaveFrontProjection := by
  ext ⟨y, η⟩; simp [twistedWaveFrontRelation_smul_of_ne_zero K hc]

theorem leftWaveFrontProjection_add_subset [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
    (K₁ K₂ : 𝓓'(W, ℂ)) :
    (K₁ + K₂).leftWaveFrontProjection ⊆
      K₁.leftWaveFrontProjection ∪ K₂.leftWaveFrontProjection := by
  rintro ⟨x, ξ⟩ ⟨y, hy⟩
  rcases twistedWaveFrontRelation_add_subset K₁ K₂ hy with h₁ | h₂
  · exact Or.inl ⟨y, h₁⟩
  · exact Or.inr ⟨y, h₂⟩

theorem rightWaveFrontProjection_add_subset [FiniteDimensional ℝ E] [FiniteDimensional ℝ D]
    (K₁ K₂ : 𝓓'(W, ℂ)) :
    (K₁ + K₂).rightWaveFrontProjection ⊆
      K₁.rightWaveFrontProjection ∪ K₂.rightWaveFrontProjection := by
  rintro ⟨y, η⟩ ⟨x, hx⟩
  rcases twistedWaveFrontRelation_add_subset K₁ K₂ hx with h₁ | h₂
  · exact Or.inl ⟨x, h₁⟩
  · exact Or.inr ⟨x, h₂⟩

end TwistedWaveFront

/-! ### Canonical Benchmark Kernels and Exact `WF'(K)` Computations -/

section BenchmarkKernels

/-! #### 1. Rank-One Tensor-Product Operators `ψ ↦ (S.complexPairing ψ) • T` -/

section RankOne

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  {Ω : Opens E} {O : Opens D} {W : Opens (WithLp 2 (E × D))}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
/-- Mapping property `W → Ω × O` under `prodContinuousLinearEquiv 2 ℝ E D`. -/
theorem mapsTo_prodLp (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O) :
    MapsTo (WithLp.prodContinuousLinearEquiv 2 ℝ E D) W
      (⟨(Ω : Set E) ×ˢ (O : Set D), Ω.isOpen.prod O.isOpen⟩ : Opens (E × D)) :=
  fun p hp ↦ (hW p).1 hp

/-- The `L²`-transported tensor product `T ⊗ S` on `W`. -/
@[expose] def tensorProductLp (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (T : 𝓓'(Ω, ℂ)) (S : 𝓓'(O, ℂ)) : 𝓓'(W, ℂ) :=
  transportCLM (WithLp.prodContinuousLinearEquiv 2 ℝ E D)
    (mapsTo_prodLp hW) (T.tensorProduct S subset_rfl)

omit [FiniteDimensional ℝ D] in
/-- `tensorProductLp hW T S` is the Schwartz kernel of the rank-one operator
`ψ ↦ (S.complexPairing ψ) • T`. -/
theorem isSchwartzKernel_tensorProduct
    (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (T : 𝓓'(Ω, ℂ)) (S : 𝓓'(O, ℂ)) :
    (tensorProductLp hW T S).IsSchwartzKernel hW (fun ψ ↦ S.complexPairing ψ • T) := by
  intro φ ψ
  have hsmul (c : ℂ) : (c • T).complexPairing φ = c * T.complexPairing φ := by
    rw [complexPairing_apply, complexPairing_apply]
    change c * T (postcompCLM (𝕜 := ℝ) reCLM φ) +
      Complex.I * (c * T (postcompCLM (𝕜 := ℝ) imCLM φ)) = _
    ring
  rw [hsmul, mul_comm, tensorProductLp, complexPairing_transportCLM]
  refine (complexPairing_tensorProduct_eq_mul T S subset_rfl subset_rfl fun ⟨x, y⟩ ↦ ?_).symm
  rw [ContinuousLinearEquiv.transportTestFunction_apply, TestFunction.prodLpMul_apply]
  rfl

/-- **Twisted wave front bound for a tensor-product kernel**: if `((x, ξ), (y, η)) ∈ WF'(T ⊗ S)`,
then either `(x, ξ) ∈ WF(T) ∧ (y, -η) ∈ WF(S)`, or `ξ = 0 ∧ x ∈ Ω ∩ dsupport T ∧ (y, -η) ∈ WF(S)`,
or `(x, ξ) ∈ WF(T) ∧ η = 0 ∧ y ∈ O ∩ dsupport S`. -/
theorem twistedWaveFrontRelation_tensorProduct_subset
    (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (T : 𝓓'(Ω, ℂ)) (S : 𝓓'(O, ℂ)) {x ξ : E} {y η : D}
    (h : ((x, ξ), (y, η)) ∈ (tensorProductLp hW T S).twistedWaveFrontRelation) :
    ((x, ξ) ∈ T.waveFrontSet ∧ (y, -η) ∈ S.waveFrontSet) ∨
      (ξ = 0 ∧ x ∈ (Ω : Set E) ∩ dsupport T ∧ (y, -η) ∈ S.waveFrontSet) ∨
      ((x, ξ) ∈ T.waveFrontSet ∧ η = 0 ∧ y ∈ (O : Set D) ∩ dsupport S) := by
  have hwf : (WithLp.toLp 2 (x, y), WithLp.toLp 2 (ξ, -η)) ∈
      (transportCLM (WithLp.prodContinuousLinearEquiv 2 ℝ E D)
        (mapsTo_prodLp hW) (T.tensorProduct S subset_rfl)).waveFrontSet := h
  have hmem := waveFrontSet_transportCLM_tensorProduct_subset T S
    (V := ⟨(Ω : Set E) ×ˢ (O : Set D), Ω.isOpen.prod O.isOpen⟩) rfl
    (mapsTo_prodLp hW) hwf
  have hpΩO : x ∈ Ω ∧ y ∈ O := (hW _).1 (mem_waveFrontSet_iff.1 h).1
  rcases hmem with ⟨hT | ⟨hTsupp, hξ0⟩, hS | ⟨hSsupp, hη0⟩⟩
  · exact Or.inl ⟨hT, hS⟩
  · have hη0' : -η = 0 := hη0
    exact Or.inr (Or.inr ⟨hT, neg_eq_zero.1 hη0', ⟨hpΩO.2, hSsupp⟩⟩)
  · have hξ0' : ξ = 0 := hξ0
    exact Or.inr (Or.inl ⟨hξ0', ⟨hpΩO.1, hTsupp⟩, hS⟩)
  · exfalso
    have hξ0' : ξ = 0 := hξ0
    have hη0' : -η = 0 := hη0
    exact (mem_waveFrontSet_iff.1 h).2.1
      ((WithLp.ext_iff 2).2 (Prod.ext (by simp [hξ0']) (by simp [hη0'])))

/-- For a tensor-product kernel `T ⊗ S`, the left endpoint projection satisfies
`WF'_X(T ⊗ S) ⊆ WF(T)`. -/
theorem leftWaveFrontProjection_tensorProduct_subset
    (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (T : 𝓓'(Ω, ℂ)) (S : 𝓓'(O, ℂ)) :
    (tensorProductLp hW T S).leftWaveFrontProjection ⊆ T.waveFrontSet := by
  rintro ⟨x, ξ⟩ ⟨y, hy⟩
  rcases twistedWaveFrontRelation_tensorProduct_subset hW T S hy with
    ⟨hT, -⟩ | ⟨-, -, hS⟩ | ⟨hT, -⟩
  · exact hT
  · exact False.elim ((mem_waveFrontSet_iff.1 hS).2.1 (by simp))
  · exact hT

/-- For a tensor-product kernel `T ⊗ S`, the right endpoint projection satisfies
`WF'_Y(T ⊗ S) ⊆ {(y, η) | (y, -η) ∈ WF(S)}` (matching Hörmander's pairing domain condition
`WF(u) ∩ WF'_Y(K) = ∅`). -/
theorem rightWaveFrontProjection_tensorProduct_subset
    (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    (T : 𝓓'(Ω, ℂ)) (S : 𝓓'(O, ℂ)) :
    (tensorProductLp hW T S).rightWaveFrontProjection ⊆
      {q : D × D | (q.1, -q.2) ∈ S.waveFrontSet} := by
  rintro ⟨y, η⟩ ⟨x, hx⟩
  rcases twistedWaveFrontRelation_tensorProduct_subset hW T S hx with
    ⟨-, hS⟩ | ⟨-, -, hS⟩ | ⟨hT, -⟩
  · exact hS
  · exact hS
  · exact False.elim ((mem_waveFrontSet_iff.1 hT).2.1 rfl)

end RankOne

/-! #### 2. Identity Operator on `Ω` and Exact Diagonal Conormal Relation -/

section IdentityKernel

/-- The diagonal linear subspace `{p : WithLp 2 (E × E) | p.fst = p.snd}` of `WithLp 2 (E × E)`. -/
def diagSubmodule (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (WithLp 2 (E × E)) where
  carrier := {p | p.fst = p.snd}
  add_mem' {a b} ha hb := by
    change a.fst + b.fst = a.snd + b.snd
    rw [ha, hb]
  zero_mem' := rfl
  smul_mem' c {a} ha := by
    change c • a.fst = c • a.snd
    rw [ha]

@[simp, grind =]
theorem mem_diagSubmodule_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : WithLp 2 (E × E)} :
    p ∈ diagSubmodule E ↔ p.fst = p.snd := by
  rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens E} {W : Opens (WithLp 2 (E × E))}

private instance instBorelSpaceDiagSubmodule : BorelSpace (diagSubmodule E) :=
  Subtype.borelSpace _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Orthogonal complement of the diagonal in `WithLp 2 (E × E)`: anti-diagonal covectors
`toLp 2 (ξ, -ξ)`. -/
theorem mem_orthogonal_diagSubmodule_iff {ζ : WithLp 2 (E × E)} :
    ζ ∈ (diagSubmodule E)ᗮ ↔ ζ.snd = -ζ.fst := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    refine ext_inner_left ℝ fun x ↦ ?_
    have hx := h (WithLp.toLp 2 (x, x)) (by simp)
    rw [WithLp.prod_inner_apply] at hx
    change ⟪x, ζ.fst⟫ + ⟪x, ζ.snd⟫ = 0 at hx
    rw [inner_neg_right]
    linarith
  · intro h p hp
    have hp' : p.fst = p.snd := (mem_diagSubmodule_iff).1 hp
    rw [WithLp.prod_inner_apply]
    change ⟪p.fst, ζ.fst⟫ + ⟪p.snd, ζ.snd⟫ = 0
    rw [hp', h, inner_neg_right, add_neg_cancel]

/-- Isometric equivalence `x ↦ (√2)⁻¹ • toLp 2 (x, x)` between `E` and `diagSubmodule E`. -/
private def diagLinearIsometryEquiv : E ≃ₗᵢ[ℝ] diagSubmodule E :=
  { toFun := fun x ↦ ⟨(√2 : ℝ)⁻¹ • WithLp.toLp 2 (x, x), by simp⟩
    map_add' := fun x y ↦ Subtype.ext <|
      (WithLp.ext_iff 2).2 (Prod.ext (by simp [smul_add]) (by simp [smul_add]))
    map_smul' := fun c x ↦ Subtype.ext <|
      (WithLp.ext_iff 2).2 (Prod.ext
        (by
          simp only [RingHom.id_apply, Submodule.coe_smul_of_tower]
          exact smul_comm (√2 : ℝ)⁻¹ c x)
        (by
          simp only [RingHom.id_apply, Submodule.coe_smul_of_tower]
          exact smul_comm (√2 : ℝ)⁻¹ c x))
    invFun := fun q ↦ (√2 : ℝ) • (q : WithLp 2 (E × E)).fst
    left_inv := fun x ↦ by
      change (√2 : ℝ) • ((√2 : ℝ)⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 zero_lt_two), one_smul]
    right_inv := fun q ↦ Subtype.ext <| by
      have hq : (q : WithLp 2 (E × E)).fst = (q : WithLp 2 (E × E)).snd :=
        (mem_diagSubmodule_iff).1 q.2
      refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
      · change (√2 : ℝ)⁻¹ • ((√2 : ℝ) • (q : WithLp 2 (E × E)).fst) = (q : WithLp 2 (E × E)).fst
        rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 zero_lt_two), one_smul]
      · change (√2 : ℝ)⁻¹ • ((√2 : ℝ) • (q : WithLp 2 (E × E)).fst) = (q : WithLp 2 (E × E)).snd
        rw [← hq, smul_smul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 zero_lt_two), one_smul]
    norm_map' := fun x ↦ by
      change ‖(√2 : ℝ)⁻¹ • WithLp.toLp 2 (x, x)‖ = ‖x‖
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg 2)),
        WithLp.prod_norm_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, ← two_mul, Real.sqrt_mul zero_le_two,
        Real.sqrt_sq (norm_nonneg x)]
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.2 zero_lt_two), one_mul] }

/-- The **diagonal Schwartz kernel** `identityKernel W : 𝓓'(W, ℂ)` on an open subset
`W : Opens (WithLp 2 (E × E))`, defined by normalized surface integration along `diagSubmodule E`
so that `(identityKernel W).complexPairing φ = ∫ x : E, φ (toLp 2 (x, x))`. -/
@[expose] def identityKernel (W : Opens (WithLp 2 (E × E))) : 𝓓'(W, ℂ) :=
  ((((√2 : ℝ) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) •
    ofFun W (1 : WithLp 2 (E × E) → ℂ)
      (volume.map ((↑) : diagSubmodule E → WithLp 2 (E × E))) ⊤

/-- Integral evaluation of the diagonal surface measure on `diagSubmodule E`. -/
private theorem integral_diagSubmodule (g : WithLp 2 (E × E) → ℂ) :
    ∫ q : diagSubmodule E, g q =
      ((√2 : ℝ) ^ Module.finrank ℝ E) • ∫ x : E, g (WithLp.toLp 2 (x, x)) := by
  have hmp : MeasurePreserving (diagLinearIsometryEquiv (E := E)) volume volume :=
    (diagLinearIsometryEquiv (E := E)).measurePreserving
  rw [← hmp.integral_comp (diagLinearIsometryEquiv (E := E)).toHomeomorph.measurableEmbedding
    (fun q : diagSubmodule E ↦ g q)]
  have hcomp : (fun x : E ↦ g (diagLinearIsometryEquiv (E := E) x)) =
      fun x : E ↦ g (WithLp.toLp 2 ((√2 : ℝ)⁻¹ • x, (√2 : ℝ)⁻¹ • x)) := by
    ext x; rfl
  rw [hcomp,
    Measure.integral_comp_smul volume (fun x : E ↦ g (WithLp.toLp 2 (x, x))) (√2 : ℝ)⁻¹]
  simp [abs_of_pos (Real.sqrt_pos.2 zero_lt_two)]

/-- Evaluation of `identityKernel W` on a real test function `φ : 𝓓(W, ℝ)`. -/
@[simp, grind =]
theorem identityKernel_apply (W : Opens (WithLp 2 (E × E))) (φ : 𝓓(W, ℝ)) :
    identityKernel W φ = ∫ x : E, (φ (WithLp.toLp 2 (x, x)) : ℂ) := by
  have hce : Topology.IsClosedEmbedding ((↑) : diagSubmodule E → WithLp 2 (E × E)) :=
    (diagSubmodule E).isClosedEmbedding_subtype (diagSubmodule E).isClosed_of_finiteDimensional
  let μ : Measure (WithLp 2 (E × E)) := volume.map ((↑) : diagSubmodule E → WithLp 2 (E × E))
  have : IsFiniteMeasureOnCompacts μ :=
    Measure.isFiniteMeasureOnCompacts_map_of_isProperMap volume hce.isProperMap
  have hloc : LocallyIntegrableOn (1 : WithLp 2 (E × E) → ℂ) W μ :=
    (locallyIntegrable_const (μ := μ) (1 : ℂ)).locallyIntegrableOn W
  change ((((√2 : ℝ) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) *
      ofFun W (1 : WithLp 2 (E × E) → ℂ) μ ⊤ φ =
    ∫ x : E, (φ (WithLp.toLp 2 (x, x)) : ℂ)
  rw [ofFun_apply hloc, hce.measurableEmbedding.integral_map]
  simp only [Pi.one_apply, Complex.real_smul, mul_one]
  rw [integral_diagSubmodule (fun p ↦ (φ p : ℂ)), Complex.real_smul, ← mul_assoc, ← ofReal_mul,
    inv_mul_cancel₀ (pow_ne_zero _ (Real.sqrt_ne_zero'.2 zero_lt_two)), ofReal_one, one_mul]

/-- Complex pairing of `identityKernel W` with `φ : 𝓓(W, ℂ)` integrates `φ` along the diagonal
`x ↦ toLp 2 (x, x)`. -/
@[simp, grind =]
theorem complexPairing_identityKernel (W : Opens (WithLp 2 (E × E))) (φ : 𝓓(W, ℂ)) :
    (identityKernel W).complexPairing φ = ∫ x : E, φ (WithLp.toLp 2 (x, x)) := by
  have hcont_diag : Continuous fun x : E ↦ WithLp.toLp 2 (x, x) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.continuous.comp
      (continuous_id.prodMk continuous_id)
  have hcpt : HasCompactSupport fun x : E ↦ φ (WithLp.toLp 2 (x, x)) :=
    HasCompactSupport.of_support_subset_isCompact
      (φ.hasCompactSupport.image (WithLp.continuous_fst 2 E E)) fun x hx ↦
        ⟨WithLp.toLp 2 (x, x), subset_tsupport _ hx, rfl⟩
  have hint : Integrable fun x : E ↦ φ (WithLp.toLp 2 (x, x)) :=
    (φ.continuous.comp hcont_diag).integrable_of_hasCompactSupport hcpt
  have hint_re : Integrable fun x : E ↦ ((φ (WithLp.toLp 2 (x, x))).re : ℂ) :=
    ofRealCLM.integrable_comp (reCLM.integrable_comp hint)
  have hint_im : Integrable fun x : E ↦ ((φ (WithLp.toLp 2 (x, x))).im : ℂ) :=
    ofRealCLM.integrable_comp (imCLM.integrable_comp hint)
  rw [complexPairing_apply, identityKernel_apply, identityKernel_apply]
  simp only [postcompCLM_apply, Function.comp_apply, reCLM_apply, imCLM_apply,
    ← integral_const_mul, ← integral_add hint_re (hint_im.const_mul Complex.I)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm Complex.I]

/-- **Identity Schwartz kernel theorem**: `identityKernel W` is the Schwartz kernel of the
canonical inclusion `ψ ↦ ofFun Ω ψ volume ⊤ : 𝓓(Ω, ℂ) → 𝓓'(Ω, ℂ)`. -/
theorem isSchwartzKernel_identityKernel
    (hW : ∀ p : WithLp 2 (E × E), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ Ω) :
    (identityKernel W).IsSchwartzKernel hW (fun ψ ↦ ofFun Ω ψ volume ⊤) := by
  intro φ ψ
  rw [complexPairing_ofFun (ψ.continuous.locallyIntegrable.locallyIntegrableOn Ω),
    complexPairing_identityKernel]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [TestFunction.prodLpMul_apply]

/-- **Exact wave front set of the diagonal identity kernel**:
`WF(identityKernel W) = {(toLp 2 (x, x), toLp 2 (ξ, -ξ)) | x ∈ Ω ∧ ξ ≠ 0}` (the punctured
conormal bundle of the diagonal over `Ω`). -/
theorem waveFrontSet_identityKernel
    (hW : ∀ p : WithLp 2 (E × E), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ Ω) :
    (identityKernel W).waveFrontSet =
      {q | ∃ x ∈ Ω, ∃ ξ : E, ξ ≠ 0 ∧
        q = (WithLp.toLp 2 (x, x), WithLp.toLp 2 (ξ, -ξ))} := by
  have hc : ((((√2 : ℝ) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (pow_ne_zero _ (Real.sqrt_ne_zero'.2 zero_lt_two))
  rw [identityKernel, waveFrontSet_smul hc, waveFrontSet_ofFun_one_map_subtype]
  ext ⟨p, ζ⟩
  simp only [mem_prod, mem_inter_iff, SetLike.mem_coe, mem_diagSubmodule_iff, Set.mem_sdiff,
    mem_singleton_iff, mem_orthogonal_diagSubmodule_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hpW, hpdiag⟩, hζ, hζ0⟩
    have hxΩ : p.fst ∈ Ω := ((hW p).1 hpW).1
    have hξ0 : ζ.fst ≠ 0 := fun h0 ↦ hζ0
      ((WithLp.ext_iff 2).2 (Prod.ext (by simp [h0]) (by simp [h0, hζ])))
    refine ⟨p.fst, hxΩ, ζ.fst, hξ0, Prod.ext ?_ ?_⟩
    · exact (WithLp.ext_iff 2).2 (Prod.ext rfl hpdiag.symm)
    · exact (WithLp.ext_iff 2).2 (Prod.ext rfl hζ)
  · rintro ⟨x, hxΩ, ξ, hξ0, hq⟩
    rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
    refine ⟨⟨(hW _).2 ⟨hxΩ, hxΩ⟩, rfl⟩, rfl, fun h0 ↦ hξ0 ?_⟩
    simpa using congrArg WithLp.fst h0

/-- **Exact twisted wave front relation of the identity kernel** (Hörmander I, §8.2):
`WF'(identityKernel W) = {((x, ξ), (x, ξ)) | x ∈ Ω ∧ ξ ≠ 0}`, the exact identity relation on the
punctured cotangent bundle `T^* Ω \ 0`. -/
theorem twistedWaveFrontRelation_identityKernel
    (hW : ∀ p : WithLp 2 (E × E), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ Ω) :
    (identityKernel W).twistedWaveFrontRelation =
      {r | r.1 = r.2 ∧ r.1.1 ∈ Ω ∧ r.1.2 ≠ 0} := by
  ext ⟨⟨x, ξ⟩, ⟨y, η⟩⟩
  rw [mem_twistedWaveFrontRelation_iff, waveFrontSet_identityKernel hW]
  simp only [mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨z, hzΩ, ζ, hζ0, hp, hcov⟩
    have hx : x = z := congrArg WithLp.fst hp
    have hy : y = z := congrArg WithLp.snd hp
    have hξ : ξ = ζ := congrArg WithLp.fst hcov
    have hη : -η = -ζ := congrArg WithLp.snd hcov
    subst hx; subst hξ
    exact ⟨⟨hy.symm, (neg_inj.1 hη).symm⟩, hzΩ, hζ0⟩
  · rintro ⟨⟨rfl, rfl⟩, hxΩ, hξ0⟩
    exact ⟨x, hxΩ, ξ, hξ0, rfl, by simp⟩

/-- The target boundary projection `WF'_X` of the identity kernel is empty on any open
subset `W`. -/
@[simp, grind =]
theorem leftWaveFrontProjection_identityKernel (W : Opens (WithLp 2 (E × E))) :
    (identityKernel W).leftWaveFrontProjection = ∅ := by
  have hc : ((((√2 : ℝ) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (pow_ne_zero _ (Real.sqrt_ne_zero'.2 zero_lt_two))
  ext ⟨x, ξ⟩
  simp only [mem_leftWaveFrontProjection_iff, mem_twistedWaveFrontRelation_iff, identityKernel,
    waveFrontSet_smul hc, waveFrontSet_ofFun_one_map_subtype, mem_prod, mem_inter_iff,
    SetLike.mem_coe, mem_diagSubmodule_iff, Set.mem_sdiff, mem_singleton_iff,
    mem_orthogonal_diagSubmodule_iff, mem_empty_iff_false, iff_false, not_exists]
  rintro y ⟨-, hanti, hne⟩
  have hξ0 : ξ = 0 := neg_eq_zero.1 (by simpa using hanti.symm)
  exact hne ((WithLp.ext_iff 2).2 (Prod.ext (by simp [hξ0]) (by simp)))

/-- The source boundary projection `WF'_Y` of the identity kernel is empty on any open
subset `W`. -/
@[simp, grind =]
theorem rightWaveFrontProjection_identityKernel (W : Opens (WithLp 2 (E × E))) :
    (identityKernel W).rightWaveFrontProjection = ∅ := by
  have hc : ((((√2 : ℝ) ^ Module.finrank ℝ E)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (pow_ne_zero _ (Real.sqrt_ne_zero'.2 zero_lt_two))
  ext ⟨y, η⟩
  simp only [mem_rightWaveFrontProjection_iff, mem_twistedWaveFrontRelation_iff, identityKernel,
    waveFrontSet_smul hc, waveFrontSet_ofFun_one_map_subtype, mem_prod, mem_inter_iff,
    SetLike.mem_coe, mem_diagSubmodule_iff, Set.mem_sdiff, mem_singleton_iff,
    mem_orthogonal_diagSubmodule_iff, mem_empty_iff_false, iff_false, not_exists]
  rintro x ⟨-, hanti, hne⟩
  have hη0 : η = 0 := neg_eq_zero.1 (by simpa using hanti)
  exact hne ((WithLp.ext_iff 2).2 (Prod.ext (by simp) (by simp [hη0])))

/-- Non-vacuity witness: on any nontrivial finite-dimensional real inner product space `E` and
nonempty open set `Ω`, every nonzero covector `(x, ξ) ∈ Ω × (E \ {0})` belongs to the diagonal of
`(identityKernel W).twistedWaveFrontRelation`. -/
theorem mem_twistedWaveFrontRelation_identityKernel
    (hW : ∀ p : WithLp 2 (E × E), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ Ω)
    {x ξ : E} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    ((x, ξ), (x, ξ)) ∈ (identityKernel W).twistedWaveFrontRelation := by
  rw [twistedWaveFrontRelation_identityKernel hW]
  exact ⟨rfl, hx, hξ⟩

end IdentityKernel

/-! #### 3. Smooth Integral Kernels (Smoothing Operators) -/

section SmoothIntegralKernel

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [MeasurableSpace D] [BorelSpace D]
  {Ω : Opens E} {O : Opens D} {W : Opens (WithLp 2 (E × D))}

/-- The integral operator `ψ ↦ ofFun Ω (fun x ↦ ∫ y : D, k (toLp 2 (x, y)) * ψ y) volume ⊤`
associated with an integral kernel `k : WithLp 2 (E × D) → ℂ`. -/
@[expose] def smoothIntegralOp (Ω : Opens E) (k : WithLp 2 (E × D) → ℂ) (ψ : 𝓓(O, ℂ)) :
    𝓓'(Ω, ℂ) :=
  ofFun Ω (fun x ↦ ∫ y : D, k (WithLp.toLp 2 (x, y)) * ψ y) volume ⊤

/-- Definitional expansion of `Distribution.smoothIntegralOp`. -/
theorem smoothIntegralOp_def (Ω : Opens E) (k : WithLp 2 (E × D) → ℂ) (ψ : 𝓓(O, ℂ)) :
    smoothIntegralOp Ω k ψ =
      ofFun Ω (fun x ↦ ∫ y : D, k (WithLp.toLp 2 (x, y)) * ψ y) volume ⊤ := rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- For a kernel `k` that is `C^∞` on `W`, the integral `x ↦ ∫ y : D, k (toLp 2 (x, y)) * ψ y` is
`C^∞` on `Ω`. -/
theorem contDiffOn_integral_smoothKernel
    (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    {k : WithLp 2 (E × D) → ℂ} (hk : ContDiffOn ℝ ∞ k W) (ψ : 𝓓(O, ℂ)) :
    ContDiffOn ℝ ∞ (fun x : E ↦ ∫ y : D, k (WithLp.toLp 2 (x, y)) * ψ y) Ω := by
  intro x₀ hx₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  let K_x : Set E := closedBall x₀ (r / 2)
  have hK_x_cpt : IsCompact K_x := isCompact_closedBall x₀ (r / 2)
  have hK_x_sub : K_x ⊆ Ω := (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hprod_cpt : IsCompact ((WithLp.prodContinuousLinearEquiv 2 ℝ E D).symm ''
      (K_x ×ˢ tsupport ψ)) :=
    (hK_x_cpt.prod ψ.hasCompactSupport).image
      (WithLp.prodContinuousLinearEquiv 2 ℝ E D).symm.continuous
  have hprod_sub : (WithLp.prodContinuousLinearEquiv 2 ℝ E D).symm ''
      (K_x ×ˢ tsupport ψ) ⊆ W := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact (hW _).2 ⟨hK_x_sub hx, ψ.tsupport_subset hy⟩
  obtain ⟨χ, hχ_smooth, -, hχ_one, hχ_cpt, hχ_supp⟩ :=
    hprod_cpt.exists_contDiff_cutoff W.isOpen hprod_sub
  let k_cut : WithLp 2 (E × D) → ℂ := fun p ↦ (χ p : ℂ) * k p
  have hk_cut : ContDiff ℝ ∞ k_cut := by
    simpa [k_cut, Complex.real_smul] using
      hk.contDiff_smul_of_tsupport_subset W.isOpen hχ_smooth.contDiffOn hχ_supp
  let θ_fun : E × D → ℂ := fun q ↦ k_cut (WithLp.toLp 2 q) * ψ q.2
  have hθ_smooth : ContDiff ℝ ∞ θ_fun :=
    (hk_cut.comp (WithLp.prodContinuousLinearEquiv 2 ℝ E D).symm.contDiff).mul
      (ψ.contDiff.comp contDiff_snd)
  have hθ_cpt : HasCompactSupport θ_fun :=
    HasCompactSupport.of_support_subset_isCompact
      (hχ_cpt.image (WithLp.prodContinuousLinearEquiv 2 ℝ E D).continuous) fun q hq ↦ by
        have hχq : χ (WithLp.toLp 2 q) ≠ 0 := by
          intro h0
          apply hq
          simp [θ_fun, k_cut, h0]
        exact ⟨WithLp.toLp 2 q, subset_tsupport _ hχq, rfl⟩
  let θ_re : 𝓓((⊤ : Opens (E × D)), ℝ) :=
    ⟨fun q ↦ (θ_fun q).re, reCLM.contDiff.comp hθ_smooth,
      hθ_cpt.comp_left rfl, subset_univ _⟩
  let θ_im : 𝓓((⊤ : Opens (E × D)), ℝ) :=
    ⟨fun q ↦ (θ_fun q).im, imCLM.contDiff.comp hθ_smooth,
      hθ_cpt.comp_left rfl, subset_univ _⟩
  let T1 : 𝓓'((⊤ : Opens D), ℂ) := ofFun (⊤ : Opens D) (1 : D → ℂ) volume ⊤
  have hsub_top : ((⊤ : Opens (E × D)) : Set (E × D)) ⊆
      ((⊤ : Opens E) : Set E) ×ˢ ((⊤ : Opens D) : Set D) := by simp
  let g_cut : E → ℂ := fun x ↦
    T1.partialPairing hsub_top θ_re x + Complex.I * T1.partialPairing hsub_top θ_im x
  have hg_cut_smooth : ContDiff ℝ ∞ g_cut :=
    (T1.partialPairing hsub_top θ_re).contDiff.add
      (contDiff_const.mul (T1.partialPairing hsub_top θ_im).contDiff)
  have hloc1 : LocallyIntegrableOn (1 : D → ℂ) (⊤ : Opens D) volume :=
    (locallyIntegrable_const (1 : ℂ)).locallyIntegrableOn _
  have hg_eq : ∀ᶠ x in 𝓝 x₀, (∫ y : D, k (WithLp.toLp 2 (x, y)) * ψ y) = g_cut x := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hr))] with x hx
    have hxK : x ∈ K_x := ball_subset_closedBall hx
    have hre_int : Integrable fun y : D ↦ ((θ_fun (x, y)).re : ℂ) :=
      ofRealCLM.integrable_comp
        ((θ_re.continuous.comp (continuous_const.prodMk continuous_id)
          ).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun y hy ↦ by
            by_contra hy0
            apply hy
            simp [θ_re, θ_fun, image_eq_zero_of_notMem_tsupport hy0]))
    have him_int : Integrable fun y : D ↦ ((θ_fun (x, y)).im : ℂ) :=
      ofRealCLM.integrable_comp
        ((θ_im.continuous.comp (continuous_const.prodMk continuous_id)
          ).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun y hy ↦ by
            by_contra hy0
            apply hy
            simp [θ_im, θ_fun, image_eq_zero_of_notMem_tsupport hy0]))
    dsimp only [g_cut, T1]
    rw [partialPairing_apply, partialPairing_apply, ofFun_apply hloc1, ofFun_apply hloc1]
    simp only [sliceRight_apply, Pi.one_apply, Complex.real_smul, mul_one]
    change (∫ y : D, k (WithLp.toLp 2 (x, y)) * ψ y) =
      (∫ y : D, ((θ_fun (x, y)).re : ℂ)) + Complex.I * ∫ y : D, ((θ_fun (x, y)).im : ℂ)
    rw [← integral_const_mul, ← integral_add hre_int (him_int.const_mul Complex.I)]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have hre_im : ((θ_fun (x, y)).re : ℂ) + Complex.I * ((θ_fun (x, y)).im : ℂ) = θ_fun (x, y) := by
      simp [mul_comm Complex.I]
    rw [hre_im]
    by_cases hy : y ∈ tsupport ψ
    · have h1 : χ (WithLp.toLp 2 (x, y)) = 1 :=
        interior_subset (hχ_one ⟨(x, y), ⟨hxK, hy⟩, rfl⟩)
      simp [θ_fun, k_cut, h1]
    · simp [θ_fun, image_eq_zero_of_notMem_tsupport hy]
  exact (hg_cut_smooth.contDiffAt.congr_of_eventuallyEq hg_eq).contDiffWithinAt

/-- **Smooth integral Schwartz kernel theorem**: for `k : WithLp 2 (E × D) → ℂ` smooth on `W`,
`ofFun W k volume ⊤` is the Schwartz kernel of `smoothIntegralOp Ω k`. -/
theorem isSchwartzKernel_ofFun_smooth
    (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    {k : WithLp 2 (E × D) → ℂ} (hk : ContDiffOn ℝ ∞ k W) :
    (ofFun W k volume ⊤).IsSchwartzKernel hW (smoothIntegralOp Ω k) := by
  intro φ ψ
  have hkloc : LocallyIntegrableOn k W volume :=
    hk.continuousOn.locallyIntegrableOn W.isOpen.measurableSet
  have hgk : ContDiffOn ℝ ∞ (fun x : E ↦ ∫ y : D, k (WithLp.toLp 2 (x, y)) * ψ y) Ω :=
    contDiffOn_integral_smoothKernel hW hk ψ
  rw [smoothIntegralOp_def,
    complexPairing_ofFun (hgk.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet),
    complexPairing_ofFun hkloc]
  let F : WithLp 2 (E × D) → ℂ := fun p ↦ TestFunction.prodLpMul hW φ ψ p * k p
  have hF_cont : Continuous F := by
    refine continuous_iff_continuousAt.2 fun p ↦ ?_
    by_cases hp : p ∈ W
    · exact (TestFunction.prodLpMul hW φ ψ).continuous.continuousAt.mul
        (hk.continuousOn.continuousAt (W.isOpen.mem_nhds hp))
    · have hnot : p ∉ tsupport (TestFunction.prodLpMul hW φ ψ) :=
        fun h ↦ hp ((TestFunction.prodLpMul hW φ ψ).tsupport_subset h)
      refine (continuousAt_const (y := (0 : ℂ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hnot] with q hq
      have hq0 : TestFunction.prodLpMul hW φ ψ q = 0 := hq
      simp only [F]
      rw [hq0, zero_mul]
  have hF_cpt : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact
      (TestFunction.prodLpMul hW φ ψ).hasCompactSupport fun p hp ↦
        subset_tsupport _ (left_ne_zero_of_mul hp)
  have hF_int : Integrable F volume := hF_cont.integrable_of_hasCompactSupport hF_cpt
  have hmp := WithLp.volume_preserving_toLp E D
  have hmemb : MeasurableEmbedding (@WithLp.toLp 2 (E × D)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E D).symm.toHomeomorph.measurableEmbedding
  have hF_prod_int : Integrable (fun q : E × D ↦ F (WithLp.toLp 2 q)) (volume.prod volume) :=
    (hmp.integrable_comp_emb hmemb).2 hF_int
  change (∫ x : E, φ x * ∫ y : D, k (WithLp.toLp 2 (x, y)) * ψ y) = ∫ p, F p
  rw [← hmp.integral_comp hmemb F, Measure.volume_eq_prod, integral_prod _ hF_prod_int]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [F, TestFunction.prodLpMul_apply, WithLp.toLp_fst, WithLp.toLp_snd]
  ring

/-- A smooth integral kernel `ofFun W k volume ⊤` has empty twisted wave front relation
`WF'(ofFun W k volume ⊤) = ∅`. -/
theorem twistedWaveFrontRelation_ofFun_eq_empty {k : WithLp 2 (E × D) → ℂ}
    (hk : ContDiffOn ℝ ∞ k W) :
    (ofFun W k volume ⊤).twistedWaveFrontRelation = ∅ := by
  ext ⟨⟨x, ξ⟩, ⟨y, η⟩⟩
  simp [waveFrontSet_ofFun_eq_empty hk]

theorem leftWaveFrontProjection_ofFun_eq_empty {k : WithLp 2 (E × D) → ℂ}
    (hk : ContDiffOn ℝ ∞ k W) :
    (ofFun W k volume ⊤).leftWaveFrontProjection = ∅ := by
  ext ⟨x, ξ⟩
  simp [twistedWaveFrontRelation_ofFun_eq_empty hk]

theorem rightWaveFrontProjection_ofFun_eq_empty {k : WithLp 2 (E × D) → ℂ}
    (hk : ContDiffOn ℝ ∞ k W) :
    (ofFun W k volume ⊤).rightWaveFrontProjection = ∅ := by
  ext ⟨y, η⟩
  simp [twistedWaveFrontRelation_ofFun_eq_empty hk]

/-- **Smoothing property of smooth integral kernels**: for every `ψ : 𝓓(O, ℂ)`,
`smoothIntegralOp Ω k ψ` has a smooth representation on `Ω` (`HasSmoothRepOn Ω`) and empty wave
front set. -/
theorem hasSmoothRepOn_smoothIntegralOp
    (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    {k : WithLp 2 (E × D) → ℂ} (hk : ContDiffOn ℝ ∞ k W) (ψ : 𝓓(O, ℂ)) :
    (smoothIntegralOp Ω k ψ).HasSmoothRepOn Ω :=
  ⟨_, contDiffOn_integral_smoothKernel hW hk ψ, fun _ _ ↦
    ofFun_apply ((contDiffOn_integral_smoothKernel hW hk ψ).continuousOn.locallyIntegrableOn
      Ω.isOpen.measurableSet)⟩

theorem waveFrontSet_smoothIntegralOp_eq_empty
    (hW : ∀ p : WithLp 2 (E × D), p ∈ W ↔ p.fst ∈ Ω ∧ p.snd ∈ O)
    {k : WithLp 2 (E × D) → ℂ} (hk : ContDiffOn ℝ ∞ k W) (ψ : 𝓓(O, ℂ)) :
    (smoothIntegralOp Ω k ψ).waveFrontSet = ∅ :=
  waveFrontSet_ofFun_eq_empty (contDiffOn_integral_smoothKernel hW hk ψ)

end SmoothIntegralKernel

end BenchmarkKernels

end Distribution
