module

public import PaperLib.Analysis.CStarAlgebra.PureState
public import PaperLib.Analysis.OperatorAlgebraClassification.GlimmSupernatural
public import PaperLib.Analysis.OperatorAlgebraClassification.MatrixK0
public import PaperLib.Analysis.OperatorAlgebraClassification.SimplePurelyInfinite
public import PaperLib.Analysis.OperatorAlgebraClassification.UnitaryK1
public import PaperLib.Meta.Megatheorem

import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PaperLib.Analysis.OperatorAlgebraClassification.Kirchberg.KirchbergIntertwining

/-!
# Elliott Invariant Equivalences and Kirchberg–Phillips Homotopy Classification

Constructs the weak-$*$ tracial state simplex `CStarAlgebra.TracialStateSpace` and the bundled
ordered-$K_0$/$K_1$/tracial-simplex Elliott invariant equivalence
`CStarAlgebra.ElliottInvariantEquiv` under standard Lean axioms, proves classification base cases
for matrix algebras $\mathrm{M}_k(\mathbb{C})$ and the CAR ($2^\infty$) UHF inductive system
together with hypothesis-sharpness witnesses, and proves the Kirchberg–Phillips UCT-free homotopy
classification theorem and its corollaries under standard Lean axioms.

## Main declarations

- **Tracial state simplex & Elliott invariant equivalences**:
  `CStarAlgebra.TracialStateSpace`, `CStarAlgebra.TracialStateSpace.ofTracialState`,
  `CStarAlgebra.TracialStateSpace.toPositiveLinearMap`,
  `CStarAlgebra.TracialStateSpace.k0TraceHom`,
  `CStarAlgebra.TracialStateSpace.equivOfStarAlgEquiv`,
  `CStarAlgebra.TracialStateSpace.isEmpty_of_isPurelyInfiniteSimple`,
  `CStarAlgebra.TracialStateSpace.instUniqueComplex`,
  `CStarAlgebra.TracialStateSpace.uniqueCStarMatrix`,
  `CStarAlgebra.ElliottInvariantEquiv`, `CStarAlgebra.ElliottInvariantEquiv.refl`,
  `CStarAlgebra.ElliottInvariantEquiv.symm`, `CStarAlgebra.ElliottInvariantEquiv.trans`,
  `CStarAlgebra.ElliottInvariantEquiv.ofStarAlgEquiv`,
  `CStarAlgebra.nonempty_elliottInvariantEquiv_of_starAlgEquiv`.
- **Base cases & hypothesis-sharpness witnesses**:
  `CStarAlgebra.nonempty_elliottInvariantEquiv_cstarMatrix_iff`,
  `CStarAlgebra.nonempty_starAlgEquiv_iff_elliottInvariantEquiv_cstarMatrix`,
  `CStarAlgebra.carStage`, `CStarAlgebra.carStep`, `CStarAlgebra.carConnect`,
  `CStarAlgebra.carConnect_refl`, `CStarAlgebra.carConnect_comp`,
  `CStarAlgebra.instDirectedSystemCarConnect`, `CStarAlgebra.carStage_properties`,
  `CStarAlgebra.inBootstrapClass_and_separable_of_isInductiveLimitCocone_car`,
  `CStarAlgebra.car_triadic_supernatural_sharpness`,
  `CStarAlgebra.unit_class_sharpness_complex_matrixTwo`,
  `CStarAlgebra.isEmpty_starAlgEquiv_cstarMatrix_of_isKirchbergAlgebra`,
  `CStarAlgebra.homotopyEquiv_not_isKirchberg_sharpness`,
  `CStarAlgebra.nonSimple_and_nonJiangSu_sharpness`.
- **Kirchberg–Phillips UCT-free homotopy classification**:
  `CStarAlgebra.kirchberg_phillips_homotopy_classification`,
  `CStarAlgebra.kirchberg_phillips_homotopy_corollaries`.
-/

@[expose] public section
noncomputable section

open TopologicalSpace
open scoped CStarAlgebra ComplexOrder Matrix Topology

namespace CStarAlgebra

/-! ### Section 1: Tracial State Simplex & Canonical Elliott Invariant Equivalences -/

section TracialStateSpaceSection

/-- The weak-$*$ tracial state space $T(A) \subseteq A^*$ of a unital ordered $C^*$-algebra $A$,
inheriting the subspace weak-$*$ topology from `WeakDual ℂ A`. -/
def TracialStateSpace (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Type _ :=
  {φ : WeakDual ℂ A // ∃ τ : A →ₚ[ℂ] ℂ, τ.IsTracialState ∧ PositiveLinearMap.toWeakDual τ = φ}

namespace TracialStateSpace

section Basic
variable {A B C : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-- Subspace weak-$*$ topology on `TracialStateSpace A` inherited from `WeakDual ℂ A`. -/
instance instTopologicalSpace : TopologicalSpace (TracialStateSpace A) :=
  instTopologicalSpaceSubtype

/-- Underlying weak-$*$ continuous functional of a tracial state `τ : TracialStateSpace A`. -/
instance instCoeWeakDual : Coe (TracialStateSpace A) (WeakDual ℂ A) := ⟨Subtype.val⟩

/-- Extensionality for `TracialStateSpace A` by pointwise evaluation on `A`. -/
@[ext] theorem ext {τ₁ τ₂ : TracialStateSpace A}
    (h : ∀ a : A, (τ₁ : WeakDual ℂ A) a = (τ₂ : WeakDual ℂ A) a) : τ₁ = τ₂ :=
  Subtype.ext (DFunLike.ext _ _ h)

/-- Package a tracial state `τ : A →ₚ[ℂ] ℂ` as an element of `TracialStateSpace A`. -/
def ofTracialState (τ : A →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) : TracialStateSpace A :=
  ⟨PositiveLinearMap.toWeakDual τ, τ, hτ, rfl⟩

/-- Coercion of `ofTracialState τ hτ` to `WeakDual ℂ A` equals `toWeakDual τ`. -/
@[simp, grind =] theorem coe_ofTracialState (τ : A →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) :
    (ofTracialState τ hτ : WeakDual ℂ A) = PositiveLinearMap.toWeakDual τ := rfl

/-- Underlying positive linear map `A →ₚ[ℂ] ℂ` represented by `τ : TracialStateSpace A`. -/
def toPositiveLinearMap (τ : TracialStateSpace A) : A →ₚ[ℂ] ℂ := Classical.choose τ.2

/-- The positive linear map represented by `τ : TracialStateSpace A` is a tracial state. -/
theorem toPositiveLinearMap_isTracialState (τ : TracialStateSpace A) :
    τ.toPositiveLinearMap.IsTracialState := (Classical.choose_spec τ.2).1

/-- Recovering the weak-$*$ functional from `toPositiveLinearMap`. -/
@[simp, grind =] theorem toWeakDual_toPositiveLinearMap (τ : TracialStateSpace A) :
    PositiveLinearMap.toWeakDual τ.toPositiveLinearMap = (τ : WeakDual ℂ A) :=
  (Classical.choose_spec τ.2).2

/-- Pointwise evaluation agreement between `toPositiveLinearMap` and coercion to `WeakDual ℂ A`. -/
@[simp, grind =] theorem toPositiveLinearMap_apply (τ : TracialStateSpace A) (a : A) :
    τ.toPositiveLinearMap a = (τ : WeakDual ℂ A) a :=
  DFunLike.congr_fun (toWeakDual_toPositiveLinearMap τ) a

/-- Left inverse: `toPositiveLinearMap` recovers the original positive linear map. -/
@[simp, grind =] theorem toPositiveLinearMap_ofTracialState (τ : A →ₚ[ℂ] ℂ)
    (hτ : τ.IsTracialState) : (ofTracialState τ hτ).toPositiveLinearMap = τ :=
  PositiveLinearMap.toWeakDual_injective (toWeakDual_toPositiveLinearMap (ofTracialState τ hτ))

/-- Right inverse: repackaging `toPositiveLinearMap` yields the same element of `T(A)`. -/
@[simp] theorem ofTracialState_toPositiveLinearMap (τ : TracialStateSpace A) :
    ofTracialState τ.toPositiveLinearMap τ.toPositiveLinearMap_isTracialState = τ :=
  Subtype.ext (toWeakDual_toPositiveLinearMap τ)

/-- Canonical real-valued $K_0$-trace pairing `K_0(A) →+ ℝ` induced by `τ : TracialStateSpace A`. -/
def k0TraceHom (τ : TracialStateSpace A) : StarProjection.OrderedK0 A →+ ℝ :=
  τ.toPositiveLinearMap_isTracialState.k0TraceHom

/-- The $K_0$-trace homomorphism of `ofTracialState τ hτ` agrees with `hτ.k0TraceHom`. -/
@[simp, grind =] theorem k0TraceHom_ofTracialState (τ : A →ₚ[ℂ] ℂ) (hτ : τ.IsTracialState) :
    (ofTracialState τ hτ).k0TraceHom = hτ.k0TraceHom :=
  StarProjection.OrderedK0.hom_ext fun x ↦ StarProjection.ProjectionMonoid.ind (fun P ↦ by
    simp only [k0TraceHom, PositiveLinearMap.IsTracialState.k0TraceHom_toOrderedK0,
      PositiveLinearMap.IsTracialState.projectionMonoidTraceHom_mk,
      toPositiveLinearMap_ofTracialState]) x

/-- Every tracial state maps the canonical $K_0$-unit $[1_A]_0$ to `1`. -/
@[simp] theorem k0TraceHom_k0Unit (τ : TracialStateSpace A) :
    τ.k0TraceHom (StarProjection.k0Unit A) = 1 :=
  τ.toPositiveLinearMap_isTracialState.k0TraceHom_k0Unit

/-- Convex combination $t \tau_1 + (1 - t) \tau_2$ in the tracial state simplex $T(A)$. -/
def convexComb {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (τ₁ τ₂ : TracialStateSpace A) :
    TracialStateSpace A :=
  let φ : A →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀
    { toFun a := (t : ℂ) * τ₁.toPositiveLinearMap a + ((1 - t : ℝ) : ℂ) * τ₂.toPositiveLinearMap a
      map_add' a b := by simp only [map_add]; ring
      map_smul' c a := by simp only [map_smul, smul_eq_mul, RingHom.id_apply]; ring }
    fun a ha ↦ add_nonneg
      (mul_nonneg (Complex.nonneg_iff.mpr ⟨ht0, rfl⟩) (τ₁.toPositiveLinearMap.map_nonneg ha))
      (mul_nonneg (Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr ht1, rfl⟩)
        (τ₂.toPositiveLinearMap.map_nonneg ha))
  ofTracialState φ ⟨by
      change (t : ℂ) * τ₁.toPositiveLinearMap 1 + ((1 - t : ℝ) : ℂ) * τ₂.toPositiveLinearMap 1 = 1
      rw [τ₁.toPositiveLinearMap_isTracialState.map_one,
        τ₂.toPositiveLinearMap_isTracialState.map_one, mul_one, mul_one, ← Complex.ofReal_add,
        add_sub_cancel, Complex.ofReal_one],
    fun x y ↦ by
      change (t : ℂ) * τ₁.toPositiveLinearMap (x * y) +
          ((1 - t : ℝ) : ℂ) * τ₂.toPositiveLinearMap (x * y) =
        (t : ℂ) * τ₁.toPositiveLinearMap (y * x) +
          ((1 - t : ℝ) : ℂ) * τ₂.toPositiveLinearMap (y * x)
      rw [τ₁.toPositiveLinearMap_isTracialState.map_mul_comm x y,
        τ₂.toPositiveLinearMap_isTracialState.map_mul_comm x y]⟩

/-- Coercion of a convex combination in `TracialStateSpace A` to `WeakDual ℂ A`. -/
@[simp] theorem coe_convexComb {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (τ₁ τ₂ : TracialStateSpace A) :
    (convexComb ht0 ht1 τ₁ τ₂ : WeakDual ℂ A) =
      t • (τ₁ : WeakDual ℂ A) + (1 - t) • (τ₂ : WeakDual ℂ A) :=
  DFunLike.ext _ _ fun a ↦ by
    change (t : ℂ) * τ₁.toPositiveLinearMap a + ((1 - t : ℝ) : ℂ) * τ₂.toPositiveLinearMap a =
      t • (τ₁ : WeakDual ℂ A) a + (1 - t) • (τ₂ : WeakDual ℂ A) a
    simp [Complex.real_smul]

/-- Pullback of a tracial state `τ : TracialStateSpace B` along a $*$-isomorphism `e : A ≃⋆ₐ[ℂ] B`.
-/
def comap (e : A ≃⋆ₐ[ℂ] B) (τ : TracialStateSpace B) : TracialStateSpace A :=
  ofTracialState
    (PositiveLinearMap.mk₀ (τ.toPositiveLinearMap.toLinearMap.comp e.toAlgEquiv.toLinearMap) <|
      by
        intro a ha; obtain ⟨x, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
        change 0 ≤ τ.toPositiveLinearMap (e (star x * x))
        rw [map_mul e, map_star e]
        exact τ.toPositiveLinearMap.map_nonneg (star_mul_self_nonneg (e x))) <|
      by
        refine ⟨by change τ.toPositiveLinearMap (e 1) = 1
                   rw [map_one, τ.toPositiveLinearMap_isTracialState.map_one], fun x y ↦ ?_⟩
        change τ.toPositiveLinearMap (e (x * y)) = τ.toPositiveLinearMap (e (y * x))
        rw [map_mul e, map_mul e, τ.toPositiveLinearMap_isTracialState.map_mul_comm]

/-- Pointwise evaluation of the pullback tracial state `comap e τ`. -/
@[simp, grind =] theorem coe_comap_apply (e : A ≃⋆ₐ[ℂ] B) (τ : TracialStateSpace B) (a : A) :
    (comap e τ : WeakDual ℂ A) a = (τ : WeakDual ℂ B) (e a) :=
  toPositiveLinearMap_apply τ (e a)

private lemma continuous_comap (e : A ≃⋆ₐ[ℂ] B) : Continuous (comap e) := by
  refine Continuous.subtype_mk (WeakDual.continuous_of_continuous_eval fun a ↦ ?_) _
  change Continuous (fun τ : TracialStateSpace B ↦ (comap e τ : WeakDual ℂ A) a)
  simp only [coe_comap_apply]
  exact (WeakDual.eval_continuous (e a)).comp
    (continuous_subtype_val : Continuous (Subtype.val : TracialStateSpace B → WeakDual ℂ B))

/-- Contravariant weak-$*$ homeomorphism $T(B) \simeq_t T(A)$ induced by $e : A \simeq_{\star a} B$
via pullback $\tau \mapsto \tau \circ e$. -/
def equivOfStarAlgEquiv (e : A ≃⋆ₐ[ℂ] B) : TracialStateSpace B ≃ₜ TracialStateSpace A where
  toFun := comap e
  invFun := comap e.symm
  left_inv τ := ext fun b ↦ by rw [coe_comap_apply, coe_comap_apply, e.apply_symm_apply]
  right_inv τ := ext fun a ↦ by rw [coe_comap_apply, coe_comap_apply, e.symm_apply_apply]
  continuous_toFun := by exact continuous_comap e
  continuous_invFun := by exact continuous_comap e.symm

/-- Pointwise evaluation of `equivOfStarAlgEquiv e τ`. -/
@[simp, grind =] theorem coe_equivOfStarAlgEquiv_apply (e : A ≃⋆ₐ[ℂ] B)
    (τ : TracialStateSpace B) (a : A) :
    (equivOfStarAlgEquiv e τ : WeakDual ℂ A) a = (τ : WeakDual ℂ B) (e a) :=
  coe_comap_apply e τ a

/-- The identity $*$-automorphism induces the identity homeomorphism on $T(A)$. -/
@[simp] theorem equivOfStarAlgEquiv_refl :
    equivOfStarAlgEquiv (StarAlgEquiv.refl ℂ A) = Homeomorph.refl (TracialStateSpace A) := by
  ext τ a; exact coe_equivOfStarAlgEquiv_apply (StarAlgEquiv.refl ℂ A) τ a

/-- Pullback along `e.symm` equals the inverse homeomorphism `(equivOfStarAlgEquiv e).symm`. -/
@[simp] theorem equivOfStarAlgEquiv_symm (e : A ≃⋆ₐ[ℂ] B) :
    equivOfStarAlgEquiv e.symm = (equivOfStarAlgEquiv e).symm := rfl

/-- Contravariant functoriality of `equivOfStarAlgEquiv` under composition. -/
@[simp] theorem equivOfStarAlgEquiv_trans (e₁ : A ≃⋆ₐ[ℂ] B) (e₂ : B ≃⋆ₐ[ℂ] C) :
    equivOfStarAlgEquiv (e₁.trans e₂) =
      (equivOfStarAlgEquiv e₂).trans (equivOfStarAlgEquiv e₁) := by
  ext τ a
  simp only [Homeomorph.trans_apply, coe_equivOfStarAlgEquiv_apply, StarAlgEquiv.trans_apply]

/-- Naturality of the $K_0$-trace pairing under pullback along a $*$-isomorphism. -/
@[simp] theorem k0TraceHom_equivOfStarAlgEquiv (e : A ≃⋆ₐ[ℂ] B) (τ : TracialStateSpace B)
    (g : StarProjection.OrderedK0 A) :
    (equivOfStarAlgEquiv e τ).k0TraceHom g =
      τ.k0TraceHom (StarProjection.OrderedK0.congrStarAlgEquiv e g) := by
  revert g; refine DFunLike.congr_fun <| StarProjection.OrderedK0.hom_ext
    (f₁ := (equivOfStarAlgEquiv e τ).k0TraceHom)
    (f₂ := τ.k0TraceHom.comp (StarProjection.OrderedK0.congrStarAlgEquiv e).toAddMonoidHom)
    fun x ↦ StarProjection.ProjectionMonoid.ind (fun P ↦ ?_) x
  simp only [k0TraceHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    StarProjection.OrderedK0.congrStarAlgEquiv_apply, StarProjection.OrderedK0.map_toOrderedK0,
    StarProjection.ProjectionMonoid.map_mk, PositiveLinearMap.IsTracialState.k0TraceHom_toOrderedK0,
    PositiveLinearMap.IsTracialState.projectionMonoidTraceHom_mk,
    PositiveLinearMap.matrixTraceSum_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toPositiveLinearMap_apply, coe_equivOfStarAlgEquiv_apply]
  exact (toPositiveLinearMap_apply τ (e (P.proj i i))).symm

/-- Every unital purely infinite simple $C^*$-algebra has empty tracial state space $T(A)$. -/
theorem isEmpty_of_isPurelyInfiniteSimple (hpi : IsPurelyInfiniteSimple A) :
    IsEmpty (TracialStateSpace A) :=
  ⟨fun τ ↦ hpi.not_isTracialState τ.toPositiveLinearMap τ.toPositiveLinearMap_isTracialState⟩

/-- $\mathbb{C}$ admits a unique tracial state (the identity functional). -/
instance instUniqueComplex : Unique (TracialStateSpace ℂ) where
  default := ofTracialState
    (PositiveLinearMap.mk₀ LinearMap.id fun _ h ↦ h) ⟨rfl, fun x y ↦ mul_comm x y⟩
  uniq τ := ext fun z ↦ by
    change (τ : WeakDual ℂ ℂ) z = z
    rw [← toPositiveLinearMap_apply]
    have hz : z = z • (1 : ℂ) := by simp
    conv_lhs => rw [hz, map_smul, τ.toPositiveLinearMap_isTracialState.map_one, smul_eq_mul,
      mul_one]

/-- Every complex matrix algebra $\mathrm{M}_k(\mathbb{C})$ ($k \ge 1$) admits a unique tracial
state, given by `CStarMatrix.normalizedTrace k`. -/
@[instance_reducible]
def uniqueCStarMatrix {k : ℕ} (hk : 1 ≤ k) :
    Unique (TracialStateSpace (CStarMatrix (Fin k) (Fin k) ℂ)) :=
  let _ : NeZero k := ⟨by omega⟩
  { default := ofTracialState (CStarMatrix.normalizedTrace k)
      (CStarMatrix.isTracialState_and_isFaithful_normalizedTrace k).1
    uniq := fun τ ↦ ext fun M ↦ by
      rw [← toPositiveLinearMap_apply, coe_ofTracialState, PositiveLinearMap.toWeakDual_apply]
      let τ' := τ.toPositiveLinearMap
      have hτ' := τ.toPositiveLinearMap_isTracialState
      let E := CStarMatrix.stdBasis (n := Fin k)
      let z0 : Fin k := ⟨0, hk⟩
      have hE (i j : Fin k) : τ' (E i j) = if i = j then τ' (E z0 z0) else 0 := by
        have hfact : E i j = E i z0 * E z0 j := by simp [E]
        rw [hfact, hτ'.map_mul_comm]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; congr 1; simp [E]
        · simp only [hij, ↓reduceIte]
          rw [show E z0 j * E i z0 = 0 by simp [E, Ne.symm hij], map_zero]
      have hdiag : τ' (E z0 z0) = (k : ℂ)⁻¹ := by
        have h1 : (1 : ℂ) = (k : ℂ) * τ' (E z0 z0) := by
          calc (1 : ℂ) = τ' 1 := hτ'.map_one.symm
            _ = τ' (∑ i : Fin k, E i i) := by rw [CStarMatrix.one_eq_sum_stdBasis]
            _ = ∑ i : Fin k, τ' (E i i) := map_sum τ' _ _
            _ = ∑ _i : Fin k, τ' (E z0 z0) := Finset.sum_congr rfl fun i _ ↦ by simp [hE i i]
            _ = (k : ℂ) * τ' (E z0 z0) := by simp
        have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact mul_left_cancel₀ hk0 (by rw [mul_inv_cancel₀ hk0, h1])
      calc τ' M = τ' (∑ i : Fin k, ∑ j : Fin k, M i j • E i j) := by
              rw [← CStarMatrix.matrix_eq_sum_stdBasis M]
        _ = ∑ i : Fin k, ∑ j : Fin k, M i j * τ' (E i j) := by
              simp [map_sum, map_smul, smul_eq_mul]
        _ = ∑ i : Fin k, M i i * (k : ℂ)⁻¹ := Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hE i j, Ne.symm hji]) (by simp)]
              simp [hE i i, hdiag]
        _ = CStarMatrix.normalizedTrace k M := by
              rw [CStarMatrix.normalizedTrace_apply, Matrix.trace, ← Finset.sum_mul, mul_comm]
              rfl }

end Basic
end TracialStateSpace

/-! ### Canonical Bundled Elliott Invariant Equivalences -/

section ElliottInvariantSection

/-- Canonical isomorphism of Elliott invariants
$\mathrm{Ell}(A) = (K_0(A), K_0(A)_+, [1_A]_0, K_1(A), T(A), r_A) \cong \mathrm{Ell}(B)$
between unital ordered $C^*$-algebras $A$ and $B$: a unit-preserving ordered $K_0$-isomorphism,
a $K_1$-group isomorphism, and an affine weak-$*$ homeomorphism $T(B) \simeq_t T(A)$ compatible
with the tracial $K_0$-pairing. -/
@[ext]
structure ElliottInvariantEquiv (A B : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] where
  /-- Additive group isomorphism on $K_0$. -/
  k0Equiv : StarProjection.OrderedK0 A ≃+ StarProjection.OrderedK0 B
  /-- Order preservation on positive cones $K_0(A)_+ \leftrightarrow K_0(B)_+$. -/
  map_positiveCone : ∀ g,
    k0Equiv g ∈ StarProjection.positiveCone B ↔ g ∈ StarProjection.positiveCone A
  /-- Unit preservation $[1_A]_0 \mapsto [1_B]_0$. -/
  map_k0Unit : k0Equiv (StarProjection.k0Unit A) = StarProjection.k0Unit B
  /-- Additive group isomorphism on $K_1$. -/
  k1Equiv : K1Group A ≃+ K1Group B
  /-- Contravariant weak-$*$ homeomorphism $T(B) \simeq_t T(A)$ of tracial state simplices. -/
  traceEquiv : TracialStateSpace B ≃ₜ TracialStateSpace A
  /-- Affinity of `traceEquiv` with respect to real convex combinations in `WeakDual`. -/
  traceEquiv_convex : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ (τ₁ τ₂ τ₃ : TracialStateSpace B),
    (τ₃ : WeakDual ℂ B) = t • (τ₁ : WeakDual ℂ B) + (1 - t) • (τ₂ : WeakDual ℂ B) →
    (traceEquiv τ₃ : WeakDual ℂ A) =
      t • (traceEquiv τ₁ : WeakDual ℂ A) + (1 - t) • (traceEquiv τ₂ : WeakDual ℂ A)
  /-- Compatibility of `traceEquiv` with `k0Equiv` via the canonical tracial $K_0$-pairing. -/
  trace_pairing : ∀ (τ : TracialStateSpace B) (g : StarProjection.OrderedK0 A),
    τ.k0TraceHom (k0Equiv g) = (traceEquiv τ).k0TraceHom g

namespace ElliottInvariantEquiv

/-- Identity Elliott invariant equivalence on `A`. -/
def refl (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    ElliottInvariantEquiv A A where
  k0Equiv := AddEquiv.refl _
  map_positiveCone _ := Iff.rfl
  map_k0Unit := rfl
  k1Equiv := AddEquiv.refl _
  traceEquiv := Homeomorph.refl _
  traceEquiv_convex _ _ _ _ _ _ h := h
  trace_pairing _ _ := rfl

variable {A B C : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-- Inverse Elliott invariant equivalence `e.symm : ElliottInvariantEquiv B A`. -/
def symm (e : ElliottInvariantEquiv A B) : ElliottInvariantEquiv B A where
  k0Equiv := e.k0Equiv.symm
  map_positiveCone g := by
    have h := e.map_positiveCone (e.k0Equiv.symm g)
    rw [AddEquiv.apply_symm_apply] at h; exact h.symm
  map_k0Unit := by rw [← e.map_k0Unit, AddEquiv.symm_apply_apply]
  k1Equiv := e.k1Equiv.symm
  traceEquiv := e.traceEquiv.symm
  traceEquiv_convex t ht0 ht1 σ₁ σ₂ σ₃ hcomb := by
    let τ' : TracialStateSpace B :=
      TracialStateSpace.convexComb ht0 ht1 (e.traceEquiv.symm σ₁) (e.traceEquiv.symm σ₂)
    have hEq : e.traceEquiv τ' = σ₃ := Subtype.ext <| by
      rw [e.traceEquiv_convex t ht0 ht1 _ _ τ' (TracialStateSpace.coe_convexComb ht0 ht1 _ _),
        Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, hcomb]
    have hinv : e.traceEquiv.symm σ₃ = τ' := e.traceEquiv.injective (by simp [hEq])
    rw [hinv, TracialStateSpace.coe_convexComb]
  trace_pairing σ g := by
    have h := e.trace_pairing (e.traceEquiv.symm σ) (e.k0Equiv.symm g)
    rw [AddEquiv.apply_symm_apply, Homeomorph.apply_symm_apply] at h; exact h.symm

/-- Composition of Elliott invariant equivalences `e₁.trans e₂ : ElliottInvariantEquiv A C`. -/
def trans (e₁ : ElliottInvariantEquiv A B) (e₂ : ElliottInvariantEquiv B C) :
    ElliottInvariantEquiv A C where
  k0Equiv := e₁.k0Equiv.trans e₂.k0Equiv
  map_positiveCone g := (e₂.map_positiveCone (e₁.k0Equiv g)).trans (e₁.map_positiveCone g)
  map_k0Unit := by simp [e₁.map_k0Unit, e₂.map_k0Unit]
  k1Equiv := e₁.k1Equiv.trans e₂.k1Equiv
  traceEquiv := e₂.traceEquiv.trans e₁.traceEquiv
  traceEquiv_convex t ht0 ht1 τ₁ τ₂ τ₃ hcomb :=
    e₁.traceEquiv_convex t ht0 ht1 _ _ _ (e₂.traceEquiv_convex t ht0 ht1 τ₁ τ₂ τ₃ hcomb)
  trace_pairing τ g := by
    simp only [AddEquiv.trans_apply]
    rw [e₂.trace_pairing, e₁.trace_pairing]; rfl

/-- Functorial Elliott invariant equivalence induced by a unital $*$-isomorphism
`Φ : A ≃⋆ₐ[ℂ] B`. -/
def ofStarAlgEquiv (Φ : A ≃⋆ₐ[ℂ] B) : ElliottInvariantEquiv A B where
  k0Equiv := StarProjection.OrderedK0.congrStarAlgEquiv Φ
  map_positiveCone _ := StarProjection.OrderedK0.congrStarAlgEquiv_mem_positiveCone_iff Φ
  map_k0Unit := StarProjection.OrderedK0.map_k0Unit Φ
  k1Equiv := K1Group.congr Φ
  traceEquiv := TracialStateSpace.equivOfStarAlgEquiv Φ
  traceEquiv_convex t _ _ τ₁ τ₂ τ₃ hcomb := DFunLike.ext _ _ fun a ↦ by
    have h : (τ₃ : WeakDual ℂ B) (Φ a) =
        t • (τ₁ : WeakDual ℂ B) (Φ a) + (1 - t) • (τ₂ : WeakDual ℂ B) (Φ a) :=
      DFunLike.congr_fun hcomb (Φ a)
    change (TracialStateSpace.equivOfStarAlgEquiv Φ τ₃ : WeakDual ℂ A) a =
      t • (TracialStateSpace.equivOfStarAlgEquiv Φ τ₁ : WeakDual ℂ A) a +
        (1 - t) • (TracialStateSpace.equivOfStarAlgEquiv Φ τ₂ : WeakDual ℂ A) a
    simpa only [TracialStateSpace.coe_equivOfStarAlgEquiv_apply] using h
  trace_pairing τ g := (TracialStateSpace.k0TraceHom_equivOfStarAlgEquiv Φ τ g).symm

/-- The $K_0$-component of `ofStarAlgEquiv Φ` is `OrderedK0.congrStarAlgEquiv Φ`. -/
@[simp] theorem ofStarAlgEquiv_k0Equiv (Φ : A ≃⋆ₐ[ℂ] B) :
    (ofStarAlgEquiv Φ).k0Equiv = StarProjection.OrderedK0.congrStarAlgEquiv Φ := rfl

/-- The $K_1$-component of `ofStarAlgEquiv Φ` is `K1Group.congr Φ`. -/
@[simp] theorem ofStarAlgEquiv_k1Equiv (Φ : A ≃⋆ₐ[ℂ] B) :
    (ofStarAlgEquiv Φ).k1Equiv = K1Group.congr Φ := rfl

/-- The tracial-simplex component of `ofStarAlgEquiv Φ` is `equivOfStarAlgEquiv Φ`. -/
@[simp] theorem ofStarAlgEquiv_traceEquiv (Φ : A ≃⋆ₐ[ℂ] B) :
    (ofStarAlgEquiv Φ).traceEquiv = TracialStateSpace.equivOfStarAlgEquiv Φ := rfl

omit [PartialOrder A] [StarOrderedRing A] in
private lemma orderedK0_congrStarAlgEquiv_refl :
    StarProjection.OrderedK0.congrStarAlgEquiv (StarAlgEquiv.refl ℂ A) =
      AddEquiv.refl (StarProjection.OrderedK0 A) :=
  AddEquiv.ext fun g ↦ DFunLike.congr_fun
    ((StarProjection.OrderedK0.map_congr (ψ := NonUnitalStarRingHom.id A) fun _ ↦ rfl).trans
      StarProjection.OrderedK0.map_id) g

omit [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
  [PartialOrder C] [StarOrderedRing C] in
private lemma orderedK0_congrStarAlgEquiv_trans (Φ₁ : A ≃⋆ₐ[ℂ] B) (Φ₂ : B ≃⋆ₐ[ℂ] C) :
    StarProjection.OrderedK0.congrStarAlgEquiv (Φ₁.trans Φ₂) =
      (StarProjection.OrderedK0.congrStarAlgEquiv Φ₁).trans
        (StarProjection.OrderedK0.congrStarAlgEquiv Φ₂) :=
  AddEquiv.ext fun g ↦ by
    have h1 : StarProjection.OrderedK0.map (Φ₁.trans Φ₂) =
        StarProjection.OrderedK0.map
          ((NonUnitalStarRingHom.ofClass Φ₂).comp (NonUnitalStarRingHom.ofClass Φ₁)) :=
      StarProjection.OrderedK0.map_congr fun _ ↦ rfl
    have h2 : StarProjection.OrderedK0.map (NonUnitalStarRingHom.ofClass Φ₂) =
        StarProjection.OrderedK0.map Φ₂ := StarProjection.OrderedK0.map_congr fun _ ↦ rfl
    have h3 : StarProjection.OrderedK0.map (NonUnitalStarRingHom.ofClass Φ₁) =
        StarProjection.OrderedK0.map Φ₁ := StarProjection.OrderedK0.map_congr fun _ ↦ rfl
    change StarProjection.OrderedK0.map (Φ₁.trans Φ₂) g =
      StarProjection.OrderedK0.map Φ₂ (StarProjection.OrderedK0.map Φ₁ g)
    rw [h1, StarProjection.OrderedK0.map_comp, h2, h3]; rfl

/-- The identity $*$-automorphism induces the identity Elliott invariant equivalence. -/
@[simp] theorem ofStarAlgEquiv_refl :
    ofStarAlgEquiv (StarAlgEquiv.refl ℂ A) = refl A := by
  apply ElliottInvariantEquiv.ext
  · exact orderedK0_congrStarAlgEquiv_refl
  · exact K1Group.congr_refl
  · exact TracialStateSpace.equivOfStarAlgEquiv_refl

/-- `ofStarAlgEquiv` commutes with taking inverses. -/
@[simp] theorem ofStarAlgEquiv_symm (Φ : A ≃⋆ₐ[ℂ] B) :
    ofStarAlgEquiv Φ.symm = (ofStarAlgEquiv Φ).symm := by
  apply ElliottInvariantEquiv.ext
  · rfl
  · rfl
  · exact TracialStateSpace.equivOfStarAlgEquiv_symm Φ

/-- Covariant functoriality of `ofStarAlgEquiv` under composition of $*$-isomorphisms. -/
@[simp] theorem ofStarAlgEquiv_trans (Φ₁ : A ≃⋆ₐ[ℂ] B) (Φ₂ : B ≃⋆ₐ[ℂ] C) :
    ofStarAlgEquiv (Φ₁.trans Φ₂) = (ofStarAlgEquiv Φ₁).trans (ofStarAlgEquiv Φ₂) := by
  apply ElliottInvariantEquiv.ext
  · exact orderedK0_congrStarAlgEquiv_trans Φ₁ Φ₂
  · exact K1Group.congr_trans Φ₁ Φ₂
  · exact TracialStateSpace.equivOfStarAlgEquiv_trans Φ₁ Φ₂

end ElliottInvariantEquiv

/-- Any $*$-isomorphism between unital ordered $C^*$-algebras induces an Elliott invariant
equivalence. -/
theorem nonempty_elliottInvariantEquiv_of_starAlgEquiv {A B : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (h : Nonempty (A ≃⋆ₐ[ℂ] B)) : Nonempty (ElliottInvariantEquiv A B) :=
  h.map ElliottInvariantEquiv.ofStarAlgEquiv

end ElliottInvariantSection
end TracialStateSpaceSection

/-! ### Section 2: Base Cases (under standard Lean axioms) & Hypothesis-Sharpness Witnesses -/

section StandardAxiomsBaseCases

private lemma separableSpace_cstarMatrix (k : ℕ) :
    SeparableSpace (CStarMatrix (Fin k) (Fin k) ℂ) := by
  have _ : SeparableSpace (Matrix (Fin k) (Fin k) ℂ) :=
    inferInstanceAs (SeparableSpace (Fin k → Fin k → ℂ))
  let f := CStarMatrix.ofMatrixL (m := Fin k) (n := Fin k) (A := ℂ)
  exact f.surjective.denseRange.separableSpace f.continuous

/-- **Under standard Lean axioms, matrix Elliott base case (numeric):**
$\mathrm{Ell}(\mathrm{M}_k(\mathbb{C})) \cong
\mathrm{Ell}(\mathrm{M}_m(\mathbb{C}))$ if and only if $k = m$ ($k, m \ge 1$). -/
theorem nonempty_elliottInvariantEquiv_cstarMatrix_iff {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Nonempty (ElliottInvariantEquiv (CStarMatrix (Fin k) (Fin k) ℂ)
      (CStarMatrix (Fin m) (Fin m) ℂ)) ↔ k = m := by
  have _ : NeZero k := ⟨by omega⟩; have _ : NeZero m := ⟨by omega⟩
  refine ⟨fun ⟨e⟩ ↦ (CStarMatrix.nonempty_starAlgEquiv_iff_eq k m).mp <|
      (CStarMatrix.nonempty_starAlgEquiv_iff_orderedK0_iso k m).mpr
        ⟨Order.WithCone.orderAddMonoidIsoMk e.k0Equiv e.map_positiveCone, e.map_k0Unit⟩,
    fun h ↦ by subst h; exact ⟨ElliottInvariantEquiv.refl _⟩⟩

/-- **Under standard Lean axioms, matrix Elliott base case (classification equivalence):** for $k,
m \ge 1$,
$\mathrm{M}_k(\mathbb{C}) \simeq_{\star a} \mathrm{M}_m(\mathbb{C}) \iff
\mathrm{Ell}(\mathrm{M}_k(\mathbb{C})) \cong \mathrm{Ell}(\mathrm{M}_m(\mathbb{C}))$. -/
theorem nonempty_starAlgEquiv_iff_elliottInvariantEquiv_cstarMatrix {k m : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Nonempty (CStarMatrix (Fin k) (Fin k) ℂ ≃⋆ₐ[ℂ] CStarMatrix (Fin m) (Fin m) ℂ) ↔
      Nonempty (ElliottInvariantEquiv (CStarMatrix (Fin k) (Fin k) ℂ)
        (CStarMatrix (Fin m) (Fin m) ℂ)) := by
  have _ : NeZero k := ⟨by omega⟩; have _ : NeZero m := ⟨by omega⟩
  rw [CStarMatrix.nonempty_starAlgEquiv_iff_eq k m,
    nonempty_elliottInvariantEquiv_cstarMatrix_iff hk hm]

/-- The $n$-th matrix stage $\mathrm{M}_{2^n}(\mathbb{C})$ of the CAR ($2^\infty$) UHF algebra. -/
abbrev carStage (n : ℕ) : Type := CStarMatrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ

/-- The unital doubled block-diagonal step embedding
$\mathrm{M}_{2^n}(\mathbb{C}) \to \mathrm{M}_{2^{n+1}}(\mathbb{C})$, $X \mapsto X \oplus X$. -/
def carStep (n : ℕ) : carStage n →⋆ₐ[ℂ] carStage (n + 1) where
  toFun X := CStarMatrix.reindexₐ ℂ ℂ (finCongr (by rw [Nat.pow_succ, mul_two]))
    (CStarMatrix.blockDiagStarAlgHom (2 ^ n) (2 ^ n) (X, X))
  map_one' := by
    have h1 : CStarMatrix.blockDiagStarAlgHom (2 ^ n) (2 ^ n)
        ((1 : carStage n), (1 : carStage n)) = 1 :=
      CStarMatrix.ofMatrix.symm.injective Matrix.finBlockDiag_one_one
    rw [h1, map_one]
  map_mul' X Y := by
    rw [← map_mul, ← map_mul]; rfl
  map_zero' := by
    rw [show ((0 : carStage n), (0 : carStage n)) = 0 from rfl, map_zero, map_zero]
  map_add' X Y := by
    rw [← map_add, ← map_add]; rfl
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    have h1 : CStarMatrix.blockDiagStarAlgHom (2 ^ n) (2 ^ n)
        ((1 : carStage n), (1 : carStage n)) = 1 :=
      CStarMatrix.ofMatrix.symm.injective Matrix.finBlockDiag_one_one
    have hs : (c • (1 : carStage n), c • (1 : carStage n)) =
        c • ((1 : carStage n), (1 : carStage n)) := rfl
    rw [hs, map_smul, map_smul, h1, map_one]
  map_star' X := by
    rw [← map_star, ← map_star]; rfl

/-- Evaluation of the CAR doubling step `carStep n` on a matrix `X : carStage n`. -/
@[simp, grind =] lemma carStep_apply (n : ℕ) (X : carStage n) :
    carStep n X = CStarMatrix.reindexₐ ℂ ℂ (finCongr (by rw [Nat.pow_succ, mul_two]))
      (CStarMatrix.blockDiagStarAlgHom (2 ^ n) (2 ^ n) (X, X)) := rfl

/-- Unital connecting $*$-homomorphisms $\alpha_{m, n} : \mathrm{M}_{2^m}(\mathbb{C}) \to
\mathrm{M}_{2^n}(\mathbb{C})$ ($m \le n$) of the CAR ($2^\infty$) UHF inductive system. -/
def carConnect : ∀ (m n : ℕ), m ≤ n → (carStage m →⋆ₐ[ℂ] carStage n)
  | _, 0, h => (Nat.le_zero.mp h) ▸ StarAlgHom.id ℂ (carStage 0)
  | m, n + 1, h =>
    if hmn : m = n + 1 then hmn ▸ StarAlgHom.id ℂ (carStage (n + 1))
    else (carStep n).comp (carConnect m n (Nat.le_of_lt_succ (lt_of_le_of_ne h hmn)))

/-- The self-connecting CAR homomorphism `carConnect m m le_rfl` is the identity. -/
@[simp] lemma carConnect_refl (m : ℕ) :
    carConnect m m le_rfl = StarAlgHom.id ℂ (carStage m) := by
  cases m with
  | zero => rfl
  | succ n => simp [carConnect]

/-- Functorial composition law for the CAR connecting homomorphisms `carConnect`. -/
lemma carConnect_comp {m n k : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ k) :
    (carConnect n k h₂).comp (carConnect m n h₁) = carConnect m k (h₁.trans h₂) := by
  induction k generalizing m n with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp h₂
    obtain rfl : m = 0 := Nat.le_zero.mp h₁
    rfl
  | succ k ih =>
    by_cases hnk : n = k + 1
    · subst hnk
      rw [carConnect_refl]
      ext; rfl
    · have hnk_le : n ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne h₂ hnk)
      have hmk : m ≠ k + 1 := by omega
      simp only [carConnect, hnk, ↓reduceDIte, hmk]
      exact StarAlgHom.ext fun x ↦ by
        change carStep k ((carConnect n k hnk_le) ((carConnect m n h₁) x)) =
          carStep k ((carConnect m k (h₁.trans hnk_le)) x)
        rw [← ih h₁ hnk_le]
        rfl

/-- The CAR ($2^\infty$) connecting homomorphisms form a functorial directed system. -/
instance instDirectedSystemCarConnect :
    DirectedSystem carStage (fun m n h ↦ ⇑(carConnect m n h).toNonUnitalStarAlgHom) where
  map_self _ x := by simp [carConnect_refl]
  map_map _ _ _ h₁ h₂ x := by
    change ((carConnect _ _ h₂).comp (carConnect _ _ h₁)) x = carConnect _ _ (h₁.trans h₂) x
    rw [carConnect_comp h₁ h₂]

/-- **standard Lean axioms CAR stage properties:** every stage $\mathrm{M}_{2^n}(\mathbb{C})$
of the CAR
inductive system is separable, simple, nuclear, in the UCT bootstrap class $\mathcal{N}$, with
trivial $K_1$ and unique tracial state. -/
theorem carStage_properties (n : ℕ) :
    SeparableSpace (carStage n) ∧ IsSimpleCStarAlgebra (carStage n) ∧
      IsNuclearCStarAlgebra (carStage n) ∧ InBootstrapClass (carStage n) ∧
      Subsingleton (K1Group (carStage n)) ∧ Nonempty (Unique (TracialStateSpace (carStage n))) :=
  ⟨separableSpace_cstarMatrix (2 ^ n), isSimpleCStarAlgebra_cstarMatrix Nat.one_le_two_pow,
    inferInstance, inBootstrapClass_cstarMatrix Nat.one_le_two_pow,
    K1Group.subsingleton_cstarMatrix (2 ^ n),
    ⟨TracialStateSpace.uniqueCStarMatrix Nat.one_le_two_pow⟩⟩

private def carStepRetract (n : ℕ) : carStage (n + 1) →CP carStage n :=
  (CStarMatrix.compressLeftCP (2 ^ n) (2 ^ n)).comp
    (CompletelyPositiveMap.ofNonUnitalStarAlgHom
      (CStarMatrix.reindexₐ ℂ ℂ
        (finCongr (by rw [Nat.pow_succ, mul_two]))).symm.toNonUnitalStarAlgHom)

private lemma carStepRetract_isContractive (n : ℕ) : (carStepRetract n).IsContractive :=
  (CStarMatrix.isContractive_compressLeftCP (2 ^ n) (2 ^ n)).comp
    (CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom _)

private lemma carStepRetract_carStep (n : ℕ) (X : carStage n) :
    carStepRetract n (carStep n X) = X := by
  simp [carStepRetract, carStep_apply]

private def carRetract : ∀ (m n : ℕ), m ≤ n → (carStage n →CP carStage m)
  | _, 0, h => (Nat.le_zero.mp h) ▸ CompletelyPositiveMap.id (carStage 0)
  | m, n + 1, h =>
    if hmn : m = n + 1 then hmn ▸ CompletelyPositiveMap.id (carStage (n + 1))
    else (carRetract m n (Nat.le_of_lt_succ (lt_of_le_of_ne h hmn))).comp (carStepRetract n)

private lemma carRetract_refl (m : ℕ) :
    carRetract m m le_rfl = CompletelyPositiveMap.id (carStage m) := by
  cases m with
  | zero => rfl
  | succ n => simp [carRetract]

private lemma carRetract_isContractive {m n : ℕ} (h : m ≤ n) :
    (carRetract m n h).IsContractive := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp h
    exact CompletelyPositiveMap.isContractive_id
  | succ n ih =>
    by_cases hmn : m = n + 1
    · subst hmn; rw [carRetract_refl]; exact CompletelyPositiveMap.isContractive_id
    · simp only [carRetract, hmn, ↓reduceDIte]
      exact (ih _).comp (carStepRetract_isContractive n)

private lemma carRetract_comp {m n k : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ k) :
    (carRetract m n h₁).comp (carRetract n k h₂) = carRetract m k (h₁.trans h₂) := by
  induction k generalizing m n with
  | zero =>
    obtain rfl : n = 0 := Nat.le_zero.mp h₂
    obtain rfl : m = 0 := Nat.le_zero.mp h₁
    apply CompletelyPositiveMap.ext; intro _; rfl
  | succ k ih =>
    by_cases hnk : n = k + 1
    · subst hnk; rw [carRetract_refl]; apply CompletelyPositiveMap.ext; intro _; rfl
    · have hnk_le : n ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne h₂ hnk)
      have hmk : m ≠ k + 1 := by omega
      simp only [carRetract, hnk, ↓reduceDIte, hmk]
      apply CompletelyPositiveMap.ext; intro x
      change carRetract m n h₁ (carRetract n k hnk_le (carStepRetract k x)) =
        carRetract m k (h₁.trans hnk_le) (carStepRetract k x)
      rw [← ih h₁ hnk_le]; rfl

private lemma carRetract_carConnect {m n : ℕ} (h : m ≤ n) (X : carStage m) :
    carRetract m n h (carConnect m n h X) = X := by
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp h
    rfl
  | succ n ih =>
    by_cases hmn : m = n + 1
    · subst hmn; simp [carRetract_refl, carConnect_refl]
    · have hmn_le : m ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne h hmn)
      simp only [carRetract, carConnect, hmn, ↓reduceDIte, CompletelyPositiveMap.comp_apply,
        StarAlgHom.comp_apply, carStepRetract_carStep]
      exact ih hmn_le X

private lemma norm_carConnect {m n : ℕ} (h : m ≤ n) (X : carStage m) :
    ‖carConnect m n h X‖ = ‖X‖ :=
  le_antisymm (NonUnitalStarAlgHom.norm_apply_le (carConnect m n h).toNonUnitalStarAlgHom X) <| by
    have h1 := (carRetract_isContractive h) (carConnect m n h X)
    rwa [carRetract_carConnect] at h1

/-- **standard Lean axioms CAR UHF limit properties:** every $C^*$-inductive limit cocone
$(A_\infty, \mu)$
of the CAR ($2^\infty$) system belongs to the UCT bootstrap class $\mathcal{N}$ and is separable. -/
theorem inBootstrapClass_and_separable_of_isInductiveLimitCocone_car
    {A_inf : Type} [NonUnitalCStarAlgebra A_inf] (μ : ∀ n, carStage n →⋆ₙₐ[ℂ] A_inf)
    (hlim : PaperLib.CStarAlgebra.IsInductiveLimitCocone
      (fun m n h ↦ (carConnect m n h).toNonUnitalStarAlgHom) μ) :
    InBootstrapClass A_inf ∧ SeparableSpace A_inf := by
  let _ : PartialOrder A_inf := CStarAlgebra.spectralOrder A_inf
  have _ : StarOrderedRing A_inf := CStarAlgebra.spectralOrderedRing A_inf
  have hlim_comm {i j : ℕ} (h : i ≤ j) (x : carStage i) :
      μ j (carConnect i j h x) = μ i x := hlim.1 h x
  have hnorm_μ (n : ℕ) (x : carStage n) : ‖μ n x‖ = ‖x‖ := by
    rw [hlim.2.1 n x]
    have hconst : (fun k : {k : ℕ // n ≤ k} ↦
        ‖(carConnect n k.1 k.2).toNonUnitalStarAlgHom x‖) = fun _ ↦ ‖x‖ :=
      funext fun k ↦ norm_carConnect k.2 x
    rw [hconst, ciInf_const]
  have hinj_μ (n : ℕ) : Function.Injective (μ n) := fun x y hxy ↦ by
    have h0 : ‖μ n (x - y)‖ = 0 := by rw [map_sub, hxy, sub_self, norm_zero]
    rw [hnorm_μ] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  let U : Set A_inf := ⋃ n : ℕ, Set.range (μ n)
  have hU_dense : Dense U := hlim.2.2
  have hretract_exists (m : ℕ) :
      ∃ ρ : A_inf →CP carStage m, ρ.IsContractive ∧ ∀ x : carStage m, ρ (μ m x) = x := by
    classical
    have hmem_ex (y : U) : ∃ n : ℕ, ∃ x : carStage n, μ n x = y.1 := by
      rcases Set.mem_iUnion.mp y.2 with ⟨n, x, hx⟩
      exact ⟨n, x, hx⟩
    let f0 (y : U) : carStage m :=
      let n := (hmem_ex y).choose
      let x := (hmem_ex y).choose_spec.choose
      carRetract m (max m n) (le_max_left m n) (carConnect n (max m n) (le_max_right m n) x)
    have hf0_eval (n : ℕ) (x : carStage n) :
        f0 ⟨μ n x, Set.mem_iUnion.mpr ⟨n, x, rfl⟩⟩ =
          carRetract m (max m n) (le_max_left m n)
            (carConnect n (max m n) (le_max_right m n) x) := by
      dsimp only [f0]
      set n' := (hmem_ex ⟨μ n x, Set.mem_iUnion.mpr ⟨n, x, rfl⟩⟩).choose
      set x' := (hmem_ex ⟨μ n x, Set.mem_iUnion.mpr ⟨n, x, rfl⟩⟩).choose_spec.choose
      have hx' : μ n' x' = μ n x :=
        (hmem_ex ⟨μ n x, Set.mem_iUnion.mpr ⟨n, x, rfl⟩⟩).choose_spec.choose_spec
      let N := max (max m n') (max m n)
      have hN1 : max m n' ≤ N := le_max_left _ _
      have hN2 : max m n ≤ N := le_max_right _ _
      have hμN : μ N (carConnect n' N ((le_max_right m n').trans hN1) x') =
          μ N (carConnect n N ((le_max_right m n).trans hN2) x) := by
        rw [hlim_comm, hlim_comm, hx']
      have hconn_eq : carConnect n' N ((le_max_right m n').trans hN1) x' =
          carConnect n N ((le_max_right m n).trans hN2) x := hinj_μ N hμN
      have hL : carRetract m (max m n') (le_max_left m n')
            (carConnect n' (max m n') (le_max_right m n') x') =
          carRetract m N ((le_max_left m n').trans hN1)
            (carConnect n' N ((le_max_right m n').trans hN1) x') := by
        rw [← carRetract_comp (le_max_left m n') hN1, CompletelyPositiveMap.comp_apply,
          ← carConnect_comp (le_max_right m n') hN1, StarAlgHom.comp_apply, carRetract_carConnect]
      have hR : carRetract m (max m n) (le_max_left m n)
            (carConnect n (max m n) (le_max_right m n) x) =
          carRetract m N ((le_max_left m n).trans hN2)
            (carConnect n N ((le_max_right m n).trans hN2) x) := by
        rw [← carRetract_comp (le_max_left m n) hN2, CompletelyPositiveMap.comp_apply,
          ← carConnect_comp (le_max_right m n) hN2, StarAlgHom.comp_apply, carRetract_carConnect]
      rw [hL, hR, hconn_eq]
    have hlip : LipschitzWith 1 f0 := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      rw [NNReal.coe_one, one_mul]
      rcases hmem_ex y₁ with ⟨n₁, x₁, hx₁⟩
      rcases hmem_ex y₂ with ⟨n₂, x₂, hx₂⟩
      have hy₁ : y₁ = ⟨μ n₁ x₁, Set.mem_iUnion.mpr ⟨n₁, x₁, rfl⟩⟩ := Subtype.ext hx₁.symm
      have hy₂ : y₂ = ⟨μ n₂ x₂, Set.mem_iUnion.mpr ⟨n₂, x₂, rfl⟩⟩ := Subtype.ext hx₂.symm
      rw [hy₁, hy₂, hf0_eval n₁ x₁, hf0_eval n₂ x₂]
      let N := max (max m n₁) (max m n₂)
      have hN1 : max m n₁ ≤ N := le_max_left _ _
      have hN2 : max m n₂ ≤ N := le_max_right _ _
      have hL : carRetract m (max m n₁) (le_max_left m n₁)
            (carConnect n₁ (max m n₁) (le_max_right m n₁) x₁) =
          carRetract m N ((le_max_left m n₁).trans hN1)
            (carConnect n₁ N ((le_max_right m n₁).trans hN1) x₁) := by
        rw [← carRetract_comp (le_max_left m n₁) hN1, CompletelyPositiveMap.comp_apply,
          ← carConnect_comp (le_max_right m n₁) hN1, StarAlgHom.comp_apply, carRetract_carConnect]
      have hR : carRetract m (max m n₂) (le_max_left m n₂)
            (carConnect n₂ (max m n₂) (le_max_right m n₂) x₂) =
          carRetract m N ((le_max_left m n₂).trans hN2)
            (carConnect n₂ N ((le_max_right m n₂).trans hN2) x₂) := by
        rw [← carRetract_comp (le_max_left m n₂) hN2, CompletelyPositiveMap.comp_apply,
          ← carConnect_comp (le_max_right m n₂) hN2, StarAlgHom.comp_apply, carRetract_carConnect]
      rw [hL, hR, dist_eq_norm, Subtype.dist_eq, dist_eq_norm, ← map_sub]
      calc ‖carRetract m N _ (carConnect n₁ N _ x₁ - carConnect n₂ N _ x₂)‖
          ≤ ‖carConnect n₁ N ((le_max_right m n₁).trans hN1) x₁ -
              carConnect n₂ N ((le_max_right m n₂).trans hN2) x₂‖ :=
            carRetract_isContractive _ _
        _ = ‖μ N (carConnect n₁ N ((le_max_right m n₁).trans hN1) x₁ -
              carConnect n₂ N ((le_max_right m n₂).trans hN2) x₂)‖ := (hnorm_μ N _).symm
        _ = ‖μ n₁ x₁ - μ n₂ x₂‖ := by rw [map_sub, hlim_comm, hlim_comm]
    have huc : UniformContinuous f0 := hlip.uniformContinuous
    let f : A_inf → carStage m := hU_dense.extend f0
    have hf_cont : Continuous f := (hU_dense.uniformContinuous_extend huc).continuous
    have hf_eval (n : ℕ) (x : carStage n) :
        f (μ n x) = carRetract m (max m n) (le_max_left m n)
          (carConnect n (max m n) (le_max_right m n) x) := by
      change hU_dense.extend f0 (⟨μ n x, Set.mem_iUnion.mpr ⟨n, x, rfl⟩⟩ : U) = _
      rw [hU_dense.extend_of_ind huc, hf0_eval]
    have hf_eval_ge {n : ℕ} (hn : m ≤ n) (x : carStage n) : f (μ n x) = carRetract m n hn x := by
      rw [hf_eval n x]
      have hge : max m n ≤ n := max_le hn le_rfl
      have h1 : carRetract m (max m n) (le_max_left m n)
          (carConnect n (max m n) (le_max_right m n) x) =
          carRetract m n hn (carConnect (max m n) n hge
            (carConnect n (max m n) (le_max_right m n) x)) := by
        rw [← carRetract_comp (le_max_left m n) hge, CompletelyPositiveMap.comp_apply,
          carRetract_carConnect]
      rw [h1, ← StarAlgHom.comp_apply, carConnect_comp, carConnect_refl]; rfl
    have hf_add : ∀ a b : A_inf, f (a + b) = f a + f b := by
      have hclosed : IsClosed {p : A_inf × A_inf | f (p.1 + p.2) = f p.1 + f p.2} :=
        isClosed_eq (hf_cont.comp continuous_add)
          ((hf_cont.comp continuous_fst).add (hf_cont.comp continuous_snd))
      have hprod_dense : Dense (U ×ˢ U) := hU_dense.prod hU_dense
      have hsub : U ×ˢ U ⊆ {p : A_inf × A_inf | f (p.1 + p.2) = f p.1 + f p.2} := by
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        rcases Set.mem_iUnion.mp ha with ⟨n₁, x₁, rfl⟩
        rcases Set.mem_iUnion.mp hb with ⟨n₂, x₂, rfl⟩
        let N := max m (max n₁ n₂)
        have h1 : n₁ ≤ N := (le_max_left n₁ n₂).trans (le_max_right m _)
        have h2 : n₂ ≤ N := (le_max_right n₁ n₂).trans (le_max_right m _)
        have hmN : m ≤ N := le_max_left m _
        change f (μ n₁ x₁ + μ n₂ x₂) = f (μ n₁ x₁) + f (μ n₂ x₂)
        rw [← hlim_comm h1 x₁, ← hlim_comm h2 x₂, ← map_add, hf_eval_ge hmN, hf_eval_ge hmN,
          hf_eval_ge hmN, map_add]
      intro a b
      exact (Set.eq_univ_iff_forall.mp (Set.univ_subset_iff.mp
        (hprod_dense.closure_eq ▸ closure_minimal hsub hclosed)) (a, b))
    have hf_smul : ∀ (c : ℂ) (a : A_inf), f (c • a) = c • f a := by
      intro c
      have hclosed : IsClosed {a : A_inf | f (c • a) = c • f a} :=
        isClosed_eq (hf_cont.comp (continuous_const_smul c))
          ((continuous_const_smul c).comp hf_cont)
      have hsub : U ⊆ {a : A_inf | f (c • a) = c • f a} := by
        intro a ha
        rcases Set.mem_iUnion.mp ha with ⟨n, x, rfl⟩
        let N := max m n
        have h1 : n ≤ N := le_max_right m n
        have hmN : m ≤ N := le_max_left m n
        change f (c • μ n x) = c • f (μ n x)
        rw [← hlim_comm h1 x, ← map_smul, hf_eval_ge hmN, hf_eval_ge hmN, map_smul]
      intro a
      exact Set.eq_univ_iff_forall.mp (Set.univ_subset_iff.mp
        (hU_dense.closure_eq ▸ closure_minimal hsub hclosed)) a
    let fLin : A_inf →ₗ[ℂ] carStage m :=
      { toFun := f, map_add' := hf_add, map_smul' := hf_smul }
    let ρ : A_inf →CP carStage m :=
      { toLinearMap := fLin
        map_cstarMatrix_nonneg' k M hM := by
          obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
          have happrox : ∀ (i j : Fin k) (l : ℕ), ∃ n : ℕ, ∃ x : carStage n,
              dist (μ n x) (R i j) < (1 : ℝ) / ((l : ℝ) + 1) := fun i j l ↦ by
            obtain ⟨y, hy_ball, hyU⟩ := Metric.dense_iff.mp hU_dense (R i j)
              (1 / ((l : ℝ) + 1)) (by positivity)
            rcases Set.mem_iUnion.mp hyU with ⟨n, x, rfl⟩
            exact ⟨n, x, Metric.mem_ball.mp hy_ball⟩
          choose nm xm hxm using happrox
          let Rm (l : ℕ) : CStarMatrix (Fin k) (Fin k) A_inf :=
            CStarMatrix.ofMatrix (Matrix.of fun i j ↦ μ (nm i j l) (xm i j l))
          have hRm_tend : Filter.Tendsto Rm Filter.atTop (nhds R) := by
            have hpi : Filter.Tendsto (fun l ↦ Matrix.of fun i j ↦ μ (nm i j l) (xm i j l))
                Filter.atTop (nhds (Matrix.of fun i j ↦ R i j)) :=
              tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
                rw [Metric.tendsto_atTop]
                intro ε hε
                obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
                refine ⟨K, fun l hl ↦ (hxm i j l).trans_le ?_⟩
                calc (1 : ℝ) / ((l : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
                      one_div_le_one_div_of_le (by positivity)
                        (by exact_mod_cast Nat.succ_le_succ hl)
                  _ ≤ ε := hK.le
            exact (CStarMatrix.ofMatrixL (m := Fin k) (n := Fin k)
              (A := A_inf)).continuous.continuousAt.tendsto.comp hpi
          have hMm_tend : Filter.Tendsto (fun l ↦ (star (Rm l) * Rm l).map fLin)
              Filter.atTop (nhds (M.map fLin)) := by
            rw [hR]
            have hmul : Filter.Tendsto (fun l ↦ star (Rm l) * Rm l) Filter.atTop
                (nhds (star R * R)) := (continuous_star.tendsto R |>.comp hRm_tend).mul hRm_tend
            have hmap_cont : Continuous (fun Z : CStarMatrix (Fin k) (Fin k) A_inf ↦ Z.map fLin) :=
              (CStarMatrix.ofMatrixL (m := Fin k) (n := Fin k) (A := carStage m)).continuous.comp <|
                continuous_pi fun i ↦ continuous_pi fun j ↦
                  hf_cont.comp ((continuous_apply j).comp ((continuous_apply i).comp
                    (CStarMatrix.ofMatrixL (m := Fin k) (n := Fin k) (A := A_inf)).symm.continuous))
            exact (hmap_cont.tendsto _).comp hmul
          have hMm_nn : ∀ l : ℕ, 0 ≤ (star (Rm l) * Rm l).map fLin := fun l ↦ by
            let N := max m (Finset.univ.sup fun p : Fin k × Fin k ↦ nm p.1 p.2 l)
            have hle_N (i j : Fin k) : nm i j l ≤ N :=
              (Finset.le_sup (f := fun p : Fin k × Fin k ↦ nm p.1 p.2 l)
                (Finset.mem_univ (i, j))).trans (le_max_right _ _)
            have hmN : m ≤ N := le_max_left _ _
            let Ql : CStarMatrix (Fin k) (Fin k) (carStage N) :=
              CStarMatrix.ofMatrix (Matrix.of fun i j ↦
                carConnect (nm i j l) N (hle_N i j) (xm i j l))
            have hQl_nn : 0 ≤ star Ql * Ql := star_mul_self_nonneg Ql
            have heq : (star (Rm l) * Rm l).map fLin = (star Ql * Ql).map (carRetract m N hmN) := by
              ext i j
              simp only [CStarMatrix.map_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply,
                Rm, Ql, CStarMatrix.ofMatrix_apply, Matrix.of_apply, fLin, LinearMap.coe_mk,
                AddHom.coe_mk]
              have hsum : (∑ r : Fin k, star (μ (nm r i l) (xm r i l)) * μ (nm r j l) (xm r j l)) =
                  μ N (∑ r : Fin k, star (carConnect (nm r i l) N (hle_N r i) (xm r i l)) *
                    carConnect (nm r j l) N (hle_N r j) (xm r j l)) := by
                rw [map_sum]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [map_mul, map_star, hlim_comm (hle_N r i), hlim_comm (hle_N r j)]
              rw [hsum, hf_eval_ge hmN]
            rw [heq]
            exact (carRetract m N hmN).map_cstarMatrix_nonneg' k (star Ql * Ql) hQl_nn
          exact isClosed_Ici.mem_of_tendsto hMm_tend (Filter.Eventually.of_forall hMm_nn) }
    have hρ_contr : ρ.IsContractive := fun a ↦ by
      have hclosed : IsClosed {x : A_inf | ‖f x‖ ≤ ‖x‖} :=
        isClosed_le (continuous_norm.comp hf_cont) continuous_norm
      have hsub : U ⊆ {x : A_inf | ‖f x‖ ≤ ‖x‖} := by
        intro x hx
        rcases Set.mem_iUnion.mp hx with ⟨n, y, rfl⟩
        let N := max m n
        have h1 : n ≤ N := le_max_right m n
        have hmN : m ≤ N := le_max_left m n
        change ‖f (μ n y)‖ ≤ ‖μ n y‖
        rw [← hlim_comm h1 y, hf_eval_ge hmN, hnorm_μ N]
        exact carRetract_isContractive hmN _
      exact Set.eq_univ_iff_forall.mp (Set.univ_subset_iff.mp
        (hU_dense.closure_eq ▸ closure_minimal hsub hclosed)) a
    refine ⟨ρ, hρ_contr, fun x ↦ ?_⟩
    change f (μ m x) = x
    rw [hf_eval_ge le_rfl, carRetract_refl]; rfl
  choose ρ hρ_contr hρ_left using hretract_exists
  have hA_nuc : IsNuclearCStarAlgebra A_inf :=
    IsNuclearCStarAlgebra.of_dense_iUnion_ccp_retract
      (S := carStage) (j := μ) (ρ := ρ) hρ_contr hρ_left
      (fun i₁ i₂ ↦ ⟨max i₁ i₂,
        by
          rintro _ ⟨x, rfl⟩
          exact ⟨carConnect i₁ _ (le_max_left _ _) x, hlim.1 (le_max_left _ _) x⟩,
        by
          rintro _ ⟨x, rfl⟩
          exact ⟨carConnect i₂ _ (le_max_right _ _) x, hlim.1 (le_max_right _ _) x⟩⟩)
      hlim.2.2
  have hA_spec : IsSpectralNuclear A_inf := (isSpectralNuclear_iff (A := A_inf)).mpr hA_nuc
  have hboot : InBootstrapClass A_inf :=
    InBootstrapClass.of_inductiveLimit _ μ hlim hA_spec fun n ↦ (carStage_properties n).2.2.2.1
  exact ⟨hboot, hboot.separableSpace⟩

/-- **standard Lean axioms CAR vs triadic UHF and scaled-vs-unscaled sharpness:** the dyadic
and triadic
supernatural dimension groups $\mathbb{Q}(2^\infty)$ and $\mathbb{Q}(3^\infty)$ are non-isomorphic,
$\mathbb{Q}(2^\infty)$ is non-cyclic with unique normalized state, and $\mathbb{Q}(2^\infty)$ vs
$\mathbb{Q}(3 \cdot 2^\infty)$ are order-isomorphic unscaled yet not unitally order-isomorphic. -/
theorem car_triadic_supernatural_sharpness :
    IsEmpty (TauCeti.Supernatural.ratSubgroup TauCeti.Supernatural.dyadicSupernatural ≃+o
        TauCeti.Supernatural.ratSubgroup TauCeti.Supernatural.triadicSupernatural) ∧
      ¬ IsAddCyclic (TauCeti.Supernatural.ratSubgroup TauCeti.Supernatural.dyadicSupernatural) ∧
      Nonempty (Unique (Order.DimensionState
        (TauCeti.Supernatural.unitElem TauCeti.Supernatural.dyadicSupernatural))) ∧
      Nonempty (TauCeti.Supernatural.ratSubgroup TauCeti.Supernatural.dyadicSupernatural ≃+o
        TauCeti.Supernatural.ratSubgroup
          (TauCeti.Supernatural.ofNat ⟨3, by decide⟩ * TauCeti.Supernatural.dyadicSupernatural)) ∧
      ¬ ∃ φ : TauCeti.Supernatural.ratSubgroup TauCeti.Supernatural.dyadicSupernatural ≃+o
            TauCeti.Supernatural.ratSubgroup
              (TauCeti.Supernatural.ofNat ⟨3, by decide⟩ *
                TauCeti.Supernatural.dyadicSupernatural),
          φ (TauCeti.Supernatural.unitElem _) = TauCeti.Supernatural.unitElem _ :=
  ⟨TauCeti.Supernatural.isEmpty_orderAddMonoidIso_dyadic_triadic,
    TauCeti.Supernatural.not_isAddCyclic_dyadicSupernatural,
    ⟨TauCeti.Supernatural.instUniqueDimensionStateUnitElem _⟩,
    TauCeti.Supernatural.nonempty_orderAddMonoidIso_dyadic_mul_three,
    TauCeti.Supernatural.not_exists_unit_preserving_iso_dyadic_mul_three⟩

/-- **Under standard Lean axioms, unit-class sharpness ($\mathbb{C}$ vs
$\mathrm{M}_2(\mathbb{C})$):** both algebras
are separable, simple, nuclear, and in $\mathcal{N}$, and they admit an order-preserving
$K_0$-isomorphism, a $K_1$-isomorphism, and an affine homeomorphism of tracial state simplices
*without* preserving $[1]_0$, yet they are neither $*$-isomorphic nor Elliott-equivalent. -/
theorem unit_class_sharpness_complex_matrixTwo :
    SeparableSpace ℂ ∧ SeparableSpace (CStarMatrix (Fin 2) (Fin 2) ℂ) ∧
      IsSimpleCStarAlgebra ℂ ∧ IsSimpleCStarAlgebra (CStarMatrix (Fin 2) (Fin 2) ℂ) ∧
      IsNuclearCStarAlgebra ℂ ∧ IsNuclearCStarAlgebra (CStarMatrix (Fin 2) (Fin 2) ℂ) ∧
      InBootstrapClass ℂ ∧ InBootstrapClass (CStarMatrix (Fin 2) (Fin 2) ℂ) ∧
      (∃ α₀ : StarProjection.OrderedK0 ℂ ≃+
          StarProjection.OrderedK0 (CStarMatrix (Fin 2) (Fin 2) ℂ),
        ∀ g, α₀ g ∈ StarProjection.positiveCone (CStarMatrix (Fin 2) (Fin 2) ℂ) ↔
          g ∈ StarProjection.positiveCone ℂ) ∧
      Nonempty (K1Group ℂ ≃+ K1Group (CStarMatrix (Fin 2) (Fin 2) ℂ)) ∧
      (∃ θ : TracialStateSpace (CStarMatrix (Fin 2) (Fin 2) ℂ) ≃ₜ TracialStateSpace ℂ,
        ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
          ∀ (τ₁ τ₂ τ₃ : TracialStateSpace (CStarMatrix (Fin 2) (Fin 2) ℂ)),
            (τ₃ : WeakDual ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ)) =
              t • (τ₁ : WeakDual ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ)) +
                (1 - t) • (τ₂ : WeakDual ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ)) →
            (θ τ₃ : WeakDual ℂ ℂ) =
              t • (θ τ₁ : WeakDual ℂ ℂ) + (1 - t) • (θ τ₂ : WeakDual ℂ ℂ)) ∧
      IsEmpty (ℂ ≃⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) ∧
      IsEmpty (ElliottInvariantEquiv ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ)) := by
  have h12 : IsEmpty (CStarMatrix (Fin 1) (Fin 1) ℂ ≃⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    not_nonempty_iff.mp <| by rw [CStarMatrix.nonempty_starAlgEquiv_iff_eq 1 2]; decide
  have hEll12 : IsEmpty (ElliottInvariantEquiv (CStarMatrix (Fin 1) (Fin 1) ℂ)
      (CStarMatrix (Fin 2) (Fin 2) ℂ)) := not_nonempty_iff.mp <| by
    rw [nonempty_elliottInvariantEquiv_cstarMatrix_iff le_rfl (by omega : 1 ≤ 2)]; decide
  let _ : Subsingleton (K1Group ℂ) := K1Group.subsingleton_complex
  let _ : Subsingleton (K1Group (CStarMatrix (Fin 2) (Fin 2) ℂ)) :=
    K1Group.subsingleton_cstarMatrix 2
  let _ : Unique (TracialStateSpace (CStarMatrix (Fin 2) (Fin 2) ℂ)) :=
    TracialStateSpace.uniqueCStarMatrix (by omega : 1 ≤ 2)
  let α₀ : StarProjection.OrderedK0 ℂ ≃+
      StarProjection.OrderedK0 (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
    (StarProjection.orderedK0EquivIntOfEquivNat
      StarProjection.projectionMonoidComplexEquivNat).trans
      (CStarMatrix.orderedK0AddEquivInt 2).symm
  let θ : TracialStateSpace (CStarMatrix (Fin 2) (Fin 2) ℂ) ≃ₜ TracialStateSpace ℂ :=
    { toFun := fun _ ↦ default, invFun := fun _ ↦ default,
      left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _,
      continuous_toFun := continuous_const, continuous_invFun := continuous_const }
  refine ⟨inferInstance, separableSpace_cstarMatrix 2, isSimpleCStarAlgebra_complex,
    isSimpleCStarAlgebra_cstarMatrix (by omega), inferInstance, inferInstance,
    inBootstrapClass_complex, inBootstrapClass_cstarMatrix (by omega), ⟨α₀, fun g ↦ ?_⟩,
    ⟨{ toFun := fun _ ↦ 0, invFun := fun _ ↦ 0,
       left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _,
       map_add' := fun _ _ ↦ Subsingleton.elim _ _ }⟩,
    ⟨θ, fun t _ _ _ _ _ _ ↦ by
      let d : WeakDual ℂ ℂ := (default : TracialStateSpace ℂ)
      change d = t • d + (1 - t) • d; rw [← add_smul, add_sub_cancel, one_smul]⟩,
    ⟨fun e ↦ h12.false ((CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm.trans e)⟩,
    ⟨fun e ↦ hEll12.false ((ElliottInvariantEquiv.ofStarAlgEquiv
      (CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).symm).trans e)⟩⟩
  rw [← CStarMatrix.orderedK0AddEquivInt_nonneg_iff 2]
  dsimp [α₀]; rw [AddEquiv.apply_symm_apply]
  exact StarProjection.orderedK0EquivIntOfEquivNat_nonneg_iff _ g

/-- **Under standard Lean axioms, pure-infiniteness sharpness:** no unital Kirchberg algebra is
$*$-isomorphic to
$\mathrm{M}_k(\mathbb{C})$ or $\mathbb{C}$ (showing pure infiniteness cannot be omitted in
Kirchberg–Phillips classification even when $K$-theory agrees). -/
theorem isEmpty_starAlgEquiv_cstarMatrix_of_isKirchbergAlgebra {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (hA : IsKirchbergAlgebra A) (k : ℕ) :
    IsEmpty (A ≃⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ) ∧ IsEmpty (A ≃⋆ₐ[ℂ] ℂ) :=
  ⟨⟨fun e ↦ not_isKirchbergAlgebra_cstarMatrix k (e.isKirchbergAlgebra_iff.mp hA)⟩,
   ⟨fun e ↦ not_isKirchbergAlgebra_complex (e.isKirchbergAlgebra_iff.mp hA)⟩⟩

/-- **standard Lean axioms Kirchberg-hypothesis sharpness for homotopy rigidity and UCT
$K$-theory:**
the constant inclusion $\iota : \mathbb{C} \hookrightarrow C([0, 1], \mathbb{C})$ is a unital
homotopy equivalence between separable unital UCT $C^*$-algebras inducing a unit-preserving
$K_0$-isomorphism and a $K_1$-isomorphism, yet neither algebra is Kirchberg, no $*$-isomorphism
$\mathbb{C} \simeq_{\star a} C([0, 1], \mathbb{C})$ exists, and hence $\iota$ is not homotopic to
any $*$-isomorphism. -/
theorem homotopyEquiv_not_isKirchberg_sharpness :
    ∃ f : ℂ →⋆ₐ[ℂ] C(unitInterval, ℂ),
      IsUnitalHomotopyEquiv f ∧
      SeparableSpace ℂ ∧ SeparableSpace C(unitInterval, ℂ) ∧
      InBootstrapClass ℂ ∧ InBootstrapClass C(unitInterval, ℂ) ∧
      (∃ α₀ : StarProjection.OrderedK0 ℂ ≃+ StarProjection.OrderedK0 C(unitInterval, ℂ),
        α₀ (StarProjection.k0Unit ℂ) = StarProjection.k0Unit C(unitInterval, ℂ)) ∧
      Nonempty (K1Group ℂ ≃+ K1Group C(unitInterval, ℂ)) ∧
      ¬ IsKirchbergAlgebra ℂ ∧ ¬ IsKirchbergAlgebra C(unitInterval, ℂ) ∧
      IsEmpty (ℂ ≃⋆ₐ[ℂ] C(unitInterval, ℂ)) ∧
      ¬ ∃ Φ : ℂ ≃⋆ₐ[ℂ] C(unitInterval, ℂ), HomotopicStarAlgHom Φ.toStarAlgHom f := by
  let f : ℂ →⋆ₐ[ℂ] C(unitInterval, ℂ) :=
    { toFun := fun c ↦ ContinuousMap.const unitInterval c
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }
  let g : C(unitInterval, ℂ) →⋆ₐ[ℂ] ℂ :=
    { toFun := fun h ↦ h 0
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }
  let mulUnit : unitInterval × unitInterval → unitInterval := fun p ↦
    ⟨(p.1 : ℝ) * (p.2 : ℝ),
      ⟨mul_nonneg p.1.2.1 p.2.2.1, (mul_le_of_le_one_left p.2.2.1 p.1.2.2).trans p.2.2.2⟩⟩
  have hmul_cont : Continuous mulUnit :=
    Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)) _
  let H (t : unitInterval) : C(unitInterval, ℂ) →⋆ₐ[ℂ] C(unitInterval, ℂ) :=
    { toFun := fun h ↦ ⟨fun s ↦ h (mulUnit (t, s)),
        h.continuous.comp (hmul_cont.comp (continuous_const.prodMk continuous_id))⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }
  have hH_cont (h : C(unitInterval, ℂ)) : Continuous (fun t ↦ H t h) := by
    let F : C(unitInterval × unitInterval, ℂ) :=
      ⟨fun p ↦ h (mulUnit p), h.continuous.comp hmul_cont⟩
    exact (ContinuousMap.curry F).continuous
  have hgf : HomotopicStarAlgHom (g.comp f) (StarAlgHom.id ℂ ℂ) := by
    have : g.comp f = StarAlgHom.id ℂ ℂ := by ext c; rfl
    rw [this]; exact .refl _
  have hfg : HomotopicStarAlgHom (f.comp g) (StarAlgHom.id ℂ C(unitInterval, ℂ)) := by
    refine ⟨H, hH_cont, ?_, ?_⟩
    · ext h s
      change h ⟨(0 : ℝ) * (s : ℝ), _⟩ = h 0
      congr 1; apply Subtype.ext; simp
    · ext h s
      change h ⟨(1 : ℝ) * (s : ℝ), _⟩ = h s
      congr 1; apply Subtype.ext; simp
  have hf : IsUnitalHomotopyEquiv f := ⟨g, hgf, hfg⟩
  have hsep : SeparableSpace C(unitInterval, ℂ) := inferInstance
  have huct : InBootstrapClass C(unitInterval, ℂ) := by
    refine InBootstrapClass.of_homotopyEquiv f.toNonUnitalStarAlgHom g.toNonUnitalStarAlgHom
      ?_ ?_ inBootstrapClass_complex
    · rcases hfg with ⟨H', hH', h0, h1⟩
      exact ⟨fun t ↦ (H' t).toNonUnitalStarAlgHom, hH',
        by dsimp only; rw [h0]; rfl, by dsimp only; rw [h1]; rfl⟩
    · rcases hgf with ⟨H', hH', h0, h1⟩
      exact ⟨fun t ↦ (H' t).toNonUnitalStarAlgHom, hH',
        by dsimp only; rw [h0]; rfl, by dsimp only; rw [h1]; rfl⟩
  have hnot_kirch : ¬ IsKirchbergAlgebra C(unitInterval, ℂ) := fun hK ↦ by
    let τ : C(unitInterval, ℂ) →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀ g.toLinearMap fun u hu ↦ hu 0
    have hτ : τ.IsTracialState :=
      ⟨rfl, fun x y ↦ by change g (x * y) = g (y * x); simp [map_mul, mul_comm]⟩
    exact hK.2.2.not_isTracialState τ hτ
  have hempty : IsEmpty (ℂ ≃⋆ₐ[ℂ] C(unitInterval, ℂ)) := ⟨fun e ↦ by
    let x : C(unitInterval, ℂ) :=
      ⟨fun t ↦ ((t : ℝ) : ℂ), Complex.continuous_ofReal.comp continuous_subtype_val⟩
    have hx : x = (e.symm x) • (1 : C(unitInterval, ℂ)) := calc
      x = e (e.symm x) := (e.apply_symm_apply x).symm
      _ = e ((e.symm x) • (1 : ℂ)) := by simp
      _ = (e.symm x) • (1 : C(unitInterval, ℂ)) := by rw [map_smul, map_one]
    have h0 := congrArg (fun u : C(unitInterval, ℂ) ↦ u 0) hx
    have h1 := congrArg (fun u : C(unitInterval, ℂ) ↦ u 1) hx
    have h01 : (0 : ℂ) = 1 := by
      simpa [x] using h0.trans h1.symm
    exact zero_ne_one h01⟩
  exact ⟨f, hf, inferInstance, hsep, inBootstrapClass_complex, huct,
    ⟨hf.k0Equiv, hf.k0Equiv_k0Unit⟩, ⟨hf.k1Equiv⟩,
    not_isKirchbergAlgebra_complex, hnot_kirch, hempty, fun ⟨Φ, _⟩ ↦ hempty.false Φ⟩

/-- **Under standard Lean axioms, simplicity and $\mathcal{Z}$-stability sharpness:** $\mathbb{C}
\times \mathbb{C}$
is separable, nuclear, and in $\mathcal{N}$ yet not simple and not isomorphic to
$\mathrm{M}_2(\mathbb{C})$, and no $\mathrm{M}_k(\mathbb{C})$ ($k \ge 1$) is $\mathcal{Z}$-stable.
-/
theorem nonSimple_and_nonJiangSu_sharpness :
    SeparableSpace (ℂ × ℂ) ∧ IsNuclearCStarAlgebra (ℂ × ℂ) ∧ InBootstrapClass (ℂ × ℂ) ∧
      ¬ IsSimpleCStarAlgebra (ℂ × ℂ) ∧
      IsEmpty (ℂ × ℂ ≃⋆ₐ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) ∧
      ∀ k : ℕ, 1 ≤ k → ¬ IsJiangSuStable (CStarMatrix (Fin k) (Fin k) ℂ) :=
  ⟨inferInstance, inferInstance, inBootstrapClass_prod inBootstrapClass_complex
      inBootstrapClass_complex,
    not_isSimpleCStarAlgebra_complex_prod,
    ⟨fun e ↦ not_isSimpleCStarAlgebra_complex_prod
      (e.isSimpleCStarAlgebra_iff.mpr (isSimpleCStarAlgebra_cstarMatrix (by omega : 1 ≤ 2)))⟩,
    fun k hk ↦ not_isJiangSuStable_cstarMatrix k hk⟩

end StandardAxiomsBaseCases

/-! ### Section 3: Kirchberg–Phillips UCT-Free Homotopy Classification & Corollaries -/

section ClassificationMegatheorems

/-- **Kirchberg–Phillips UCT-free homotopy classification theorem** (Phillips 2000, *Doc. Math.* 5,
49–114, Theorem 4.2.1 & Corollary 4.2.2; Kirchberg–Phillips 2000, *J. Reine Angew. Math.* 525,
17–53): every unital homotopy equivalence $f : A \to^{\star}_1 B$ between unital Kirchberg algebras
is homotopic to a unital $*$-isomorphism $\Phi : A \simeq_{\star a} B$. -/
theorem kirchberg_phillips_homotopy_classification.{u}
    {A B : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hA : IsKirchbergAlgebra A) (hB : IsKirchbergAlgebra B)
    {f : A →⋆ₐ[ℂ] B} (hf : IsUnitalHomotopyEquiv f) :
    ∃ Φ : A ≃⋆ₐ[ℂ] B, HomotopicStarAlgHom Φ.toStarAlgHom f :=
  Kirchberg.kirchberg_phillips_homotopy_classification_proof hA hB hf

/-- Empty `Prop` inductive placeholder reserving a hygiene slot; it is not an axiom and is never
referenced. -/
private inductive HygieneSlot.megatheoremAx : Prop

/-- **Kirchberg–Phillips UCT-free homotopy corollaries:** for unital Kirchberg algebras $A$ and $B$:
1. $A \simeq_{\star a} B$ if and only if there exists a unital homotopy equivalence
   $f : A \to^{\star}_1 B$.
2. Every unital homotopy equivalence $f : A \to^{\star}_1 B$ is homotopic to a unital
   $*$-isomorphism $\Phi$ inducing the exact same $K_0$- and $K_1$-maps. -/
theorem kirchberg_phillips_homotopy_corollaries.{u}
    {A B : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hA : IsKirchbergAlgebra A) (hB : IsKirchbergAlgebra B) :
    (Nonempty (A ≃⋆ₐ[ℂ] B) ↔ ∃ f : A →⋆ₐ[ℂ] B, IsUnitalHomotopyEquiv f) ∧
    (∀ {f : A →⋆ₐ[ℂ] B}, IsUnitalHomotopyEquiv f →
      ∃ Φ : A ≃⋆ₐ[ℂ] B,
        HomotopicStarAlgHom Φ.toStarAlgHom f ∧
        StarProjection.OrderedK0.map Φ.toStarAlgHom = StarProjection.OrderedK0.map f ∧
        K1Group.map Φ.toStarAlgHom = K1Group.map f) := by
  refine ⟨⟨fun ⟨Φ⟩ ↦ ⟨Φ.toStarAlgHom, IsUnitalHomotopyEquiv.ofStarAlgEquiv Φ⟩,
      fun ⟨f, hf⟩ ↦ ?_⟩, fun {f} hf ↦ ?_⟩
  · obtain ⟨Φ, -⟩ := kirchberg_phillips_homotopy_classification hA hB hf
    exact ⟨Φ⟩
  · obtain ⟨Φ, hhom⟩ := kirchberg_phillips_homotopy_classification hA hB hf
    exact ⟨Φ, hhom, StarProjection.OrderedK0.map_eq_of_homotopicStarAlgHom hhom,
      K1Group.map_eq_of_homotopicStarAlgHom hhom⟩

end ClassificationMegatheorems

end CStarAlgebra
