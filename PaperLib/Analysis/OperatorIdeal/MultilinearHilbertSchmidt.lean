module

public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt

/-!
# Hilbert–Schmidt Operator Hilbert Space and Multilinear Hilbert–Schmidt Spaces

Equips `((TauCeti.OperatorIdealFamily.hilbertSchmidt 𝕜).operatorGauge E F).Carrier` (abbreviated
`TauCeti.HilbertSchmidtOp 𝕜 E F`) with its canonical Hilbert-space structure and develops
the iterated multilinear Hilbert–Schmidt spaces `TauCeti.MultilinearHilbertSchmidt 𝕜 H Y i`
for all arities $i \in \mathbb{N}$ over real or complex Hilbert spaces $H$ and $Y$.

## Main declarations

- `ContinuousLinearMap.hilbertSchmidtEnergy_rankOne`, `isHilbertSchmidt_rankOne`,
  `hilbertSchmidtNorm_rankOne`, `hilbertSchmidtInner_rankOne`: rank-one Hilbert–Schmidt formulas.
- `TauCeti.HilbertSchmidtOp`, `instInnerHilbertSchmidtCarrier`,
  `instInnerProductSpaceHilbertSchmidtCarrier`, `instSeparableSpaceHilbertSchmidtCarrier`:
  Hilbert-space and separability instances on the Hilbert–Schmidt operator carrier.
- `TauCeti.HilbertSchmidtOp.ofIsHilbertSchmidt`, `columnEquiv`, `postComp`,
  `postCompLinearIsometryEquiv`, `preComp`, `rankOne`, `dense_span_rankOne`: column
  $\ell^2$-isometry, ideal composition maps, rank-one tensors, and finite-rank density.
- `TauCeti.MultilinearHilbertSchmidt`, `zeroEquiv`, `curryLeftEquiv`, `oneEquiv`,
  `toContinuousMultilinearMap`, `sq_norm_eq_tsum`, `inner_eq_tsum`: recursive spaces
  $\mathcal{L}_2^i(H, Y)$, contractive embedding into continuous $i$-linear maps, and
  multi-index orthonormal basis formulas.
- `TauCeti.MultilinearHilbertSchmidt.pureTensor`, `norm_pureTensor`, `inner_pureTensor`,
  `continuous_pureTensor`, `pureTensorMultilinear`, `dense_span_pureTensor`: pure tensors,
  multiplicative cross-norm, joint continuity, real multilinearity, and span density.
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace lp

universe u v w

/-! ### Rank-one operators and Hilbert–Schmidt quantities -/

namespace ContinuousLinearMap

variable {𝕜 : Type u} {E : Type v} {F : Type w} {ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Hilbert–Schmidt energy of $x \mapsto \langle h, x \rangle y$: $\|h\|_e^2 \|y\|_e^2$. -/
theorem hilbertSchmidtEnergy_rankOne (h : E) (y : F) (b : HilbertBasis ι 𝕜 E) :
    ((innerSL 𝕜 h).smulRight y).hilbertSchmidtEnergy b = ‖h‖ₑ ^ 2 * ‖y‖ₑ ^ 2 := by
  rw [hilbertSchmidtEnergy_def]
  have hterm (i : ι) :
      ‖((innerSL 𝕜 h).smulRight y) (b i)‖ₑ ^ 2 = ‖⟪b i, h⟫_𝕜‖ₑ ^ 2 * ‖y‖ₑ ^ 2 := by
    rw [smulRight_apply, innerSL_apply_apply, eNorm_smul, mul_pow, ← ofReal_norm ⟪h, b i⟫_𝕜,
      norm_inner_symm, ofReal_norm]
  simp_rw [hterm, ENNReal.tsum_mul_right, b.tsum_enorm_sq_inner]

/-- Every rank-one operator $x \mapsto \langle h, x \rangle y$ is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_rankOne [CompleteSpace E] (h : E) (y : F) :
    ((innerSL 𝕜 h).smulRight y).IsHilbertSchmidt := by
  rw [isHilbertSchmidt_iff, hilbertSchmidtEnergy_rankOne]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top) (ENNReal.pow_ne_top eNorm_ne_top)

/-- The Hilbert–Schmidt norm of $x \mapsto \langle h, x \rangle y$ equals $\|h\| \|y\|$. -/
@[simp, nolint unusedArguments]
theorem hilbertSchmidtNorm_rankOne [CompleteSpace E] [CompleteSpace F] (h : E) (y : F) :
    ((innerSL 𝕜 h).smulRight y).hilbertSchmidtNorm = ‖h‖ * ‖y‖ := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [hilbertSchmidtNorm_eq_sqrt _ b, hilbertSchmidtEnergy_rankOne, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow, toReal_eNorm, toReal_eNorm,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- The Hilbert–Schmidt inner product of $h_1 \otimes y_1$ and $h_2 \otimes y_2$ equals
$\langle h_2, h_1 \rangle \langle y_1, y_2 \rangle$. -/
@[nolint unusedArguments]
theorem hilbertSchmidtInner_rankOne [CompleteSpace E] [CompleteSpace F]
    (h₁ h₂ : E) (y₁ y₂ : F) :
    PaperLib.ContinuousLinearMap.hilbertSchmidtInner
        ((innerSL 𝕜 h₁).smulRight y₁) ((innerSL 𝕜 h₂).smulRight y₂) =
      ⟪h₂, h₁⟫_𝕜 * ⟪y₁, y₂⟫_𝕜 := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
  rw [hilbertSchmidtInner_eq_tsum (isHilbertSchmidt_rankOne h₁ y₁)
    (isHilbertSchmidt_rankOne h₂ y₂) b]
  have hterm (i : _) :
      ⟪((innerSL 𝕜 h₁).smulRight y₁) (b i), ((innerSL 𝕜 h₂).smulRight y₂) (b i)⟫_𝕜 =
        (⟪h₂, b i⟫_𝕜 * ⟪b i, h₁⟫_𝕜) * ⟪y₁, y₂⟫_𝕜 := by
    rw [smulRight_apply, smulRight_apply, innerSL_apply_apply, innerSL_apply_apply,
      inner_smul_left, inner_smul_right, inner_conj_symm]; ring
  simp_rw [hterm, tsum_mul_right, b.tsum_inner_mul_inner]

end ContinuousLinearMap

/-! ### Hilbert-space structure on the Hilbert–Schmidt operator ideal carrier -/

namespace TauCeti

/-- The Hilbert space of Hilbert–Schmidt operators from $E$ to $F$, realized as the normed carrier
of `TauCeti.OperatorIdealFamily.hilbertSchmidt`. -/
abbrev HilbertSchmidtOp (𝕜 : Type u) (E : Type v) (F : Type w) [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F] : Type (max v w) :=
  ((OperatorIdealFamily.hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).Carrier

section HilbertSchmidtCarrierInstances

variable {𝕜 : Type u} {E : Type v} {F : Type w} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The Hilbert–Schmidt inner product on the Hilbert–Schmidt operator carrier. -/
instance instInnerHilbertSchmidtCarrier :
    Inner 𝕜 ((OperatorIdealFamily.hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).Carrier where
  inner S T :=
    PaperLib.ContinuousLinearMap.hilbertSchmidtInner
      S.toContinuousLinearMap T.toContinuousLinearMap

/-- Every element of `HilbertSchmidtOp 𝕜 E F` has a Hilbert–Schmidt underlying operator. -/
theorem HilbertSchmidtOp.isHilbertSchmidt_toContinuousLinearMap (T : HilbertSchmidtOp 𝕜 E F) :
    T.toContinuousLinearMap.IsHilbertSchmidt :=
  (OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff
    T.toContinuousLinearMap (exists_hilbertBasis 𝕜 E).choose_spec.choose).1 T.mem_finiteSubmodule

/-- The Hilbert–Schmidt operator carrier is a Hilbert space over $\mathbb{k}$ whose inner product
`PaperLib.ContinuousLinearMap.hilbertSchmidtInner` induces the existing carrier norm. -/
instance instInnerProductSpaceHilbertSchmidtCarrier :
    InnerProductSpace 𝕜
      ((OperatorIdealFamily.hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).Carrier where
  toNormedSpace := inferInstance
  norm_sq_eq_re_inner S := by
    change ‖S‖ ^ 2 = RCLike.re
      (PaperLib.ContinuousLinearMap.hilbertSchmidtInner
        S.toContinuousLinearMap S.toContinuousLinearMap)
    rw [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
      OperatorIdealFamily.toReal_gauge_hilbertSchmidt,
      PaperLib.ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
  conj_inner_symm S T :=
    S.toContinuousLinearMap.hilbertSchmidtInner_conj_symm T.toContinuousLinearMap
  add_left S₁ S₂ T := PaperLib.ContinuousLinearMap.hilbertSchmidtInner_add_left
    (HilbertSchmidtOp.isHilbertSchmidt_toContinuousLinearMap S₁)
    (HilbertSchmidtOp.isHilbertSchmidt_toContinuousLinearMap S₂)
    (HilbertSchmidtOp.isHilbertSchmidt_toContinuousLinearMap T)
  smul_left S T c :=
    PaperLib.ContinuousLinearMap.hilbertSchmidtInner_smul_left
      c S.toContinuousLinearMap T.toContinuousLinearMap

end HilbertSchmidtCarrierInstances

namespace HilbertSchmidtOp

variable {𝕜 : Type u} {E : Type v} {F : Type w} {E' : Type*} {G : Type*} {ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Package a bounded Hilbert–Schmidt operator into `HilbertSchmidtOp 𝕜 E F`. -/
def ofIsHilbertSchmidt (T : E →L[𝕜] F) (hT : T.IsHilbertSchmidt) : HilbertSchmidtOp 𝕜 E F :=
  ⟨T, (OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff T
    (exists_hilbertBasis 𝕜 E).choose_spec.choose).2 hT⟩

/-- Definitional formula for `HilbertSchmidtOp.ofIsHilbertSchmidt`. -/
theorem ofIsHilbertSchmidt_def (T : E →L[𝕜] F) (hT : T.IsHilbertSchmidt) :
    ofIsHilbertSchmidt T hT = ⟨T, (OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff T
      (exists_hilbertBasis 𝕜 E).choose_spec.choose).2 hT⟩ := rfl

@[simp, grind =] theorem toContinuousLinearMap_ofIsHilbertSchmidt
    (T : E →L[𝕜] F) (hT : T.IsHilbertSchmidt) :
    (ofIsHilbertSchmidt T hT).toContinuousLinearMap = T := rfl

/-- The norm on `HilbertSchmidtOp 𝕜 E F` agrees with `ContinuousLinearMap.hilbertSchmidtNorm`. -/
theorem norm_eq_hilbertSchmidtNorm (T : HilbertSchmidtOp 𝕜 E F) :
    ‖T‖ = T.toContinuousLinearMap.hilbertSchmidtNorm := by
  rw [OperatorGauge.Carrier.norm_def, OperatorIdealFamily.operatorGauge_apply,
    OperatorIdealFamily.toReal_gauge_hilbertSchmidt]

/-- Definitional formula for the inner product on `HilbertSchmidtOp 𝕜 E F`. -/
theorem inner_def (S T : HilbertSchmidtOp 𝕜 E F) :
    ⟪S, T⟫_𝕜 =
      PaperLib.ContinuousLinearMap.hilbertSchmidtInner
        S.toContinuousLinearMap T.toContinuousLinearMap := rfl

/-- Squared column norms $\|T(b_i)\|^2$ are summable for any Hilbert basis $b$ of $E$. -/
theorem summable_norm_sq_apply (T : HilbertSchmidtOp 𝕜 E F) (b : HilbertBasis ι 𝕜 E) :
    Summable fun i ↦ ‖T.toContinuousLinearMap (b i)‖ ^ 2 :=
  T.isHilbertSchmidt_toContinuousLinearMap.summable_norm_sq_apply b

/-- For any Hilbert basis $b$ of $E$, $\|T\|^2 = \sum_i \|T(b_i)\|^2$. -/
theorem sq_norm_eq_tsum (T : HilbertSchmidtOp 𝕜 E F) (b : HilbertBasis ι 𝕜 E) :
    ‖T‖ ^ 2 = ∑' i, ‖T.toContinuousLinearMap (b i)‖ ^ 2 := by
  rw [norm_eq_hilbertSchmidtNorm, T.isHilbertSchmidt_toContinuousLinearMap.tsum_norm_sq_apply b]

/-- Column inner products $\langle S(b_i), T(b_i) \rangle$ are summable. -/
theorem summable_inner_apply (S T : HilbertSchmidtOp 𝕜 E F) (b : HilbertBasis ι 𝕜 E) :
    Summable fun i ↦ ⟪S.toContinuousLinearMap (b i), T.toContinuousLinearMap (b i)⟫_𝕜 :=
  S.isHilbertSchmidt_toContinuousLinearMap.summable_inner_apply
    T.isHilbertSchmidt_toContinuousLinearMap b

/-- Column inner product series: $\langle S, T \rangle = \sum_i \langle S(b_i), T(b_i) \rangle$. -/
theorem inner_eq_tsum (S T : HilbertSchmidtOp 𝕜 E F) (b : HilbertBasis ι 𝕜 E) :
    ⟪S, T⟫_𝕜 = ∑' i, ⟪S.toContinuousLinearMap (b i), T.toContinuousLinearMap (b i)⟫_𝕜 :=
  ContinuousLinearMap.hilbertSchmidtInner_eq_tsum S.isHilbertSchmidt_toContinuousLinearMap
    T.isHilbertSchmidt_toContinuousLinearMap b

section Composition

variable [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']

/-- Post-composition of a Hilbert–Schmidt operator with $L : F \to_L G$. -/
def postComp (L : F →L[𝕜] G) : HilbertSchmidtOp 𝕜 E F →L[𝕜] HilbertSchmidtOp 𝕜 E G :=
  LinearMap.mkContinuous
    { toFun T := ofIsHilbertSchmidt (L.comp T.toContinuousLinearMap)
        (T.isHilbertSchmidt_toContinuousLinearMap.comp_left L)
      map_add' _ _ := by ext x; simp
      map_smul' _ _ := by ext x; simp }
    ‖L‖ fun T ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_eq_hilbertSchmidtNorm,
        toContinuousLinearMap_ofIsHilbertSchmidt]
      obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
      have h := ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le L T.toContinuousLinearMap
        (ContinuousLinearMap.id 𝕜 E) b
        (T.isHilbertSchmidt_toContinuousLinearMap.hilbertSchmidtEnergy_ne_top b)
      rw [ContinuousLinearMap.comp_id] at h
      exact h.trans (mul_le_of_le_one_right
        (mul_nonneg (norm_nonneg L) (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
        ContinuousLinearMap.norm_id_le)

@[simp, grind =] theorem toContinuousLinearMap_postComp
    (L : F →L[𝕜] G) (T : HilbertSchmidtOp 𝕜 E F) :
    (postComp L T).toContinuousLinearMap = L.comp T.toContinuousLinearMap := rfl

/-- The operator norm of `HilbertSchmidtOp.postComp L` is at most $\|L\|$. -/
theorem norm_postComp_le (L : F →L[𝕜] G) : ‖postComp (E := E) L‖ ≤ ‖L‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg L) _

/-- Post-composition satisfies $\|L \circ T\|_{\mathrm{HS}} \le \|L\| \|T\|_{\mathrm{HS}}$. -/
theorem norm_postComp_apply_le (L : F →L[𝕜] G) (T : HilbertSchmidtOp 𝕜 E F) :
    ‖postComp L T‖ ≤ ‖L‖ * ‖T‖ :=
  (ContinuousLinearMap.le_opNorm (postComp L) T).trans
    (mul_le_mul_of_nonneg_right (norm_postComp_le L) (norm_nonneg T))

/-- Post-composition with $e : F \simeq_{\ell i} G$ induces
$\mathcal{L}_2(E, F) \simeq_{\ell i} \mathcal{L}_2(E, G)$. -/
def postCompLinearIsometryEquiv (e : F ≃ₗᵢ[𝕜] G) :
    HilbertSchmidtOp 𝕜 E F ≃ₗᵢ[𝕜] HilbertSchmidtOp 𝕜 E G where
  toLinearEquiv :=
    { toFun := postComp (e : F →L[𝕜] G)
      invFun := postComp (e.symm : G →L[𝕜] F)
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv _ := by ext x; simp
      right_inv _ := by ext x; simp }
  norm_map' T := by
    obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq_norm_eq_tsum _ b, sq_norm_eq_tsum T b]
    exact tsum_congr fun _ ↦ by simp

@[simp, grind =] theorem toContinuousLinearMap_postCompLinearIsometryEquiv
    (e : F ≃ₗᵢ[𝕜] G) (T : HilbertSchmidtOp 𝕜 E F) :
    (postCompLinearIsometryEquiv e T).toContinuousLinearMap =
      (e : F →L[𝕜] G).comp T.toContinuousLinearMap := rfl

@[simp, grind =] theorem toContinuousLinearMap_postCompLinearIsometryEquiv_symm
    (e : F ≃ₗᵢ[𝕜] G) (T : HilbertSchmidtOp 𝕜 E G) :
    ((postCompLinearIsometryEquiv e).symm T).toContinuousLinearMap =
      (e.symm : G →L[𝕜] F).comp T.toContinuousLinearMap := rfl

/-- Pre-composition of a Hilbert–Schmidt operator with $R : E' \to_L E$. -/
def preComp (R : E' →L[𝕜] E) : HilbertSchmidtOp 𝕜 E F →L[𝕜] HilbertSchmidtOp 𝕜 E' F :=
  LinearMap.mkContinuous
    { toFun T := ofIsHilbertSchmidt (T.toContinuousLinearMap.comp R)
        (T.isHilbertSchmidt_toContinuousLinearMap.comp_right R)
      map_add' _ _ := by ext x; simp
      map_smul' _ _ := by ext x; simp }
    ‖R‖ fun T ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_eq_hilbertSchmidtNorm,
        toContinuousLinearMap_ofIsHilbertSchmidt]
      obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E
      have h := ContinuousLinearMap.hilbertSchmidtNorm_comp_comp_le
        (ContinuousLinearMap.id 𝕜 F) T.toContinuousLinearMap R b
        (T.isHilbertSchmidt_toContinuousLinearMap.hilbertSchmidtEnergy_ne_top b)
      rw [ContinuousLinearMap.id_comp] at h
      have h1 := mul_le_of_le_one_left (ContinuousLinearMap.hilbertSchmidtNorm_nonneg
        T.toContinuousLinearMap) (ContinuousLinearMap.norm_id_le (𝕜 := 𝕜) (E := F))
      exact h.trans ((mul_le_mul_of_nonneg_right h1 (norm_nonneg R)).trans_eq (mul_comm _ _))

@[simp, grind =] theorem toContinuousLinearMap_preComp
    (R : E' →L[𝕜] E) (T : HilbertSchmidtOp 𝕜 E F) :
    (preComp R T).toContinuousLinearMap = T.toContinuousLinearMap.comp R := rfl

/-- The operator norm of `HilbertSchmidtOp.preComp R` is at most $\|R\|$. -/
theorem norm_preComp_le (R : E' →L[𝕜] E) : ‖preComp (F := F) R‖ ≤ ‖R‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg R) _

/-- Pre-composition satisfies $\|T \circ R\|_{\mathrm{HS}} \le \|R\| \|T\|_{\mathrm{HS}}$. -/
theorem norm_preComp_apply_le (R : E' →L[𝕜] E) (T : HilbertSchmidtOp 𝕜 E F) :
    ‖preComp R T‖ ≤ ‖R‖ * ‖T‖ :=
  (ContinuousLinearMap.le_opNorm (preComp R) T).trans
    (mul_le_mul_of_nonneg_right (norm_preComp_le R) (norm_nonneg T))

end Composition

/-! ### Column $\ell^2$-isometry and rank-one tensors -/

/-- **Column $\ell^2$-isometry for Hilbert–Schmidt operators:**
$\ell^2(\iota, F) \simeq_{\ell i} \mathcal{L}_2(E, F)$ via a Hilbert basis $b$ of $E$. -/
def columnEquiv (b : HilbertBasis ι 𝕜 E) : ℓ²(ι, F) ≃ₗᵢ[𝕜] HilbertSchmidtOp 𝕜 E F where
  toLinearEquiv :=
    { toFun f := ofIsHilbertSchmidt (b.columnOperator f) <| by
        rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
          b.hilbertSchmidtEnergy_columnOperator]; exact ENNReal.pow_ne_top eNorm_ne_top
      invFun T := ⟨fun i ↦ T.toContinuousLinearMap (b i),
        T.isHilbertSchmidt_toContinuousLinearMap.memℓp_apply b⟩
      map_add' _ _ := by ext x; simp
      map_smul' _ _ := by ext x; simp
      left_inv f := lp.ext <| funext fun i ↦ b.columnOperator_apply_self f i
      right_inv T := OperatorGauge.Carrier.ext <| b.columnOperator_mk T.toContinuousLinearMap
        (T.isHilbertSchmidt_toContinuousLinearMap.memℓp_apply b) }
  norm_map' f := by
    have hhs : (b.columnOperator f).IsHilbertSchmidt := by
      rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
        b.hilbertSchmidtEnergy_columnOperator]; exact ENNReal.pow_ne_top eNorm_ne_top
    change ‖ofIsHilbertSchmidt (b.columnOperator f) hhs‖ = ‖f‖
    rw [norm_eq_hilbertSchmidtNorm, toContinuousLinearMap_ofIsHilbertSchmidt,
      b.hilbertSchmidtNorm_columnOperator]

@[simp, grind =] theorem toContinuousLinearMap_columnEquiv
    (b : HilbertBasis ι 𝕜 E) (f : ℓ²(ι, F)) :
    (columnEquiv b f).toContinuousLinearMap = b.columnOperator f := rfl

@[simp, grind =] theorem columnEquiv_symm_apply
    (b : HilbertBasis ι 𝕜 E) (T : HilbertSchmidtOp 𝕜 E F) (i : ι) :
    ((columnEquiv b).symm T) i = T.toContinuousLinearMap (b i) := rfl

/-- The rank-one Hilbert–Schmidt operator $h \otimes y : x \mapsto \langle h, x \rangle y$. -/
def rankOne (h : E) (y : F) : HilbertSchmidtOp 𝕜 E F :=
  ofIsHilbertSchmidt ((innerSL 𝕜 h).smulRight y) (ContinuousLinearMap.isHilbertSchmidt_rankOne h y)

/-- Definitional formula for `HilbertSchmidtOp.rankOne`. -/
theorem rankOne_def (h : E) (y : F) : rankOne (𝕜 := 𝕜) h y =
    ofIsHilbertSchmidt ((innerSL 𝕜 h).smulRight y)
      (ContinuousLinearMap.isHilbertSchmidt_rankOne h y) := rfl

@[simp, grind =] theorem toContinuousLinearMap_rankOne (h : E) (y : F) :
    (rankOne (𝕜 := 𝕜) h y).toContinuousLinearMap = (innerSL 𝕜 h).smulRight y := rfl

/-- The Hilbert–Schmidt norm of a rank-one operator equals $\|h\| \|y\|$. -/
@[simp] theorem norm_rankOne (h : E) (y : F) : ‖rankOne (𝕜 := 𝕜) h y‖ = ‖h‖ * ‖y‖ := by
  rw [norm_eq_hilbertSchmidtNorm, toContinuousLinearMap_rankOne,
    ContinuousLinearMap.hilbertSchmidtNorm_rankOne]

/-- Inner product of two rank-one Hilbert–Schmidt operators. -/
theorem inner_rankOne (h₁ h₂ : E) (y₁ y₂ : F) :
    ⟪rankOne (𝕜 := 𝕜) h₁ y₁, rankOne (𝕜 := 𝕜) h₂ y₂⟫_𝕜 = ⟪h₂, h₁⟫_𝕜 * ⟪y₁, y₂⟫_𝕜 :=
  ContinuousLinearMap.hilbertSchmidtInner_rankOne h₁ h₂ y₁ y₂

@[simp] theorem rankOne_zero_left (y : F) : rankOne (𝕜 := 𝕜) (0 : E) y = 0 := by ext x; simp

@[simp] theorem rankOne_zero_right (h : E) : rankOne (𝕜 := 𝕜) h (0 : F) = 0 := by ext x; simp

theorem rankOne_add_left (h₁ h₂ : E) (y : F) :
    rankOne (𝕜 := 𝕜) (h₁ + h₂) y = rankOne h₁ y + rankOne h₂ y := by ext x; simp [add_smul]

theorem rankOne_add_right (h : E) (y₁ y₂ : F) :
    rankOne (𝕜 := 𝕜) h (y₁ + y₂) = rankOne h y₁ + rankOne h y₂ := by ext x; simp [smul_add]

theorem rankOne_sub_left (h₁ h₂ : E) (y : F) :
    rankOne (𝕜 := 𝕜) (h₁ - h₂) y = rankOne h₁ y - rankOne h₂ y := by ext x; simp [sub_smul]

theorem rankOne_sub_right (h : E) (y₁ y₂ : F) :
    rankOne (𝕜 := 𝕜) h (y₁ - y₂) = rankOne h y₁ - rankOne h y₂ := by ext x; simp [smul_sub]

@[simp] theorem rankOne_smul_left (c : 𝕜) (h : E) (y : F) :
    rankOne (𝕜 := 𝕜) (c • h) y = starRingEnd 𝕜 c • rankOne h y := by ext x; simp [mul_smul]

@[simp] theorem rankOne_smul_right (c : 𝕜) (h : E) (y : F) :
    rankOne (𝕜 := 𝕜) h (c • y) = c • rankOne h y := by ext x; simp [smul_comm _ c]

/-- Under `columnEquiv`, a single-index column corresponds to a rank-one operator. -/
theorem columnEquiv_single [DecidableEq ι] (b : HilbertBasis ι 𝕜 E) (i : ι) (y : F) :
    columnEquiv b (lp.single 2 i y) = rankOne (b i) y :=
  OperatorGauge.Carrier.ext (b.columnOperator_single i y)

/-- The rank-one operator map $(h, y) \mapsto h \otimes y$ is jointly continuous. -/
theorem continuous_rankOne : Continuous (fun p : E × F ↦ rankOne (𝕜 := 𝕜) p.1 p.2) := by
  rw [Metric.continuous_iff]; intro ⟨h₀, y₀⟩ ε hε
  let M : ℝ := max (‖h₀‖ + 1) (‖y₀‖ + 1)
  have hM : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨min 1 (ε / (2 * M)), lt_min one_pos (by positivity), fun ⟨h, y⟩ hdist ↦ ?_⟩
  have hh : ‖h - h₀‖ < min 1 (ε / (2 * M)) :=
    (le_max_left _ _).trans_lt (by simpa [Prod.dist_eq, dist_eq_norm] using hdist)
  have hy : ‖y - y₀‖ < min 1 (ε / (2 * M)) :=
    (le_max_right _ _).trans_lt (by simpa [Prod.dist_eq, dist_eq_norm] using hdist)
  have hh1 : ‖h‖ ≤ M := by
    have htri : ‖h‖ ≤ ‖h - h₀‖ + ‖h₀‖ := by simpa using norm_add_le (h - h₀) h₀
    have hle1 : ‖h - h₀‖ ≤ 1 := hh.le.trans (min_le_left _ _)
    exact (by linarith : ‖h‖ ≤ ‖h₀‖ + 1).trans (le_max_left _ _)
  have hy0 : ‖y₀‖ ≤ M := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
  rw [dist_eq_norm, show rankOne (𝕜 := 𝕜) h y - rankOne h₀ y₀ =
      rankOne (h - h₀) y₀ + rankOne h (y - y₀) by rw [rankOne_sub_left, rankOne_sub_right]; abel]
  calc ‖rankOne (𝕜 := 𝕜) (h - h₀) y₀ + rankOne h (y - y₀)‖
      ≤ ‖h - h₀‖ * ‖y₀‖ + ‖h‖ * ‖y - y₀‖ := by
        simpa only [norm_rankOne] using
          norm_add_le (rankOne (𝕜 := 𝕜) (h - h₀) y₀) (rankOne (𝕜 := 𝕜) h (y - y₀))
    _ ≤ ‖h - h₀‖ * M + M * ‖y - y₀‖ := add_le_add (mul_le_mul_of_nonneg_left hy0 (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hh1 (norm_nonneg _))
    _ < (ε / (2 * M)) * M + M * (ε / (2 * M)) := add_lt_add
        (mul_lt_mul_of_pos_right (hh.trans_le (min_le_right _ _)) hM)
        (mul_lt_mul_of_pos_left (hy.trans_le (min_le_right _ _)) hM)
    _ = ε := by field_simp; ring

/-- **Density of finite-rank operators in $\mathcal{L}_2(E, F)$.** The linear span of rank-one
operators is dense in the Hilbert–Schmidt operator space. -/
theorem dense_span_rankOne :
    Dense (Submodule.span 𝕜 {T : HilbertSchmidtOp 𝕜 E F | ∃ h y, T = rankOne h y} :
      Set (HilbertSchmidtOp 𝕜 E F)) := by
  classical
  obtain ⟨_, b, -⟩ := exists_hilbertBasis 𝕜 E; intro T
  let f := (columnEquiv b).symm T
  have hsum : HasSum (fun i ↦ rankOne (𝕜 := 𝕜) (b i) (f i)) T := by
    have h0 := (lp.hasSum_single ENNReal.ofNat_ne_top f).mapL
      (columnEquiv (F := F) b).toLinearIsometry.toContinuousLinearMap
    rw [show (columnEquiv (F := F) b).toLinearIsometry.toContinuousLinearMap f = T from
      (columnEquiv b).apply_symm_apply T] at h0
    exact h0.congr_fun fun i ↦ (columnEquiv_single b i (f i)).symm
  exact mem_closure_of_tendsto hsum <| Eventually.of_forall fun _ ↦
    Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨b i, f i, rfl⟩

end HilbertSchmidtOp

/-- If $E$ and $F$ are separable Hilbert spaces, then `HilbertSchmidtOp 𝕜 E F` is separable. -/
instance instSeparableSpaceHilbertSchmidtCarrier {𝕜 : Type u} {E : Type v} {F : Type w}
    [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    [SeparableSpace E] [SeparableSpace F] :
    SeparableSpace
      ((OperatorIdealFamily.hilbertSchmidt.{u, v, w} 𝕜).operatorGauge E F).Carrier := by
  have hrange : Set.range (fun p : E × F ↦ HilbertSchmidtOp.rankOne (𝕜 := 𝕜) p.1 p.2) =
      {T : HilbertSchmidtOp 𝕜 E F | ∃ h y, T = HilbertSchmidtOp.rankOne h y} := by
    ext T; exact ⟨fun ⟨⟨h, y⟩, hT⟩ ↦ ⟨h, y, hT.symm⟩, fun ⟨h, y, hT⟩ ↦ ⟨⟨h, y⟩, hT.symm⟩⟩
  have hsep : IsSeparable (Submodule.span 𝕜
      {T : HilbertSchmidtOp 𝕜 E F | ∃ h y, T = HilbertSchmidtOp.rankOne h y} :
        Set (HilbertSchmidtOp 𝕜 E F)) := by
    rw [← hrange]; exact (isSeparable_range HilbertSchmidtOp.continuous_rankOne).span
  exact HilbertSchmidtOp.dense_span_rankOne.isSeparable_iff.mp hsep

/-! ### Iterated / multilinear Hilbert–Schmidt spaces -/

/-- Auxiliary bundle of a Hilbert space carrier with its `NormedAddCommGroup`,
`InnerProductSpace`, and `CompleteSpace` instances. -/
structure HilbertSpaceBundle (𝕜 : Type u) [RCLike 𝕜] where
  /-- The underlying type. -/
  carrier : Type w
  /-- Normed additive commutative group structure on `carrier`. -/
  instNACG : NormedAddCommGroup carrier
  /-- Inner product space structure on `carrier`. -/
  instIPS : InnerProductSpace 𝕜 carrier
  /-- Completeness of `carrier`. -/
  instComplete : CompleteSpace carrier

/-- Inner product space instance on `ULift Y` inherited from `Y`. -/
@[instance_reducible] def uliftInnerProductSpace {𝕜 : Type u} {Y : Type w} [RCLike 𝕜]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] : InnerProductSpace 𝕜 (ULift.{v} Y) where
  toNormedSpace := ULift.normedSpace
  inner x y := ⟪x.down, y.down⟫_𝕜
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.down y.down
  add_left x y z := InnerProductSpace.add_left x.down y.down z.down
  smul_left x y r := InnerProductSpace.smul_left x.down y.down r

/-- Recursive bundle defining `MultilinearHilbertSchmidt 𝕜 H Y i` and its Hilbert-space
instances. -/
def multilinearHilbertSchmidtBundle (𝕜 : Type u) (H : Type v) (Y : Type w) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y] :
    ℕ → HilbertSpaceBundle.{u, max v w} 𝕜
  | 0 => ⟨ULift.{v} Y, ULift.normedAddCommGroup, uliftInnerProductSpace, ULift.instCompleteSpace⟩
  | i + 1 =>
    let prev := multilinearHilbertSchmidtBundle 𝕜 H Y i
    let _ : NormedAddCommGroup prev.carrier := prev.instNACG
    let _ : InnerProductSpace 𝕜 prev.carrier := prev.instIPS
    let _ : CompleteSpace prev.carrier := prev.instComplete
    ⟨HilbertSchmidtOp 𝕜 H prev.carrier, inferInstance, inferInstance, inferInstance⟩

/-- The **iterated multilinear Hilbert–Schmidt space** $\mathcal{L}_2^i(H, Y)$ for
$i \in \mathbb{N}$, with $\mathcal{L}_2^0(H, Y) \simeq_{\ell i} Y$ and
$\mathcal{L}_2^{i+1}(H, Y) = \mathcal{L}_2(H, \mathcal{L}_2^i(H, Y))$. -/
def MultilinearHilbertSchmidt (𝕜 : Type u) (H : Type v) (Y : Type w) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y] (i : ℕ) : Type (max v w) :=
  (multilinearHilbertSchmidtBundle 𝕜 H Y i).carrier

section MultilinearInstances

variable {𝕜 : Type u} {H : Type v} {Y : Type w} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y]

/-- Normed additive commutative group structure on `MultilinearHilbertSchmidt 𝕜 H Y i`. -/
instance instNormedAddCommGroupMultilinearHilbertSchmidt (i : ℕ) :
    NormedAddCommGroup (MultilinearHilbertSchmidt 𝕜 H Y i) :=
  (multilinearHilbertSchmidtBundle 𝕜 H Y i).instNACG

/-- Inner product space structure on `MultilinearHilbertSchmidt 𝕜 H Y i`. -/
instance instInnerProductSpaceMultilinearHilbertSchmidt (i : ℕ) :
    InnerProductSpace 𝕜 (MultilinearHilbertSchmidt 𝕜 H Y i) :=
  (multilinearHilbertSchmidtBundle 𝕜 H Y i).instIPS

/-- Completeness of `MultilinearHilbertSchmidt 𝕜 H Y i`. -/
instance instCompleteSpaceMultilinearHilbertSchmidt (i : ℕ) :
    CompleteSpace (MultilinearHilbertSchmidt 𝕜 H Y i) :=
  (multilinearHilbertSchmidtBundle 𝕜 H Y i).instComplete

namespace MultilinearHilbertSchmidt

/-- The canonical isometric identification $\mathcal{L}_2^0(H, Y) \simeq_{\ell i} Y$. -/
def zeroEquiv : MultilinearHilbertSchmidt 𝕜 H Y 0 ≃ₗᵢ[𝕜] Y := LinearIsometryEquiv.ulift 𝕜 Y

/-- The canonical currying isometric equivalence
$\mathcal{L}_2^{i+1}(H, Y) \simeq_{\ell i} \mathcal{L}_2(H, \mathcal{L}_2^i(H, Y))$. -/
def curryLeftEquiv (i : ℕ) :
    MultilinearHilbertSchmidt 𝕜 H Y (i + 1) ≃ₗᵢ[𝕜]
      HilbertSchmidtOp 𝕜 H (MultilinearHilbertSchmidt 𝕜 H Y i) := LinearIsometryEquiv.refl 𝕜 _

/-- The canonical isometric identification $\mathcal{L}_2^1(H, Y) \simeq_{\ell i}
\mathcal{L}_2(H, Y)$. -/
def oneEquiv : MultilinearHilbertSchmidt 𝕜 H Y 1 ≃ₗᵢ[𝕜] HilbertSchmidtOp 𝕜 H Y :=
  (curryLeftEquiv 0).trans (HilbertSchmidtOp.postCompLinearIsometryEquiv zeroEquiv)

/-- If $H$ and $Y$ are separable Hilbert spaces, then $\mathcal{L}_2^i(H, Y)$ is separable. -/
instance instSeparableSpace [SeparableSpace H] [SeparableSpace Y] :
    ∀ i : ℕ, SeparableSpace (MultilinearHilbertSchmidt 𝕜 H Y i)
  | 0 => zeroEquiv.symm.surjective.denseRange.separableSpace zeroEquiv.symm.continuous
  | i + 1 =>
    let _ : SeparableSpace (MultilinearHilbertSchmidt 𝕜 H Y i) := instSeparableSpace i
    (curryLeftEquiv i).symm.surjective.denseRange.separableSpace (curryLeftEquiv i).symm.continuous

/-! ### Canonical embedding into continuous multilinear maps -/

/-- The canonical bounded linear embedding $\mathcal{L}_2^i(H, Y) \to_L \mathcal{L}^i(H; Y)$. -/
def toContinuousMultilinearMap :
    ∀ {i : ℕ}, MultilinearHilbertSchmidt 𝕜 H Y i →L[𝕜]
      ContinuousMultilinearMap 𝕜 (fun _ : Fin i ↦ H) Y
  | 0 => (continuousMultilinearCurryFin0 𝕜 H Y).symm.toLinearIsometry.toContinuousLinearMap.comp
      (zeroEquiv (𝕜 := 𝕜) (H := H) (Y := Y)).toLinearIsometry.toContinuousLinearMap
  | i + 1 =>
    let f := (ContinuousLinearMap.compL 𝕜 H (MultilinearHilbertSchmidt 𝕜 H Y i)
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin i ↦ H) Y)
      (toContinuousMultilinearMap (i := i))).comp (OperatorGauge.Carrier.toContinuousLinearMapL _)
    let g := (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (i + 1) ↦ H) Y).symm
    g.toLinearIsometry.toContinuousLinearMap.comp
      (f.comp (curryLeftEquiv (𝕜 := 𝕜) (H := H) (Y := Y) i).toLinearIsometry.toContinuousLinearMap)

@[simp, grind =] theorem toContinuousMultilinearMap_zero_apply
    (T : MultilinearHilbertSchmidt 𝕜 H Y 0) (v : Fin 0 → H) :
    toContinuousMultilinearMap T v = zeroEquiv T := by
  change (continuousMultilinearCurryFin0 𝕜 H Y).symm (zeroEquiv T) v = zeroEquiv T; simp

private lemma toContinuousMultilinearMap_succ_eq {i : ℕ}
    (T : MultilinearHilbertSchmidt 𝕜 H Y (i + 1)) :
    toContinuousMultilinearMap T =
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (i + 1) ↦ H) Y).symm
        ((toContinuousMultilinearMap (i := i)).comp
          (curryLeftEquiv i T).toContinuousLinearMap) := by
  change (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (i + 1) ↦ H) Y).symm
    ((ContinuousLinearMap.compL 𝕜 H (MultilinearHilbertSchmidt 𝕜 H Y i)
      (ContinuousMultilinearMap 𝕜 (fun _ : Fin i ↦ H) Y) (toContinuousMultilinearMap (i := i)))
      (OperatorGauge.Carrier.toContinuousLinearMapL _ (curryLeftEquiv i T))) = _
  simp [OperatorGauge.Carrier.toContinuousLinearMapL_apply]

@[simp, grind =] theorem toContinuousMultilinearMap_succ_apply {i : ℕ}
    (T : MultilinearHilbertSchmidt 𝕜 H Y (i + 1)) (v : Fin (i + 1) → H) :
    toContinuousMultilinearMap T v =
      toContinuousMultilinearMap ((curryLeftEquiv i T).toContinuousLinearMap (v 0))
        (Fin.tail v) := by
  rw [toContinuousMultilinearMap_succ_eq, continuousMultilinearCurryLeftEquiv_symm_apply]; rfl

/-- Evaluation at `Fin.cons x w` agrees with currying in the first slot. -/
theorem toContinuousMultilinearMap_succ_cons {i : ℕ}
    (T : MultilinearHilbertSchmidt 𝕜 H Y (i + 1)) (x : H) (w : Fin i → H) :
    toContinuousMultilinearMap T (Fin.cons x w) =
      toContinuousMultilinearMap ((curryLeftEquiv i T).toContinuousLinearMap x) w := by
  simp [toContinuousMultilinearMap_succ_apply]

/-- For $i = 1$, `toContinuousMultilinearMap` agrees with evaluation of `oneEquiv T`. -/
theorem toContinuousMultilinearMap_one_apply
    (T : MultilinearHilbertSchmidt 𝕜 H Y 1) (v : Fin 1 → H) :
    toContinuousMultilinearMap T v = (oneEquiv T).toContinuousLinearMap (v 0) := by
  rw [toContinuousMultilinearMap_succ_apply, toContinuousMultilinearMap_zero_apply]; rfl

/-- The canonical embedding into continuous multilinear maps is a contraction. -/
theorem norm_toContinuousMultilinearMap_apply_le :
    ∀ {i : ℕ} (T : MultilinearHilbertSchmidt 𝕜 H Y i), ‖toContinuousMultilinearMap T‖ ≤ ‖T‖
  | 0, T => by
    change ‖(continuousMultilinearCurryFin0 𝕜 H Y).symm (zeroEquiv T)‖ ≤ ‖T‖
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  | i + 1, T => by
    have ih : ‖toContinuousMultilinearMap (𝕜 := 𝕜) (H := H) (Y := Y) (i := i)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun S ↦
        (one_mul ‖S‖).symm ▸ norm_toContinuousMultilinearMap_apply_le S
    rw [toContinuousMultilinearMap_succ_eq, LinearIsometryEquiv.norm_map,
      ← (curryLeftEquiv i).norm_map T]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <| (mul_le_mul ih
      (OperatorGauge.Carrier.norm_toContinuousLinearMap_le _) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)

/-- The operator norm of `toContinuousMultilinearMap` is at most $1$. -/
theorem norm_toContinuousMultilinearMap_le {i : ℕ} :
    ‖toContinuousMultilinearMap (𝕜 := 𝕜) (H := H) (Y := Y) (i := i)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦
    (one_mul ‖T‖).symm ▸ norm_toContinuousMultilinearMap_apply_le T

/-- The canonical map `toContinuousMultilinearMap` is injective for every arity $i$. -/
theorem toContinuousMultilinearMap_injective :
    ∀ {i : ℕ}, Function.Injective (toContinuousMultilinearMap (𝕜 := 𝕜) (H := H) (Y := Y) (i := i))
  | 0, _, _, h => zeroEquiv.injective <| by
      simpa only [toContinuousMultilinearMap_zero_apply] using congrArg (fun f ↦ f Fin.elim0) h
  | i + 1, _, _, h => (curryLeftEquiv i).injective <| OperatorGauge.Carrier.ext <|
      ContinuousLinearMap.ext fun x ↦ toContinuousMultilinearMap_injective (i := i) <|
        ContinuousMultilinearMap.ext fun w ↦ by
          simpa only [toContinuousMultilinearMap_succ_cons] using
            congrArg (fun f ↦ f (Fin.cons x w)) h

@[simp] theorem toContinuousMultilinearMap_inj {i : ℕ} {S T : MultilinearHilbertSchmidt 𝕜 H Y i} :
    toContinuousMultilinearMap S = toContinuousMultilinearMap T ↔ S = T :=
  toContinuousMultilinearMap_injective.eq_iff

/-! ### Orthonormal basis formulas for norm and inner product -/

variable {ι : Type*}

private lemma tsum_enorm_sq_apply :
    ∀ {i : ℕ} (T : MultilinearHilbertSchmidt 𝕜 H Y i) (b : HilbertBasis ι 𝕜 H),
      (∑' idx : Fin i → ι, ‖toContinuousMultilinearMap T (fun t ↦ b (idx t))‖ₑ ^ 2) = ‖T‖ₑ ^ 2
  | 0, T, _ => by rw [tsum_fintype]; simp [toContinuousMultilinearMap_zero_apply]
  | i + 1, T, b => by
    let e : ι × (Fin i → ι) ≃ (Fin (i + 1) → ι) := Fin.consEquiv (fun _ ↦ ι)
    rw [← e.tsum_eq, _root_.tsum_prod']
    have hstep (j : ι) :
        (∑' idx : Fin i → ι, ‖toContinuousMultilinearMap T (fun t ↦ b (e (j, idx) t))‖ₑ ^ 2) =
          ‖(curryLeftEquiv i T).toContinuousLinearMap (b j)‖ₑ ^ 2 := by
      have hcongr (idx : Fin i → ι) :
          toContinuousMultilinearMap T (fun t ↦ b (e (j, idx) t)) =
            toContinuousMultilinearMap ((curryLeftEquiv i T).toContinuousLinearMap (b j))
              (fun t ↦ b (idx t)) := by
        rw [show (fun t ↦ b (e (j, idx) t)) = Fin.cons (b j) (fun t ↦ b (idx t)) from
          funext fun t ↦ Fin.cases (by simp [e]) (fun _ ↦ by simp [e]) t,
          toContinuousMultilinearMap_succ_cons]
      simp_rw [hcongr]
      exact tsum_enorm_sq_apply ((curryLeftEquiv i T).toContinuousLinearMap (b j)) b
    simp_rw [hstep]
    rw [← ContinuousLinearMap.hilbertSchmidtEnergy_def,
      ← ContinuousLinearMap.ofReal_sq_hilbertSchmidtNorm _ b
        ((curryLeftEquiv i T).isHilbertSchmidt_toContinuousLinearMap.hilbertSchmidtEnergy_ne_top b),
      ← HilbertSchmidtOp.norm_eq_hilbertSchmidtNorm, LinearIsometryEquiv.norm_map,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- For any Hilbert basis $b$ of $H$, $\|T(b_{j_1}, \ldots, b_{j_i})\|^2$ is summable. -/
theorem summable_norm_sq_apply {i : ℕ} (T : MultilinearHilbertSchmidt 𝕜 H Y i)
    (b : HilbertBasis ι 𝕜 H) :
    Summable fun idx : Fin i → ι ↦ ‖toContinuousMultilinearMap T (fun t ↦ b (idx t))‖ ^ 2 := by
  have h := tsum_eNorm_ne_top_iff_summable_norm
    (f := fun idx : Fin i → ι ↦ ‖toContinuousMultilinearMap T (fun t ↦ b (idx t))‖ ^ 2)
  simp only [eNorm_pow, eNorm_norm, norm_pow, norm_norm] at h
  rw [← h, tsum_enorm_sq_apply T b]; exact ENNReal.pow_ne_top eNorm_ne_top

/-- **Orthonormal basis norm formula:** $\|T\|^2 = \sum_{j \in \iota^i}
\|T(b_{j_1}, \ldots, b_{j_i})\|^2$. -/
theorem sq_norm_eq_tsum {i : ℕ} (T : MultilinearHilbertSchmidt 𝕜 H Y i) (b : HilbertBasis ι 𝕜 H) :
    ‖T‖ ^ 2 = ∑' idx : Fin i → ι, ‖toContinuousMultilinearMap T (fun t ↦ b (idx t))‖ ^ 2 := by
  refine (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _)).1 ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← tsum_enorm_sq_apply T b,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (summable_norm_sq_apply T b)]
  exact tsum_congr fun _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Absolute summability of multi-index basis inner products. -/
theorem summable_norm_inner_apply {i : ℕ} (S T : MultilinearHilbertSchmidt 𝕜 H Y i)
    (b : HilbertBasis ι 𝕜 H) :
    Summable fun idx : Fin i → ι ↦
      ‖⟪toContinuousMultilinearMap S (fun t ↦ b (idx t)),
        toContinuousMultilinearMap T (fun t ↦ b (idx t))⟫_𝕜‖ := by
  refine .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun idx ↦ (norm_inner_le_norm _ _).trans ?_)
    (((summable_norm_sq_apply S b).add (summable_norm_sq_apply T b)).div_const 2)
  nlinarith [sq_nonneg (‖toContinuousMultilinearMap S (fun t ↦ b (idx t))‖ -
    ‖toContinuousMultilinearMap T (fun t ↦ b (idx t))‖)]

/-- Unconditional summability of multi-index basis inner products. -/
theorem summable_inner_apply {i : ℕ} (S T : MultilinearHilbertSchmidt 𝕜 H Y i)
    (b : HilbertBasis ι 𝕜 H) :
    Summable fun idx : Fin i → ι ↦
      ⟪toContinuousMultilinearMap S (fun t ↦ b (idx t)),
        toContinuousMultilinearMap T (fun t ↦ b (idx t))⟫_𝕜 :=
  .of_norm (summable_norm_inner_apply S T b)

/-- **Orthonormal basis inner product formula:**
$\langle S, T \rangle = \sum_{j \in \iota^i}
\langle S(b_{j_1}, \ldots, b_{j_i}), T(b_{j_1}, \ldots, b_{j_i}) \rangle$. -/
theorem inner_eq_tsum {i : ℕ} (S T : MultilinearHilbertSchmidt 𝕜 H Y i)
    (b : HilbertBasis ι 𝕜 H) :
    ⟪S, T⟫_𝕜 = ∑' idx : Fin i → ι,
      ⟪toContinuousMultilinearMap S (fun t ↦ b (idx t)),
        toContinuousMultilinearMap T (fun t ↦ b (idx t))⟫_𝕜 := by
  have hhas (U : MultilinearHilbertSchmidt 𝕜 H Y i) :
      HasSum (fun idx : Fin i → ι ↦
        (‖toContinuousMultilinearMap U (fun t ↦ b (idx t))‖ : 𝕜) ^ 2) ((‖U‖ : 𝕜) ^ 2) := by
    have hr : HasSum (fun idx : Fin i → ι ↦
        ‖toContinuousMultilinearMap U (fun t ↦ b (idx t))‖ ^ 2) (‖U‖ ^ 2) :=
      (sq_norm_eq_tsum U b).symm ▸ (summable_norm_sq_apply U b).hasSum
    simpa only [RCLike.ofRealCLM_apply, RCLike.ofReal_pow] using
      (RCLike.ofRealCLM (K := 𝕜)).hasSum hr
  have hcomb := (((hhas (S + T)).sub (hhas (S - T))).add
    (((hhas (S - (RCLike.I : 𝕜) • T)).sub (hhas (S + (RCLike.I : 𝕜) • T))).mul_right
      RCLike.I)).div_const 4
  have hpol : HasSum (fun idx : Fin i → ι ↦
      ⟪toContinuousMultilinearMap S (fun t ↦ b (idx t)),
        toContinuousMultilinearMap T (fun t ↦ b (idx t))⟫_𝕜) ⟪S, T⟫_𝕜 := by
    rw [inner_eq_sum_norm_sq_div_four (𝕜 := 𝕜) S T]
    refine hcomb.congr_fun fun idx ↦ ?_
    simpa only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply] using
      inner_eq_sum_norm_sq_div_four (𝕜 := 𝕜)
        (toContinuousMultilinearMap S (fun t ↦ b (idx t)))
        (toContinuousMultilinearMap T (fun t ↦ b (idx t)))
  exact hpol.tsum_eq.symm

/-! ### Pure rank-one multilinear tensors, cross-norm, continuity, and density -/

/-- The **pure rank-one multilinear tensor** $h_1 \otimes \cdots \otimes h_i \otimes y$ in
$\mathcal{L}_2^i(H, Y)$. -/
def pureTensor : ∀ {i : ℕ}, (Fin i → H) → Y → MultilinearHilbertSchmidt 𝕜 H Y i
  | 0, _, y => zeroEquiv.symm y
  | i + 1, h, y =>
    (curryLeftEquiv i).symm (HilbertSchmidtOp.rankOne (h 0) (pureTensor (Fin.tail h) y))

@[simp] theorem pureTensor_zero (h : Fin 0 → H) (y : Y) :
    pureTensor (𝕜 := 𝕜) h y = zeroEquiv.symm y := rfl

@[simp] theorem curryLeftEquiv_pureTensor_succ {i : ℕ} (h : Fin (i + 1) → H) (y : Y) :
    curryLeftEquiv i (pureTensor (𝕜 := 𝕜) h y) =
      HilbertSchmidtOp.rankOne (h 0) (pureTensor (Fin.tail h) y) := rfl

/-- Evaluation of `pureTensor h y` as a continuous $i$-linear map. -/
@[simp, grind =] theorem toContinuousMultilinearMap_pureTensor :
    ∀ {i : ℕ} (h k : Fin i → H) (y : Y),
      toContinuousMultilinearMap (pureTensor (𝕜 := 𝕜) h y) k = (∏ t : Fin i, ⟪h t, k t⟫_𝕜) • y
  | 0, _, _, y => by simp [pureTensor]
  | i + 1, h, k, y => by
    rw [toContinuousMultilinearMap_succ_apply, curryLeftEquiv_pureTensor_succ,
      HilbertSchmidtOp.toContinuousLinearMap_rankOne, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, map_smul, smul_apply,
      toContinuousMultilinearMap_pureTensor (Fin.tail h) (Fin.tail k) y, smul_smul,
      Fin.prod_univ_succ]; rfl

/-- **Cross-norm identity:** $\|h_1 \otimes \cdots \otimes h_i \otimes y\| =
\bigl(\prod_t \|h_t\|\bigr) \|y\|$. -/
@[simp] theorem norm_pureTensor :
    ∀ {i : ℕ} (h : Fin i → H) (y : Y), ‖pureTensor (𝕜 := 𝕜) h y‖ = (∏ t : Fin i, ‖h t‖) * ‖y‖
  | 0, _, y => by simp [pureTensor]
  | i + 1, h, y => by
    rw [← (curryLeftEquiv i).norm_map, curryLeftEquiv_pureTensor_succ,
      HilbertSchmidtOp.norm_rankOne, norm_pureTensor (Fin.tail h) y, ← mul_assoc,
      Fin.prod_univ_succ]; rfl

/-- Inner product of two pure multilinear Hilbert–Schmidt tensors. -/
theorem inner_pureTensor :
    ∀ {i : ℕ} (h₁ h₂ : Fin i → H) (y₁ y₂ : Y),
      ⟪pureTensor (𝕜 := 𝕜) h₁ y₁, pureTensor (𝕜 := 𝕜) h₂ y₂⟫_𝕜 =
        (∏ t : Fin i, ⟪h₂ t, h₁ t⟫_𝕜) * ⟪y₁, y₂⟫_𝕜
  | 0, _, _, y₁, y₂ => by simp [pureTensor]
  | i + 1, h₁, h₂, y₁, y₂ => by
    rw [← (curryLeftEquiv i).inner_map_map, curryLeftEquiv_pureTensor_succ,
      curryLeftEquiv_pureTensor_succ, HilbertSchmidtOp.inner_rankOne,
      inner_pureTensor (Fin.tail h₁) (Fin.tail h₂) y₁ y₂, ← mul_assoc, Fin.prod_univ_succ]; rfl

@[simp] theorem pureTensor_zero_right {i : ℕ} (h : Fin i → H) :
    pureTensor (𝕜 := 𝕜) h (0 : Y) = 0 := by apply toContinuousMultilinearMap_injective; ext k; simp

theorem pureTensor_add_right {i : ℕ} (h : Fin i → H) (y₁ y₂ : Y) :
    pureTensor (𝕜 := 𝕜) h (y₁ + y₂) = pureTensor h y₁ + pureTensor h y₂ := by
  apply toContinuousMultilinearMap_injective; ext k; simp [smul_add]

@[simp] theorem pureTensor_smul_right {i : ℕ} (c : 𝕜) (h : Fin i → H) (y : Y) :
    pureTensor (𝕜 := 𝕜) h (c • y) = c • pureTensor h y := by
  apply toContinuousMultilinearMap_injective; ext k; simp [smul_comm _ c]

/-- Additivity of `pureTensor` in each coordinate $t : \mathrm{Fin}\, i$. -/
theorem pureTensor_update_add {i : ℕ} [DecidableEq (Fin i)] (h : Fin i → H) (t : Fin i)
    (u v : H) (y : Y) : pureTensor (𝕜 := 𝕜) (Function.update h t (u + v)) y =
      pureTensor (Function.update h t u) y + pureTensor (Function.update h t v) y := by
  apply toContinuousMultilinearMap_injective; ext k
  have hupd (w : H) : (∏ s ∈ Finset.univ.erase t, ⟪Function.update h t w s, k s⟫_𝕜) =
      ∏ s ∈ Finset.univ.erase t, ⟪h s, k s⟫_𝕜 :=
    Finset.prod_congr rfl fun _ hs ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  simp only [toContinuousMultilinearMap_pureTensor, map_add, add_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
  simp only [Function.update_self, hupd, inner_add_left, add_mul, add_smul]

/-- Conjugate-homogeneity of `pureTensor` in each coordinate $t : \mathrm{Fin}\, i$. -/
theorem pureTensor_update_smul {i : ℕ} [DecidableEq (Fin i)] (h : Fin i → H) (t : Fin i)
    (c : 𝕜) (u : H) (y : Y) : pureTensor (𝕜 := 𝕜) (Function.update h t (c • u)) y =
      starRingEnd 𝕜 c • pureTensor (Function.update h t u) y := by
  apply toContinuousMultilinearMap_injective; ext k
  have hupd (w : H) : (∏ s ∈ Finset.univ.erase t, ⟪Function.update h t w s, k s⟫_𝕜) =
      ∏ s ∈ Finset.univ.erase t, ⟪h s, k s⟫_𝕜 :=
    Finset.prod_congr rfl fun _ hs ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  simp only [toContinuousMultilinearMap_pureTensor, map_smul, smul_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
  simp only [Function.update_self, hupd, inner_smul_left, mul_assoc, mul_smul]

/-- If any factor $h_t$ vanishes, then the pure tensor vanishes. -/
theorem pureTensor_eq_zero_of_exists_zero {i : ℕ} {h : Fin i → H} (y : Y) (h0 : ∃ t, h t = 0) :
    pureTensor (𝕜 := 𝕜) h y = 0 := by
  obtain ⟨t, ht⟩ := h0
  rw [← norm_eq_zero, norm_pureTensor,
    Finset.prod_eq_zero (Finset.mem_univ t) (by rw [ht, norm_zero]), zero_mul]

/-- The pure tensor map $(h, y) \mapsto h_1 \otimes \cdots \otimes h_i \otimes y$ is jointly
continuous. -/
theorem continuous_pureTensor :
    ∀ {i : ℕ}, Continuous (fun p : (Fin i → H) × Y ↦ pureTensor (𝕜 := 𝕜) p.1 p.2)
  | 0 => zeroEquiv.symm.continuous.comp continuous_snd
  | i + 1 => by
    have htail : Continuous (fun p : (Fin (i + 1) → H) × Y ↦ (Fin.tail p.1, p.2)) :=
      (continuous_pi fun t ↦ (continuous_apply t.succ).comp continuous_fst).prodMk continuous_snd
    exact (curryLeftEquiv i).symm.continuous.comp <| HilbertSchmidtOp.continuous_rankOne.comp <|
      ((continuous_apply 0).comp continuous_fst).prodMk
        ((continuous_pureTensor (i := i)).comp htail)

/-- **Density of the span of pure tensors in $\mathcal{L}_2^i(H, Y)$.** -/
theorem dense_span_pureTensor :
    ∀ {i : ℕ},
      Dense (Submodule.span 𝕜 {T : MultilinearHilbertSchmidt 𝕜 H Y i |
        ∃ h y, T = pureTensor h y} : Set (MultilinearHilbertSchmidt 𝕜 H Y i))
  | 0 => fun T ↦
    subset_closure (Submodule.subset_span ⟨Fin.elim0, zeroEquiv T, by simp [pureTensor]⟩)
  | i + 1 => by
    let S₀ : Submodule 𝕜 (MultilinearHilbertSchmidt 𝕜 H Y i) :=
      Submodule.span 𝕜 {T | ∃ h y, T = pureTensor h y}
    let S₁ : Submodule 𝕜 (MultilinearHilbertSchmidt 𝕜 H Y (i + 1)) :=
      Submodule.span 𝕜 {T | ∃ h y, T = pureTensor h y}
    have hrank_mem (h₀ : H) (z : MultilinearHilbertSchmidt 𝕜 H Y i) :
        (curryLeftEquiv i).symm (HilbertSchmidtOp.rankOne h₀ z) ∈ S₁.topologicalClosure := by
      let φ : MultilinearHilbertSchmidt 𝕜 H Y i →ₗ[𝕜] MultilinearHilbertSchmidt 𝕜 H Y (i + 1) :=
        { toFun w := (curryLeftEquiv i).symm (HilbertSchmidtOp.rankOne h₀ w)
          map_add' _ _ := by simp [HilbertSchmidtOp.rankOne_add_right]
          map_smul' _ _ := by simp [HilbertSchmidtOp.rankOne_smul_right] }
      have hφ_cont : Continuous φ := (curryLeftEquiv i).symm.continuous.comp <|
        HilbertSchmidtOp.continuous_rankOne.comp (continuous_const.prodMk continuous_id)
      have hφ_le : S₀ ≤ S₁.comap φ := Submodule.span_le.mpr fun _ hw ↦ by
        rcases hw with ⟨h', y, rfl⟩
        exact Submodule.subset_span ⟨Fin.cons h₀ h', y,
          (curryLeftEquiv i).injective (by simp [φ, curryLeftEquiv_pureTensor_succ])⟩
      exact (show Set.MapsTo φ (S₀ : Set _) (S₁ : Set _) from fun _ hw ↦ hφ_le hw).closure
        hφ_cont (dense_span_pureTensor z)
    let C : Submodule 𝕜 (HilbertSchmidtOp 𝕜 H (MultilinearHilbertSchmidt 𝕜 H Y i)) :=
      S₁.topologicalClosure.comap (curryLeftEquiv i).symm.toLinearMap
    let R₀ : Set (HilbertSchmidtOp 𝕜 H (MultilinearHilbertSchmidt 𝕜 H Y i)) :=
      {A | ∃ h₀ z, A = HilbertSchmidtOp.rankOne h₀ z}
    have hspan_sub : Submodule.span 𝕜 R₀ ≤ C :=
      Submodule.span_le.mpr fun _ ⟨h₀, z, hA⟩ ↦ hA ▸ hrank_mem h₀ z
    have hsub := closure_minimal
      (fun A (hA : A ∈ Submodule.span 𝕜 R₀) ↦
        (hspan_sub hA : (curryLeftEquiv i).symm A ∈ S₁.topologicalClosure))
      (S₁.isClosed_topologicalClosure.preimage (curryLeftEquiv i).symm.continuous)
    rw [HilbertSchmidtOp.dense_span_rankOne.closure_eq] at hsub
    intro T
    have hmem : (curryLeftEquiv i).symm (curryLeftEquiv i T) ∈ S₁.topologicalClosure :=
      hsub (Set.mem_univ (curryLeftEquiv i T))
    rwa [(curryLeftEquiv i).symm_apply_apply] at hmem

end MultilinearHilbertSchmidt

end MultilinearInstances

section RealMultilinear

namespace MultilinearHilbertSchmidt

variable {Hℝ : Type v} {Yℝ : Type w}
  [NormedAddCommGroup Hℝ] [InnerProductSpace ℝ Hℝ] [CompleteSpace Hℝ]
  [NormedAddCommGroup Yℝ] [InnerProductSpace ℝ Yℝ] [CompleteSpace Yℝ]

/-- Over $\mathbb{R}$, for fixed $y \in Y$, $(h_1, \ldots, h_i) \mapsto h_1 \otimes \cdots \otimes
h_i \otimes y$ is a continuous $\mathbb{R}$-multilinear map of norm at most $\|y\|$. -/
def pureTensorMultilinear {i : ℕ} (y : Yℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ Hℝ) (MultilinearHilbertSchmidt ℝ Hℝ Yℝ i) :=
  MultilinearMap.mkContinuous
    { toFun h := pureTensor (𝕜 := ℝ) h y
      map_update_add' h t u v := pureTensor_update_add h t u v y
      map_update_smul' h t c u := by simpa using pureTensor_update_smul h t c u y }
    ‖y‖ fun h ↦ by simp only [MultilinearMap.coe_mk, norm_pureTensor, mul_comm ‖y‖]; exact le_rfl

@[simp, grind =] theorem pureTensorMultilinear_apply {i : ℕ} (y : Yℝ) (h : Fin i → Hℝ) :
    pureTensorMultilinear y h = pureTensor (𝕜 := ℝ) h y := rfl

/-- The multilinear operator norm of `pureTensorMultilinear y` is at most $\|y\|$. -/
theorem norm_pureTensorMultilinear_le {i : ℕ} (y : Yℝ) :
    ‖pureTensorMultilinear (Hℝ := Hℝ) (i := i) y‖ ≤ ‖y‖ :=
  MultilinearMap.mkContinuous_norm_le _ (norm_nonneg y) _

/-! ### Nontrivial positive and negative witnesses -/

/-- Nontrivial witness ($i = 1$): $\|a \otimes y\| = |a| |y|$ in $\mathcal{L}_2^1(\mathbb{R},
\mathbb{R})$. -/
theorem norm_pureTensor_real_one (a y : ℝ) :
    ‖pureTensor (𝕜 := ℝ) (H := ℝ) (Y := ℝ) ![a] y‖ = |a| * |y| := by simp [norm_pureTensor]

/-- Nontrivial witness ($i = 1$): $1 \otimes 1 \neq 0$ in $\mathcal{L}_2^1(\mathbb{R},
\mathbb{R})$. -/
theorem pureTensor_real_one_ne_zero :
    pureTensor (𝕜 := ℝ) (H := ℝ) (Y := ℝ) ![(1 : ℝ)] (1 : ℝ) ≠ 0 := by
  intro h; have := congrArg (‖·‖) h; rw [norm_pureTensor_real_one, norm_zero] at this
  norm_num at this

/-- Nontrivial witness ($i = 2$): $\|a \otimes b \otimes y\| = |a| |b| |y|$ in
$\mathcal{L}_2^2(\mathbb{R}, \mathbb{R})$. -/
theorem norm_pureTensor_real_two (a b y : ℝ) :
    ‖pureTensor (𝕜 := ℝ) (H := ℝ) (Y := ℝ) ![a, b] y‖ = |a| * |b| * |y| := by
  simp [norm_pureTensor, Fin.prod_univ_two]

/-- Nontrivial witness ($i = 2$): $1 \otimes 2 \otimes 3 \neq 0$ in
$\mathcal{L}_2^2(\mathbb{R}, \mathbb{R})$. -/
theorem pureTensor_real_two_ne_zero :
    pureTensor (𝕜 := ℝ) (H := ℝ) (Y := ℝ) ![(1 : ℝ), 2] (3 : ℝ) ≠ 0 := by
  intro h; have := congrArg (‖·‖) h; rw [norm_pureTensor_real_two, norm_zero] at this
  norm_num at this

end MultilinearHilbertSchmidt

end RealMultilinear

/-- Nontrivial negative witness: the identity operator on $\ell^2(\mathbb{N}, \mathbb{R})$ is not
Hilbert–Schmidt. -/
theorem HilbertSchmidtOp.not_isHilbertSchmidt_id_lp_nat_real :
    ¬ (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).IsHilbertSchmidt := by
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := default
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b,
    ContinuousLinearMap.hilbertSchmidtEnergy_def, not_not]
  simp_rw [show ∀ n : ℕ, ‖(ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (b n)‖ₑ ^ 2 = 1 from
    fun n ↦ by simp [← ofReal_norm, b.orthonormal.1 n]]
  exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero

/-- Nontrivial negative witness: the identity operator on $\ell^2(\mathbb{N}, \mathbb{R})$ does
not lie in the Hilbert–Schmidt operator ideal. -/
theorem HilbertSchmidtOp.id_lp_nat_real_notMem_hilbertSchmidt :
    ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∉
      ((OperatorIdealFamily.hilbertSchmidt ℝ).operatorGauge
        (lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2)).finiteSubmodule := by
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := default
  rw [OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff _ b,
    ← ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ b]
  exact HilbertSchmidtOp.not_isHilbertSchmidt_id_lp_nat_real

end TauCeti
