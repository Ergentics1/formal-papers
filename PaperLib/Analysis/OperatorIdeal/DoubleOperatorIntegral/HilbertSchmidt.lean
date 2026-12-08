module

public import PaperLib.Analysis.OperatorIdeal.DoubleOperatorIntegral.ProductPvm
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.Family.HilbertSchmidt

import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass

/-!
# Hilbert–Schmidt Double Operator Integrals

Given projection-valued measures `E₁ : TauCeti.ProjValMeasure X H` and
`E₂ : TauCeti.ProjValMeasure Y H` on standard Borel spaces `X` and `Y` acting on a complex
Hilbert space `H`, this module constructs the Hilbert–Schmidt Hilbert space `HilbertSchmidtSpace H`,
the commuting left/right multiplication spectral measures `leftSchattenPVM` and `rightSchattenPVM`,
their joint product measure `schattenProdPVM`, and the Birman–Solomyak double operator integral
`doubleOpIntegralHS` together with dominated convergence, rectangle induction, adjoint symmetry,
and trace-pairing laws.

## Main declarations

* `DoubleOperatorIntegral.HilbertSchmidtSpace`, `DoubleOperatorIntegral.HilbertSchmidtSpace.op`,
  `DoubleOperatorIntegral.HilbertSchmidtSpace.opCLM`,
  `DoubleOperatorIntegral.HilbertSchmidtSpace.adjoint`: the Hilbert–Schmidt Hilbert space.
* `DoubleOperatorIntegral.leftSchattenPVM`, `DoubleOperatorIntegral.rightSchattenPVM`,
  `DoubleOperatorIntegral.schattenProdPVM`: commuting left/right spectral measures and joint
  product PVM on `HilbertSchmidtSpace H`.
* `DoubleOperatorIntegral.doubleOpIntegralHS`,
  `DoubleOperatorIntegral.doubleOpIntegralHS_adjoint_op`,
  `DoubleOperatorIntegral.operatorTrace_doubleOpIntegralHS_comp`: the `S₂` double operator
  integral, adjoint law, and trace pairing symmetry.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology InnerProductSpace
open scoped InnerProductSpace ENNReal lp

namespace DoubleOperatorIntegral

/-! ## Hilbert–Schmidt Hilbert space and commuting multiplication PVMs -/
section HilbertSchmidtSpace
/-- The **Hilbert–Schmidt Hilbert space** on a complex Hilbert space `H`: a 1-field wrapper around
`((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge H H).Carrier` carrying the complete
inner product `⟪Q, R⟫_ℂ = Q.op.hilbertSchmidtInner R.op`. -/
@[ext] structure HilbertSchmidtSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- Underlying carrier element in the Hilbert–Schmidt operator ideal. -/
  toCarrier : ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge H H).Carrier
namespace HilbertSchmidtSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Underlying continuous linear endomorphism of an element of `HilbertSchmidtSpace H`. -/
def op (Q : HilbertSchmidtSpace H) : H →L[ℂ] H := Q.toCarrier.toContinuousLinearMap

/-- Definitional expansion of `HilbertSchmidtSpace.op`. -/
theorem op_def (Q : HilbertSchmidtSpace H) : Q.op = Q.toCarrier.toContinuousLinearMap := by rfl

/-- Injectivity of `HilbertSchmidtSpace.toCarrier`. -/
theorem toCarrier_injective : Function.Injective (toCarrier : HilbertSchmidtSpace H →
    ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge H H).Carrier) :=
  fun _ _ ↦ HilbertSchmidtSpace.ext

/-- Two elements of `HilbertSchmidtSpace H` are equal when their underlying operators agree. -/
theorem ext_op {Q R : HilbertSchmidtSpace H} (h : Q.op = R.op) : Q = R :=
  HilbertSchmidtSpace.ext (TauCeti.OperatorGauge.Carrier.ext (by rwa [← op_def, ← op_def]))

/-- Underlying-operator equality iff carrier equality on `HilbertSchmidtSpace H`. -/
@[simp] theorem op_inj {Q R : HilbertSchmidtSpace H} : Q.op = R.op ↔ Q = R := ⟨ext_op, congrArg op⟩

/-- Every element of `HilbertSchmidtSpace H` has a Hilbert–Schmidt underlying operator. -/
theorem isHilbertSchmidt_op (Q : HilbertSchmidtSpace H) : Q.op.IsHilbertSchmidt := by
  rw [Q.op.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top
    (exists_hilbertBasis ℂ H).choose_spec.choose,
    ← TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff, op_def]
  exact Q.toCarrier.mem_finiteSubmodule

/-- Bundle a Hilbert–Schmidt operator `T : H →L[ℂ] H` into `HilbertSchmidtSpace H`. -/
def ofOp (T : H →L[ℂ] H) (hT : T.IsHilbertSchmidt) : HilbertSchmidtSpace H :=
  ⟨⟨T, (TauCeti.OperatorIdealFamily.mem_finiteSubmodule_hilbertSchmidt_iff T
    (exists_hilbertBasis ℂ H).choose_spec.choose).2 (hT.hilbertSchmidtEnergy_ne_top _)⟩⟩

/-- Underlying operator of `ofOp T hT`. -/
@[simp] theorem op_ofOp (T : H →L[ℂ] H) (hT : T.IsHilbertSchmidt) : (ofOp T hT).op = T := by
  rw [op_def]; rfl

/-- Re-bundling `Q.op` recovers `Q`. -/
@[simp] theorem ofOp_op (Q : HilbertSchmidtSpace H)
    (hQ : Q.op.IsHilbertSchmidt := Q.isHilbertSchmidt_op) : ofOp Q.op hQ = Q :=
  ext_op (op_ofOp Q.op hQ)

/-- Zero element of `HilbertSchmidtSpace H`. -/
instance instZero : Zero (HilbertSchmidtSpace H) := ⟨⟨0⟩⟩

/-- Addition on `HilbertSchmidtSpace H`. -/
instance instAdd : Add (HilbertSchmidtSpace H) := ⟨fun Q R ↦ ⟨Q.toCarrier + R.toCarrier⟩⟩

/-- Negation on `HilbertSchmidtSpace H`. -/
instance instNeg : Neg (HilbertSchmidtSpace H) := ⟨fun Q ↦ ⟨-Q.toCarrier⟩⟩

/-- Subtraction on `HilbertSchmidtSpace H`. -/
instance instSub : Sub (HilbertSchmidtSpace H) := ⟨fun Q R ↦ ⟨Q.toCarrier - R.toCarrier⟩⟩

/-- Scalar multiplication on `HilbertSchmidtSpace H`. -/
instance instSMul {R : Type*} [SMul R ℂ] [SMul R (H →L[ℂ] H)]
    [IsScalarTower R ℂ (H →L[ℂ] H)] : SMul R (HilbertSchmidtSpace H) :=
  ⟨fun c Q ↦ ⟨c • Q.toCarrier⟩⟩

@[simp] theorem toCarrier_zero : (0 : HilbertSchmidtSpace H).toCarrier = 0 := rfl

@[simp] theorem toCarrier_add (Q R : HilbertSchmidtSpace H) :
    (Q + R).toCarrier = Q.toCarrier + R.toCarrier := rfl

@[simp] theorem toCarrier_neg (Q : HilbertSchmidtSpace H) : (-Q).toCarrier = -Q.toCarrier := rfl

@[simp] theorem toCarrier_sub (Q R : HilbertSchmidtSpace H) :
    (Q - R).toCarrier = Q.toCarrier - R.toCarrier := rfl

@[simp] theorem toCarrier_smul {R : Type*} [SMul R ℂ] [SMul R (H →L[ℂ] H)]
    [IsScalarTower R ℂ (H →L[ℂ] H)] (c : R) (Q : HilbertSchmidtSpace H) :
    (c • Q).toCarrier = c • Q.toCarrier := rfl

/-- Additive commutative group structure on `HilbertSchmidtSpace H`. -/
instance instAddCommGroup : AddCommGroup (HilbertSchmidtSpace H) :=
  toCarrier_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Module structure over `ℂ` on `HilbertSchmidtSpace H`. -/
instance instModule : Module ℂ (HilbertSchmidtSpace H) := toCarrier_injective.module ℂ
  { toFun := toCarrier, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

@[simp] theorem op_zero : (0 : HilbertSchmidtSpace H).op = 0 := by
  rw [op_def, toCarrier_zero, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_zero]

@[simp] theorem op_add (Q R : HilbertSchmidtSpace H) : (Q + R).op = Q.op + R.op := by
  simp only [op_def, toCarrier_add, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add]

@[simp] theorem op_neg (Q : HilbertSchmidtSpace H) : (-Q).op = -Q.op := by
  simp only [op_def, toCarrier_neg, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_neg]

@[simp] theorem op_sub (Q R : HilbertSchmidtSpace H) : (Q - R).op = Q.op - R.op := by
  simp only [op_def, toCarrier_sub, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub]

@[simp] theorem op_smul {R : Type*} [SMul R ℂ] [SMul R (H →L[ℂ] H)]
    [IsScalarTower R ℂ (H →L[ℂ] H)] (c : R) (Q : HilbertSchmidtSpace H) :
    (c • Q).op = c • Q.op := by
  simp only [op_def, toCarrier_smul, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul]

/-- Additive group norm on `HilbertSchmidtSpace H` pulled back from `toCarrier`. -/
def addGroupNormHS : AddGroupNorm (HilbertSchmidtSpace H) where
  toFun Q := ‖Q.toCarrier‖; map_zero' := by simp
  add_le' Q R := norm_add_le Q.toCarrier R.toCarrier; neg' Q := norm_neg Q.toCarrier
  eq_zero_of_map_eq_zero' Q hQ := HilbertSchmidtSpace.ext (norm_eq_zero.mp hQ)

/-- Normed additive group structure on `HilbertSchmidtSpace H`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (HilbertSchmidtSpace H) :=
  addGroupNormHS.toNormedAddCommGroup

/-- Norm of `Q : HilbertSchmidtSpace H` equals `‖Q.toCarrier‖`. -/
theorem norm_eq_norm_toCarrier (Q : HilbertSchmidtSpace H) : ‖Q‖ = ‖Q.toCarrier‖ := by rfl

/-- Norm of `Q : HilbertSchmidtSpace H` equals `Q.op.hilbertSchmidtNorm`. -/
theorem norm_eq_hilbertSchmidtNorm (Q : HilbertSchmidtSpace H) : ‖Q‖ = Q.op.hilbertSchmidtNorm := by
  rw [norm_eq_norm_toCarrier, TauCeti.OperatorGauge.Carrier.norm_def,
    TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.toReal_gauge_hilbertSchmidt, ← op_def]

/-- Complex normed space structure on `HilbertSchmidtSpace H`. -/
instance instNormedSpace : NormedSpace ℂ (HilbertSchmidtSpace H) where
  norm_smul_le c Q := by simp only [norm_eq_norm_toCarrier, toCarrier_smul, norm_smul, le_rfl]

/-- Linear isometry equivalence with the `TauCeti` Hilbert–Schmidt carrier. -/
def carrierEquiv : HilbertSchmidtSpace H ≃ₗᵢ[ℂ]
    ((TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).operatorGauge H H).Carrier where
  toFun := toCarrier; invFun C := ⟨C⟩; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl; norm_map' Q := (norm_eq_norm_toCarrier Q).symm

/-- Completeness of `HilbertSchmidtSpace H`. -/
instance instCompleteSpace : CompleteSpace (HilbertSchmidtSpace H) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨C, hC⟩ := cauchySeq_tendsto_of_complete
    ((carrierEquiv (H := H)).isometry.uniformContinuous.comp_cauchySeq hu)
  exact ⟨carrierEquiv.symm C, by
    simpa [Function.comp_def] using (carrierEquiv.symm.continuous.tendsto C).comp hC⟩

/-- The operator norm of `Q.op` is bounded by `‖Q‖`. -/
theorem norm_op_le (Q : HilbertSchmidtSpace H) : ‖Q.op‖ ≤ ‖Q‖ :=
  TauCeti.OperatorGauge.Carrier.norm_toContinuousLinearMap_le Q.toCarrier

/-- Contractive continuous linear inclusion `HilbertSchmidtSpace H →L[ℂ] (H →L[ℂ] H)`. -/
def opCLM : HilbertSchmidtSpace H →L[ℂ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous { toFun := op, map_add' := op_add, map_smul' := op_smul } 1
    fun Q ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using Q.norm_op_le

@[simp] theorem opCLM_apply (Q : HilbertSchmidtSpace H) : opCLM Q = Q.op := by rfl

/-- Sesquilinear inner product on `HilbertSchmidtSpace H` given by `hilbertSchmidtInner`. -/
instance instInner : Inner ℂ (HilbertSchmidtSpace H) :=
  ⟨fun Q R ↦ PaperLib.ContinuousLinearMap.hilbertSchmidtInner Q.op R.op⟩

/-- Definitional expansion of the inner product on `HilbertSchmidtSpace H`. -/
theorem inner_def (Q R : HilbertSchmidtSpace H) :
    ⟪Q, R⟫_ℂ = PaperLib.ContinuousLinearMap.hilbertSchmidtInner Q.op R.op := rfl

/-- Complex polarization formula for the inner product on `HilbertSchmidtSpace H`. -/
theorem four_mul_inner (Q R : HilbertSchmidtSpace H) :
    4 * ⟪Q, R⟫_ℂ = (‖R + Q‖ : ℂ) ^ 2 - (‖R - Q‖ : ℂ) ^ 2 -
      Complex.I * (‖R - Complex.I • Q‖ : ℂ) ^ 2 + Complex.I * (‖R + Complex.I • Q‖ : ℂ) ^ 2 := by
  simp only [inner_def, norm_eq_hilbertSchmidtNorm, op_add, op_sub, op_smul]
  exact ContinuousLinearMap.four_mul_hilbertSchmidtInner Q.isHilbertSchmidt_op
    R.isHilbertSchmidt_op

/-- Inner product space structure on `HilbertSchmidtSpace H`. -/
instance instInnerProductSpace : InnerProductSpace ℂ (HilbertSchmidtSpace H) where
  norm_sq_eq_re_inner Q := by
    rw [inner_def,
      PaperLib.ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm,
      norm_eq_hilbertSchmidtNorm]; simp [sq]
  conj_inner_symm Q R := ContinuousLinearMap.hilbertSchmidtInner_conj_symm Q.op R.op
  add_left Q₁ Q₂ R := by
    simpa only [inner_def, op_add] using
      PaperLib.ContinuousLinearMap.hilbertSchmidtInner_add_left
        Q₁.isHilbertSchmidt_op Q₂.isHilbertSchmidt_op R.isHilbertSchmidt_op
  smul_left Q R c := by
    simpa only [inner_def, op_smul] using
      PaperLib.ContinuousLinearMap.hilbertSchmidtInner_smul_left c Q.op R.op

/-- Hilbert-space adjoint endomorphism on `HilbertSchmidtSpace H`. -/
def adjoint (Q : HilbertSchmidtSpace H) : HilbertSchmidtSpace H :=
  ofOp (ContinuousLinearMap.adjoint Q.op) Q.isHilbertSchmidt_op.adjoint

@[simp] theorem op_adjoint (Q : HilbertSchmidtSpace H) :
    Q.adjoint.op = ContinuousLinearMap.adjoint Q.op :=
  op_ofOp (ContinuousLinearMap.adjoint Q.op) Q.isHilbertSchmidt_op.adjoint

@[simp] theorem adjoint_adjoint (Q : HilbertSchmidtSpace H) : Q.adjoint.adjoint = Q :=
  ext_op (by simp [ContinuousLinearMap.adjoint_adjoint])

@[simp] theorem norm_adjoint (Q : HilbertSchmidtSpace H) : ‖Q.adjoint‖ = ‖Q‖ := by
  simp [norm_eq_hilbertSchmidtNorm, ContinuousLinearMap.hilbertSchmidtNorm_adjoint]

/-- Operator trace `(M.op ∘L R.op).operatorTrace` equals `⟪R.adjoint, M⟫_ℂ`. -/
theorem operatorTrace_comp_eq_inner_adjoint_left (M R : HilbertSchmidtSpace H) :
    (M.op ∘L R.op).operatorTrace = ⟪R.adjoint, M⟫_ℂ := by
  rw [M.isHilbertSchmidt_op.operatorTrace_comp_comm R.isHilbertSchmidt_op, inner_def, op_adjoint,
    ← ContinuousLinearMap.operatorTrace_adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

/-- Operator trace `(Q.op ∘L N.op).operatorTrace` equals `⟪Q.adjoint, N⟫_ℂ`. -/
theorem operatorTrace_comp_eq_inner_adjoint_right (Q N : HilbertSchmidtSpace H) :
    (Q.op ∘L N.op).operatorTrace = ⟪Q.adjoint, N⟫_ℂ := by
  rw [inner_def, op_adjoint, ← ContinuousLinearMap.operatorTrace_adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]
end HilbertSchmidtSpace
end HilbertSchmidtSpace
section SchattenPVM
variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private lemma mulHS_norm_le_aux (Q : HilbertSchmidtSpace H) (T : H →L[ℂ] H)
    (hT : T.IsHilbertSchmidt) (c : ℝ)
    (hgauge : (TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).gauge T ≤ ‖c‖ₑ *
      (TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).gauge Q.op) :
    ‖HilbertSchmidtSpace.ofOp T hT‖ ≤ ‖c‖ * ‖Q‖ := by
  have hne : (TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).gauge Q.op ≠ ∞ := by
    rw [HilbertSchmidtSpace.op_def, ← TauCeti.OperatorIdealFamily.operatorGauge_apply]
    exact Q.toCarrier.gauge_lt_top.ne
  simpa only [ENNReal.toReal_mul, toReal_eNorm,
    TauCeti.OperatorIdealFamily.toReal_gauge_hilbertSchmidt,
    HilbertSchmidtSpace.norm_eq_hilbertSchmidtNorm, HilbertSchmidtSpace.op_ofOp] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top hne) hgauge

/-- Continuous linear map on `HilbertSchmidtSpace H` induced by left composition `Q ↦ L ∘L Q`. -/
def leftMulHS (L : H →L[ℂ] H) : HilbertSchmidtSpace H →L[ℂ] HilbertSchmidtSpace H :=
  LinearMap.mkContinuous
    { toFun := fun Q ↦ HilbertSchmidtSpace.ofOp (L ∘L Q.op) (Q.isHilbertSchmidt_op.comp_left L)
      map_add' := fun _ _ ↦ HilbertSchmidtSpace.ext_op (by simp [ContinuousLinearMap.comp_add])
      map_smul' := fun _ _ ↦ HilbertSchmidtSpace.ext_op (by simp) } ‖L‖ fun Q ↦ by
    simpa [norm_norm] using mulHS_norm_le_aux Q _ (Q.isHilbertSchmidt_op.comp_left L) ‖L‖
      (by simpa [eNorm_norm] using
        (TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).gauge_comp_left_le L Q.op)

@[simp] theorem leftMulHS_op (L : H →L[ℂ] H) (Q : HilbertSchmidtSpace H) :
    (leftMulHS L Q).op = L ∘L Q.op :=
  HilbertSchmidtSpace.op_ofOp (L ∘L Q.op) (Q.isHilbertSchmidt_op.comp_left L)

/-- Continuous linear map on `HilbertSchmidtSpace H` induced by right composition `Q ↦ Q ∘L R`. -/
def rightMulHS (R : H →L[ℂ] H) : HilbertSchmidtSpace H →L[ℂ] HilbertSchmidtSpace H :=
  LinearMap.mkContinuous
    { toFun := fun Q ↦ HilbertSchmidtSpace.ofOp (Q.op ∘L R) (Q.isHilbertSchmidt_op.comp_right R)
      map_add' := fun _ _ ↦ HilbertSchmidtSpace.ext_op (by simp [ContinuousLinearMap.add_comp])
      map_smul' := fun _ _ ↦ HilbertSchmidtSpace.ext_op (by simp) } ‖R‖ fun Q ↦ by
    simpa [norm_norm] using mulHS_norm_le_aux Q _ (Q.isHilbertSchmidt_op.comp_right R) ‖R‖
      (by simpa [eNorm_norm, mul_comm] using
        (TauCeti.OperatorIdealFamily.hilbertSchmidt ℂ).gauge_comp_right_le Q.op R)

@[simp] theorem rightMulHS_op (R : H →L[ℂ] H) (Q : HilbertSchmidtSpace H) :
    (rightMulHS R Q).op = Q.op ∘L R :=
  HilbertSchmidtSpace.op_ofOp (Q.op ∘L R) (Q.isHilbertSchmidt_op.comp_right R)

private lemma sum_diag_toReal_eq {Z : Type*} [MeasurableSpace Z] (E : TauCeti.ProjValMeasure Z H)
    {T : H →L[ℂ] H} (hT : T.IsHilbertSchmidt) {S : Set Z} (hS : MeasurableSet S) :
    (((Measure.sum fun i ↦
        E.diag (T ((exists_hilbertBasis ℂ H).choose_spec.choose i))) S).toReal : ℂ) =
      ∑' i, (((E.diag (T ((exists_hilbertBasis ℂ H).choose_spec.choose i))) S).toReal : ℂ) := by
  have hfin : (∑' i, E.diag (T ((exists_hilbertBasis ℂ H).choose_spec.choose i)) Set.univ) ≠ ∞ :=
    by simp_rw [E.diag_univ, ← ContinuousLinearMap.hilbertSchmidtEnergy_def]
       exact hT.hilbertSchmidtEnergy_ne_top _
  rw [Measure.sum_apply _ hS, ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _]
  exact Complex.ofRealCLM.map_tsum (ENNReal.summable_toReal
    (ne_top_of_le_ne_top hfin (by gcongr with i; exact Set.subset_univ S)))

private lemma sum_diag_lt_top {Z : Type*} [MeasurableSpace Z] (E : TauCeti.ProjValMeasure Z H)
    {T : H →L[ℂ] H} (hT : T.IsHilbertSchmidt) :
    IsFiniteMeasure (Measure.sum fun i ↦
      E.diag (T ((exists_hilbertBasis ℂ H).choose_spec.choose i))) := by
  rw [isFiniteMeasure_iff, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [E.diag_univ, ← ContinuousLinearMap.hilbertSchmidtEnergy_def]
  exact (hT.hilbertSchmidtEnergy_ne_top _).lt_top

/-- Left multiplication projection-valued measure `A ↦ (Q ↦ E₁.proj A hA ∘L Q)` on
`HilbertSchmidtSpace H`. -/
def leftSchattenPVM (E₁ : TauCeti.ProjValMeasure X H) :
    TauCeti.ProjValMeasure X (HilbertSchmidtSpace H) where
  proj A hA := leftMulHS (E₁.proj A hA)
  diag Q := Measure.sum fun i ↦ E₁.diag (Q.op ((exists_hilbertBasis ℂ H).choose_spec.choose i))
  diag_finite Q := sum_diag_lt_top E₁ Q.isHilbertSchmidt_op
  inner_proj A hA Q := by
    rw [sum_diag_toReal_eq E₁ Q.isHilbertSchmidt_op hA, HilbertSchmidtSpace.inner_def,
      leftMulHS_op, PaperLib.ContinuousLinearMap.hilbertSchmidtInner_def]
    exact tsum_congr fun i ↦ E₁.inner_proj A hA _
  proj_univ := by ext Q : 1; apply HilbertSchmidtSpace.ext_op; simp
  proj_inter A₁ A₂ hA₁ hA₂ := by
    ext Q : 1; apply HilbertSchmidtSpace.ext_op
    rw [mul_apply_eq_comp, leftMulHS_op, leftMulHS_op, leftMulHS_op]
    change (E₁.proj A₁ hA₁ * E₁.proj A₂ hA₂) ∘L Q.op = E₁.proj (A₁ ∩ A₂) (hA₁.inter hA₂) ∘L Q.op
    rw [E₁.proj_inter A₁ A₂ hA₁ hA₂]

@[simp] theorem leftSchattenPVM_proj_op (E₁ : TauCeti.ProjValMeasure X H) {A : Set X}
    (hA : MeasurableSet A) (Q : HilbertSchmidtSpace H) :
    ((leftSchattenPVM E₁).proj A hA Q).op = E₁.proj A hA ∘L Q.op := leftMulHS_op _ _

/-- Right multiplication projection-valued measure `B ↦ (Q ↦ Q ∘L E₂.proj B hB)` on
`HilbertSchmidtSpace H`. -/
def rightSchattenPVM (E₂ : TauCeti.ProjValMeasure Y H) :
    TauCeti.ProjValMeasure Y (HilbertSchmidtSpace H) where
  proj B hB := rightMulHS (E₂.proj B hB)
  diag Q := Measure.sum fun i ↦
    E₂.diag (ContinuousLinearMap.adjoint Q.op ((exists_hilbertBasis ℂ H).choose_spec.choose i))
  diag_finite Q := sum_diag_lt_top E₂ Q.isHilbertSchmidt_op.adjoint
  inner_proj B hB Q := by
    let Qs := ContinuousLinearMap.adjoint Q.op
    have hadj : E₂.proj B hB ∘L Qs = ContinuousLinearMap.adjoint (Q.op ∘L E₂.proj B hB) := by
      rw [ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.isSelfAdjoint_iff'.mp (E₂.isSelfAdjoint_proj B hB)]
    have htsum : (∑' i, ((E₂.diag (Qs ((exists_hilbertBasis ℂ H).choose_spec.choose i))
        B).toReal : ℂ)) =
        PaperLib.ContinuousLinearMap.hilbertSchmidtInner (E₂.proj B hB ∘L Qs) Qs := by
      rw [PaperLib.ContinuousLinearMap.hilbertSchmidtInner_def]
      exact tsum_congr fun i ↦ (E₂.inner_proj_apply_left B hB _).symm
    rw [sum_diag_toReal_eq E₂ Q.isHilbertSchmidt_op.adjoint hB, htsum, hadj,
      ← ContinuousLinearMap.operatorTrace_adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      (Q.isHilbertSchmidt_op.comp_right (E₂.proj B hB)).operatorTrace_comp_comm
        Q.isHilbertSchmidt_op.adjoint, ContinuousLinearMap.operatorTrace_adjoint_comp,
      HilbertSchmidtSpace.inner_def, rightMulHS_op]
  proj_univ := by ext Q : 1; apply HilbertSchmidtSpace.ext_op; simp
  proj_inter B₁ B₂ hB₁ hB₂ := by
    ext Q : 1; apply HilbertSchmidtSpace.ext_op
    rw [mul_apply_eq_comp, rightMulHS_op, rightMulHS_op, rightMulHS_op]
    change Q.op ∘L (E₂.proj B₂ hB₂ * E₂.proj B₁ hB₁) = Q.op ∘L E₂.proj (B₁ ∩ B₂) (hB₁.inter hB₂)
    rw [E₂.proj_mul_comm B₂ B₁ hB₂ hB₁, E₂.proj_inter B₁ B₂ hB₁ hB₂]

@[simp] theorem rightSchattenPVM_proj_op (E₂ : TauCeti.ProjValMeasure Y H) {B : Set Y}
    (hB : MeasurableSet B) (Q : HilbertSchmidtSpace H) :
    ((rightSchattenPVM E₂).proj B hB Q).op = Q.op ∘L E₂.proj B hB := rightMulHS_op _ _

private lemma schatten_integral_op_aux {Z : Type*} [MeasurableSpace Z]
    (E : TauCeti.ProjValMeasure Z H) (P : TauCeti.ProjValMeasure Z (HilbertSchmidtSpace H))
    (Q : HilbertSchmidtSpace H) (M : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H))
    (hproj : ∀ (S : Set Z) (hS : MeasurableSet S), (P.proj S hS Q).op = M (E.proj S hS))
    (f : TauCeti.BoundedBorelFunction Z) : (P.integral f Q).op = M (E.integral f) := by
  induction f using TauCeti.BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on with
  | hp =>
    exact isClosed_eq (HilbertSchmidtSpace.opCLM.continuous.comp
      ((ContinuousLinearMap.apply ℂ _ Q).continuous.comp P.continuous_integral))
      (M.continuous.comp E.continuous_integral)
  | ih s =>
    rw [P.integral_ofSimpleFunc s, E.integral_ofSimpleFunc s, sum_apply, map_sum,
      ← HilbertSchmidtSpace.opCLM_apply, map_sum HilbertSchmidtSpace.opCLM]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [HilbertSchmidtSpace.opCLM_apply, smul_apply, HilbertSchmidtSpace.op_smul, map_smul,
      hproj _ (s.measurableSet_fiber c)]

@[simp] theorem leftSchattenPVM_integral_op (E₁ : TauCeti.ProjValMeasure X H)
    (f : TauCeti.BoundedBorelFunction X) (Q : HilbertSchmidtSpace H) :
    ((leftSchattenPVM E₁).integral f Q).op = E₁.integral f ∘L Q.op :=
  schatten_integral_op_aux E₁ (leftSchattenPVM E₁) Q ((ContinuousLinearMap.compL ℂ H H H).flip Q.op)
    (fun _ hS ↦ leftSchattenPVM_proj_op E₁ hS Q) f

@[simp] theorem rightSchattenPVM_integral_op (E₂ : TauCeti.ProjValMeasure Y H)
    (g : TauCeti.BoundedBorelFunction Y) (Q : HilbertSchmidtSpace H) :
    ((rightSchattenPVM E₂).integral g Q).op = Q.op ∘L E₂.integral g :=
  schatten_integral_op_aux E₂ (rightSchattenPVM E₂) Q (ContinuousLinearMap.compL ℂ H H H Q.op)
    (fun _ hS ↦ rightSchattenPVM_proj_op E₂ hS Q) g

/-- `leftSchattenPVM E₁` and `rightSchattenPVM E₂` commute on `HilbertSchmidtSpace H`. -/
theorem leftSchattenPVM_comm_rightSchattenPVM (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) (A : Set X) (hA : MeasurableSet A)
    (B : Set Y) (hB : MeasurableSet B) :
    Commute ((leftSchattenPVM E₁).proj A hA) ((rightSchattenPVM E₂).proj B hB) := by
  ext Q : 1; apply HilbertSchmidtSpace.ext_op
  simp [mul_apply_eq_comp, ContinuousLinearMap.comp_assoc]

/-- Joint product projection-valued measure on `X × Y` acting on `HilbertSchmidtSpace H`. -/
def schattenProdPVM [StandardBorelSpace X] [StandardBorelSpace Y]
    (E₁ : TauCeti.ProjValMeasure X H) (E₂ : TauCeti.ProjValMeasure Y H) :
    TauCeti.ProjValMeasure (X × Y) (HilbertSchmidtSpace H) :=
  TauCeti.ProjValMeasure.prodPVM (leftSchattenPVM E₁) (rightSchattenPVM E₂)
    (leftSchattenPVM_comm_rightSchattenPVM E₁ E₂)

/-- Definitional expansion of `schattenProdPVM`. -/
theorem schattenProdPVM_def [StandardBorelSpace X] [StandardBorelSpace Y]
    (E₁ : TauCeti.ProjValMeasure X H) (E₂ : TauCeti.ProjValMeasure Y H) :
    schattenProdPVM E₁ E₂ = TauCeti.ProjValMeasure.prodPVM (leftSchattenPVM E₁)
      (rightSchattenPVM E₂) (leftSchattenPVM_comm_rightSchattenPVM E₁ E₂) := by rfl

@[simp] theorem schattenProdPVM_proj_prod_op [StandardBorelSpace X] [StandardBorelSpace Y]
    (E₁ : TauCeti.ProjValMeasure X H) (E₂ : TauCeti.ProjValMeasure Y H)
    {A : Set X} (hA : MeasurableSet A) {B : Set Y} (hB : MeasurableSet B)
    (Q : HilbertSchmidtSpace H) :
    ((schattenProdPVM E₁ E₂).proj (A ×ˢ B) (hA.prod hB) Q).op =
      E₁.proj A hA ∘L Q.op ∘L E₂.proj B hB := by
  rw [schattenProdPVM_def, TauCeti.ProjValMeasure.prodPVM_proj_prod _ _ _ hA hB,
    mul_apply_eq_comp, leftSchattenPVM_proj_op, rightSchattenPVM_proj_op]
end SchattenPVM
section SwapAndDCT
variable {Z K X Y : Type*} [MeasurableSpace Z] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [MeasurableSpace X] [MeasurableSpace Y]
/-- **Pointwise-bounded dominated convergence for projection-valued integrals.** -/
theorem tendsto_integral_apply_of_dominated_convergence (E : TauCeti.ProjValMeasure Z K)
    {Φ : ℕ → TauCeti.BoundedBorelFunction Z} {Ψ : TauCeti.BoundedBorelFunction Z} {M : ℝ}
    (hbound : ∀ n z, ‖Φ n z‖ ≤ M) (hlim : ∀ z, Tendsto (fun n ↦ Φ n z) atTop (𝓝 (Ψ z)))
    (ξ : K) : Tendsto (fun n ↦ E.integral (Φ n) ξ) atTop (𝓝 (E.integral Ψ ξ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n ↦ ‖E.integral (Φ n) ξ - E.integral Ψ ξ‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [← sub_apply, ← map_sub, E.norm_sq_integral_apply,
      TauCeti.BoundedBorelFunction.sub_apply]
    simpa [integral_zero] using tendsto_integral_of_dominated_convergence
      (f := fun _ ↦ (0 : ℝ)) (μ := E.diag ξ) (fun _ ↦ (max M 0 + ‖Ψ‖) ^ 2)
      (fun n ↦ (((Φ n).measurable.sub Ψ.measurable).norm.pow_const 2).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
          (add_le_add ((hbound n z).trans (le_max_left M 0)) (Ψ.norm_coe_le_norm z))) 2)
      (Eventually.of_forall fun z ↦ by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (hlim z)).pow 2)
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

/-- Coordinate-swapped bounded Borel symbol `(y, x) ↦ Φ (x, y)` on `Y × X`. -/
def swapSymbol (Φ : TauCeti.BoundedBorelFunction (X × Y)) :
    TauCeti.BoundedBorelFunction (Y × X) :=
  TauCeti.BoundedBorelFunction.compStarAlgHom' Prod.swap measurable_swap Φ

/-- Definitional expansion of `swapSymbol`. -/
theorem swapSymbol_def (Φ : TauCeti.BoundedBorelFunction (X × Y)) :
    swapSymbol Φ = TauCeti.BoundedBorelFunction.compStarAlgHom' Prod.swap measurable_swap Φ := by
  rfl

@[simp] theorem swapSymbol_apply (Φ : TauCeti.BoundedBorelFunction (X × Y)) (p : Y × X) :
    swapSymbol Φ p = Φ p.swap := TauCeti.BoundedBorelFunction.compStarAlgHom'_apply _ _ Φ p

@[simp] theorem swapSymbol_swapSymbol (Φ : TauCeti.BoundedBorelFunction (X × Y)) :
    swapSymbol (swapSymbol Φ) = Φ := by ext ⟨x, y⟩; simp

private theorem continuous_swapSymbol :
    Continuous (swapSymbol : TauCeti.BoundedBorelFunction (X × Y) →
      TauCeti.BoundedBorelFunction (Y × X)) := by
  refine continuous_iff_continuousAt.mpr fun Φ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun {Ψ} hΨ ↦ ?_⟩
  rw [dist_eq_norm, show swapSymbol Ψ - swapSymbol Φ = swapSymbol (Ψ - Φ) from by
    simp only [swapSymbol_def, map_sub]]
  exact ((TauCeti.BoundedBorelFunction.norm_le (norm_nonneg (Ψ - Φ))).2 fun p ↦ by
    rw [swapSymbol_apply]; exact (Ψ - Φ).norm_coe_le_norm p.swap).trans_lt (dist_eq_norm Ψ Φ ▸ hΨ)

/-- Bundle a curried bounded Borel kernel `Φ : X → Y → ℂ` as a `BoundedBorelFunction (X × Y)`. -/
def uncurryBoundedBorel (Φ : X → Y → ℂ) (hm : Measurable (Function.uncurry Φ))
    (hb : ∃ B : ℝ, ∀ x y, ‖Φ x y‖ ≤ B) : TauCeti.BoundedBorelFunction (X × Y) :=
  TauCeti.BoundedBorelFunction.ofFunction (Function.uncurry Φ) hm
    ⟨max hb.choose 0, le_max_right _ _, fun p ↦ (hb.choose_spec p.1 p.2).trans (le_max_left _ _)⟩

@[simp] theorem uncurryBoundedBorel_apply (Φ : X → Y → ℂ) (hm : Measurable (Function.uncurry Φ))
    (hb : ∃ B : ℝ, ∀ x y, ‖Φ x y‖ ≤ B) (p : X × Y) :
    uncurryBoundedBorel Φ hm hb p = Φ p.1 p.2 :=
  TauCeti.BoundedBorelFunction.ofFunction_apply _ _ _ p

/-- Induction principle on `BoundedBorelFunction (X × Y)`: a continuous functional vanishing on all
measurable rectangles `A ×ˢ B` and closed under `0`, `+`, `ℂ •`, and countable disjoint unions of
indicators vanishes identically. -/
theorem eq_zero_of_forall_indicator_prod {F : Type*} [AddCommGroup F]
    [TopologicalSpace F] [T2Space F] {D : TauCeti.BoundedBorelFunction (X × Y) → F}
    (hcont : Continuous D) (hzero : D 0 = 0) (hadd : ∀ Φ₁ Φ₂, D (Φ₁ + Φ₂) = D Φ₁ + D Φ₂)
    (hsmul : ∀ (c : ℂ) Φ, D Φ = 0 → D (c • Φ) = 0)
    (hseq : ∀ (k : ℕ → Set (X × Y)) (hk : ∀ j, MeasurableSet (k j)),
      Pairwise (Function.onFun Disjoint k) →
      Tendsto (fun n ↦ ∑ j < n, D (TauCeti.BoundedBorelFunction.indicator (k j) (hk j) 1))
        atTop (𝓝 (D (TauCeti.BoundedBorelFunction.indicator (⋃ j, k j) (.iUnion hk) 1))))
    (hrect : ∀ {A : Set X} (hA : MeasurableSet A) {B : Set Y} (hB : MeasurableSet B),
      D (TauCeti.BoundedBorelFunction.indicator (A ×ˢ B) (hA.prod hB) 1) = 0)
    (Ψ : TauCeti.BoundedBorelFunction (X × Y)) : D Ψ = 0 := by
  have hmeas (S : Set (X × Y)) (hS : MeasurableSet S) :
      D (TauCeti.BoundedBorelFunction.indicator S hS 1) = 0 := by
    refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod
      (C := fun T hT ↦ D (TauCeti.BoundedBorelFunction.indicator T hT 1) = 0)
      (by rw [TauCeti.BoundedBorelFunction.indicator_empty, hzero])
      (by rintro _ ⟨A, hA, B, hB, rfl⟩; exact hrect hA hB) ?_ ?_ S hS
    · intro T hT ih
      have hu := hrect MeasurableSet.univ MeasurableSet.univ
      rw [show TauCeti.BoundedBorelFunction.indicator (Set.univ ×ˢ Set.univ)
          (MeasurableSet.univ.prod MeasurableSet.univ) (1 : TauCeti.BoundedBorelFunction (X × Y)) =
          TauCeti.BoundedBorelFunction.indicator Tᶜ hT.compl 1 +
            TauCeti.BoundedBorelFunction.indicator T hT 1 from by
          ext p; by_cases hp : p ∈ T <;> simp [hp],
        hadd, ih, add_zero] at hu; exact hu
    · exact fun k hk hdisj ih ↦ tendsto_nhds_unique (hseq k hdisj hk)
        (tendsto_const_nhds.congr fun n ↦ (Finset.sum_eq_zero fun j _ ↦ ih j).symm)
  induction Ψ using TauCeti.BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on with
  | hp => exact isClosed_eq hcont continuous_const
  | ih s =>
    induction s using SimpleFunc.induction with
    | @const c S hS =>
      rw [show TauCeti.BoundedBorelFunction.ofSimpleFunc
          (SimpleFunc.piecewise S hS (SimpleFunc.const _ c) (SimpleFunc.const _ 0)) =
          c • TauCeti.BoundedBorelFunction.indicator S hS 1 from by
          ext p; by_cases hm : p ∈ S <;> simp [SimpleFunc.piecewise_apply, hm]]
      exact hsmul c _ (hmeas S hS)
    | @add s₁ s₂ _ ih₁ ih₂ => rw [map_add, hadd, ih₁, ih₂, add_zero]
end SwapAndDCT
section DoubleOpIntegralHS
variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X]
  [StandardBorelSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- The **Birman–Solomyak double operator integral** on `HilbertSchmidtSpace H`. -/
def doubleOpIntegralHS (E₁ : TauCeti.ProjValMeasure X H) (E₂ : TauCeti.ProjValMeasure Y H)
    (Φ : TauCeti.BoundedBorelFunction (X × Y)) :
    HilbertSchmidtSpace H →L[ℂ] HilbertSchmidtSpace H := (schattenProdPVM E₁ E₂).integral Φ

/-- Definitional expansion of `doubleOpIntegralHS`. -/
theorem doubleOpIntegralHS_def (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) (Φ : TauCeti.BoundedBorelFunction (X × Y)) :
    doubleOpIntegralHS E₁ E₂ Φ = (schattenProdPVM E₁ E₂).integral Φ := by rfl

@[simp] theorem doubleOpIntegralHS_zero (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) : doubleOpIntegralHS E₁ E₂ 0 = 0 := map_zero _

@[simp] theorem doubleOpIntegralHS_one (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) :
    doubleOpIntegralHS E₁ E₂ 1 = ContinuousLinearMap.id ℂ (HilbertSchmidtSpace H) := by
  rw [doubleOpIntegralHS_def, map_one]; rfl

/-- Additivity of `doubleOpIntegralHS E₁ E₂` in the symbol. -/
theorem doubleOpIntegralHS_add (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) (Φ Ψ : TauCeti.BoundedBorelFunction (X × Y)) :
    doubleOpIntegralHS E₁ E₂ (Φ + Ψ) =
      doubleOpIntegralHS E₁ E₂ Φ + doubleOpIntegralHS E₁ E₂ Ψ := map_add _ Φ Ψ

/-- Scalar homogeneity of `doubleOpIntegralHS E₁ E₂` in the symbol. -/
theorem doubleOpIntegralHS_smul (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) (c : ℂ) (Φ : TauCeti.BoundedBorelFunction (X × Y)) :
    doubleOpIntegralHS E₁ E₂ (c • Φ) = c • doubleOpIntegralHS E₁ E₂ Φ := map_smul _ c Φ

/-- Multiplicativity of `doubleOpIntegralHS E₁ E₂` in the symbol. -/
theorem doubleOpIntegralHS_mul (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) (Φ Ψ : TauCeti.BoundedBorelFunction (X × Y)) :
    doubleOpIntegralHS E₁ E₂ (Φ * Ψ) =
      doubleOpIntegralHS E₁ E₂ Φ * doubleOpIntegralHS E₁ E₂ Ψ := map_mul _ Φ Ψ

/-- Star preservation of `doubleOpIntegralHS E₁ E₂` on `HilbertSchmidtSpace H`. -/
theorem doubleOpIntegralHS_star (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) (Φ : TauCeti.BoundedBorelFunction (X × Y)) :
    doubleOpIntegralHS E₁ E₂ (star Φ) = star (doubleOpIntegralHS E₁ E₂ Φ) := map_star _ Φ

/-- Continuity of `Φ ↦ doubleOpIntegralHS E₁ E₂ Φ` in the supremum norm. -/
theorem continuous_doubleOpIntegralHS (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) : Continuous (doubleOpIntegralHS E₁ E₂) :=
  (schattenProdPVM E₁ E₂).continuous_integral

/-- The operator norm of `doubleOpIntegralHS E₁ E₂ Φ` on `HilbertSchmidtSpace H`
is at most `‖Φ‖`. -/
theorem norm_doubleOpIntegralHS_le (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) (Φ : TauCeti.BoundedBorelFunction (X × Y)) :
    ‖doubleOpIntegralHS E₁ E₂ Φ‖ ≤ ‖Φ‖ :=
  (schattenProdPVM E₁ E₂).norm_integral_le (norm_nonneg Φ) Φ.norm_coe_le_norm

/-- Hilbert–Schmidt norm bound `‖doubleOpIntegralHS E₁ E₂ Φ Q‖ ≤ ‖Φ‖ * ‖Q‖`. -/
theorem norm_doubleOpIntegralHS_apply_le (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) (Φ : TauCeti.BoundedBorelFunction (X × Y))
    (Q : HilbertSchmidtSpace H) : ‖doubleOpIntegralHS E₁ E₂ Φ Q‖ ≤ ‖Φ‖ * ‖Q‖ :=
  ((doubleOpIntegralHS E₁ E₂ Φ).le_opNorm Q).trans
    (mul_le_mul_of_nonneg_right (norm_doubleOpIntegralHS_le E₁ E₂ Φ) (norm_nonneg Q))

@[simp] theorem doubleOpIntegralHS_indicator_prod_op (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) {A : Set X} (hA : MeasurableSet A)
    {B : Set Y} (hB : MeasurableSet B) (Q : HilbertSchmidtSpace H) :
    (doubleOpIntegralHS E₁ E₂ (TauCeti.BoundedBorelFunction.indicator (A ×ˢ B) (hA.prod hB) 1)
      Q).op = E₁.proj A hA ∘L Q.op ∘L E₂.proj B hB := by
  rw [doubleOpIntegralHS_def, (schattenProdPVM E₁ E₂).integral_indicator (hA.prod hB),
    schattenProdPVM_proj_prod_op]

@[simp] theorem doubleOpIntegralHS_prod_op (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) (f : TauCeti.BoundedBorelFunction X)
    (g : TauCeti.BoundedBorelFunction Y) (Q : HilbertSchmidtSpace H) :
    (doubleOpIntegralHS E₁ E₂ (f.prod g) Q).op = E₁.integral f ∘L Q.op ∘L E₂.integral g := by
  rw [doubleOpIntegralHS_def, schattenProdPVM_def, TauCeti.ProjValMeasure.prodPVM_integral_prod,
    mul_apply_eq_comp, leftSchattenPVM_integral_op, rightSchattenPVM_integral_op]

/-- Pointwise-bounded dominated convergence for `doubleOpIntegralHS E₁ E₂`. -/
theorem tendsto_doubleOpIntegralHS_of_dominated_convergence
    (E₁ : TauCeti.ProjValMeasure X H) (E₂ : TauCeti.ProjValMeasure Y H)
    {Φ : ℕ → TauCeti.BoundedBorelFunction (X × Y)}
    {Ψ : TauCeti.BoundedBorelFunction (X × Y)} {M : ℝ}
    (hbound : ∀ n p, ‖Φ n p‖ ≤ M) (hlim : ∀ p, Tendsto (fun n ↦ Φ n p) atTop (𝓝 (Ψ p)))
    (Q : HilbertSchmidtSpace H) :
    Tendsto (fun n ↦ doubleOpIntegralHS E₁ E₂ (Φ n) Q) atTop
      (𝓝 (doubleOpIntegralHS E₁ E₂ Ψ Q)) :=
  tendsto_integral_apply_of_dominated_convergence (schattenProdPVM E₁ E₂) hbound hlim Q

/-- Continuity of symbol evaluation `Φ ↦ (doubleOpIntegralHS E₁ E₂ Φ Q).op` in `B(H)`. -/
theorem continuous_doubleOpIntegralHS_op (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) (Q : HilbertSchmidtSpace H) :
    Continuous fun Φ : TauCeti.BoundedBorelFunction (X × Y) ↦
      (doubleOpIntegralHS E₁ E₂ Φ Q).op :=
  HilbertSchmidtSpace.opCLM.continuous.comp ((ContinuousLinearMap.apply ℂ _ Q).continuous.comp
    (continuous_doubleOpIntegralHS E₁ E₂))

/-- Countable additivity of `doubleOpIntegralHS` on pairwise disjoint Borel indicator series. -/
theorem tendsto_sum_doubleOpIntegralHS_indicator_op (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) (Q : HilbertSchmidtSpace H) {k : ℕ → Set (X × Y)}
    (hk : ∀ j, MeasurableSet (k j)) (hdisj : Pairwise (Function.onFun Disjoint k)) :
    Tendsto (fun n ↦ ∑ j < n, (doubleOpIntegralHS E₁ E₂
      (TauCeti.BoundedBorelFunction.indicator (k j) (hk j) 1) Q).op) atTop
      (𝓝 (doubleOpIntegralHS E₁ E₂ (TauCeti.BoundedBorelFunction.indicator
        (⋃ j, k j) (.iUnion hk) 1) Q).op) := by
  let P := schattenProdPVM E₁ E₂
  have hP (S : Set (X × Y)) (hS : MeasurableSet S) : (doubleOpIntegralHS E₁ E₂
      (TauCeti.BoundedBorelFunction.indicator S hS 1) Q).op = (P.proj S hS Q).op := by
    rw [doubleOpIntegralHS_def]; exact congrArg (fun x ↦ (x Q).op) (P.integral_indicator hS)
  simp_rw [hP]
  simpa only [Function.comp_def, HilbertSchmidtSpace.opCLM_apply, sum_apply,
    map_sum HilbertSchmidtSpace.opCLM] using (HilbertSchmidtSpace.opCLM.continuous.tendsto _).comp
      (P.tendsto_sum_proj_of_pairwise_disjoint hk hdisj Q)

/-- Pointwise indicator of `1` is self-adjoint under `star`. -/
@[simp] theorem star_indicator_one {Z : Type*} [MeasurableSpace Z] (S : Set Z)
    (hS : MeasurableSet S) :
    star (TauCeti.BoundedBorelFunction.indicator S hS (1 : TauCeti.BoundedBorelFunction Z)) =
      TauCeti.BoundedBorelFunction.indicator S hS 1 := by
  ext z; by_cases hz : z ∈ S <;> simp [hz]

/-- **Adjoint law for `doubleOpIntegralHS`.** -/
theorem doubleOpIntegralHS_adjoint_op (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) (Φ : TauCeti.BoundedBorelFunction (X × Y))
    (Q : HilbertSchmidtSpace H) :
    ContinuousLinearMap.adjoint ((doubleOpIntegralHS E₁ E₂ Φ Q).op) =
      (doubleOpIntegralHS E₂ E₁ (star (swapSymbol Φ)) Q.adjoint).op := by
  rw [← sub_eq_zero]
  have hcont_adj : Continuous (ContinuousLinearMap.adjoint : (H →L[ℂ] H) → (H →L[ℂ] H)) :=
    (ContinuousLinearMap.adjoint : (H →L[ℂ] H) ≃ₗᵢ⋆[ℂ] (H →L[ℂ] H)).continuous
  refine eq_zero_of_forall_indicator_prod
    (D := fun Ψ ↦ ContinuousLinearMap.adjoint ((doubleOpIntegralHS E₁ E₂ Ψ Q).op) -
      (doubleOpIntegralHS E₂ E₁ (star (swapSymbol Ψ)) Q.adjoint).op)
    ((hcont_adj.comp (continuous_doubleOpIntegralHS_op E₁ E₂ Q)).sub
      ((continuous_doubleOpIntegralHS_op E₂ E₁ Q.adjoint).comp
        (continuous_star.comp continuous_swapSymbol)))
    (by rw [swapSymbol_def, map_zero, star_zero]; simp)
    (fun Φ₁ Φ₂ ↦ by
      rw [show star (swapSymbol (Φ₁ + Φ₂)) = star (swapSymbol Φ₁) + star (swapSymbol Φ₂) from by
        ext p; simp, doubleOpIntegralHS_add, doubleOpIntegralHS_add, add_apply, add_apply,
        HilbertSchmidtSpace.op_add, HilbertSchmidtSpace.op_add, map_add, sub_add_sub_comm])
    (fun c Ψ hΨ ↦ by
      rw [show star (swapSymbol (c • Ψ)) = star c • star (swapSymbol Ψ) from by ext p; simp,
        doubleOpIntegralHS_smul, doubleOpIntegralHS_smul, smul_apply, smul_apply,
        HilbertSchmidtSpace.op_smul, HilbertSchmidtSpace.op_smul,
        map_smulₛₗ ContinuousLinearMap.adjoint, ← RCLike.star_def, ← smul_sub, hΨ, smul_zero])
    (fun k hk hdisj ↦ ?_) (fun {A} hA {B} hB ↦ ?_) Φ
  · let P₂ := (schattenProdPVM E₂ E₁).map Prod.swap measurable_swap
    have hsw (S : Set (X × Y)) (hS : MeasurableSet S) :
        (doubleOpIntegralHS E₂ E₁ (star (swapSymbol
          (TauCeti.BoundedBorelFunction.indicator S hS 1))) Q.adjoint).op =
          (P₂.proj S hS Q.adjoint).op := by
      rw [show star (swapSymbol (TauCeti.BoundedBorelFunction.indicator S hS 1)) =
          TauCeti.BoundedBorelFunction.compStarAlgHom' Prod.swap measurable_swap
            (TauCeti.BoundedBorelFunction.indicator S hS 1) from by
          ext p; by_cases hp : p.swap ∈ S <;> simp [hp],
        doubleOpIntegralHS_def, ← TauCeti.ProjValMeasure.integral_map]
      exact congrArg (fun x ↦ (x Q.adjoint).op) (P₂.integral_indicator hS)
    have ht_map : Tendsto (fun n ↦ ∑ j < n, (P₂.proj (k j) (hk j) Q.adjoint).op) atTop
        (𝓝 (P₂.proj (⋃ j, k j) (.iUnion hk) Q.adjoint).op) := by
      simpa only [Function.comp_def, HilbertSchmidtSpace.opCLM_apply, sum_apply,
        map_sum HilbertSchmidtSpace.opCLM] using
        (HilbertSchmidtSpace.opCLM.continuous.tendsto _).comp
          (P₂.tendsto_sum_proj_of_pairwise_disjoint hk hdisj Q.adjoint)
    have ht_left : Tendsto (fun n ↦ ∑ j < n, ContinuousLinearMap.adjoint
        ((doubleOpIntegralHS E₁ E₂ (TauCeti.BoundedBorelFunction.indicator
          (k j) (hk j) 1) Q).op)) atTop
        (𝓝 (ContinuousLinearMap.adjoint ((doubleOpIntegralHS E₁ E₂
          (TauCeti.BoundedBorelFunction.indicator (⋃ j, k j) (.iUnion hk) 1) Q).op))) := by
      simpa only [Function.comp_def, map_sum] using
        hcont_adj.continuousAt.tendsto.comp (tendsto_sum_doubleOpIntegralHS_indicator_op E₁ E₂
          Q hk hdisj)
    rw [hsw]; refine (ht_left.sub ht_map).congr fun n ↦ ?_; simp [Finset.sum_sub_distrib, hsw]
  · rw [show star (swapSymbol (TauCeti.BoundedBorelFunction.indicator (A ×ˢ B) (hA.prod hB) 1)) =
        TauCeti.BoundedBorelFunction.indicator (B ×ˢ A) (hB.prod hA) 1 from by
        ext ⟨y, x⟩; by_cases hp : x ∈ A ∧ y ∈ B <;> simp [hp, and_comm],
      doubleOpIntegralHS_indicator_prod_op E₁ E₂ hA hB,
      doubleOpIntegralHS_indicator_prod_op E₂ E₁ hB hA, HilbertSchmidtSpace.op_adjoint,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (E₁.isSelfAdjoint_proj A hA),
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (E₂.isSelfAdjoint_proj B hB),
      ContinuousLinearMap.comp_assoc, sub_self]

/-- **Trace pairing symmetry for `doubleOpIntegralHS` on `S₂ × S₂`.** -/
theorem operatorTrace_doubleOpIntegralHS_comp (E₁ : TauCeti.ProjValMeasure X H)
    (E₂ : TauCeti.ProjValMeasure Y H) (Φ : TauCeti.BoundedBorelFunction (X × Y))
    (Q R : HilbertSchmidtSpace H) :
    ((doubleOpIntegralHS E₁ E₂ Φ Q).op ∘L R.op).operatorTrace =
      (Q.op ∘L (doubleOpIntegralHS E₂ E₁ (swapSymbol Φ) R).op).operatorTrace := by
  rw [HilbertSchmidtSpace.operatorTrace_comp_eq_inner_adjoint_left,
    HilbertSchmidtSpace.operatorTrace_comp_eq_inner_adjoint_right]
  calc ⟪R.adjoint, doubleOpIntegralHS E₁ E₂ Φ Q⟫_ℂ
      = ⟪doubleOpIntegralHS E₁ E₂ (star Φ) R.adjoint, Q⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left (doubleOpIntegralHS E₁ E₂ Φ) Q R.adjoint,
            ← ContinuousLinearMap.star_eq_adjoint, ← doubleOpIntegralHS_star]
    _ = ⟪(doubleOpIntegralHS E₂ E₁ (swapSymbol Φ) R).adjoint, Q⟫_ℂ := by
          congr 1; apply HilbertSchmidtSpace.ext_op
          rw [HilbertSchmidtSpace.op_adjoint,
            doubleOpIntegralHS_adjoint_op E₂ E₁ (swapSymbol Φ) R, swapSymbol_swapSymbol]
    _ = ⟪Q.adjoint, doubleOpIntegralHS E₂ E₁ (swapSymbol Φ) R⟫_ℂ := by
          let N := doubleOpIntegralHS E₂ E₁ (swapSymbol Φ) R
          rw [← HilbertSchmidtSpace.operatorTrace_comp_eq_inner_adjoint_left Q N,
            ← HilbertSchmidtSpace.operatorTrace_comp_eq_inner_adjoint_right Q N]
end DoubleOpIntegralHS
end DoubleOperatorIntegral
