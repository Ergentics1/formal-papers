module

public import PaperLib.AlgebraicGeometry.LogGeometry.KatoFan
public import Mathlib.Topology.Order.WithTop
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness
public import TauCeti.Geometry.Toric.Analytic.AffinePoint.Basic

import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Geometry.Convex.Cone.FiniteDuality
import TauCeti.Geometry.Convex.Cone.FiniteGeneration
import TauCeti.Geometry.Toric.Algebraic.RationalFunctional

/-!
# Extended Real Topological Monoid and Affine Extended Tropicalizations

This module develops the topological monoid structure on the extended real line
`WithTop ℝ = ℝ ∪ {⊤}` and the affine extended tropicalization `TauCeti.Toric.AffineExtendedTrop S`
of additive commutative monoids and dual semigroups of lattice-rational cones:

1. **Extended real topological monoid (`WithTop ℝ`)**: explicit order-reversing order isomorphisms
   and homeomorphisms `WithTop.realOrderIsoUnitIco`, `WithTop.nonnegRealOrderIsoUnitIcc`, and
   `WithTop.nnrealNegLogOrderIso`, deducing local compactness, non-compactness of `WithTop ℝ`,
   compactness and closedness of `Set.Icc (0 : WithTop ℝ) ⊤`, openness and density of `ℝ` in
   `WithTop ℝ`, and global continuity of `+` (`ContinuousAdd`) and `min`.
2. **Affine extended tropicalizations (`TauCeti.Toric.AffineExtendedTrop`)**: the space
   `AffineExtendedTrop S` of additive monoid homomorphisms `S →+ WithTop ℝ` with its monomial
   evaluation topology, closed embedding into `S → WithTop ℝ`, compactness of
   `AffineExtendedTrop.nonnegLocus`, contravariant functoriality `AffineExtendedTrop.comap`,
   non-compactness of `AffineExtendedTrop ℕ ≃ₜ WithTop ℝ`, closed embedding into
   `Fin r → WithTop ℝ` for finite generating families (yielding second countability, metrizability,
   and local compactness for finitely generated monoids), the continuous Kato support map
   `AffineExtendedTrop.katoSupport`, and closedness of compatibility on submonoid joins.
3. **Dual-semigroup bipolarity and tropical torus action**: `mem_iff_forall_dualSemigroup_nonneg`
   for arbitrary lattice-rational cones `σ`, the tropical torus inclusion `TauCeti.Toric.ofVector`,
   and the continuous additive action of `V` on `AffineExtendedTrop (dualSemigroup hi σ)`.

## Main declarations

- `WithTop.expNeg`, `WithTop.negLog`, `WithTop.nnrealNegLogOrderIso`,
  `WithTop.nnrealNegLogHomeomorph`, `WithTop.realOrderIsoUnitIco`, `WithTop.realHomeomorphUnitIco`,
  `WithTop.nonnegRealOrderIsoUnitIcc`, `WithTop.nonnegRealHomeomorphUnitIcc`,
  `WithTop.instLocallyCompactSpaceReal`, `WithTop.instContinuousAddReal`: order homeomorphisms and
  global continuity of addition on `WithTop ℝ`.
- `TauCeti.Toric.AffineExtendedTrop`, `TauCeti.Toric.AffineExtendedTrop.nonnegLocus`,
  `TauCeti.Toric.AffineExtendedTrop.comap`, `TauCeti.Toric.AffineExtendedTrop.natHomeomorph`,
  `TauCeti.Toric.AffineExtendedTrop.nontrivial_nat`,
  `TauCeti.Toric.AffineExtendedTrop.zero_mem_nonnegLocus_nat`,
  `TauCeti.Toric.AffineExtendedTrop.natHomeomorph_symm_neg_one_notMem_nonnegLocus`,
  `TauCeti.Toric.AffineExtendedTrop.genEmbedding`, `TauCeti.Toric.AffineExtendedTrop.katoSupport`:
  affine extended tropicalization and its topological properties.
- `PaperLib.AlgebraicGeometry.Tropical.IsLatticeRational.mem_iff_forall_dualSemigroup_nonneg`,
  `TauCeti.Toric.ofVector`, `TauCeti.Toric.instAddActionVectorAffineExtendedTrop`,
  `TauCeti.Toric.instContinuousVAddVectorAffineExtendedTrop`: rational cone bipolarity and
  continuous tropical torus action.
-/

@[expose] public section

open Filter Multiplicative Set Topology
open scoped NNReal

namespace WithTop

section ExtendedReal

/-- Negative exponential `WithTop ℝ → ℝ≥0` sending `⊤ ↦ 0` and `(r : ℝ) ↦ Real.exp (-r)`. -/
noncomputable def expNeg : WithTop ℝ → ℝ≥0
  | ⊤ => 0
  | (r : ℝ) => ⟨Real.exp (-r), (Real.exp_pos (-r)).le⟩

/-- Definitional unfolding of `WithTop.expNeg`. -/
theorem expNeg_def (x : WithTop ℝ) :
    expNeg x = match x with | ⊤ => 0 | (r : ℝ) => ⟨Real.exp (-r), (Real.exp_pos (-r)).le⟩ := rfl

/-- `WithTop.expNeg` sends `⊤` to `0`. -/
@[simp, grind =] theorem expNeg_top : expNeg ⊤ = 0 := rfl

/-- `WithTop.expNeg` sends a finite real `r` to `Real.exp (-r)`. -/
@[simp, grind =] theorem expNeg_coe (r : ℝ) :
    expNeg (r : WithTop ℝ) = ⟨Real.exp (-r), (Real.exp_pos (-r)).le⟩ := rfl

/-- Real coercion of `WithTop.expNeg (r : WithTop ℝ)` equals `Real.exp (-r)`. -/
theorem coe_expNeg_coe (r : ℝ) :
    ((expNeg (r : WithTop ℝ) : ℝ≥0) : ℝ) = Real.exp (-r) := rfl

/-- `WithTop.expNeg` sends `0` to `1`. -/
@[simp, grind =] theorem expNeg_zero : expNeg (0 : WithTop ℝ) = 1 := by
  rw [← WithTop.coe_zero, expNeg_coe]; exact Subtype.ext (by simp)

/-- `WithTop.expNeg` converts extended real addition into nonnegative real multiplication. -/
@[simp, grind =] theorem expNeg_add (x y : WithTop ℝ) : expNeg (x + y) = expNeg x * expNeg y := by
  cases x with
  | top => simp
  | coe r =>
    cases y with
    | top => rw [WithTop.add_top, expNeg_top, mul_zero]
    | coe s =>
      rw [← WithTop.coe_add, expNeg_coe, expNeg_coe, expNeg_coe]
      refine Subtype.ext ?_
      change Real.exp (-(r + s)) = Real.exp (-r) * Real.exp (-s)
      rw [neg_add, Real.exp_add]

/-- `WithTop.expNeg x` vanishes if and only if `x = ⊤`. -/
@[simp, grind =] theorem expNeg_eq_zero_iff {x : WithTop ℝ} : expNeg x = 0 ↔ x = ⊤ := by
  cases x with
  | top => simp
  | coe r => exact ⟨fun h ↦ absurd (congrArg Subtype.val h) (Real.exp_pos (-r)).ne',
      fun h ↦ absurd h (WithTop.coe_ne_top (a := r))⟩

/-- Extended negative logarithm `ℝ≥0 → WithTop ℝ` sending `0 ↦ ⊤` and `u > 0 ↦ -Real.log u`. -/
noncomputable def negLog (u : ℝ≥0) : WithTop ℝ :=
  if u = 0 then ⊤ else ((-Real.log (u : ℝ) : ℝ) : WithTop ℝ)

/-- Definitional unfolding of `WithTop.negLog`. -/
theorem negLog_def (u : ℝ≥0) :
    negLog u = if u = 0 then ⊤ else ((-Real.log (u : ℝ) : ℝ) : WithTop ℝ) := rfl

/-- `WithTop.negLog` sends `0` to `⊤`. -/
@[simp, grind =] theorem negLog_zero : negLog 0 = ⊤ := by simp [negLog]

/-- `WithTop.negLog` sends `1` to `0`. -/
@[simp, grind =] theorem negLog_one : negLog 1 = 0 := by simp [negLog]

/-- For `u ≠ 0`, `WithTop.negLog u` equals `((-Real.log (u : ℝ) : ℝ) : WithTop ℝ)`. -/
theorem negLog_of_ne_zero {u : ℝ≥0} (hu : u ≠ 0) :
    negLog u = ((-Real.log (u : ℝ) : ℝ) : WithTop ℝ) := by simp [negLog, hu]

/-- `WithTop.negLog u` equals `⊤` if and only if `u = 0`. -/
@[simp, grind =] theorem negLog_eq_top_iff {u : ℝ≥0} : negLog u = ⊤ ↔ u = 0 := by
  by_cases hu : u = 0 <;> simp [negLog, hu]

/-- `WithTop.negLog` converts multiplication on `ℝ≥0` into extended addition on `WithTop ℝ`. -/
@[simp, grind =] theorem negLog_mul (u v : ℝ≥0) : negLog (u * v) = negLog u + negLog v := by
  by_cases hu : u = 0
  · subst hu; simp
  · by_cases hv : v = 0
    · subst hv; simp
    · rw [negLog_of_ne_zero (mul_ne_zero hu hv), negLog_of_ne_zero hu, negLog_of_ne_zero hv,
        ← WithTop.coe_add, WithTop.coe_inj, NNReal.coe_mul,
        Real.log_mul (NNReal.coe_ne_zero.mpr hu) (NNReal.coe_ne_zero.mpr hv)]
      ring

/-- `WithTop.expNeg` is a left inverse to `WithTop.negLog`. -/
@[simp, grind =] theorem expNeg_negLog (u : ℝ≥0) : expNeg (negLog u) = u := by
  by_cases hu : u = 0
  · subst hu; simp
  · rw [negLog_of_ne_zero hu, expNeg_coe]
    refine Subtype.ext ?_
    change Real.exp (- -Real.log (u : ℝ)) = (u : ℝ)
    rw [neg_neg, Real.exp_log (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu))]

/-- `WithTop.negLog` is a left inverse to `WithTop.expNeg`. -/
@[simp, grind =] theorem negLog_expNeg (x : WithTop ℝ) : negLog (expNeg x) = x := by
  cases x with
  | top => simp
  | coe r =>
    rw [negLog_of_ne_zero (expNeg_eq_zero_iff.not.mpr (WithTop.coe_ne_top (a := r))), expNeg_coe,
      WithTop.coe_inj]
    change -Real.log (Real.exp (-r)) = r; rw [Real.log_exp, neg_neg]

private lemma strictAnti_negLog : StrictAnti negLog := fun u v huv ↦ by
  by_cases hu : u = 0
  · subst hu; rw [negLog_zero, negLog_of_ne_zero huv.ne']; exact WithTop.coe_lt_top _
  · rw [negLog_of_ne_zero hu, negLog_of_ne_zero ((pos_iff_ne_zero.mpr hu).trans huv).ne',
      WithTop.coe_lt_coe, neg_lt_neg_iff]
    exact Real.log_lt_log (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu)) huv

/-- Order isomorphism `ℝ≥0ᵒᵈ ≃o WithTop ℝ` given by `negLog` (`0 ↦ ⊤`, `u > 0 ↦ -log u`) with
inverse `expNeg`. -/
noncomputable def nnrealNegLogOrderIso : ℝ≥0ᵒᵈ ≃o WithTop ℝ where
  toFun u := negLog (OrderDual.ofDual u)
  invFun x := OrderDual.toDual (expNeg x)
  left_inv u := congrArg OrderDual.toDual (expNeg_negLog (OrderDual.ofDual u))
  right_inv := negLog_expNeg
  map_rel_iff' := by exact strictAnti_negLog.le_iff_ge

/-- Forward evaluation of `WithTop.nnrealNegLogOrderIso`. -/
@[simp, grind =] theorem nnrealNegLogOrderIso_apply (u : ℝ≥0ᵒᵈ) :
    nnrealNegLogOrderIso u = negLog (OrderDual.ofDual u) := rfl

/-- Inverse evaluation of `WithTop.nnrealNegLogOrderIso`. -/
@[simp, grind =] theorem nnrealNegLogOrderIso_symm_apply (x : WithTop ℝ) :
    nnrealNegLogOrderIso.symm x = OrderDual.toDual (expNeg x) := rfl

/-- Homeomorphism `ℝ≥0ᵒᵈ ≃ₜ WithTop ℝ` induced by `WithTop.nnrealNegLogOrderIso`. -/
noncomputable def nnrealNegLogHomeomorph : ℝ≥0ᵒᵈ ≃ₜ WithTop ℝ := nnrealNegLogOrderIso.toHomeomorph

/-- Continuity of `WithTop.negLog : ℝ≥0 → WithTop ℝ`. -/
@[fun_prop] theorem continuous_negLog : Continuous negLog := nnrealNegLogHomeomorph.continuous

/-- Continuity of `WithTop.expNeg : WithTop ℝ → ℝ≥0`. -/
@[fun_prop] theorem continuous_expNeg : Continuous expNeg := nnrealNegLogHomeomorph.symm.continuous

/-- Map `WithTop ℝ → Set.Ico (0 : ℝ) 1` sending `⊤ ↦ 0` and `(r : ℝ) ↦ (1 + exp r)⁻¹`. -/
noncomputable def toUnitIco : WithTop ℝ → Set.Ico (0 : ℝ) 1
  | ⊤ => ⟨0, by norm_num⟩
  | (r : ℝ) => ⟨(1 + Real.exp r)⁻¹,
      ⟨inv_nonneg.mpr (by linarith [Real.exp_pos r]),
       inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos r])⟩⟩

/-- `WithTop.toUnitIco` maps `⊤` to `0`. -/
@[simp, grind =] theorem coe_toUnitIco_top : (toUnitIco ⊤ : ℝ) = 0 := rfl

/-- `WithTop.toUnitIco` maps `(r : WithTop ℝ)` to `(1 + Real.exp r)⁻¹`. -/
@[simp, grind =] theorem coe_toUnitIco_coe (r : ℝ) :
    (toUnitIco (r : WithTop ℝ) : ℝ) = (1 + Real.exp r)⁻¹ := rfl

/-- Inverse map `Set.Ico (0 : ℝ) 1 → WithTop ℝ` sending `0 ↦ ⊤` and `w > 0 ↦ log ((1 - w) / w)`. -/
noncomputable def ofUnitIco (w : Set.Ico (0 : ℝ) 1) : WithTop ℝ :=
  if w.1 = 0 then ⊤ else ((Real.log ((1 - w.1) / w.1) : ℝ) : WithTop ℝ)

/-- `WithTop.toUnitIco` is a left inverse to `WithTop.ofUnitIco`. -/
@[simp, grind =] theorem toUnitIco_ofUnitIco (w : Set.Ico (0 : ℝ) 1) :
    toUnitIco (ofUnitIco w) = w := by
  ext
  by_cases hw : w.1 = 0
  · simp [ofUnitIco, hw]
  · have hdiv : 0 < (1 - w.1) / w.1 :=
      div_pos (sub_pos.mpr w.2.2) (lt_of_le_of_ne w.2.1 (Ne.symm hw))
    simp only [ofUnitIco, hw, ↓reduceIte, coe_toUnitIco_coe, Real.exp_log hdiv]
    field_simp; ring

/-- `WithTop.ofUnitIco` is a left inverse to `WithTop.toUnitIco`. -/
@[simp, grind =] theorem ofUnitIco_toUnitIco (x : WithTop ℝ) : ofUnitIco (toUnitIco x) = x := by
  cases x with
  | top => simp [ofUnitIco]
  | coe r =>
    have hne : ((1 + Real.exp r)⁻¹ : ℝ) ≠ 0 := inv_ne_zero (by linarith [Real.exp_pos r])
    simp only [ofUnitIco, coe_toUnitIco_coe, hne, ↓reduceIte, WithTop.coe_inj]
    have hcalc : (1 - (1 + Real.exp r)⁻¹) / (1 + Real.exp r)⁻¹ = Real.exp r := by field_simp; ring
    rw [hcalc, Real.log_exp]

private lemma strictAnti_toUnitIco : StrictAnti toUnitIco := fun x y hxy ↦ by
  cases x with
  | top => exact absurd hxy (not_lt_of_ge le_top)
  | coe r =>
    cases y with
    | top =>
      rw [← Subtype.coe_lt_coe, coe_toUnitIco_top, coe_toUnitIco_coe]
      exact inv_pos.mpr (by linarith [Real.exp_pos r])
    | coe s =>
      rw [WithTop.coe_lt_coe] at hxy
      rw [← Subtype.coe_lt_coe, coe_toUnitIco_coe, coe_toUnitIco_coe]
      exact inv_strictAnti₀ (by linarith [Real.exp_pos r])
        (by linarith [Real.exp_lt_exp.mpr hxy])

/-- Order-reversing isomorphism `(WithTop ℝ)ᵒᵈ ≃o Set.Ico (0 : ℝ) 1` sending `⊤ ↦ 0` and
`(r : ℝ) ↦ (1 + exp r)⁻¹`. -/
noncomputable def realOrderIsoUnitIco : (WithTop ℝ)ᵒᵈ ≃o Set.Ico (0 : ℝ) 1 where
  toFun x := toUnitIco (OrderDual.ofDual x)
  invFun w := OrderDual.toDual (ofUnitIco w)
  left_inv x := congrArg OrderDual.toDual (ofUnitIco_toUnitIco (OrderDual.ofDual x))
  right_inv := toUnitIco_ofUnitIco
  map_rel_iff' := by exact strictAnti_toUnitIco.le_iff_ge

/-- Forward evaluation of `WithTop.realOrderIsoUnitIco`. -/
@[simp, grind =] theorem realOrderIsoUnitIco_apply (x : (WithTop ℝ)ᵒᵈ) :
    realOrderIsoUnitIco x = toUnitIco (OrderDual.ofDual x) := rfl

/-- Inverse evaluation of `WithTop.realOrderIsoUnitIco`. -/
@[simp, grind =] theorem realOrderIsoUnitIco_symm_apply (w : Set.Ico (0 : ℝ) 1) :
    realOrderIsoUnitIco.symm w = OrderDual.toDual (ofUnitIco w) := rfl

/-- Homeomorphism `(WithTop ℝ)ᵒᵈ ≃ₜ Set.Ico (0 : ℝ) 1` induced by `WithTop.realOrderIsoUnitIco`. -/
noncomputable def realHomeomorphUnitIco : (WithTop ℝ)ᵒᵈ ≃ₜ Set.Ico (0 : ℝ) 1 :=
  realOrderIsoUnitIco.toHomeomorph

/-- Map `Set.Icc (0 : WithTop ℝ) ⊤ → Set.Icc (0 : ℝ) 1` sending `⊤ ↦ 0` and `r ≥ 0 ↦ exp (-r)`. -/
noncomputable def nonnegToUnitIcc (x : Set.Icc (0 : WithTop ℝ) ⊤) : Set.Icc (0 : ℝ) 1 :=
  ⟨(expNeg x.1 : ℝ), ⟨(expNeg x.1).2, by
    rcases x with ⟨x, hx0, _⟩
    cases x with
    | top => simp
    | coe r =>
      have hr : 0 ≤ r := by rwa [← WithTop.coe_zero, WithTop.coe_le_coe] at hx0
      rw [coe_expNeg_coe]; exact Real.exp_le_one_iff.mpr (by linarith)⟩⟩

/-- Real coercion of `WithTop.nonnegToUnitIcc x` equals `(WithTop.expNeg x.1 : ℝ)`. -/
@[simp, grind =] theorem coe_nonnegToUnitIcc (x : Set.Icc (0 : WithTop ℝ) ⊤) :
    (nonnegToUnitIcc x : ℝ) = (expNeg x.1 : ℝ) := rfl

/-- Inverse map `Set.Icc (0 : ℝ) 1 → Set.Icc (0 : WithTop ℝ) ⊤` via `negLog`. -/
noncomputable def ofUnitIcc (w : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : WithTop ℝ) ⊤ :=
  ⟨negLog ⟨w.1, w.2.1⟩, ⟨by
    let u : ℝ≥0 := ⟨w.1, w.2.1⟩
    change 0 ≤ negLog u
    by_cases hu : u = 0
    · rw [hu, negLog_zero]; exact le_top
    · rw [negLog_of_ne_zero hu, ← WithTop.coe_zero, WithTop.coe_le_coe, Left.nonneg_neg_iff]
      exact Real.log_nonpos w.2.1 w.2.2, le_top⟩⟩

/-- Coercion of `WithTop.ofUnitIcc w` to `WithTop ℝ` equals `WithTop.negLog ⟨w.1, w.2.1⟩`. -/
@[simp, grind =] theorem coe_ofUnitIcc (w : Set.Icc (0 : ℝ) 1) :
    (ofUnitIcc w : WithTop ℝ) = negLog ⟨w.1, w.2.1⟩ := rfl

/-- `WithTop.nonnegToUnitIcc` is a left inverse to `WithTop.ofUnitIcc`. -/
@[simp, grind =] theorem nonnegToUnitIcc_ofUnitIcc (w : Set.Icc (0 : ℝ) 1) :
    nonnegToUnitIcc (ofUnitIcc w) = w := by
  ext
  change (expNeg (negLog ⟨w.1, w.2.1⟩) : ℝ) = w.1
  exact congrArg Subtype.val (expNeg_negLog ⟨w.1, w.2.1⟩)

/-- `WithTop.ofUnitIcc` is a left inverse to `WithTop.nonnegToUnitIcc`. -/
@[simp, grind =] theorem ofUnitIcc_nonnegToUnitIcc (x : Set.Icc (0 : WithTop ℝ) ⊤) :
    ofUnitIcc (nonnegToUnitIcc x) = x := by
  ext
  exact negLog_expNeg x.1

/-- Order-reversing isomorphism `(Set.Icc (0 : WithTop ℝ) ⊤)ᵒᵈ ≃o Set.Icc (0 : ℝ) 1` sending
`⊤ ↦ 0` and `(r : ℝ) ↦ exp (-r)`. -/
noncomputable def nonnegRealOrderIsoUnitIcc :
    (Set.Icc (0 : WithTop ℝ) ⊤)ᵒᵈ ≃o Set.Icc (0 : ℝ) 1 where
  toFun x := nonnegToUnitIcc (OrderDual.ofDual x)
  invFun w := OrderDual.toDual (ofUnitIcc w)
  left_inv x := congrArg OrderDual.toDual (ofUnitIcc_nonnegToUnitIcc (OrderDual.ofDual x))
  right_inv := nonnegToUnitIcc_ofUnitIcc
  map_rel_iff' {x y} := by
    change nonnegToUnitIcc (OrderDual.ofDual x) ≤ nonnegToUnitIcc (OrderDual.ofDual y) ↔
      (OrderDual.ofDual y).1 ≤ (OrderDual.ofDual x).1
    rw [← Subtype.coe_le_coe, coe_nonnegToUnitIcc, coe_nonnegToUnitIcc, NNReal.coe_le_coe]
    exact nnrealNegLogOrderIso.symm.le_iff_le

/-- Forward evaluation of `WithTop.nonnegRealOrderIsoUnitIcc`. -/
@[simp, grind =] theorem nonnegRealOrderIsoUnitIcc_apply (x : (Set.Icc (0 : WithTop ℝ) ⊤)ᵒᵈ) :
    nonnegRealOrderIsoUnitIcc x = nonnegToUnitIcc (OrderDual.ofDual x) := rfl

/-- Inverse evaluation of `WithTop.nonnegRealOrderIsoUnitIcc`. -/
@[simp, grind =] theorem nonnegRealOrderIsoUnitIcc_symm_apply (w : Set.Icc (0 : ℝ) 1) :
    nonnegRealOrderIsoUnitIcc.symm w = OrderDual.toDual (ofUnitIcc w) := rfl

/-- Homeomorphism `(Set.Icc (0 : WithTop ℝ) ⊤)ᵒᵈ ≃ₜ Set.Icc (0 : ℝ) 1` induced by
`WithTop.nonnegRealOrderIsoUnitIcc`. -/
noncomputable def nonnegRealHomeomorphUnitIcc :
    (Set.Icc (0 : WithTop ℝ) ⊤)ᵒᵈ ≃ₜ Set.Icc (0 : ℝ) 1 :=
  nonnegRealOrderIsoUnitIcc.toHomeomorph

/-- `WithTop ℝ` is locally compact via `WithTop.nnrealNegLogHomeomorph`. -/
theorem instLocallyCompactSpaceReal : LocallyCompactSpace (WithTop ℝ) :=
  nnrealNegLogHomeomorph.locallyCompactSpace_iff.mp inferInstance

scoped[TauCeti.Toric] attribute [instance] WithTop.instLocallyCompactSpaceReal

/-- `WithTop ℝ` is not compact (`[0, ∞)` is not compact). -/
theorem not_compactSpace_real : ¬ CompactSpace (WithTop ℝ) := by
  intro _
  have hcomp_nn : IsCompact (Set.univ : Set ℝ≥0) := by
    have heq : expNeg '' Set.univ = Set.univ :=
      Set.eq_univ_of_forall fun u ↦ ⟨negLog u, trivial, expNeg_negLog u⟩
    rw [← heq]; exact isCompact_univ.image continuous_expNeg
  have hcomp_ici : IsCompact (Set.Ici (0 : ℝ)) := by
    have heq : ((↑) : ℝ≥0 → ℝ) '' Set.univ = Set.Ici (0 : ℝ) := by
      ext r; exact ⟨fun ⟨u, _, hr⟩ ↦ hr ▸ u.2, fun hr ↦ ⟨⟨r, hr⟩, trivial, rfl⟩⟩
    rw [← heq]; exact hcomp_nn.image continuous_subtype_val
  obtain ⟨R, hR⟩ := hcomp_ici.bddAbove
  have hmem : max R 0 + 1 ∈ Set.Ici (0 : ℝ) := by
    change 0 ≤ max R 0 + 1; linarith [le_max_right R 0]
  linarith [hR hmem, le_max_left R 0]

/-- The nonnegative extended interval `[0, ⊤]` is closed in `WithTop ℝ`. -/
theorem isClosed_Icc_zero_top : IsClosed (Set.Icc (0 : WithTop ℝ) ⊤) := isClosed_Icc

/-- The nonnegative extended interval `[0, ⊤]` is compact in `WithTop ℝ`. -/
theorem isCompact_Icc_zero_top : IsCompact (Set.Icc (0 : WithTop ℝ) ⊤) := by
  have heq : Set.Icc (0 : WithTop ℝ) ⊤ = negLog '' Set.Icc (0 : ℝ≥0) 1 := by
    ext x
    refine ⟨fun ⟨hx0, _⟩ ↦ ⟨expNeg x, ⟨(expNeg x).2, ?_⟩, negLog_expNeg x⟩, ?_⟩
    · cases x with
      | top => simp
      | coe r =>
        have hr : 0 ≤ r := by rwa [← WithTop.coe_zero, WithTop.coe_le_coe] at hx0
        rw [← NNReal.coe_le_coe, coe_expNeg_coe, NNReal.coe_one]
        exact Real.exp_le_one_iff.mpr (by linarith)
    · rintro ⟨u, ⟨_, hu1⟩, rfl⟩
      exact ⟨negLog_one ▸ nnrealNegLogOrderIso.monotone hu1, le_top⟩
  rw [heq]; exact isCompact_Icc.image continuous_negLog

/-- The real line `Set.range ((↑) : ℝ → WithTop ℝ)` is open in `WithTop ℝ`. -/
theorem isOpen_range_coe_real : IsOpen (Set.range ((↑) : ℝ → WithTop ℝ)) :=
  WithTop.isOpenEmbedding_coe.isOpen_range

/-- The real line `((↑) : ℝ → WithTop ℝ)` has dense range in `WithTop ℝ`. -/
theorem denseRange_coe_real : DenseRange ((↑) : ℝ → WithTop ℝ) := fun x ↦ by
  cases x with
  | coe r => exact subset_closure ⟨r, rfl⟩
  | top =>
    exact mem_closure_of_tendsto (WithTop.tendsto_coe_atTop (ι := ℝ))
      (Eventually.of_forall fun r ↦ ⟨r, rfl⟩)

/-- Extended addition `+ : WithTop ℝ × WithTop ℝ → WithTop ℝ` is globally continuous. -/
theorem instContinuousAddReal : ContinuousAdd (WithTop ℝ) where
  continuous_add := by
    have heq : (fun p : WithTop ℝ × WithTop ℝ ↦ p.1 + p.2) =
        fun p ↦ negLog (expNeg p.1 * expNeg p.2) := by
      ext ⟨x, y⟩; rw [negLog_mul, negLog_expNeg, negLog_expNeg]
    rw [heq]
    exact continuous_negLog.comp
      ((continuous_expNeg.comp continuous_fst).mul (continuous_expNeg.comp continuous_snd))

scoped[TauCeti.Toric] attribute [instance] WithTop.instContinuousAddReal

/-- Binary minimum `min : WithTop ℝ × WithTop ℝ → WithTop ℝ` is globally continuous. -/
theorem continuous_min_real : Continuous (fun p : WithTop ℝ × WithTop ℝ ↦ min p.1 p.2) :=
  continuous_min

end ExtendedReal

end WithTop

namespace TauCeti.Toric

/-- The affine extended tropicalization `Trop(S) = Hom_Mon(S, WithTop ℝ)` of an additive
commutative monoid `S`, endowed with its monomial evaluation topology. -/
structure AffineExtendedTrop (S : Type*) [AddCommMonoid S] where
  /-- The underlying additive monoid homomorphism `S →+ WithTop ℝ`. -/
  toAddMonoidHom : S →+ WithTop ℝ

namespace AffineExtendedTrop

section Monoid

variable {S T U : Type*} [AddCommMonoid S] [AddCommMonoid T] [AddCommMonoid U] {r : ℕ}

/-- Coercion of `AffineExtendedTrop S` to functions `S → WithTop ℝ`. -/
instance instFunLike : FunLike (AffineExtendedTrop S) S (WithTop ℝ) where
  coe x := x.toAddMonoidHom
  coe_injective x y h := by cases x; cases y; congr; exact DFunLike.coe_injective h

/-- `AffineExtendedTrop S` is a class of additive monoid homomorphisms `S →+ WithTop ℝ`. -/
instance instAddMonoidHomClass : AddMonoidHomClass (AffineExtendedTrop S) S (WithTop ℝ) where
  map_add x := x.toAddMonoidHom.map_add'
  map_zero x := x.toAddMonoidHom.map_zero'

/-- Evaluation of the underlying `AddMonoidHom` agrees with `FunLike` coercion. -/
@[simp, grind =] theorem toAddMonoidHom_apply (x : AffineExtendedTrop S) (s : S) :
    x.toAddMonoidHom s = x s := rfl

/-- Evaluation of `⟨f⟩ : AffineExtendedTrop S` at `s` equals `f s`. -/
@[simp, grind =] theorem mk_apply (f : S →+ WithTop ℝ) (s : S) :
    (⟨f⟩ : AffineExtendedTrop S) s = f s := rfl

/-- Extensionality for `AffineExtendedTrop S`: equality holds iff all evaluations agree. -/
@[ext] theorem ext {x y : AffineExtendedTrop S} (h : ∀ s : S, x s = y s) : x = y :=
  DFunLike.ext x y h

/-- Zero element of `AffineExtendedTrop S`, sending every `s : S` to `0 : WithTop ℝ`. -/
instance instZero : Zero (AffineExtendedTrop S) := ⟨⟨0⟩⟩

/-- Inhabited instance on `AffineExtendedTrop S` given by `0`. -/
instance instInhabited : Inhabited (AffineExtendedTrop S) := ⟨0⟩

/-- The zero element of `AffineExtendedTrop S` evaluates to `0` at every `s : S`. -/
@[simp, grind =] theorem zero_apply (s : S) : (0 : AffineExtendedTrop S) s = 0 := rfl

/-- Pointwise addition on `AffineExtendedTrop S`. -/
instance instAdd : Add (AffineExtendedTrop S) := ⟨fun x y ↦ ⟨x.toAddMonoidHom + y.toAddMonoidHom⟩⟩

/-- Evaluation of pointwise addition on `AffineExtendedTrop S`. -/
@[simp, grind =] theorem add_apply (x y : AffineExtendedTrop S) (s : S) :
    (x + y) s = x s + y s := rfl

/-- Additive commutative monoid structure on `AffineExtendedTrop S`. -/
instance instAddCommMonoid : AddCommMonoid (AffineExtendedTrop S) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  nsmul n x := ⟨n • x.toAddMonoidHom⟩
  nsmul_zero _ := ext fun _ ↦ zero_nsmul _
  nsmul_succ _ _ := ext fun _ ↦ succ_nsmul _ _

/-- Monomial evaluation topology on `AffineExtendedTrop S`, induced from `S → WithTop ℝ`. -/
instance instTopologicalSpace : TopologicalSpace (AffineExtendedTrop S) :=
  TopologicalSpace.induced (fun x : AffineExtendedTrop S ↦ (⇑x : S → WithTop ℝ)) inferInstance

/-- Coercion `AffineExtendedTrop S → (S → WithTop ℝ)` is topologically inducing. -/
theorem isInducing_coeFn :
    IsInducing (fun x : AffineExtendedTrop S ↦ (⇑x : S → WithTop ℝ)) := ⟨rfl⟩

/-- Coercion `AffineExtendedTrop S → (S → WithTop ℝ)` is continuous. -/
@[fun_prop] theorem continuous_coeFn :
    Continuous (fun x : AffineExtendedTrop S ↦ (⇑x : S → WithTop ℝ)) := continuous_induced_dom

/-- Evaluation at a fixed `s : S` is continuous on `AffineExtendedTrop S`. -/
@[fun_prop] theorem continuous_eval (s : S) : Continuous (fun x : AffineExtendedTrop S ↦ x s) :=
  (continuous_apply s).comp continuous_coeFn

/-- A map into `AffineExtendedTrop S` is continuous iff every monomial evaluation is continuous. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {g : X → AffineExtendedTrop S} :
    Continuous g ↔ ∀ s : S, Continuous (fun a ↦ g a s) :=
  isInducing_coeFn.continuous_iff.trans continuous_pi_iff

/-- Coercion `AffineExtendedTrop S → (S → WithTop ℝ)` is a closed topological embedding. -/
theorem isClosedEmbedding_coeFn :
    IsClosedEmbedding (fun x : AffineExtendedTrop S ↦ (⇑x : S → WithTop ℝ)) := by
  refine ⟨⟨isInducing_coeFn, DFunLike.coe_injective⟩, ?_⟩
  have hrange : Set.range (fun x : AffineExtendedTrop S ↦ (⇑x : S → WithTop ℝ)) =
      {f : S → WithTop ℝ | f 0 = 0} ∩ ⋂ (s : S) (t : S), {f | f (s + t) = f s + f t} := by
    ext f
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ ⟨map_zero x, map_add x⟩,
      fun ⟨h0, hadd⟩ ↦ ⟨⟨⟨⟨f, h0⟩, hadd⟩⟩, rfl⟩⟩
  rw [hrange]
  exact (isClosed_eq (continuous_apply 0) continuous_const).inter
    (isClosed_iInter fun s ↦ isClosed_iInter fun t ↦
      isClosed_eq (continuous_apply (s + t)) ((continuous_apply s).add (continuous_apply t)))

/-- `AffineExtendedTrop S` is Hausdorff for every additive commutative monoid `S`. -/
instance instT2Space : T2Space (AffineExtendedTrop S) := isClosedEmbedding_coeFn.isEmbedding.t2Space

/-- Pointwise addition on `AffineExtendedTrop S` is jointly continuous. -/
instance instContinuousAdd : ContinuousAdd (AffineExtendedTrop S) where
  continuous_add := continuous_iff.mpr fun s ↦
    ((continuous_eval s).comp continuous_fst).add ((continuous_eval s).comp continuous_snd)

variable (S) in
/-- The nonnegative locus `Trop_{≥ 0}(S) = {x ∈ Trop(S) | ∀ s, 0 ≤ x s}`. -/
def nonnegLocus : Set (AffineExtendedTrop S) :=
  {x | ∀ s : S, 0 ≤ x s}

variable (S) in
/-- Definitional unfolding of `AffineExtendedTrop.nonnegLocus`. -/
theorem nonnegLocus_def :
    nonnegLocus S = {x : AffineExtendedTrop S | ∀ s : S, 0 ≤ x s} := rfl

/-- Membership characterization of `AffineExtendedTrop.nonnegLocus`. -/
@[simp, grind =] theorem mem_nonnegLocus {x : AffineExtendedTrop S} :
    x ∈ nonnegLocus S ↔ ∀ s : S, 0 ≤ x s := Iff.rfl

/-- `AffineExtendedTrop.nonnegLocus S` is closed in `AffineExtendedTrop S`. -/
theorem isClosed_nonnegLocus : IsClosed (nonnegLocus S) := by
  have heq : nonnegLocus S = ⋂ s : S, {x : AffineExtendedTrop S | 0 ≤ x s} := by ext; simp
  rw [heq]; exact isClosed_iInter fun s ↦ isClosed_le continuous_const (continuous_eval s)

/-- `AffineExtendedTrop.nonnegLocus S` is compact in `AffineExtendedTrop S`. -/
theorem isCompact_nonnegLocus : IsCompact (nonnegLocus S) := by
  have hpre : nonnegLocus S =
      (fun x : AffineExtendedTrop S ↦ (⇑x : S → WithTop ℝ)) ⁻¹'
        (Set.univ.pi fun _ : S ↦ Set.Icc (0 : WithTop ℝ) ⊤) :=
    Set.ext fun x ↦ ⟨fun hx s _ ↦ ⟨hx s, le_top⟩, fun hx s ↦ (hx s trivial).1⟩
  rw [hpre]
  exact isClosedEmbedding_coeFn.isCompact_preimage
    (isCompact_univ_pi fun _ ↦ WithTop.isCompact_Icc_zero_top)

/-- Contravariant continuous pullback `f^trop : C(Trop(T), Trop(S))` induced by `f : S →+ T`. -/
def comap (f : S →+ T) : C(AffineExtendedTrop T, AffineExtendedTrop S) where
  toFun y := ⟨y.toAddMonoidHom.comp f⟩
  continuous_toFun := continuous_iff.mpr fun s ↦ continuous_eval (f s)

/-- Definitional unfolding of `AffineExtendedTrop.comap`. -/
theorem comap_def (f : S →+ T) (y : AffineExtendedTrop T) :
    comap f y = ⟨y.toAddMonoidHom.comp f⟩ := rfl

/-- Evaluation of `AffineExtendedTrop.comap f y` at `s : S` equals `y (f s)`. -/
@[simp, grind =] theorem comap_apply (f : S →+ T) (y : AffineExtendedTrop T) (s : S) :
    comap f y s = y (f s) := rfl

/-- `AffineExtendedTrop.comap` sends the identity homomorphism to the identity continuous map. -/
@[simp, grind =] theorem comap_id :
    comap (AddMonoidHom.id S) = ContinuousMap.id (AffineExtendedTrop S) := by ext; rfl

/-- Contravariant functoriality of `AffineExtendedTrop.comap` under composition. -/
theorem comap_comp (g : T →+ U) (f : S →+ T) : comap (g.comp f) = (comap f).comp (comap g) := by
  ext; rfl

/-- Homeomorphism `AffineExtendedTrop T ≃ₜ AffineExtendedTrop S` induced by `e : S ≃+ T`. -/
def comapHomeomorph (e : S ≃+ T) : AffineExtendedTrop T ≃ₜ AffineExtendedTrop S where
  toFun := comap e.toAddMonoidHom
  invFun := comap e.symm.toAddMonoidHom
  left_inv y := ext fun _ ↦ by simp
  right_inv x := ext fun _ ↦ by simp
  continuous_toFun := (comap e.toAddMonoidHom).continuous
  continuous_invFun := (comap e.symm.toAddMonoidHom).continuous

/-- Forward evaluation of `AffineExtendedTrop.comapHomeomorph`. -/
@[simp, grind =] theorem comapHomeomorph_apply (e : S ≃+ T) (y : AffineExtendedTrop T) (s : S) :
    comapHomeomorph e y s = y (e s) := rfl

/-- Inverse evaluation of `AffineExtendedTrop.comapHomeomorph`. -/
@[simp, grind =] theorem comapHomeomorph_symm_apply (e : S ≃+ T) (x : AffineExtendedTrop S)
    (t : T) : (comapHomeomorph e).symm x t = x (e.symm t) := rfl

/-- Homeomorphism `AffineExtendedTrop ℕ ≃ₜ WithTop ℝ` given by evaluation at `1 : ℕ`. -/
def natHomeomorph : AffineExtendedTrop ℕ ≃ₜ WithTop ℝ where
  toFun x := x 1
  invFun z := ⟨{ toFun := fun k ↦ k • z
                 map_zero' := zero_nsmul z
                 map_add' := fun a b ↦ add_nsmul z a b }⟩
  left_inv x := ext fun k ↦ by change k • x 1 = x k; rw [← map_nsmul, smul_eq_mul, mul_one]
  right_inv z := one_nsmul z
  continuous_toFun := continuous_eval 1
  continuous_invFun := continuous_iff.mpr fun k ↦ by
    change Continuous (fun z : WithTop ℝ ↦ k • z)
    induction k with
    | zero => simpa using continuous_const
    | succ k ih => simp only [succ_nsmul]; exact ih.add continuous_id

/-- Forward evaluation of `AffineExtendedTrop.natHomeomorph` is evaluation at `1`. -/
@[simp, grind =] theorem natHomeomorph_apply (x : AffineExtendedTrop ℕ) :
    natHomeomorph x = x 1 := rfl

/-- Inverse evaluation of `AffineExtendedTrop.natHomeomorph` sends `z` to `k ↦ k • z`. -/
@[simp, grind =] theorem natHomeomorph_symm_apply (z : WithTop ℝ) (k : ℕ) :
    natHomeomorph.symm z k = k • z := rfl

/-- Non-compactness witness: `AffineExtendedTrop ℕ` is not compact. -/
theorem not_compactSpace_nat : ¬ CompactSpace (AffineExtendedTrop ℕ) := by
  intro _
  have hcomp : IsCompact (Set.univ : Set (WithTop ℝ)) := by
    rw [← natHomeomorph.surjective.range_eq]; exact isCompact_range natHomeomorph.continuous
  exact WithTop.not_compactSpace_real { isCompact_univ := hcomp }

/-- Non-vacuity witness: `AffineExtendedTrop ℕ` is nontrivial (`0` and `natHomeomorph.symm ⊤`
are distinct). -/
theorem nontrivial_nat : Nontrivial (AffineExtendedTrop ℕ) :=
  ⟨⟨0, natHomeomorph.symm ⊤, fun h ↦ by
    have h1 := DFunLike.congr_fun h 1
    simp at h1⟩⟩

/-- Non-vacuity witness: `0` belongs to `AffineExtendedTrop.nonnegLocus ℕ`. -/
theorem zero_mem_nonnegLocus_nat : (0 : AffineExtendedTrop ℕ) ∈ nonnegLocus ℕ :=
  fun _ ↦ le_rfl

/-- Non-tautology witness: `natHomeomorph.symm (-1 : ℝ)` does not belong to
`AffineExtendedTrop.nonnegLocus ℕ`. -/
theorem natHomeomorph_symm_neg_one_notMem_nonnegLocus :
    natHomeomorph.symm ((-1 : ℝ) : WithTop ℝ) ∉ nonnegLocus ℕ := fun h ↦ by
  have h1 : (0 : WithTop ℝ) ≤ ((-1 : ℝ) : WithTop ℝ) := by simpa using h 1
  rw [← WithTop.coe_zero, WithTop.coe_le_coe] at h1
  linarith

/-- Evaluation `AffineExtendedTrop S → (Fin r → WithTop ℝ)` on a finite generating family `g`. -/
def genEmbedding (g : AddGeneratingFamily S r) (x : AffineExtendedTrop S) : Fin r → WithTop ℝ :=
  fun j ↦ x (g.toFun j)

/-- Definitional unfolding of `AffineExtendedTrop.genEmbedding`. -/
theorem genEmbedding_def (g : AddGeneratingFamily S r) (x : AffineExtendedTrop S) :
    genEmbedding g x = fun j ↦ x (g.toFun j) := rfl

/-- Evaluation of `AffineExtendedTrop.genEmbedding g x` at index `j`. -/
@[simp, grind =] theorem genEmbedding_apply (g : AddGeneratingFamily S r)
    (x : AffineExtendedTrop S) (j : Fin r) : genEmbedding g x j = x (g.toFun j) := rfl

/-- Value `x s` expressed as an `ℕ`-linear combination of `genEmbedding g x` along a generator
decomposition `s = ∑ j, a j • g.toFun j`. -/
theorem apply_eq_sum_genEmbedding (g : AddGeneratingFamily S r) {s : S} {a : Fin r → ℕ}
    (ha : s = ∑ j, a j • g.toFun j) (x : AffineExtendedTrop S) :
    x s = ∑ j, a j • genEmbedding g x j := by
  rw [ha, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_nsmul x (a j) (g.toFun j)

/-- Evaluation `AffineExtendedTrop.genEmbedding g` on a generating family is injective. -/
theorem injective_genEmbedding (g : AddGeneratingFamily S r) :
    Function.Injective (genEmbedding g) := fun x y hxy ↦ ext fun s ↦ by
  obtain ⟨a, ha⟩ := g.exists_eq_sum s
  rw [apply_eq_sum_genEmbedding g ha x, apply_eq_sum_genEmbedding g ha y, hxy]

/-- Explicit characterization of `Set.range (genEmbedding g)` by linear relations among the
generators `g`. -/
theorem range_genEmbedding (g : AddGeneratingFamily S r) :
    Set.range (genEmbedding g) =
      {z : Fin r → WithTop ℝ | ∀ a b : Fin r → ℕ,
        ∑ j, a j • g.toFun j = ∑ j, b j • g.toFun j → ∑ j, a j • z j = ∑ j, b j • z j} := by
  ext z
  refine ⟨fun ⟨x, hx⟩ a b hab ↦ ?_, fun hz ↦ ?_⟩
  · subst hx; rw [← apply_eq_sum_genEmbedding g rfl x, ← apply_eq_sum_genEmbedding g rfl x, hab]
  · choose a ha using g.exists_eq_sum
    have hrel : ∀ (b : Fin r → ℕ) (s : S), s = ∑ j, b j • g.toFun j →
        ∑ j, a s j • z j = ∑ j, b j • z j := fun b s hs ↦ hz (a s) b (by rw [← ha s, ← hs])
    refine ⟨⟨{
      toFun := fun s ↦ ∑ j, a s j • z j
      map_zero' := by rw [hrel 0 0 (by simp)]; simp
      map_add' := fun s t ↦ by
        rw [hrel (a s + a t) (s + t)
          (by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ← ha])]
        simp [add_nsmul, Finset.sum_add_distrib]
    }⟩, funext fun j ↦ ?_⟩
    have hsingle : g.toFun j = ∑ k, (Pi.single j 1 : Fin r → ℕ) k • g.toFun k := by
      simp [Pi.single_apply, ite_smul, Finset.sum_ite_eq']
    change ∑ k, a (g.toFun j) k • z k = z j
    rw [hrel (Pi.single j 1) (g.toFun j) hsingle]
    simp [Pi.single_apply, ite_smul, Finset.sum_ite_eq']

/-- For any finite generating family `g : AddGeneratingFamily S r`, evaluation `genEmbedding g` is a
closed topological embedding `AffineExtendedTrop S ↪ (Fin r → WithTop ℝ)`. -/
theorem isClosedEmbedding_genEmbedding (g : AddGeneratingFamily S r) :
    IsClosedEmbedding (genEmbedding g) := by
  have hcont_nsmul : ∀ (n : ℕ) (j : Fin r),
      Continuous (fun z : Fin r → WithTop ℝ ↦ n • z j) := fun n j ↦ by
    induction n with
    | zero => simpa using continuous_const
    | succ n ih => simp only [succ_nsmul]; exact ih.add (continuous_apply j)
  have hind : IsInducing (genEmbedding g) := by
    refine ⟨le_antisymm (continuous_pi fun j ↦ continuous_eval (g.toFun j)).le_induced ?_⟩
    choose a ha using g.exists_eq_sum
    have hfactor : (fun x : AffineExtendedTrop S ↦ (⇑x : S → WithTop ℝ)) =
        (fun (z : Fin r → WithTop ℝ) (s : S) ↦ ∑ j, a s j • z j) ∘ genEmbedding g := by
      ext x s; exact apply_eq_sum_genEmbedding g (ha s) x
    rw [instTopologicalSpace, hfactor, ← induced_compose]
    exact induced_mono
      (continuous_pi fun s ↦ continuous_finsetSum Finset.univ
        fun j _ ↦ hcont_nsmul (a s j) j).le_induced
  refine ⟨⟨hind, injective_genEmbedding g⟩, ?_⟩
  rw [range_genEmbedding g]
  have heq : {z : Fin r → WithTop ℝ | ∀ a b : Fin r → ℕ,
      ∑ j, a j • g.toFun j = ∑ j, b j • g.toFun j → ∑ j, a j • z j = ∑ j, b j • z j} =
      ⋂ (a : Fin r → ℕ) (b : Fin r → ℕ) (_ : ∑ j, a j • g.toFun j = ∑ j, b j • g.toFun j),
        {z | ∑ j, a j • z j = ∑ j, b j • z j} := by ext z; simp
  rw [heq]
  exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_finsetSum Finset.univ fun j _ ↦ hcont_nsmul (a j) j)
      (continuous_finsetSum Finset.univ fun j _ ↦ hcont_nsmul (b j) j)

/-- A finitely generated additive commutative monoid has second countable extended
tropicalization. -/
instance instSecondCountableTopology [AddMonoid.FG S] :
    SecondCountableTopology (AffineExtendedTrop S) := by
  obtain ⟨_, ⟨g⟩⟩ := exists_addGeneratingFamily S
  exact (isClosedEmbedding_genEmbedding g).isEmbedding.secondCountableTopology

/-- A finitely generated additive commutative monoid has metrizable extended tropicalization. -/
instance instMetrizableSpace [AddMonoid.FG S] :
    TopologicalSpace.MetrizableSpace (AffineExtendedTrop S) := by
  obtain ⟨_, ⟨g⟩⟩ := exists_addGeneratingFamily S
  exact (isClosedEmbedding_genEmbedding g).isEmbedding.metrizableSpace

/-- A finitely generated additive commutative monoid has locally compact extended
tropicalization. -/
instance instLocallyCompactSpace [AddMonoid.FG S] :
    LocallyCompactSpace (AffineExtendedTrop S) := by
  obtain ⟨_, ⟨g⟩⟩ := exists_addGeneratingFamily S
  exact (isClosedEmbedding_genEmbedding g).locallyCompactSpace

/-- The infinite locus `𝔭_x = {s ∈ S | x s = ⊤}` of `x : AffineExtendedTrop S` is a prime monoid
ideal of `Multiplicative S`. -/
theorem isPrimeMonoidIdeal_infiniteLocus (x : AffineExtendedTrop S) :
    Monoid.IsPrimeMonoidIdeal {m : Multiplicative S | x m.toAdd = ⊤} := by
  refine ⟨by simp, fun m y hy ↦ ?_, fun a b hab ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, toAdd_mul, map_add] at hy ⊢
    rw [hy, WithTop.add_top]
  · simpa only [Set.mem_ofPred_eq, toAdd_mul, map_add, WithTop.add_eq_top] using hab

/-- The continuous Kato support map `π_Kato : C(Trop(S), KatoSpectrum (Multiplicative S))` sending
`x` to `{m | x m.toAdd = ⊤}`. -/
def katoSupport : C(AffineExtendedTrop S, KatoSpectrum (Multiplicative S)) where
  toFun x := KatoSpectrum.mk {m : Multiplicative S | x m.toAdd = ⊤}
    (isPrimeMonoidIdeal_infiniteLocus x)
  continuous_toFun := continuous_generateFrom_iff.mpr fun _ ⟨m, hm⟩ ↦ by
    subst hm; exact isOpen_ne_fun (continuous_eval m.toAdd) continuous_const

/-- Membership in `AffineExtendedTrop.katoSupport x` is equivalent to `x m.toAdd = ⊤`. -/
@[simp, grind =] theorem mem_katoSupport_iff (x : AffineExtendedTrop S) (m : Multiplicative S) :
    m ∈ katoSupport x ↔ x m.toAdd = ⊤ := Iff.rfl

end Monoid

section SubmonoidJoin

variable {M : Type*} [AddCommMonoid M] {S₁ S₂ S₃ : AddSubmonoid M}

/-- Two points `x : Trop(S₁)` and `y : Trop(S₂)` come from a common point of `Trop(S₃)` when
`S₃ ≤ S₁ ⊔ S₂` if and only if `x s + y t = x s' + y t'` whenever `(s : M) + t = s' + t'`. -/
theorem exists_comap_inclusion_eq_iff (h₁ : S₁ ≤ S₃) (h₂ : S₂ ≤ S₃) (h₃ : S₃ ≤ S₁ ⊔ S₂)
    (x : AffineExtendedTrop S₁) (y : AffineExtendedTrop S₂) :
    (∃ z : AffineExtendedTrop S₃,
        comap (AddSubmonoid.inclusion h₁) z = x ∧ comap (AddSubmonoid.inclusion h₂) z = y) ↔
      ∀ (s s' : S₁) (t t' : S₂), (s : M) + t = s' + t' → x s + y t = x s' + y t' := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨z, rfl, rfl⟩ s s' t t' hst
    simp only [comap_apply, ← map_add]
    exact congrArg z (Subtype.ext hst)
  · let π : S₁ × S₂ →+ S₃ := (AddSubmonoid.inclusion h₁).coprod (AddSubmonoid.inclusion h₂)
    have hπ : Function.Surjective π := fun w ↦ by
      obtain ⟨s, hs, t, ht, hst⟩ := AddSubmonoid.mem_sup.mp (h₃ w.2)
      exact ⟨(⟨s, hs⟩, ⟨t, ht⟩), Subtype.ext hst⟩
    let χ : S₁ × S₂ → WithTop ℝ := fun p ↦ x p.1 + y p.2
    have hχ : ∀ p, χ (Function.surjInv hπ (π p)) = χ p := fun p ↦
      h _ _ _ _ (congrArg Subtype.val (Function.surjInv_eq hπ (π p)))
    have hχ_add : ∀ p q, χ (p + q) = χ p + χ q := fun p q ↦ by
      simp only [χ, Prod.fst_add, Prod.snd_add, map_add]; ac_rfl
    refine ⟨⟨{
      toFun := fun w ↦ χ (Function.surjInv hπ w)
      map_zero' := by
        have h0 : π 0 = 0 := map_zero π
        rw [← h0, hχ]; simp [χ]
      map_add' := fun w w' ↦ by
        have hadd : w + w' = π (Function.surjInv hπ w + Function.surjInv hπ w') := by
          rw [map_add, Function.surjInv_eq hπ, Function.surjInv_eq hπ]
        conv_lhs => rw [hadd]
        rw [hχ, hχ_add]
    }⟩, ext fun s ↦ ?_, ext fun t ↦ ?_⟩
    · have hs : AddSubmonoid.inclusion h₁ s = π (s, 0) := by simp [π]
      change χ (Function.surjInv hπ (AddSubmonoid.inclusion h₁ s)) = x s
      rw [hs, hχ]; simp [χ]
    · have ht : AddSubmonoid.inclusion h₂ t = π (0, t) := by simp [π]
      change χ (Function.surjInv hπ (AddSubmonoid.inclusion h₂ t)) = y t
      rw [ht, hχ]; simp [χ]

/-- When `S₃ ≤ S₁ ⊔ S₂`, the compatibility locus in `Trop(S₁) × Trop(S₂)` is closed. -/
theorem isClosed_setOf_exists_comap_inclusion_eq (h₁ : S₁ ≤ S₃) (h₂ : S₂ ≤ S₃)
    (h₃ : S₃ ≤ S₁ ⊔ S₂) :
    IsClosed {p : AffineExtendedTrop S₁ × AffineExtendedTrop S₂ |
      ∃ z : AffineExtendedTrop S₃,
        comap (AddSubmonoid.inclusion h₁) z = p.1 ∧ comap (AddSubmonoid.inclusion h₂) z = p.2} := by
  have heq : {p : AffineExtendedTrop S₁ × AffineExtendedTrop S₂ |
      ∃ z : AffineExtendedTrop S₃,
        comap (AddSubmonoid.inclusion h₁) z = p.1 ∧ comap (AddSubmonoid.inclusion h₂) z = p.2} =
      ⋂ (s : S₁) (s' : S₁) (t : S₂) (t' : S₂) (_ : (s : M) + t = s' + t'),
        {p | p.1 s + p.2 t = p.1 s' + p.2 t'} := by
    ext ⟨x, y⟩; simp [exists_comap_inclusion_eq_iff h₁ h₂ h₃]
  rw [heq]
  exact isClosed_iInter fun s ↦ isClosed_iInter fun s' ↦ isClosed_iInter fun t ↦
    isClosed_iInter fun t' ↦ isClosed_iInter fun _ ↦
      isClosed_eq (((continuous_eval s).comp continuous_fst).add
        ((continuous_eval t).comp continuous_snd))
        (((continuous_eval s').comp continuous_fst).add
          ((continuous_eval t').comp continuous_snd))

end SubmonoidJoin

end AffineExtendedTrop

section RationalCone

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {σ : PointedCone ℝ V}

/-- Tropical torus inclusion `V → Trop(S_σ)` sending `v` to `m ↦ m_ℝ(v)`. -/
noncomputable def ofVector (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) (v : V) :
    AffineExtendedTrop (dualSemigroup hi σ) where
  toAddMonoidHom :=
    { toFun := fun m ↦ ((hi.realCharacter m.1 v : ℝ) : WithTop ℝ)
      map_zero' := by simp
      map_add' := fun a b ↦ by
        rw [← WithTop.coe_add]; congr 1
        change hi.realCharacter (a.1 + b.1) v = hi.realCharacter a.1 v + hi.realCharacter b.1 v
        rw [map_add, LinearMap.add_apply] }

/-- Evaluation of `ofVector hi σ v` at a dual semigroup element `m`. -/
@[simp, grind =] theorem ofVector_apply (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) (v : V)
    (m : dualSemigroup hi σ) :
    ofVector hi σ v m = ((hi.realCharacter m.1 v : ℝ) : WithTop ℝ) := rfl

/-- `ofVector hi σ` sends `0 : V` to `0 : AffineExtendedTrop (dualSemigroup hi σ)`. -/
@[simp, grind =] theorem ofVector_zero (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    ofVector hi σ 0 = 0 := AffineExtendedTrop.ext fun _ ↦ by simp

/-- `ofVector hi σ` is additive in `v : V`. -/
@[simp, grind =] theorem ofVector_add (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) (u v : V) :
    ofVector hi σ (u + v) = ofVector hi σ u + ofVector hi σ v :=
  AffineExtendedTrop.ext fun _ ↦ by simp [map_add, WithTop.coe_add]

/-- Additive tropical torus action `(v +ᵥ x) m = m_ℝ(v) + x m` on `Trop(S_σ)`. -/
noncomputable instance instVAddVectorAffineExtendedTrop (hi : IsIntegralLattice i) :
    VAdd V (AffineExtendedTrop (dualSemigroup hi σ)) where
  vadd v x := ofVector hi σ v + x

/-- Evaluation of the tropical torus translation `v +ᵥ x` at `m : dualSemigroup hi σ`. -/
@[simp, grind =] theorem vadd_apply (hi : IsIntegralLattice i) (v : V)
    (x : AffineExtendedTrop (dualSemigroup hi σ)) (m : dualSemigroup hi σ) :
    (v +ᵥ x) m = ((hi.realCharacter m.1 v : ℝ) : WithTop ℝ) + x m := rfl

/-- `V` acts additively on `AffineExtendedTrop (dualSemigroup hi σ)`. -/
noncomputable instance instAddActionVectorAffineExtendedTrop (hi : IsIntegralLattice i) :
    AddAction V (AffineExtendedTrop (dualSemigroup hi σ)) where
  zero_vadd x := AffineExtendedTrop.ext fun _ ↦ by simp
  add_vadd u v x := AffineExtendedTrop.ext fun _ ↦ by simp [map_add, WithTop.coe_add, add_assoc]

end RationalCone

section TorusContinuity

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
  {i : N →+ V} {σ : PointedCone ℝ V}

/-- Continuous tropical torus inclusion `ofVector hi σ` when `V` is a Hausdorff real TVS. -/
@[fun_prop] theorem continuous_ofVector (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    Continuous (ofVector hi σ) := by
  have := hi.finiteDimensional
  exact AffineExtendedTrop.continuous_iff.mpr fun m ↦
    WithTop.continuous_coe.comp (hi.realCharacter m.1).continuous_of_finiteDimensional

/-- Joint continuity of the additive `V`-action on `Trop(S_σ)`. -/
instance instContinuousVAddVectorAffineExtendedTrop (hi : IsIntegralLattice i) :
    ContinuousVAdd V (AffineExtendedTrop (dualSemigroup hi σ)) where
  continuous_vadd := ((continuous_ofVector hi σ).comp continuous_fst).add continuous_snd

end TorusContinuity

end TauCeti.Toric

namespace PaperLib.AlgebraicGeometry.Tropical

section RationalConeBipolarity

open TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {σ : PointedCone ℝ V}

private lemma exists_pos_smul_realCharacter {hi : IsIntegralLattice i}
    {φ : Module.Dual ℝ V} (hφ : IsRationalFunctional hi φ) :
    ∃ (c : ℝ) (m : N →+ ℤ), 0 < c ∧ c • φ = hi.realCharacter m := by
  obtain ⟨q, m, rfl⟩ := IsRationalFunctional.iff_exists_character.mp hφ
  refine ⟨(q.den : ℝ), q.num • m.toAddMonoidHom, by exact_mod_cast q.den_pos, ?_⟩
  ext v
  have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  change (q.den : ℝ) * ((q : ℝ) * hi.realCharacter m.toAddMonoidHom v) =
    hi.realCharacter (q.num • m.toAddMonoidHom) v
  rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, hq]
  field_simp

private lemma isRationalFunctional_boundaryCombination_eval {hi : IsIntegralLattice i} (n : N)
    {u v : Module.Dual ℝ V} (hu : IsRationalFunctional hi u) (hv : IsRationalFunctional hi v) :
    IsRationalFunctional hi ((Module.Dual.eval ℝ V (i n)).boundaryCombination u v) := by
  rw [LinearMap.boundaryCombination_def]
  obtain ⟨qu, hqu⟩ := hu.exists_rat_apply n
  obtain ⟨qv, hqv⟩ := hv.exists_rat_apply n
  change IsRationalFunctional hi ((-v (i n)) • u + u (i n) • v)
  rw [hqu, hqv, show -(qv : ℝ) = ((-qv : ℚ) : ℝ) by push_cast; rfl]
  exact (hu.rat_smul (-qv)).add (hv.rat_smul qu)

private lemma exists_rational_generators_top (hi : IsIntegralLattice i) :
    ∃ T : Finset (Module.Dual ℝ V),
      (∀ φ ∈ T, IsRationalFunctional hi φ) ∧
      PointedCone.hull ℝ (T : Set (Module.Dual ℝ V)) = ⊤ := by
  classical
  let _ := hi.free; let _ := hi.finite
  let b := Module.Free.chooseBasis ℤ N
  let br := hi.isBaseChange.basis b
  have : Fintype (Module.Free.ChooseBasisIndex ℤ N) := inferInstance
  let T : Finset (Module.Dual ℝ V) :=
    Finset.univ.image (fun j ↦ br.coord j) ∪ Finset.univ.image (fun j ↦ -br.coord j)
  refine ⟨T, fun φ hφ ↦ ?_, eq_top_iff.mpr fun φ _ ↦ ?_⟩
  · simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hφ
    rcases hφ with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [← hi.realCharacter_coord b j]; exact IsRationalFunctional.realCharacter hi (b.coord j)
    · rw [← hi.realCharacter_coord b j]
      exact (IsRationalFunctional.realCharacter hi (b.coord j)).neg
  · have hsum : φ = ∑ j, φ (br j) • br.coord j := br.ext fun k ↦ by simp
    rw [hsum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases h0 : 0 ≤ φ (br j)
    · exact PointedCone.smul_mem _ h0 (PointedCone.subset_hull (Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))
    · rw [show φ (br j) • br.coord j = (-φ (br j)) • (-br.coord j) by simp]
      exact PointedCone.smul_mem _ (neg_nonneg.mpr (le_of_not_ge h0))
        (PointedCone.subset_hull (Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))))

private lemma exists_rational_generators_dual_image (hi : IsIntegralLattice i) (s : Finset N) :
    ∃ T : Finset (Module.Dual ℝ V),
      (∀ φ ∈ T, IsRationalFunctional hi φ) ∧
      PointedCone.hull ℝ (T : Set (Module.Dual ℝ V)) =
        PointedCone.dual (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V).flip
          (i '' (s : Set N)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨T, hT, htop⟩ := exists_rational_generators_top hi
    exact ⟨T, hT, by simpa using htop⟩
  | @insert a s _ ih =>
    obtain ⟨T, hT, hThull⟩ := ih
    let g : Module.Dual ℝ V →ₗ[ℝ] ℝ := Module.Dual.eval ℝ V (i a)
    refine ⟨T.halfspaceGenerators g, fun φ hφ ↦ ?_, ?_⟩
    · rcases Finset.mem_halfspaceGenerators_iff.mp hφ with ⟨hφT, _⟩ | ⟨u, hu, w, hw, _, _, rfl⟩
      · exact hT φ hφT
      · exact isRationalFunctional_boundaryCombination_eval a (hT u hu) (hT w hw)
    · rw [Finset.hull_halfspaceGenerators, hThull, Finset.coe_insert, Set.image_insert_eq,
        PointedCone.dual_insert, inf_comm]
      congr 1; ext ψ; simp [g]

/-- **Dual-semigroup bipolarity**: a vector `v : V` belongs to a lattice-rational cone `σ` if and
only if every character in `dualSemigroup hi σ` is nonnegative at `v`. -/
theorem IsLatticeRational.mem_iff_forall_dualSemigroup_nonneg (hi : IsIntegralLattice i)
    (hσ : IsLatticeRational i σ) {v : V} :
    v ∈ σ ↔ ∀ m ∈ dualSemigroup hi σ, 0 ≤ hi.realCharacter m v := by
  refine ⟨fun hv m hm ↦ (mem_dualSemigroup hi m).mp hm hv, fun hv ↦ ?_⟩
  obtain ⟨s, rfl⟩ := isLatticeRational_iff.mp hσ
  obtain ⟨T, hT, hThull⟩ := exists_rational_generators_dual_image hi s
  rw [← PointedCone.dual_hull] at hThull
  have hfg : (PointedCone.hull ℝ (i '' (s : Set N))).FG :=
    Submodule.fg_span ((s : Set N).toFinite.image i)
  rw [← hfg.cone_dual_dual_flip_id, ← hThull, PointedCone.dual_hull]
  intro φ hφ
  obtain ⟨c, m, hc, hcm⟩ := exists_pos_smul_realCharacter (hT φ hφ)
  have hm_dual : m ∈ dualSemigroup hi (PointedCone.hull ℝ (i '' (s : Set N))) :=
    (mem_dualSemigroup hi m).mpr fun x hx ↦ by
      have hmem : φ ∈ PointedCone.hull ℝ (T : Set (Module.Dual ℝ V)) := PointedCone.subset_hull hφ
      rw [hThull] at hmem
      have : 0 ≤ (c • φ) x := mul_nonneg hc.le (hmem hx)
      rwa [hcm] at this
  have hmv := hv m hm_dual
  rw [← hcm, LinearMap.smul_apply, smul_eq_mul] at hmv
  exact nonneg_of_mul_nonneg_right hmv hc

end RationalConeBipolarity

end PaperLib.AlgebraicGeometry.Tropical
