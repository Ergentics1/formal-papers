module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import TauCeti.Topology.Algebra.Module.LinearPMap.Intertwining
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Yosida
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Operator-Lipschitz Calculus and Extended Commutators for Unbounded Operators

Algebraic, resolvent, adjoint, and inverse calculus for `D`-Lipschitz bounded operators on a
complex Hilbert space, spectral invariance of the unital `⋆`-subalgebra `Lip(D)`, permanence of
`IsOperatorLipschitz` and resolvents under unitary conjugation and bounded additive perturbations,
and a negative `ℓ²(ℕ, ℂ)` witness exhibiting a self-adjoint operator with a non-Lipschitz bounded
operator.

## Main declarations

* `LinearPMap.IsOperatorLipschitz`, `LinearPMap.commutatorCLM`,
  `LinearPMap.lipschitzStarSubalgebra`
* `LinearPMap.mul_resolvent_sub_resolvent_mul`, `LinearPMap.resolvent_mul_sub_mul_resolvent`
* `LinearPMap.IsOperatorLipschitz.star`, `LinearPMap.commutatorCLM_star`,
  `LinearPMap.IsOperatorLipschitz.units_inv`, `LinearPMap.commutatorCLM_units_inv`,
  `LinearPMap.spectrum_lipschitzStarSubalgebra_mk`
* `LinearPMap.IsOperatorLipschitz.unitaryConj`,
  `LinearPMap.resolvent_unitaryConj_eq_conjStarAlgEquiv`,
  `LinearPMap.IsOperatorLipschitz.vadd`, `LinearPMap.commutatorCLM_vadd`,
  `LinearPMap.resolvent_vadd_eq_resolvent_mul`
* `LinearPMap.exists_isSelfAdjoint_not_isOperatorLipschitz_l2`
-/

public section
noncomputable section
open Complex Filter
open scoped ENNReal Topology InnerProductSpace ComplexStarModule lp

namespace LinearPMap
section OperatorLipschitz
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
/-- `T : H →L[ℂ] H` is **`D`-Lipschitz** if `T(dom D) ⊆ dom D` and `D(T x) - T(D x)` is bounded. -/
@[expose] def IsOperatorLipschitz (D : H →ₗ.[ℂ] H) (T : H →L[ℂ] H) : Prop :=
  ∃ (hdom : ∀ x : D.domain, T x ∈ D.domain) (C : ℝ),
    0 ≤ C ∧ ∀ x : D.domain, ‖D ⟨T x, hdom x⟩ - T (D x)‖ ≤ C * ‖(x : H)‖

/-- Characterization of `D.IsOperatorLipschitz T` via domain invariance and a uniform commutator
norm bound on `D.domain`. -/
@[grind =] theorem isOperatorLipschitz_iff {D : H →ₗ.[ℂ] H} {T : H →L[ℂ] H} :
    D.IsOperatorLipschitz T ↔ ∃ (hdom : ∀ x : D.domain, T x ∈ D.domain) (C : ℝ),
      0 ≤ C ∧ ∀ x : D.domain, ‖D ⟨T x, hdom x⟩ - T (D x)‖ ≤ C * ‖(x : H)‖ := Iff.rfl

/-- A `D`-Lipschitz bounded operator maps `D.domain` into `D.domain`. -/
theorem IsOperatorLipschitz.map_mem_domain {D : H →ₗ.[ℂ] H} {T : H →L[ℂ] H}
    (hT : D.IsOperatorLipschitz T) (x : D.domain) : T x ∈ D.domain := hT.choose x

/-- A `D`-Lipschitz bounded operator admits a nonnegative commutator norm bound on `D.domain`. -/
theorem IsOperatorLipschitz.exists_norm_sub_le {D : H →ₗ.[ℂ] H} {T : H →L[ℂ] H}
    (hT : D.IsOperatorLipschitz T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : D.domain, ‖D ⟨T x, hT.map_mem_domain x⟩ - T (D x)‖ ≤ C * ‖(x : H)‖ :=
  hT.choose_spec

private def commutatorDomainCLM {D : H →ₗ.[ℂ] H} {T : H →L[ℂ] H}
    (hT : D.IsOperatorLipschitz T) : D.domain →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun x := D ⟨T x, hT.map_mem_domain x⟩ - T (D x)
      map_add' x y := by
        rw [show (⟨T (x + y : D.domain), _⟩ : D.domain) = ⟨T x, hT.map_mem_domain x⟩ +
          ⟨T y, hT.map_mem_domain y⟩ from Subtype.ext (by simp), D.map_add, D.map_add, T.map_add]
        abel
      map_smul' c x := by
        rw [show (⟨T (c • x : D.domain), _⟩ : D.domain) = c • ⟨T x, hT.map_mem_domain x⟩ from
          Subtype.ext (by simp), D.map_smul, D.map_smul, T.map_smul, RingHom.id_apply, smul_sub] }
    hT.exists_norm_sub_le.choose hT.exists_norm_sub_le.choose_spec.2

/-- The unique continuous linear extension `[D, T]_ext : H →L[ℂ] H` from a dense `D.domain`. -/
def commutatorCLM [CompleteSpace H] (D : H →ₗ.[ℂ] H) {T : H →L[ℂ] H}
    (hdense : Dense (D.domain : Set H)) (hT : D.IsOperatorLipschitz T) : H →L[ℂ] H := by
  classical exact if h : Dense (D.domain : Set H) then
    (commutatorDomainCLM hT).extend (Submodule.subtypeL D.domain) else False.elim (h hdense)

private theorem commutatorCLM_eq_extend [CompleteSpace H] (D : H →ₗ.[ℂ] H) {T : H →L[ℂ] H}
    (hd : Dense (D.domain : Set H)) (hT : D.IsOperatorLipschitz T) :
    D.commutatorCLM hd hT = (commutatorDomainCLM hT).extend (Submodule.subtypeL D.domain) := by
  classical dsimp [commutatorCLM]; split_ifs; rfl

/-- On `x : D.domain`, the extended commutator `D.commutatorCLM hd hT` evaluates to
`D ⟨T x, hT.map_mem_domain x⟩ - T (D x)`. -/
@[simp, grind =] theorem commutatorCLM_apply_coe [CompleteSpace H] (D : H →ₗ.[ℂ] H) {T : H →L[ℂ] H}
    (hd : Dense (D.domain : Set H)) (hT : D.IsOperatorLipschitz T) (x : D.domain) :
    D.commutatorCLM hd hT (x : H) = D ⟨T x, hT.map_mem_domain x⟩ - T (D x) := by
  rw [commutatorCLM_eq_extend]; exact ContinuousLinearMap.extend_eq (commutatorDomainCLM hT)
    hd.denseRange_val isUniformEmbedding_subtype_val.isUniformInducing x

/-- Uniqueness of `D.commutatorCLM hd hT` on a dense domain. -/
theorem commutatorCLM_unique [CompleteSpace H] (D : H →ₗ.[ℂ] H) {T K : H →L[ℂ] H}
    (hd : Dense (D.domain : Set H)) (hT : D.IsOperatorLipschitz T)
    (hK : ∀ x : D.domain, K (x : H) = D ⟨T x, hT.map_mem_domain x⟩ - T (D x)) :
    D.commutatorCLM hd hT = K := by
  rw [commutatorCLM_eq_extend]; exact ContinuousLinearMap.extend_unique (commutatorDomainCLM hT)
    hd.denseRange_val isUniformEmbedding_subtype_val.isUniformInducing K (by ext x; exact hK x)

/-- Congruence of `D.commutatorCLM` in the bounded operator argument. -/
theorem commutatorCLM_congr [CompleteSpace H] {D : H →ₗ.[ℂ] H} {S T : H →L[ℂ] H}
    (hd : Dense (D.domain : Set H)) (hS : D.IsOperatorLipschitz S) (hT : D.IsOperatorLipschitz T)
    (h : S = T) : D.commutatorCLM hd hS = D.commutatorCLM hd hT := by subst h; rfl

/-- Operator-norm bound for `D.commutatorCLM hd hT` from a pointwise bound on `D.domain`. -/
theorem norm_commutatorCLM_le_of_bound [CompleteSpace H] {D : H →ₗ.[ℂ] H} {T : H →L[ℂ] H}
    (hd : Dense (D.domain : Set H)) (hT : D.IsOperatorLipschitz T) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x : D.domain, ‖D ⟨T x, hT.map_mem_domain x⟩ - T (D x)‖ ≤ C * ‖(x : H)‖) :
    ‖D.commutatorCLM hd hT‖ ≤ C :=
  (D.commutatorCLM hd hT).opNorm_le_bound hC <| isClosed_property hd.denseRange_val
    (isClosed_le (by fun_prop) (by fun_prop)) fun x ↦ by simpa using hb x

/-- Zero is `D`-Lipschitz for every partial linear operator `D`. -/
theorem IsOperatorLipschitz.zero (D : H →ₗ.[ℂ] H) : D.IsOperatorLipschitz (0 : H →L[ℂ] H) :=
  ⟨fun _ ↦ D.domain.zero_mem, 0, le_rfl, fun x ↦ by
    rw [show (⟨(0 : H →L[ℂ] H) x, _⟩ : D.domain) = 0 from Subtype.ext (by simp), D.map_zero]; simp⟩

/-- The identity bounded operator `1` is `D`-Lipschitz. -/
theorem IsOperatorLipschitz.one (D : H →ₗ.[ℂ] H) : D.IsOperatorLipschitz (1 : H →L[ℂ] H) :=
  ⟨fun x ↦ x.2, 0, le_rfl, fun x ↦ by
    rw [show (⟨(1 : H →L[ℂ] H) x, x.2⟩ : D.domain) = x from Subtype.ext (by simp)]; simp⟩

/-- The identity `ContinuousLinearMap.id ℂ H` is `D`-Lipschitz. -/
theorem IsOperatorLipschitz.id (D : H →ₗ.[ℂ] H) :
    D.IsOperatorLipschitz (ContinuousLinearMap.id ℂ H) := IsOperatorLipschitz.one D

/-- Every bounded operator is `D`-Lipschitz when `D = (F : H →ₗ[ℂ] H).toPMap ⊤`. -/
theorem IsOperatorLipschitz.toPMap_top (F T : H →L[ℂ] H) :
    ((F : H →ₗ[ℂ] H).toPMap ⊤).IsOperatorLipschitz T :=
  ⟨fun _ ↦ Submodule.mem_top, ‖F * T - T * F‖, norm_nonneg _, fun ⟨x, _⟩ ↦ by
    simpa [_root_.sub_apply, mul_apply_eq_comp] using (F * T - T * F).le_opNorm x⟩

/-- Sum of `D`-Lipschitz bounded operators is `D`-Lipschitz. -/
theorem IsOperatorLipschitz.add {D : H →ₗ.[ℂ] H} {S T : H →L[ℂ] H} (hS : D.IsOperatorLipschitz S)
    (hT : D.IsOperatorLipschitz T) : D.IsOperatorLipschitz (S + T) := by
  obtain ⟨CS, hCS0, hCS⟩ := hS.exists_norm_sub_le; obtain ⟨CT, hCT0, hCT⟩ := hT.exists_norm_sub_le
  refine ⟨fun x ↦ D.domain.add_mem (hS.map_mem_domain x) (hT.map_mem_domain x), CS + CT,
    add_nonneg hCS0 hCT0, fun x ↦ ?_⟩
  rw [show D ⟨(S + T) x, _⟩ - (S + T) (D x) = (D ⟨S x, hS.map_mem_domain x⟩ - S (D x)) +
      (D ⟨T x, hT.map_mem_domain x⟩ - T (D x)) by
    rw [show (⟨(S + T) x, _⟩ : D.domain) = ⟨S x, hS.map_mem_domain x⟩ +
      ⟨T x, hT.map_mem_domain x⟩ from Subtype.ext (by simp), D.map_add, _root_.add_apply]; abel,
    add_mul]; exact (norm_add_le _ _).trans (add_le_add (hCS x) (hCT x))

/-- Scalar multiple of a `D`-Lipschitz bounded operator is `D`-Lipschitz. -/
theorem IsOperatorLipschitz.smul {D : H →ₗ.[ℂ] H} {T : H →L[ℂ] H} (c : ℂ)
    (hT : D.IsOperatorLipschitz T) : D.IsOperatorLipschitz (c • T) := by
  obtain ⟨C, hC0, hC⟩ := hT.exists_norm_sub_le
  refine ⟨fun x ↦ D.domain.smul_mem c (hT.map_mem_domain x), ‖c‖ * C,
    mul_nonneg (norm_nonneg c) hC0, fun x ↦ ?_⟩
  rw [show (⟨(c • T) x, _⟩ : D.domain) = c • ⟨T x, hT.map_mem_domain x⟩ from Subtype.ext (by simp),
    D.map_smul, _root_.smul_apply, ← smul_sub, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)

/-- Negation of a `D`-Lipschitz bounded operator is `D`-Lipschitz. -/
theorem IsOperatorLipschitz.neg {D : H →ₗ.[ℂ] H} {T : H →L[ℂ] H} (hT : D.IsOperatorLipschitz T) :
    D.IsOperatorLipschitz (-T) := by simpa using hT.smul (-1 : ℂ)

/-- Difference of `D`-Lipschitz bounded operators is `D`-Lipschitz. -/
theorem IsOperatorLipschitz.sub {D : H →ₗ.[ℂ] H} {S T : H →L[ℂ] H} (hS : D.IsOperatorLipschitz S)
    (hT : D.IsOperatorLipschitz T) : D.IsOperatorLipschitz (S - T) :=
  sub_eq_add_neg S T ▸ hS.add hT.neg

/-- Product of `D`-Lipschitz bounded operators is `D`-Lipschitz. -/
theorem IsOperatorLipschitz.mul {D : H →ₗ.[ℂ] H} {S T : H →L[ℂ] H} (hS : D.IsOperatorLipschitz S)
    (hT : D.IsOperatorLipschitz T) : D.IsOperatorLipschitz (S * T) := by
  obtain ⟨CS, hCS0, hCS⟩ := hS.exists_norm_sub_le; obtain ⟨CT, hCT0, hCT⟩ := hT.exists_norm_sub_le
  have hdom (x : D.domain) : (S * T) x ∈ D.domain := hS.map_mem_domain ⟨T x, hT.map_mem_domain x⟩
  refine ⟨hdom, CS * ‖T‖ + ‖S‖ * CT,
    add_nonneg (mul_nonneg hCS0 (norm_nonneg T)) (mul_nonneg (norm_nonneg S) hCT0), fun x ↦ ?_⟩
  set tx : D.domain := ⟨T x, hT.map_mem_domain x⟩; rw [show D ⟨(S * T) x, hdom x⟩ - (S * T) (D x) =
      (D ⟨S tx, hS.map_mem_domain tx⟩ - S (D tx)) + S (D tx - T (D x)) by
    rw [show (⟨(S * T) x, hdom x⟩ : D.domain) = ⟨S tx, hS.map_mem_domain tx⟩ from rfl,
      mul_apply_eq_comp, S.map_sub]; abel, add_mul]; exact (norm_add_le _ _).trans (add_le_add
    ((hCS tx).trans ((mul_le_mul_of_nonneg_left (T.le_opNorm x) hCS0).trans_eq (mul_assoc ..).symm))
    ((S.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hCT x) (norm_nonneg S)).trans_eq (mul_assoc ..).symm)))

section CompleteSpace
variable [CompleteSpace H] {D : H →ₗ.[ℂ] H} {S T : H →L[ℂ] H}
/-- The extended commutator of `D` with the zero operator vanishes. -/
@[simp] theorem commutatorCLM_zero (hd : Dense (D.domain : Set H))
    (h0 : D.IsOperatorLipschitz (0 : H →L[ℂ] H)) : D.commutatorCLM hd h0 = 0 :=
  D.commutatorCLM_unique hd h0 fun x ↦ by
    rw [show (⟨(0 : H →L[ℂ] H) x, _⟩ : D.domain) = 0 from Subtype.ext (by simp), D.map_zero]; simp

/-- The extended commutator of `D` with the identity operator `1` vanishes. -/
@[simp] theorem commutatorCLM_one (hd : Dense (D.domain : Set H))
    (h1 : D.IsOperatorLipschitz (1 : H →L[ℂ] H)) : D.commutatorCLM hd h1 = 0 :=
  D.commutatorCLM_unique hd h1 fun x ↦ by
    rw [show (⟨(1 : H →L[ℂ] H) x, _⟩ : D.domain) = x from Subtype.ext (by simp)]; simp

/-- The extended commutator of `D` with `ContinuousLinearMap.id ℂ H` vanishes. -/
theorem commutatorCLM_id (hd : Dense (D.domain : Set H))
    (h1 : D.IsOperatorLipschitz (ContinuousLinearMap.id ℂ H)) : D.commutatorCLM hd h1 = 0 :=
  commutatorCLM_one hd h1

/-- If `T` intertwines `D` with itself, `[D, T]_ext = 0`. -/
theorem commutatorCLM_eq_zero_of_intertwines (hd : Dense (D.domain : Set H))
    (hT : D.IsOperatorLipschitz T) (hi : D.Intertwines D T) : D.commutatorCLM hd hT = 0 :=
  D.commutatorCLM_unique hd hT fun x ↦ by
    rw [show (⟨T x, hT.map_mem_domain x⟩ : D.domain) = ⟨T x, hi.mem_domain x⟩ from rfl,
      ← hi.apply_eq x, sub_self, _root_.zero_apply]

/-- Additivity of the extended commutator: `[D, S + T]_ext = [D, S]_ext + [D, T]_ext`. -/
@[simp] theorem commutatorCLM_add (hd : Dense (D.domain : Set H)) (hS : D.IsOperatorLipschitz S)
    (hT : D.IsOperatorLipschitz T) (hST : D.IsOperatorLipschitz (S + T)) :
    D.commutatorCLM hd hST = D.commutatorCLM hd hS + D.commutatorCLM hd hT :=
  D.commutatorCLM_unique hd hST fun x ↦ by
    rw [_root_.add_apply, commutatorCLM_apply_coe, commutatorCLM_apply_coe,
      show (⟨(S + T) x, _⟩ : D.domain) = ⟨S x, hS.map_mem_domain x⟩ + ⟨T x, hT.map_mem_domain x⟩
        from Subtype.ext (by simp), D.map_add, _root_.add_apply]; abel

/-- Complex scalar homogeneity of the extended commutator: `[D, c • T]_ext = c • [D, T]_ext`. -/
@[simp] theorem commutatorCLM_smul (hd : Dense (D.domain : Set H)) (c : ℂ)
    (hT : D.IsOperatorLipschitz T) (hcT : D.IsOperatorLipschitz (c • T)) :
    D.commutatorCLM hd hcT = c • D.commutatorCLM hd hT := D.commutatorCLM_unique hd hcT fun x ↦ by
  rw [_root_.smul_apply, commutatorCLM_apply_coe, show (⟨(c • T) x, _⟩ : D.domain) =
    c • ⟨T x, hT.map_mem_domain x⟩ from Subtype.ext (by simp), D.map_smul, _root_.smul_apply,
    smul_sub]

/-- Negation rule for the extended commutator: `[D, -T]_ext = -[D, T]_ext`. -/
@[simp] theorem commutatorCLM_neg (hd : Dense (D.domain : Set H)) (hT : D.IsOperatorLipschitz T)
    (hneg : D.IsOperatorLipschitz (-T)) : D.commutatorCLM hd hneg = -D.commutatorCLM hd hT := by
  simpa using D.commutatorCLM_smul hd (-1 : ℂ) hT (by simpa using hneg)

/-- Subtraction rule for the extended commutator: `[D, S - T]_ext = [D, S]_ext - [D, T]_ext`. -/
@[simp] theorem commutatorCLM_sub (hd : Dense (D.domain : Set H)) (hS : D.IsOperatorLipschitz S)
    (hT : D.IsOperatorLipschitz T) (hST : D.IsOperatorLipschitz (S - T)) :
    D.commutatorCLM hd hST = D.commutatorCLM hd hS - D.commutatorCLM hd hT := by
  rw [commutatorCLM_congr hd hST (hS.add hT.neg) (sub_eq_add_neg S T),
    D.commutatorCLM_add hd hS hT.neg, D.commutatorCLM_neg hd hT, sub_eq_add_neg]

/-- **Leibniz rule**: `[D, S T]_ext = [D, S]_ext T + S [D, T]_ext`. -/
@[simp] theorem commutatorCLM_mul (hd : Dense (D.domain : Set H)) (hS : D.IsOperatorLipschitz S)
    (hT : D.IsOperatorLipschitz T) (hST : D.IsOperatorLipschitz (S * T)) :
    D.commutatorCLM hd hST = D.commutatorCLM hd hS * T + S * D.commutatorCLM hd hT :=
  D.commutatorCLM_unique hd hST fun x ↦ by
    set tx : D.domain := ⟨T x, hT.map_mem_domain x⟩
    rw [_root_.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, D.commutatorCLM_apply_coe hd hS tx,
      D.commutatorCLM_apply_coe hd hT x, S.map_sub,
      show (⟨(S * T) x, hST.map_mem_domain x⟩ : D.domain) = ⟨S tx, hS.map_mem_domain tx⟩ from rfl]
    abel

/-- **Exact resolvent commutator identity**: `T R_z - R_z T = -R_z [D, T]_ext R_z`. -/
theorem mul_resolvent_sub_resolvent_mul (hd : Dense (D.domain : Set H))
    (hT : D.IsOperatorLipschitz T) {z : ℂ} (hz : z ∈ D.resolventSet) :
    T * D.resolvent z - D.resolvent z * T =
      -(D.resolvent z * D.commutatorCLM hd hT * D.resolvent z) := by
  ext y; set x : D.domain := ⟨D.resolvent z y, D.resolvent_mem_domain hz y⟩
  have hleft := D.resolvent_smul_sub_apply hz ⟨T x, hT.map_mem_domain x⟩
  change D.resolvent z (z • T (x : H) - D ⟨T x, hT.map_mem_domain x⟩) = T (x : H) at hleft
  rw [show z • T (x : H) - D ⟨T x, hT.map_mem_domain x⟩ = T y - D.commutatorCLM hd hT (x : H) by
      rw [← D.smul_sub_apply_resolvent hz y, T.map_sub, T.map_smul, commutatorCLM_apply_coe]; abel,
    ContinuousLinearMap.map_sub, show (x : H) = D.resolvent z y from rfl] at hleft
  simp only [_root_.sub_apply, _root_.neg_apply, mul_apply_eq_comp]; rw [← hleft]; abel

/-- Symmetric resolvent commutator identity: `R_z T - T R_z = R_z [D, T]_ext R_z`. -/
theorem resolvent_mul_sub_mul_resolvent (hd : Dense (D.domain : Set H))
    (hT : D.IsOperatorLipschitz T) {z : ℂ} (hz : z ∈ D.resolventSet) :
    D.resolvent z * T - T * D.resolvent z =
      D.resolvent z * D.commutatorCLM hd hT * D.resolvent z := by
  rw [← neg_sub, mul_resolvent_sub_resolvent_mul hd hT hz, neg_neg]
end CompleteSpace
end OperatorLipschitz

section SelfAdjointCalculus
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : H →ₗ.[ℂ] H} {S T : H →L[ℂ] H}
private theorem isOperatorLipschitz_of_inner_pair (hD : IsSelfAdjoint D) (B W : H →L[ℂ] H)
    (hpair : ∀ y x : D.domain, ⟪B (D y) - W (y : H), (x : H)⟫_ℂ = ⟪B (y : H), D x⟫_ℂ) :
    D.IsOperatorLipschitz B ∧ ∀ hB : D.IsOperatorLipschitz B,
      D.commutatorCLM hD.dense_domain hB = -W := by
  have hdom (y : D.domain) : B y ∈ D.domain := by
    have hm := D.mem_adjoint_domain_of_exists _ ⟨B (D y) - W (y : H), hpair y⟩
    rwa [LinearPMap.isSelfAdjoint_def.mp hD] at hm
  have heval (hdom' : ∀ y : D.domain, B y ∈ D.domain) (y : D.domain) :
      D ⟨B y, hdom' y⟩ = B (D y) - W (y : H) := by
    have hm : B (y : H) ∈ D†.domain := (LinearPMap.isSelfAdjoint_def.mp hD).symm ▸ hdom' y
    exact (LinearPMap.congr_fun (LinearPMap.isSelfAdjoint_def.mp hD) hm (hdom' y)).symm.trans
      (D.adjoint_apply_eq hD.dense_domain ⟨B y, hm⟩ (hpair y))
  refine ⟨⟨hdom, ‖W‖, norm_nonneg _, fun y ↦ ?_⟩, fun hB ↦ D.commutatorCLM_unique hD.dense_domain
    hB fun y ↦ by rw [heval hB.map_mem_domain y, _root_.neg_apply]; abel⟩
  rw [heval hdom y, sub_sub_cancel_left, norm_neg]; exact W.le_opNorm (y : H)

private theorem inner_star_commutator_pair (hD : IsSelfAdjoint D) (hT : D.IsOperatorLipschitz T)
    (y x : D.domain) :
    ⟪(Star.star T) (D y) - (Star.star (D.commutatorCLM hD.dense_domain hT)) (y : H), (x : H)⟫_ℂ =
      ⟪(Star.star T) (y : H), D x⟫_ℂ := by
  rw [inner_sub_left, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    hD.isFormalAdjoint y ⟨T x, hT.map_mem_domain x⟩, ← inner_sub_right, commutatorCLM_apply_coe,
    sub_sub_cancel, ContinuousLinearMap.adjoint_inner_left]

/-- If `D` is self-adjoint and `T` is `D`-Lipschitz, then `star T` is `D`-Lipschitz. -/
protected theorem IsOperatorLipschitz.star (hD : IsSelfAdjoint D) (hT : D.IsOperatorLipschitz T) :
    D.IsOperatorLipschitz (Star.star T) :=
  (isOperatorLipschitz_of_inner_pair hD _ _ (inner_star_commutator_pair hD hT)).1

/-- For self-adjoint `D`, `[D, star T]_ext = -star [D, T]_ext`. -/
@[simp] theorem commutatorCLM_star (hD : IsSelfAdjoint D) (hT : D.IsOperatorLipschitz T)
    (hTs : D.IsOperatorLipschitz (Star.star T)) :
    D.commutatorCLM hD.dense_domain hTs = -Star.star (D.commutatorCLM hD.dense_domain hT) :=
  (isOperatorLipschitz_of_inner_pair hD _ _ (inner_star_commutator_pair hD hT)).2 hTs

/-- Taking the Hilbert-space adjoint of `[D, T]_ext` negates `[D, T^*]_ext`. -/
theorem star_commutatorCLM (hD : IsSelfAdjoint D) (hT : D.IsOperatorLipschitz T) :
    Star.star (D.commutatorCLM hD.dense_domain hT) =
      -D.commutatorCLM hD.dense_domain (hT.star hD) := by
  rw [commutatorCLM_star hD hT (hT.star hD), neg_neg]

/-- Taking the Hilbert-space adjoint preserves the operator norm of the extended commutator. -/
theorem norm_commutatorCLM_star (hD : IsSelfAdjoint D) (hT : D.IsOperatorLipschitz T)
    (hTs : D.IsOperatorLipschitz (Star.star T)) :
    ‖D.commutatorCLM hD.dense_domain hTs‖ = ‖D.commutatorCLM hD.dense_domain hT‖ := by
  rw [commutatorCLM_star hD hT hTs, norm_neg, norm_star]

/-- The unital `⋆`-subalgebra `Lip(D)` of `D`-Lipschitz bounded operators on `H`. -/
@[expose] def lipschitzStarSubalgebra (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) :
    StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {T | D.IsOperatorLipschitz T}; mul_mem' ha hb := ha.mul hb
  one_mem' := IsOperatorLipschitz.one D; add_mem' ha hb := ha.add hb
  zero_mem' := IsOperatorLipschitz.zero D; star_mem' ha := ha.star hD
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]; exact (IsOperatorLipschitz.one D).smul c

/-- Membership in `D.lipschitzStarSubalgebra hD` is equivalent to `D.IsOperatorLipschitz`. -/
@[simp, grind =] theorem mem_lipschitzStarSubalgebra_iff {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    {T : H →L[ℂ] H} : T ∈ D.lipschitzStarSubalgebra hD ↔ D.IsOperatorLipschitz T := Iff.rfl

private theorem inner_units_inv_commutator_pair (hD : IsSelfAdjoint D) (u : (H →L[ℂ] H)ˣ)
    (hu : D.IsOperatorLipschitz (u : H →L[ℂ] H)) (y x : D.domain) :
    ⟪(↑u⁻¹ : H →L[ℂ] H) (D y) -
        ((↑u⁻¹ : H →L[ℂ] H) * D.commutatorCLM hD.dense_domain hu * (↑u⁻¹ : H →L[ℂ] H)) (y : H),
      (x : H)⟫_ℂ = ⟪(↑u⁻¹ : H →L[ℂ] H) (y : H), D x⟫_ℂ := by
  set T : H →L[ℂ] H := (u : H →L[ℂ] H); set S : H →L[ℂ] H := (↑u⁻¹ : H →L[ℂ] H)
  set K : H →L[ℂ] H := D.commutatorCLM hD.dense_domain hu
  let N (r : ℝ) : H →L[ℂ] H := (I * (r : ℂ)) • D.resolvent (I * r)
  have hTS : T * S = 1 := u.val_inv; have hST : S * T = 1 := u.inv_val
  have hyosida (r : ℝ) (hr : r ≠ 0) :
      D.imaginaryYosidaApproximation r * S - S * D.imaginaryYosidaApproximation r =
        -(S * N r * K * N r * S) := by
    set R := D.resolvent (I * r)
    have hRcomm := mul_resolvent_sub_resolvent_mul hD.dense_domain hu (hD.mem_resolventSet_I_mul hr)
    have hSR : R * S - S * R = -(S * R * K * R * S) := by
      calc R * S - S * R = S * (T * R - R * T) * S := by
            simp only [mul_sub, sub_mul, ← mul_assoc, hST, one_mul]
            simp only [mul_assoc, hTS, mul_one]
        _ = -(S * R * K * R * S) := by
            rw [hRcomm]; dsimp only [R, K]; simp only [mul_neg, neg_mul, mul_assoc]
    rw [D.imaginaryYosidaApproximation_def, show (-((r : ℂ) ^ 2 • R) - (I * (r : ℂ)) • 1) * S -
        S * (-((r : ℂ) ^ 2 • R) - (I * (r : ℂ)) • 1) = -((r : ℂ) ^ 2 • (R * S - S * R)) by
        simp only [sub_mul, mul_sub, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, one_mul,
          mul_one]; module, hSR, show (r : ℂ) ^ 2 = -((I * (r : ℂ)) * (I * (r : ℂ))) by
        calc (r : ℂ) ^ 2 = -(I ^ 2 * (r : ℂ) ^ 2) := by simp
          _ = -((I * (r : ℂ)) * (I * (r : ℂ))) := by ring]
    dsimp only [N, R]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]; module
  have hlim_rhs := Filter.Tendsto.inner (𝕜 := ℂ) (tendsto_const_nhds (x := S (y : H))) <|
    (hD.tendsto_imaginaryYosidaApproximation_apply x).comp
      (Homeomorph.neg ℝ).isClosedEmbedding.tendsto_cocompact
  let G (r : ℝ) : H := S (D.imaginaryYosidaApproximation r (y : H)) - S (N r (K (N r (S (y : H)))))
  have hG_eq : (fun r : ℝ ↦ ⟪G r, (x : H)⟫_ℂ) =ᶠ[cocompact ℝ]
      (fun r : ℝ ↦ ⟪S (y : H), D.imaginaryYosidaApproximation (-r) (x : H)⟫_ℂ) := by
    filter_upwards [show ∀ᶠ r : ℝ in cocompact ℝ, r ≠ 0 by
      simpa using (isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with r hr
    have hcomm := congrArg (fun L : H →L[ℂ] H ↦ L (y : H)) (hyosida r hr)
    simp only [_root_.sub_apply, _root_.neg_apply, mul_apply_eq_comp] at hcomm
    rw [← hD.adjoint_imaginaryYosidaApproximation r, ContinuousLinearMap.adjoint_inner_right,
      show D.imaginaryYosidaApproximation r (S (y : H)) = G r by
        dsimp only [G]; rw [sub_eq_iff_eq_add.mp hcomm]; abel]
  have hlim_G : Tendsto G (cocompact ℝ) (𝓝 (S (D y) - (S * K * S) (y : H))) := by
    refine (S.continuous.tendsto _ |>.comp (hD.tendsto_imaginaryYosidaApproximation_apply y)).sub ?_
    have hN (z : H) : Tendsto (fun r : ℝ ↦ N r z) (cocompact ℝ) (𝓝 z) := by
      simpa [N, _root_.smul_apply] using hD.tendsto_smul_resolvent_I_mul_apply z
    have h2 := (K.continuous.tendsto _).comp (hN (S (y : H)))
    have hm := (squeeze_zero_norm (fun r ↦ ((N r).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (hD.norm_smul_resolvent_I_mul_le_one r)
        (norm_nonneg _)).trans_eq (one_mul _)))
      (by simpa using tendsto_iff_norm_sub_tendsto_zero.mp h2)).add (hN (K (S (y : H))))
    rw [zero_add, show (fun r : ℝ ↦ N r (K (N r (S y)) - K (S y)) + N r (K (S y))) =
      fun r ↦ N r (K (N r (S y))) by ext r; rw [← (N r).map_add, sub_add_cancel]] at hm
    simpa only [Function.comp_def, mul_apply_eq_comp] using (S.continuous.tendsto _).comp hm
  exact tendsto_nhds_unique (Filter.Tendsto.inner hlim_G tendsto_const_nhds)
    (hlim_rhs.congr' hG_eq.symm)

/-- **Inverse closure of `Lip(D)`**: if `u : (H →L[ℂ] H)ˣ` is `D`-Lipschitz, so is `↑u⁻¹`. -/
theorem IsOperatorLipschitz.units_inv (hD : IsSelfAdjoint D) (u : (H →L[ℂ] H)ˣ)
    (hu : D.IsOperatorLipschitz (u : H →L[ℂ] H)) : D.IsOperatorLipschitz (↑u⁻¹ : H →L[ℂ] H) :=
  (isOperatorLipschitz_of_inner_pair hD _ _ (inner_units_inv_commutator_pair hD u hu)).1

/-- Inverse closure of `Lip(D)` formulated with `Ring.inverse` under `IsUnit T`. -/
theorem IsOperatorLipschitz.ringInverse (hD : IsSelfAdjoint D) (hT : D.IsOperatorLipschitz T)
    (hu : IsUnit T) : D.IsOperatorLipschitz (Ring.inverse T) := by
  rcases hu with ⟨u, rfl⟩; rw [Ring.inverse_unit]; exact IsOperatorLipschitz.units_inv hD u hT

/-- Exact commutator formula `[D, u⁻¹]_ext = -u⁻¹ [D, u]_ext u⁻¹` for an invertible `u ∈ Lip(D)`. -/
theorem commutatorCLM_units_inv (hD : IsSelfAdjoint D) (u : (H →L[ℂ] H)ˣ)
    (hu : D.IsOperatorLipschitz (u : H →L[ℂ] H)) (hi : D.IsOperatorLipschitz (↑u⁻¹ : H →L[ℂ] H)) :
    D.commutatorCLM hD.dense_domain hi =
      -((↑u⁻¹ : H →L[ℂ] H) * D.commutatorCLM hD.dense_domain hu * (↑u⁻¹ : H →L[ℂ] H)) :=
  (isOperatorLipschitz_of_inner_pair hD _ _ (inner_units_inv_commutator_pair hD u hu)).2 hi

/-- Operator-norm estimate `‖[D, u⁻¹]_ext‖ ≤ ‖u⁻¹‖² ‖[D, u]_ext‖`. -/
theorem norm_commutatorCLM_units_inv_le (hD : IsSelfAdjoint D) (u : (H →L[ℂ] H)ˣ)
    (hu : D.IsOperatorLipschitz (u : H →L[ℂ] H)) (hi : D.IsOperatorLipschitz (↑u⁻¹ : H →L[ℂ] H)) :
    ‖D.commutatorCLM hD.dense_domain hi‖ ≤
      ‖(↑u⁻¹ : H →L[ℂ] H)‖ ^ 2 * ‖D.commutatorCLM hD.dense_domain hu‖ := by
  rw [commutatorCLM_units_inv hD u hu hi, norm_neg]
  exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (norm_nonneg _))).trans_eq (by ring)

/-- An element of `D.lipschitzStarSubalgebra hD` is a unit iff its underlying operator is a unit
in `H →L[ℂ] H`. -/
@[simp] theorem isUnit_lipschitzStarSubalgebra_mk_iff (hD : IsSelfAdjoint D)
    (hT : D.IsOperatorLipschitz T) : IsUnit (⟨T, hT⟩ : D.lipschitzStarSubalgebra hD) ↔ IsUnit T :=
  ⟨fun h ↦ h.map (D.lipschitzStarSubalgebra hD).subtype, fun ⟨u, hu⟩ ↦ by
    subst hu; exact ⟨⟨⟨(u : H →L[ℂ] H), hT⟩, ⟨(↑u⁻¹ : H →L[ℂ] H),
      IsOperatorLipschitz.units_inv hD u hT⟩, Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩, rfl⟩⟩

/-- **Spectral invariance of `Lip(D)`**: the spectrum in `Lip(D)` equals the spectrum in `B(H)`. -/
@[simp] theorem spectrum_lipschitzStarSubalgebra_mk (hD : IsSelfAdjoint D)
    (hT : D.IsOperatorLipschitz T) :
    _root_.spectrum ℂ (⟨T, hT⟩ : D.lipschitzStarSubalgebra hD) = _root_.spectrum ℂ T := by
  ext z; simp only [_root_.spectrum.mem_iff, not_iff_not]
  exact isUnit_lipschitzStarSubalgebra_mk_iff hD
    (((D.lipschitzStarSubalgebra hD).algebraMap_mem z).sub hT)
end SelfAdjointCalculus

section PermanenceHelpers
variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
private theorem unitaryConj_apply_conjStarAlgEquiv {D : H →ₗ.[ℂ] H} {T : H →L[ℂ] H}
    (U : H ≃ₗᵢ[ℂ] H') (x : H') (hx : U.conjStarAlgEquiv T x ∈ (LinearPMap.unitaryConj U D).domain)
    (hy : T (U.symm x) ∈ D.domain) :
    LinearPMap.unitaryConj U D ⟨U.conjStarAlgEquiv T x, hx⟩ = U (D ⟨T (U.symm x), hy⟩) := by
  rw [unitaryConj_apply]; exact congrArg U (congrArg D (Subtype.ext (by simp)))

/-- Unitary conjugation transports `IsOperatorLipschitz` to `LinearPMap.unitaryConj U D`. -/
theorem IsOperatorLipschitz.unitaryConj {D : H →ₗ.[ℂ] H} {T : H →L[ℂ] H} (U : H ≃ₗᵢ[ℂ] H')
    (hT : D.IsOperatorLipschitz T) :
    (LinearPMap.unitaryConj U D).IsOperatorLipschitz (U.conjStarAlgEquiv T) := by
  obtain ⟨C, hC0, hC⟩ := hT.exists_norm_sub_le
  have hdom (x : (LinearPMap.unitaryConj U D).domain) :
      U.conjStarAlgEquiv T x ∈ (LinearPMap.unitaryConj U D).domain := by
    rw [mem_unitaryConj_domain_iff, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      U.symm_apply_apply]; exact hT.map_mem_domain ⟨U.symm x, (mem_unitaryConj_domain_iff).mp x.2⟩
  refine ⟨hdom, C, hC0, fun x ↦ ?_⟩
  set y : D.domain := ⟨U.symm x, (mem_unitaryConj_domain_iff).mp x.2⟩
  rw [unitaryConj_apply_conjStarAlgEquiv U x (hdom x) (hT.map_mem_domain y), unitaryConj_apply,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.symm_apply_apply, ← U.map_sub, U.norm_map]
  simpa [y] using hC y

/-- Unitary conjugation transports the resolvent operator via `U.conjStarAlgEquiv`. -/
theorem resolvent_unitaryConj_eq_conjStarAlgEquiv {D : H →ₗ.[ℂ] H} {z : ℂ} (U : H ≃ₗᵢ[ℂ] H')
    (hz : z ∈ D.resolventSet) :
    (LinearPMap.unitaryConj U D).resolvent z = U.conjStarAlgEquiv (D.resolvent z) := by
  have hR := D.isResolventAt_resolvent hz
  have hdom (y : H') : U.conjStarAlgEquiv (D.resolvent z) y ∈
      (LinearPMap.unitaryConj U D).domain := by
    rw [mem_unitaryConj_domain_iff, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      U.symm_apply_apply]; exact hR.mem_domain (U.symm y)
  refine resolvent_eq_of_isResolventAt ⟨hdom, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [unitaryConj_apply_conjStarAlgEquiv U y (hdom y) (hR.mem_domain (U.symm y)),
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, ← U.map_smul, ← U.map_sub,
      hR.smul_sub_apply (U.symm y), U.apply_symm_apply]
  · set y : D.domain := ⟨U.symm x, (mem_unitaryConj_domain_iff).mp x.2⟩
    rw [unitaryConj_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.symm.map_sub,
      U.symm.map_smul, U.symm_apply_apply]
    change U (D.resolvent z (z • (y : H) - D y)) = (x : H')
    rw [hR.apply_smul_sub y, U.apply_symm_apply]
end PermanenceHelpers

section VaddPermanence
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
/-- Adding a bounded operator `(V : H →ₗ[ℂ] H) +ᵥ D` preserves `IsOperatorLipschitz`. -/
theorem IsOperatorLipschitz.vadd {D : H →ₗ.[ℂ] H} {T : H →L[ℂ] H} (V : H →L[ℂ] H)
    (hT : D.IsOperatorLipschitz T) : ((V : H →ₗ[ℂ] H) +ᵥ D).IsOperatorLipschitz T := by
  obtain ⟨C, hC0, hC⟩ := hT.exists_norm_sub_le
  refine ⟨hT.map_mem_domain, C + ‖V * T - T * V‖, add_nonneg hC0 (norm_nonneg _), fun x ↦ ?_⟩
  rw [show ((V : H →ₗ[ℂ] H) +ᵥ D) ⟨T x, hT.map_mem_domain x⟩ - T (((V : H →ₗ[ℂ] H) +ᵥ D) x) =
      (D ⟨T x, hT.map_mem_domain x⟩ - T (D x)) + (V * T - T * V) x by
    rw [LinearPMap.vadd_apply (V : H →ₗ[ℂ] H) D ⟨T x, hT.map_mem_domain x⟩,
      LinearPMap.vadd_apply (V : H →ₗ[ℂ] H) D x, T.map_add, _root_.sub_apply, mul_apply_eq_comp,
      mul_apply_eq_comp]; simp only [ContinuousLinearMap.coe_coe]; abel, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC x) ((V * T - T * V).le_opNorm x))

/-- Commutator formula `[V + D, T]_ext = [D, T]_ext + (V T - T V)`. -/
theorem commutatorCLM_vadd [CompleteSpace H] {D : H →ₗ.[ℂ] H} {T : H →L[ℂ] H} (V : H →L[ℂ] H)
    (hd : Dense (D.domain : Set H)) (hT : D.IsOperatorLipschitz T)
    (hVT : ((V : H →ₗ[ℂ] H) +ᵥ D).IsOperatorLipschitz T) :
    ((V : H →ₗ[ℂ] H) +ᵥ D).commutatorCLM hd hVT = D.commutatorCLM hd hT + (V * T - T * V) :=
  ((V : H →ₗ[ℂ] H) +ᵥ D).commutatorCLM_unique hd hVT fun x ↦ by
    rw [LinearPMap.vadd_apply (V : H →ₗ[ℂ] H) D ⟨T x, hVT.map_mem_domain x⟩,
      LinearPMap.vadd_apply (V : H →ₗ[ℂ] H) D x, T.map_add, _root_.add_apply,
      D.commutatorCLM_apply_coe hd hT x, _root_.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
    abel

/-- **Second resolvent identity** `R(z, V + D) = R(z, D) (1 + V R(z, V + D))`. -/
theorem resolvent_vadd_eq_resolvent_mul {D : H →ₗ.[ℂ] H} {z : ℂ} (V : H →L[ℂ] H)
    (hz : z ∈ D.resolventSet) (hz' : z ∈ ((V : H →ₗ[ℂ] H) +ᵥ D).resolventSet) :
    ((V : H →ₗ[ℂ] H) +ᵥ D).resolvent z =
      D.resolvent z * (1 + V * ((V : H →ₗ[ℂ] H) +ᵥ D).resolvent z) := by
  ext y; set x : H := ((V : H →ₗ[ℂ] H) +ᵥ D).resolvent z y
  have hx : x ∈ D.domain := resolvent_mem_domain hz' y
  have hright : z • x - (V x + D ⟨x, hx⟩) = y := by
    have h := smul_sub_apply_resolvent hz' y; rwa [LinearPMap.vadd_apply _ D ⟨x, hx⟩] at h
  have hleft : D.resolvent z (y + V x) = x := by
    rw [show y + V x = z • x - D ⟨x, hx⟩ by rw [← hright]; abel]
    exact D.resolvent_smul_sub_apply hz ⟨x, hx⟩
  simpa only [mul_apply_eq_comp, _root_.add_apply, one_apply_eq_self, x] using hleft.symm
end VaddPermanence

section NegativeWitness
private abbrev l2Nat := lp (fun _ : ℕ ↦ ℂ) 2

private def expDiagPMap : l2Nat →ₗ.[ℂ] l2Nat where
  domain :=
    { carrier := {x | Memℓp (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℂ) * x n) 2}
      zero_mem' := by
        rw [Set.mem_ofPred_eq]; convert zero_memℓp (E := fun _ : ℕ ↦ ℂ) (p := 2) using 1
        ext n; simp
      add_mem' {x y} hx hy := by
        rw [Set.mem_ofPred_eq] at hx hy ⊢; convert hx.add hy using 1; ext n; simp [mul_add]
      smul_mem' c x hx := by
        rw [Set.mem_ofPred_eq] at hx ⊢
        convert hx.const_smul c using 1; ext n; simp [mul_left_comm] }
  toFun :=
    { toFun x := ⟨fun n : ℕ ↦ ((2 ^ n : ℕ) : ℂ) * (x : l2Nat) n, x.2⟩
      map_add' x y := by ext n; simp only [Submodule.coe_add, lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' c x := by
        ext n; simp only [SetLike.val_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_left_comm] }

@[simp] private theorem expDiagPMap_apply_coe (x : expDiagPMap.domain) (n : ℕ) :
    (expDiagPMap x : l2Nat) n = ((2 ^ n : ℕ) : ℂ) * (x : l2Nat) n := rfl

private theorem exp_shift_surjective (s : ℂ) (hs : |s.im| = 1) (φ : l2Nat) :
    ∃ ψ : expDiagPMap.domain, expDiagPMap ψ + s • (ψ : l2Nat) = φ := by
  have hnorm (n : ℕ) : 1 ≤ ‖((2 ^ n : ℕ) : ℂ) + s‖ :=
    (show (1 : ℝ) = |Complex.im (((2 ^ n : ℕ) : ℂ) + s)| by
      rw [Complex.add_im, Complex.natCast_im, zero_add, hs]).trans_le (Complex.abs_im_le_norm _)
  have hne (n : ℕ) : ((2 ^ n : ℕ) : ℂ) + s ≠ 0 := fun h ↦ by
    have := hnorm n; rw [h, norm_zero] at this; linarith
  have hd : Memℓp (fun n : ℕ ↦ (((2 ^ n : ℕ) : ℂ) + s)⁻¹) ∞ := memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩; dsimp only; rw [norm_inv]; exact inv_le_one_of_one_le₀ (hnorm n)⟩
  let ψ₀ : l2Nat := lp.diagonalCLM ⟨fun n ↦ (((2 ^ n : ℕ) : ℂ) + s)⁻¹, hd⟩ φ
  have hdom : ψ₀ ∈ expDiagPMap.domain := by
    change Memℓp (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℂ) * ψ₀ n) 2
    rw [show (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℂ) * ψ₀ n) = (φ : ℕ → ℂ) - s • (ψ₀ : ℕ → ℂ) by
      ext n; simp only [ψ₀, lp.diagonalCLM_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc ((2 ^ n : ℕ) : ℂ) * ((((2 ^ n : ℕ) : ℂ) + s)⁻¹ * φ n)
          = (((2 ^ n : ℕ) : ℂ) + s) * (((2 ^ n : ℕ) : ℂ) + s)⁻¹ * φ n -
              s * ((((2 ^ n : ℕ) : ℂ) + s)⁻¹ * φ n) := by ring
        _ = φ n - s * ((((2 ^ n : ℕ) : ℂ) + s)⁻¹ * φ n) := by rw [mul_inv_cancel₀ (hne n), one_mul]]
    exact (lp.memℓp φ).sub ((lp.memℓp ψ₀).const_smul s)
  refine ⟨⟨ψ₀, hdom⟩, ?_⟩
  ext n; simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    expDiagPMap_apply_coe, ψ₀, lp.diagonalCLM_apply]
  calc ((2 ^ n : ℕ) : ℂ) * ((((2 ^ n : ℕ) : ℂ) + s)⁻¹ * φ n) +
        s * ((((2 ^ n : ℕ) : ℂ) + s)⁻¹ * φ n)
      = (((2 ^ n : ℕ) : ℂ) + s) * (((2 ^ n : ℕ) : ℂ) + s)⁻¹ * φ n := by ring
    _ = φ n := by rw [mul_inv_cancel₀ (hne n), one_mul]

private theorem isSelfAdjoint_expDiagPMap : IsSelfAdjoint expDiagPMap := by
  have hsym : expDiagPMap.IsFormalAdjoint expDiagPMap := fun x y ↦ by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; refine tsum_congr fun n ↦ ?_
    rw [expDiagPMap_apply_coe, expDiagPMap_apply_coe, ← smul_eq_mul, ← smul_eq_mul,
      inner_smul_left, inner_smul_right, Complex.conj_natCast]
  refine LinearPMap.isSelfAdjoint_def.mpr
    (hsym.adjoint_eq_of_smul_sub_surjective (c := I) (fun φ ↦ ?_) fun φ ↦ ?_)
  · obtain ⟨ψ, hψ⟩ := exp_shift_surjective (-I) (by simp) (-φ)
    rw [_root_.neg_smul] at hψ
    exact ⟨ψ, by dsimp only; rw [← neg_neg φ, ← hψ]; abel⟩
  · obtain ⟨ψ, hψ⟩ := exp_shift_surjective I (by simp) (-φ)
    exact ⟨ψ, by dsimp only; rw [Complex.conj_I, _root_.neg_smul, ← neg_neg φ, ← hψ]; abel⟩

/-- **Negative witness**: on `ℓ²(ℕ, ℂ)`, there exist an unbounded self-adjoint operator `D` and a
bounded operator `T` failing `D.IsOperatorLipschitz`. -/
theorem exists_isSelfAdjoint_not_isOperatorLipschitz_l2 :
    ∃ (D : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2),
      IsSelfAdjoint D ∧ ¬D.IsOperatorLipschitz T := by
  let w : l2Nat := ⟨fun n : ℕ ↦ (2⁻¹ : ℂ) ^ n, Memℓp.of_norm_le_geometric (C := 1) (r := 2⁻¹)
    (by norm_num) (by norm_num) (fun n ↦ by simp) (by norm_num)⟩
  let T : l2Nat →L[ℂ] l2Nat := (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0).smulRight w
  refine ⟨expDiagPMap, T, isSelfAdjoint_expDiagPMap, fun hlip ↦ ?_⟩
  let e₀ : l2Nat := lp.single 2 0 (1 : ℂ)
  have he₀ : e₀ ∈ expDiagPMap.domain := by
    change Memℓp (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℂ) * e₀ n) 2; convert lp.memℓp e₀ using 1
    ext n; rcases eq_or_ne n 0 with rfl | hn; · simp [e₀]
    rw [lp.single_apply_ne 2 0 1 hn, mul_zero]
  have hw_dom : Memℓp (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℂ) * w n) 2 := by
    have hm := hlip.map_mem_domain ⟨e₀, he₀⟩; rwa [show T e₀ = w by simp [T, e₀]] at hm
  have hlim := (hw_dom.summable (by simp : 0 < (2 : ℝ≥0∞).toReal)).tendsto_atTop_zero
  rw [show (fun n : ℕ ↦ ‖((2 ^ n : ℕ) : ℂ) * w n‖ ^ (2 : ℝ≥0∞).toReal) = fun _ ↦ 1 by
    ext n; dsimp [w]; push_cast; rw [← mul_pow]; norm_num] at hlim
  exact one_ne_zero (tendsto_nhds_unique hlim tendsto_const_nhds).symm
end NegativeWitness
end LinearPMap
end
