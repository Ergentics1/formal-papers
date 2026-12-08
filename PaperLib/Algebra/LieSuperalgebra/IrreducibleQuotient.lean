module

public import PaperLib.Algebra.LieSuperalgebra.HighestWeight
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import TauCeti.LinearAlgebra.Eigenspace.Separation

/-!
# Irreducible Highest-Weight Quotients, Weight Spaces, and Supercharacters

Develops the Kac highest-weight quotient theory for Lie superalgebras equipped with a
`SuperTriangularDecomposition` over characteristic-zero fields:

1. **Eigenvalue separation**: `shiftedEigenspace` and `strictLowerSpan` decompose any Verma
   module or cyclic highest-weight module as `(K ∙ v) ⊔ strictLowerSpan`, showing every proper
   action-stable `K`-submodule (even ungraded) lies inside `strictLowerSpan`.
2. **Maximal proper submodule and irreducible quotient**: `superMaximalSubmodule`,
   `SuperIrreducibleQuotient`, `superIrreducibleGrading`,
   `instIsIrreducibleSuperIrreducibleQuotient`, the ungraded simplicity theorem
   `superIrreducibleQuotient_eq_bot_or_eq_top_of_act_mem`, isomorphism classification
   `quotientMaximalSubmoduleEquiv`, parity-shift equivalence `superIrreducibleParityShiftEquiv`,
   trivial-module realization `superIrreducibleZeroEquivTrivial`, and parity-aware uniqueness
   `nonempty_lieSupermoduleEquiv_iff_eq`.
3. **Weight spaces, characters, supercharacters, and direct sums**: `weightSpace`,
   `weightEvenDim`, `weightOddDim`, `character`, `superCharacter`, `signedCharacter`,
   parity-shift transformation laws, invariance under `LieSupermoduleEquiv`, trivial-weight
   evaluations, and direct-sum additivity on `prodGrading`.

## Main declarations

- `LieSuperalgebra.shiftedEigenspace`, `LieSuperalgebra.strictLowerSpan`,
  `LieSuperalgebra.envelopingOrbit_le_sup_strictLowerSpan`,
  `LieSuperalgebra.disjoint_shiftedEigenspace_zero_strictLowerSpan`,
  `LieSuperalgebra.le_strictLowerSpan_of_act_mem_of_ne_top`.
- `LieSuperalgebra.superMaximalSubmodule`, `LieSuperalgebra.SuperIrreducibleQuotient`,
  `LieSuperalgebra.superIrreducibleGrading`, `LieSuperalgebra.superIrreducibleMk`,
  `LieSuperalgebra.superIrreducibleGenerator`,
  `LieSuperalgebra.instIsIrreducibleSuperIrreducibleQuotient`,
  `LieSuperalgebra.quotientMaximalSubmoduleEquiv`,
  `LieSuperalgebra.superIrreducibleParityShiftEquiv`,
  `LieSuperalgebra.superIrreducibleZeroEquivTrivial`,
  `LieSuperalgebra.nonempty_lieSupermoduleEquiv_iff_eq`.
- `LieSuperalgebra.weightSpace`, `LieSuperalgebra.weightEvenDim`, `LieSuperalgebra.weightOddDim`,
  `LieSuperalgebra.character`, `LieSuperalgebra.superCharacter`,
  `LieSuperalgebra.signedCharacter`, `LieSuperalgebra.prodGrading`,
  `LieSuperalgebra.HasFiniteWeightSpaces`, `LieSuperalgebra.signedCharacter_prodGrading`.
-/

public section

namespace LieSuperalgebra

open Superalgebra
open scoped DirectSum

private lemma isGradedSubmodule_iSup {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] {ι : Sort*}
    {W : ι → Submodule R M} (hW : ∀ i, IsGradedSubmodule ℳ (W i)) :
    IsGradedSubmodule ℳ (⨆ i, W i) := fun p m hm ↦ by
  induction hm using Submodule.iSup_induction' with
  | mem i x hx => exact Submodule.mem_iSup_of_mem i (hW i p x hx)
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb

private lemma isGradedSubmodule_iInf {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] {ι : Sort*}
    {W : ι → Submodule R M} (hW : ∀ i, IsGradedSubmodule ℳ (W i)) :
    IsGradedSubmodule ℳ (⨅ i, W i) := fun p m hm ↦ by
  rw [Submodule.mem_iInf] at hm ⊢
  exact fun i ↦ hW i p m (hm i)

/-- Action of `[h, y]` for an even element `h ∈ ℒ 0` equals the ordinary commutator of actions. -/
theorem act_bracket_of_mem_zero_left {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {M : Type*} [AddCommGroup M] [Module R M] (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] [GradedLieSupermodule R ℒ ℳ] {h y : L} (hh : h ∈ ℒ 0) (m : M) :
    GradedLieSupermodule.act ℒ ℳ (bracket ℒ h y) m =
      GradedLieSupermodule.act ℒ ℳ h (GradedLieSupermodule.act ℒ ℳ y m) -
        GradedLieSupermodule.act ℒ ℳ y (GradedLieSupermodule.act ℒ ℳ h m) := by
  have h0 : GradedLieSupermodule.act ℒ ℳ (bracket ℒ h (proj ℒ 0 y)) m =
      GradedLieSupermodule.act ℒ ℳ h (GradedLieSupermodule.act ℒ ℳ (proj ℒ 0 y) m) -
        GradedLieSupermodule.act ℒ ℳ (proj ℒ 0 y) (GradedLieSupermodule.act ℒ ℳ h m) := by
    simpa only [koszulSign_zero_left, one_smul] using
      GradedLieSupermodule.act_bracket (ℒ := ℒ) (ℳ := ℳ) m hh (proj_mem ℒ 0 y)
  have h1 : GradedLieSupermodule.act ℒ ℳ (bracket ℒ h (proj ℒ 1 y)) m =
      GradedLieSupermodule.act ℒ ℳ h (GradedLieSupermodule.act ℒ ℳ (proj ℒ 1 y) m) -
        GradedLieSupermodule.act ℒ ℳ (proj ℒ 1 y) (GradedLieSupermodule.act ℒ ℳ h m) := by
    simpa only [koszulSign_zero_left, one_smul] using
      GradedLieSupermodule.act_bracket (ℒ := ℒ) (ℳ := ℳ) m hh (proj_mem ℒ 1 y)
  calc GradedLieSupermodule.act ℒ ℳ (bracket ℒ h y) m
      = GradedLieSupermodule.act ℒ ℳ (bracket ℒ h (proj ℒ 0 y + proj ℒ 1 y)) m := by
          rw [proj_zero_add_proj_one]
    _ = GradedLieSupermodule.act ℒ ℳ (bracket ℒ h (proj ℒ 0 y)) m +
          GradedLieSupermodule.act ℒ ℳ (bracket ℒ h (proj ℒ 1 y)) m := by
          simp only [map_add, LinearMap.add_apply]
    _ = (GradedLieSupermodule.act ℒ ℳ h (GradedLieSupermodule.act ℒ ℳ (proj ℒ 0 y) m) -
          GradedLieSupermodule.act ℒ ℳ (proj ℒ 0 y) (GradedLieSupermodule.act ℒ ℳ h m)) +
          (GradedLieSupermodule.act ℒ ℳ h (GradedLieSupermodule.act ℒ ℳ (proj ℒ 1 y) m) -
          GradedLieSupermodule.act ℒ ℳ (proj ℒ 1 y) (GradedLieSupermodule.act ℒ ℳ h m)) := by
          rw [h0, h1]
    _ = GradedLieSupermodule.act ℒ ℳ h
          (GradedLieSupermodule.act ℒ ℳ (proj ℒ 0 y + proj ℒ 1 y) m) -
          GradedLieSupermodule.act ℒ ℳ (proj ℒ 0 y + proj ℒ 1 y)
            (GradedLieSupermodule.act ℒ ℳ h m) := by
          simp only [map_add, LinearMap.add_apply]; abel
    _ = GradedLieSupermodule.act ℒ ℳ h (GradedLieSupermodule.act ℒ ℳ y m) -
          GradedLieSupermodule.act ℒ ℳ y (GradedLieSupermodule.act ℒ ℳ h m) := by
          rw [proj_zero_add_proj_one]

private lemma aeval_apply_of_apply_eq_smul {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    (A : Module.End K M) {c : K} {v : M} (hv : A v = c • v) (p : Polynomial K) :
    Polynomial.aeval A p v = p.eval c • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul, hp, hq]
  | monomial n a =>
    have hpow : (A ^ n) v = c ^ n • v := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, pow_succ, mul_comm]
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, LinearMap.smul_apply, hpow, smul_smul]

/-! ### 1. Eigenvalue separation for `D.gradingElem` -/

section Separation

section GeneralRing

variable {K L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
variable {ℒ : ZMod 2 → Submodule K L} [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
variable (D : SuperTriangularDecomposition K L ℒ)
variable {M : Type*} [AddCommGroup M] [Module K M]
variable (ℳ : ZMod 2 → Submodule K M) [DirectSum.Decomposition ℳ] [GradedLieSupermodule K ℒ ℳ]

/-- The `n`-th lowered eigenspace of `D.gradingElem` with eigenvalue `lam D.gradingElem - n`. -/
def shiftedEigenspace (lam : ↥D.H →ₗ[K] K) (n : ℕ) : Submodule K M :=
  Module.End.eigenspace (GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L))
    (lam D.gradingElem - (n : K))

theorem shiftedEigenspace_def (lam : ↥D.H →ₗ[K] K) (n : ℕ) :
    shiftedEigenspace D ℳ lam n =
      Module.End.eigenspace (GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L))
        (lam D.gradingElem - (n : K)) := (rfl)

@[simp, grind =] theorem mem_shiftedEigenspace_iff {lam : ↥D.H →ₗ[K] K} {n : ℕ} {m : M} :
    m ∈ shiftedEigenspace D ℳ lam n ↔
      GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L) m = (lam D.gradingElem - (n : K)) • m :=
  Module.End.mem_eigenspace_iff

/-- The span of all strictly lowered `D.gradingElem`-eigenspaces (`n ≥ 1`). -/
def strictLowerSpan (lam : ↥D.H →ₗ[K] K) : Submodule K M :=
  ⨆ n : ℕ+, shiftedEigenspace D ℳ lam (n : ℕ)

theorem strictLowerSpan_def (lam : ↥D.H →ₗ[K] K) :
    strictLowerSpan D ℳ lam = ⨆ n : ℕ+, shiftedEigenspace D ℳ lam (n : ℕ) := (rfl)

theorem isGradedSubmodule_shiftedEigenspace (lam : ↥D.H →ₗ[K] K) (n : ℕ) :
    IsGradedSubmodule ℳ (shiftedEigenspace D ℳ lam n) :=
  isGradedSubmodule_eigenspace_of_act_zero ℒ ℳ (D.H_even D.gradingElem.2) _

theorem isGradedSubmodule_strictLowerSpan (lam : ↥D.H →ₗ[K] K) :
    IsGradedSubmodule ℳ (strictLowerSpan D ℳ lam) :=
  isGradedSubmodule_iSup ℳ fun _ ↦ isGradedSubmodule_shiftedEigenspace D ℳ lam _

/-- Action of an adjoint eigenvector of `D.gradingElem` with eigenvalue `-k` shifts
`shiftedEigenspace` from `n` to `n + k`. -/
theorem act_shiftedEigenspace_mem_of_mem_eigenspace {lam : ↥D.H →ₗ[K] K} {n : ℕ} {k : ℕ+}
    {x : L} (hx : x ∈ Module.End.eigenspace (bracket ℒ (D.gradingElem : L)) (-((k : ℕ) : K)))
    {m : M} (hm : m ∈ shiftedEigenspace D ℳ lam n) :
    GradedLieSupermodule.act ℒ ℳ x m ∈ shiftedEigenspace D ℳ lam (n + (k : ℕ)) := by
  rw [Module.End.mem_eigenspace_iff] at hx
  rw [mem_shiftedEigenspace_iff] at hm ⊢
  have hbr := act_bracket_of_mem_zero_left ℒ ℳ (D.H_even D.gradingElem.2) m (y := x)
  have heq : GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L) (GradedLieSupermodule.act ℒ ℳ x m) =
      GradedLieSupermodule.act ℒ ℳ (bracket ℒ (D.gradingElem : L) x) m +
        GradedLieSupermodule.act ℒ ℳ x (GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L) m) := by
    rw [hbr, sub_add_cancel]
  rw [heq, hx, hm, map_smul, map_smul, LinearMap.smul_apply, neg_smul, Nat.cast_add]
  module

private lemma act_nNeg_mem_strictLowerSpan_of_shiftedEigenspace {lam : ↥D.H →ₗ[K] K} {n : ℕ}
    {x : L} (hx : x ∈ D.nNeg) {m : M} (hm : m ∈ shiftedEigenspace D ℳ lam n) :
    GradedLieSupermodule.act ℒ ℳ x m ∈ strictLowerSpan D ℳ lam := by
  have hx' := D.nNeg_graded_by_elem hx
  clear hx
  induction hx' using Submodule.iSup_induction' with
  | mem k y hy =>
    exact Submodule.mem_iSup_of_mem ⟨n + (k : ℕ), Nat.add_pos_right n k.pos⟩
      (act_shiftedEigenspace_mem_of_mem_eigenspace D ℳ hy hm)
  | zero => simp
  | add _ _ _ _ ha hb => simp only [map_add, LinearMap.add_apply]; exact add_mem ha hb

/-- Elements of `U(N⁻)` preserve `strictLowerSpan D ℳ lam`. -/
theorem envelopingAct_nNeg_mem_strictLowerSpan {lam : ↥D.H →ₗ[K] K}
    {a : EnvelopingSuperalgebra K ℒ} (ha : a ∈ envelopingSubalgebra K ℒ D.nNeg) {m : M}
    (hm : m ∈ strictLowerSpan D ℳ lam) :
    envelopingAct ℒ ℳ a m ∈ strictLowerSpan D ℳ lam := by
  rw [envelopingSubalgebra_def] at ha
  induction ha using Algebra.adjoin_induction generalizing m with
  | mem u hu =>
    obtain ⟨x, hx, rfl⟩ := hu
    rw [envelopingAct_ι]
    rw [strictLowerSpan_def] at hm
    induction hm using Submodule.iSup_induction' with
    | mem n y hy => exact act_nNeg_mem_strictLowerSpan_of_shiftedEigenspace D ℳ hx hy
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | algebraMap r =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact (strictLowerSpan D ℳ lam).smul_mem r hm
  | add _ _ _ _ h1 h2 =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem (h1 hm) (h2 hm)
  | mul _ _ _ _ h1 h2 =>
    rw [map_mul, mul_apply_eq_comp]
    exact h1 (h2 hm)

/-- Elements of `U(N⁻)` preserve `(K ∙ v) ⊔ strictLowerSpan D ℳ lam` whenever
`v ∈ shiftedEigenspace D ℳ lam 0`. -/
theorem envelopingAct_nNeg_mem_sup {lam : ↥D.H →ₗ[K] K} {v : M}
    (hv : v ∈ shiftedEigenspace D ℳ lam 0) {a : EnvelopingSuperalgebra K ℒ}
    (ha : a ∈ envelopingSubalgebra K ℒ D.nNeg) {m : M}
    (hm : m ∈ Submodule.span K {v} ⊔ strictLowerSpan D ℳ lam) :
    envelopingAct ℒ ℳ a m ∈ Submodule.span K {v} ⊔ strictLowerSpan D ℳ lam := by
  rw [envelopingSubalgebra_def] at ha
  induction ha using Algebra.adjoin_induction generalizing m with
  | mem u hu =>
    obtain ⟨x, hx, rfl⟩ := hu
    rw [envelopingAct_ι]
    rw [Submodule.mem_sup] at hm
    obtain ⟨y, hy, z, hz, rfl⟩ := hm
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    rw [map_add, map_smul]
    refine Submodule.mem_sup_right (add_mem ((strictLowerSpan D ℳ lam).smul_mem c ?_) ?_)
    · exact act_nNeg_mem_strictLowerSpan_of_shiftedEigenspace D ℳ hx hv
    · rw [strictLowerSpan_def] at hz
      induction hz using Submodule.iSup_induction' with
      | mem n w hw => exact act_nNeg_mem_strictLowerSpan_of_shiftedEigenspace D ℳ hx hw
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | algebraMap r =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ r hm
  | add _ _ _ _ h1 h2 =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem (h1 hm) (h2 hm)
  | mul _ _ _ _ h1 h2 =>
    rw [map_mul, mul_apply_eq_comp]
    exact h1 (h2 hm)

end GeneralRing

section FieldCharZero

variable {K L : Type*} [Field K] [CharZero K] [AddCommGroup L] [Module K L]
variable {ℒ : ZMod 2 → Submodule K L} [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
variable (D : SuperTriangularDecomposition K L ℒ)
variable {M : Type*} [AddCommGroup M] [Module K M]
variable (ℳ : ZMod 2 → Submodule K M) [DirectSum.Decomposition ℳ] [GradedLieSupermodule K ℒ ℳ]

omit [CharZero K] in
/-- Elements of `U(B)` preserve the `K`-span of any highest-weight vector `v`. -/
theorem envelopingAct_borel_mem_span {lam : ↥D.H →ₗ[K] K} {p₀ : ZMod 2} {v : M}
    (hv : IsHighestWeightSuperVector D ℳ lam p₀ v) {b : EnvelopingSuperalgebra K ℒ}
    (hb : b ∈ envelopingSubalgebra K ℒ D.borelSubmodule) :
    envelopingAct ℒ ℳ b v ∈ Submodule.span K {v} := by
  rw [envelopingSubalgebra_def] at hb
  induction hb using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨x, hx, rfl⟩ := hu
    have hx' : x ∈ D.H ⊔ D.nPos := by
      simpa only [SuperTriangularDecomposition.borelSubmodule_def] using
        (show x ∈ D.borelSubmodule from hx)
    obtain ⟨h, hh, n, hn, rfl⟩ := Submodule.mem_sup.mp hx'
    rw [envelopingAct_ι, map_add, LinearMap.add_apply, hv.act_H ⟨h, hh⟩, hv.act_nPos n hn,
      add_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  | algebraMap r =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  | add _ _ _ _ h1 h2 => rw [map_add, LinearMap.add_apply]; exact add_mem h1 h2
  | mul b₁ b₂ hb₁ _ h1 h2 =>
    rw [map_mul, mul_apply_eq_comp]
    rw [Submodule.mem_span_singleton] at h1 h2
    obtain ⟨c₁, hc1⟩ := h1; obtain ⟨c₂, hc2⟩ := h2
    rw [← hc2, map_smul, ← hc1, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))

/-- Every highest-weight vector `v` satisfies
`envelopingOrbit ℒ ℳ v ≤ (K ∙ v) ⊔ strictLowerSpan D ℳ lam`. -/
theorem envelopingOrbit_le_sup_strictLowerSpan {lam : ↥D.H →ₗ[K] K} {p₀ : ZMod 2} {v : M}
    (hv : IsHighestWeightSuperVector D ℳ lam p₀ v) :
    envelopingOrbit ℒ ℳ v ≤ Submodule.span K {v} ⊔ strictLowerSpan D ℳ lam := by
  intro x hx
  rw [mem_envelopingOrbit_iff] at hx
  obtain ⟨u, rfl⟩ := hx
  have hmul := envelopingSubalgebra_mul_eq_top ℒ D.nNeg_graded D.nNeg_sub D.borel_graded
    D.borel_sub (D.borelSubmodule_def ▸ D.isCompl)
  have hu : u ∈ (envelopingSubalgebra K ℒ D.nNeg).toSubmodule *
      (envelopingSubalgebra K ℒ D.borelSubmodule).toSubmodule := hmul.symm ▸ Submodule.mem_top
  refine Submodule.mul_induction_on hu (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
  · rw [map_mul, mul_apply_eq_comp]
    have hv0 : v ∈ shiftedEigenspace D ℳ lam 0 := by
      rw [mem_shiftedEigenspace_iff, Nat.cast_zero, sub_zero]
      exact hv.act_H D.gradingElem
    exact envelopingAct_nNeg_mem_sup D ℳ hv0 ha
      (Submodule.mem_sup_left (envelopingAct_borel_mem_span D ℳ hv hb))
  · rw [map_add, LinearMap.add_apply]; exact add_mem hx hy

/-- The `0`-th `D.gradingElem`-eigenspace and `strictLowerSpan` are disjoint. -/
theorem disjoint_shiftedEigenspace_zero_strictLowerSpan (lam : ↥D.H →ₗ[K] K) :
    Disjoint (shiftedEigenspace D ℳ lam 0) (strictLowerSpan D ℳ lam) := by
  let A : Module.End K M := GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L)
  let W : ℕ → Submodule K M := fun n ↦ if n = 0 then ⊥ else shiftedEigenspace D ℳ lam n
  let g : ℕ → K := fun n ↦ lam D.gradingElem - (n : K)
  have hsep := Module.End.biSup_inf_genEigenspace_eq_of_mem A W g (n := 1) (s := Set.univ)
    (fun j _ ↦ by
      by_cases hj : j = 0
      · simp [W, hj]
      · simp only [W, hj, ↓reduceIte, shiftedEigenspace_def, g, A]
        exact le_rfl)
    (Set.mem_univ 0) (fun j _ hj ↦ by
      simp only [g, Nat.cast_zero, sub_zero, ne_eq, sub_eq_self, Nat.cast_eq_zero]
      exact hj)
  have hsep' : (⨆ j ∈ (Set.univ : Set ℕ), W j) ⊓ A.eigenspace (g 0) = W 0 := hsep
  have hbot : W 0 = ⊥ := by simp [W]
  rw [hbot] at hsep'
  have hle : strictLowerSpan D ℳ lam ≤ ⨆ j ∈ (Set.univ : Set ℕ), W j := by
    refine iSup_le fun n ↦ ?_
    refine le_iSup₂_of_le (n : ℕ) (Set.mem_univ _) ?_
    simp [W, n.ne_zero]
  have heig0 : shiftedEigenspace D ℳ lam 0 ≤ Module.End.eigenspace A (g 0) := by
    simp [shiftedEigenspace_def, g, A]
  rw [disjoint_iff]
  refine le_antisymm ?_ bot_le
  calc shiftedEigenspace D ℳ lam 0 ⊓ strictLowerSpan D ℳ lam
      = strictLowerSpan D ℳ lam ⊓ shiftedEigenspace D ℳ lam 0 := inf_comm _ _
    _ ≤ (⨆ j ∈ (Set.univ : Set ℕ), W j) ⊓ Module.End.eigenspace A (g 0) := inf_le_inf hle heig0
    _ = ⊥ := hsep'

/-- Any element `m ∈ strictLowerSpan D ℳ lam` is killed by a polynomial in
`act ℒ ℳ (D.gradingElem : L)` not vanishing at `lam D.gradingElem`. -/
theorem exists_poly_aeval_eq_zero_of_mem_strictLowerSpan {lam : ↥D.H →ₗ[K] K} {m : M}
    (hm : m ∈ strictLowerSpan D ℳ lam) :
    ∃ p : Polynomial K, p.eval (lam D.gradingElem) ≠ 0 ∧
      Polynomial.aeval (GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L)) p m = 0 := by
  rw [strictLowerSpan_def] at hm
  induction hm using Submodule.iSup_induction' with
  | mem n x hx =>
    refine ⟨Polynomial.X - Polynomial.C (lam D.gradingElem - (n : K)), ?_, ?_⟩
    · simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_sub_cancel,
        ne_eq, Nat.cast_eq_zero]
      exact n.ne_zero
    · rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero]
      exact (mem_shiftedEigenspace_iff D ℳ).mp hx
  | zero => exact ⟨1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨p₁, hp1_eval, hp1_aeval⟩ := hx; obtain ⟨p₂, hp2_eval, hp2_aeval⟩ := hy
    refine ⟨p₁ * p₂, by simp [Polynomial.eval_mul, hp1_eval, hp2_eval], ?_⟩
    have hcomm : Polynomial.aeval (GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L)) p₁ *
        Polynomial.aeval (GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L)) p₂ =
        Polynomial.aeval (GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L)) p₂ *
        Polynomial.aeval (GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L)) p₁ := by
      rw [← map_mul, mul_comm p₁ p₂, map_mul]
    rw [map_mul, map_add, mul_apply_eq_comp, mul_apply_eq_comp, hp2_aeval, map_zero, add_zero]
    calc (Polynomial.aeval (GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L)) p₁)
          ((Polynomial.aeval (GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L)) p₂) x)
        = (Polynomial.aeval (GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L)) p₁ *
            Polynomial.aeval (GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L)) p₂) x := rfl
      _ = (Polynomial.aeval (GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L)) p₂ *
            Polynomial.aeval (GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L)) p₁) x :=
            DFunLike.congr_fun hcomm x
      _ = 0 := by rw [mul_apply_eq_comp, hp1_aeval, map_zero]

omit [CharZero K] in
private lemma aeval_mem_of_act_mem {N : Submodule K M}
    (hact : ∀ x : L, ∀ m ∈ N, GradedLieSupermodule.act ℒ ℳ x m ∈ N) (x : L)
    (p : Polynomial K) {m : M} (hm : m ∈ N) :
    Polynomial.aeval (GradedLieSupermodule.act ℒ ℳ x) p m ∈ N := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply]
    exact add_mem hp hq
  | monomial n a =>
    have hpow : (GradedLieSupermodule.act ℒ ℳ x ^ n) m ∈ N := by
      induction n with
      | zero => simpa using hm
      | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hact x _ ih
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply]
    exact N.smul_mem a hpow

/-- Any proper `act`-stable `K`-submodule (possibly ungraded) of a cyclic highest-weight module
lies inside `strictLowerSpan D ℳ lam`. -/
theorem le_strictLowerSpan_of_act_mem_of_ne_top_of_envelopingOrbit {lam : ↥D.H →ₗ[K] K}
    {p₀ : ZMod 2} {v : M} (hv : IsHighestWeightSuperVector D ℳ lam p₀ v)
    (horb : envelopingOrbit ℒ ℳ v = ⊤) {N : Submodule K M}
    (hact : ∀ x : L, ∀ m ∈ N, GradedLieSupermodule.act ℒ ℳ x m ∈ N) (hN : N ≠ ⊤) :
    N ≤ strictLowerSpan D ℳ lam := fun m hm ↦ by
  have hm_sup : m ∈ Submodule.span K {v} ⊔ strictLowerSpan D ℳ lam :=
    envelopingOrbit_le_sup_strictLowerSpan D ℳ hv (horb.symm ▸ Submodule.mem_top)
  rw [Submodule.mem_sup] at hm_sup
  obtain ⟨_, hy, s, hs, rfl⟩ := hm_sup
  rw [Submodule.mem_span_singleton] at hy
  obtain ⟨c, rfl⟩ := hy
  by_cases hc : c = 0
  · subst hc; simpa using hs
  · exfalso
    obtain ⟨p, hpeval, hpaeval⟩ := exists_poly_aeval_eq_zero_of_mem_strictLowerSpan D ℳ hs
    have hmem : Polynomial.aeval (GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L)) p
        (c • v + s) ∈ N := aeval_mem_of_act_mem ℳ hact (D.gradingElem : L) p hm
    have hval : Polynomial.aeval (GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L)) p (c • v + s) =
        (c * p.eval (lam D.gradingElem)) • v := by
      rw [map_add, map_smul, hpaeval, add_zero,
        aeval_apply_of_apply_eq_smul _ (hv.act_H D.gradingElem) p, smul_smul]
    rw [hval] at hmem
    have hprod : c * p.eval (lam D.gradingElem) ≠ 0 := mul_ne_zero hc hpeval
    have hvN : v ∈ N := by
      have hsmul := N.smul_mem (c * p.eval (lam D.gradingElem))⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hprod, one_smul] at hsmul
    exact hN (top_le_iff.mp (horb ▸ envelopingOrbit_le_of_act_mem ℒ ℳ hvN hact))

/-- Any proper `act`-stable `K`-submodule (possibly ungraded) of `SuperVermaModule D lam p₀` lies
inside `strictLowerSpan D (superVermaGrading D lam p₀) lam`. -/
theorem le_strictLowerSpan_of_act_mem_of_ne_top (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2)
    {N : Submodule K (SuperVermaModule D lam p₀)}
    (hact : ∀ x : L, ∀ m ∈ N,
      GradedLieSupermodule.act ℒ (superVermaGrading D lam p₀) x m ∈ N)
    (hN : N ≠ ⊤) :
    N ≤ strictLowerSpan D (superVermaGrading D lam p₀) lam :=
  le_strictLowerSpan_of_act_mem_of_ne_top_of_envelopingOrbit D (superVermaGrading D lam p₀)
    (isHighestWeightSuperVector_superVermaGenerator D lam p₀)
    (envelopingOrbit_superVermaGenerator D lam p₀) hact hN

end FieldCharZero

end Separation

/-! ### 2. Trivial `1`-dimensional graded supermodule -/

/-- The `1`-dimensional `ZMod 2`-grading on `K` concentrated in parity `p₀`. -/
@[expose] def trivialGrading (K : Type*) [Field K] (p₀ i : ZMod 2) : Submodule K K :=
  if i = p₀ then ⊤ else ⊥

theorem trivialGrading_def (K : Type*) [Field K] (p₀ i : ZMod 2) :
    trivialGrading K p₀ i = if i = p₀ then ⊤ else ⊥ := (rfl)

section TrivialSupermodule

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
variable {ℒ : ZMod 2 → Submodule K L} [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

@[simp, grind =] theorem mem_trivialGrading_iff {p₀ i : ZMod 2} {c : K} :
    c ∈ trivialGrading K p₀ i ↔ (i = p₀ ∨ c = 0) := by
  rw [trivialGrading_def]
  split_ifs with h <;> simp [h]

instance instDecompositionTrivialGrading (p₀ : ZMod 2) :
    DirectSum.Decomposition (trivialGrading K p₀) :=
  let p (i : ZMod 2) : K →ₗ[K] ↥(trivialGrading K p₀ i) :=
    (if i = p₀ then LinearMap.id else 0).codRestrict (trivialGrading K p₀ i) fun c ↦ by
      split_ifs with h <;> simp [trivialGrading_def, h]
  DirectSum.Decomposition.ofLinearMap (trivialGrading K p₀)
    ((DirectSum.lof K (ZMod 2) (fun i ↦ ↥(trivialGrading K p₀ i)) 0).comp (p 0) +
      (DirectSum.lof K (ZMod 2) (fun i ↦ ↥(trivialGrading K p₀ i)) 1).comp (p 1))
    (LinearMap.ext fun c ↦ by
      rcases eq_zero_or_eq_one p₀ with rfl | rfl <;>
        simp [p, DirectSum.coeLinearMap_lof])
    (DirectSum.linearMap_ext K fun i ↦ LinearMap.ext fun y ↦ by
      have hy := (mem_trivialGrading_iff (K := K)).mp y.2
      rcases eq_zero_or_eq_one p₀ with rfl | rfl <;>
        rcases eq_zero_or_eq_one i with rfl | rfl
      · have h0 : p 0 (y : K) = y := Subtype.ext (by simp [p])
        have h1 : p 1 (y : K) = 0 := Subtype.ext (by simp [p])
        simp [h0, h1]
      · have hy0 : (y : K) = 0 := hy.resolve_left (by decide)
        have hy_zero : y = 0 := Subtype.ext hy0
        subst hy_zero; simp
      · have hy0 : (y : K) = 0 := hy.resolve_left (by decide)
        have hy_zero : y = 0 := Subtype.ext hy0
        subst hy_zero; simp
      · have h0 : p 0 (y : K) = 0 := Subtype.ext (by simp [p])
        have h1 : p 1 (y : K) = y := Subtype.ext (by simp [p])
        simp [h0, h1])

instance instLieSupermoduleTrivialGrading (p₀ : ZMod 2) :
    GradedLieSupermodule K ℒ (trivialGrading K p₀) where
  act := 0
  act_mem_grading _ _ _ _ _ _ := zero_mem _
  act_bracket _ _ _ _ _ _ _ := by simp

@[simp, grind =] theorem trivialGrading_act (p₀ : ZMod 2) (x : L) (c : K) :
    GradedLieSupermodule.act ℒ (trivialGrading K p₀) x c = 0 := (rfl)

instance instIsIrreducibleTrivialGrading (p₀ : ZMod 2) :
    GradedLieSupermodule.IsIrreducible K ℒ (trivialGrading K p₀) where
  nontrivial := inferInstance
  eq_bot_or_eq_top N _ := by
    by_cases h : ∃ c ∈ N, c ≠ 0
    · right
      obtain ⟨c, hcN, hc0⟩ := h
      refine eq_top_iff.mpr fun x _ ↦ ?_
      have h1 : (1 : K) ∈ N := by simpa [inv_mul_cancel₀ hc0] using N.smul_mem c⁻¹ hcN
      simpa using N.smul_mem x h1
    · left
      push Not at h
      exact eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot K).mpr (h x hx)

end TrivialSupermodule

/-! ### 3. Maximal proper submodule, irreducible quotient, and classification -/

section MaximalAndQuotient

variable {K L : Type*} [Field K] [CharZero K] [AddCommGroup L] [Module K L]
variable {ℒ : ZMod 2 → Submodule K L} [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
variable (D : SuperTriangularDecomposition K L ℒ)

/-- Parity shift preserves irreducibility of a graded Lie supermodule. -/
instance instIsIrreducibleParityShift {M : Type*} [AddCommGroup M] [Module K M]
    (ℳ : ZMod 2 → Submodule K M) [DirectSum.Decomposition ℳ] [GradedLieSupermodule K ℒ ℳ]
    [GradedLieSupermodule.IsIrreducible K ℒ ℳ] :
    GradedLieSupermodule.IsIrreducible K ℒ (parityShift ℳ) where
  nontrivial := GradedLieSupermodule.IsIrreducible.nontrivial (R := K) (ℒ := ℒ) (ℳ := ℳ)
  eq_bot_or_eq_top N hN := by
    refine GradedLieSupermodule.IsIrreducible.eq_bot_or_eq_top (R := K) (ℒ := ℒ) (ℳ := ℳ)
      N ⟨?_, hN.2⟩
    intro i m hm
    have hsum : proj (parityShift ℳ) 0 m + proj (parityShift ℳ) 1 m = m :=
      proj_zero_add_proj_one (parityShift ℳ) m
    have h0 : proj (parityShift ℳ) 0 m ∈ ℳ 1 := proj_mem (parityShift ℳ) 0 m
    have h1 : proj (parityShift ℳ) 1 m ∈ ℳ 0 := by
      simpa only [parityShift_def, show (1 : ZMod 2) + 1 = 0 by decide] using
        proj_mem (parityShift ℳ) 1 m
    rcases eq_zero_or_eq_one i with rfl | rfl
    · have hp : proj ℳ 0 m = proj (parityShift ℳ) 1 m := by
        conv_lhs => rw [← hsum]
        rw [map_add, proj_of_mem_ne ℳ h0 (by decide), proj_of_mem_same ℳ h1, zero_add]
      rw [hp]; exact hN.1 1 m hm
    · have hp : proj ℳ 1 m = proj (parityShift ℳ) 0 m := by
        conv_lhs => rw [← hsum]
        rw [map_add, proj_of_mem_same ℳ h0, proj_of_mem_ne ℳ h1 (by decide), add_zero]
      rw [hp]; exact hN.1 0 m hm

/-- The unique maximal proper graded Lie super-submodule of `SuperVermaModule D lam p₀`. -/
noncomputable def superMaximalSubmodule (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    Submodule K (SuperVermaModule D lam p₀) :=
  sSup {N : Submodule K (SuperVermaModule D lam p₀) |
    IsLieSuperSubmodule ℒ (superVermaGrading D lam p₀) N ∧ N ≠ ⊤}

omit [CharZero K] in
theorem superMaximalSubmodule_def (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    superMaximalSubmodule D lam p₀ =
      sSup {N : Submodule K (SuperVermaModule D lam p₀) |
        IsLieSuperSubmodule ℒ (superVermaGrading D lam p₀) N ∧ N ≠ ⊤} := (rfl)

omit [CharZero K] in
theorem isLieSuperSubmodule_superMaximalSubmodule (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    IsLieSuperSubmodule ℒ (superVermaGrading D lam p₀) (superMaximalSubmodule D lam p₀) :=
  isLieSuperSubmodule_sSup ℒ (superVermaGrading D lam p₀) fun _ hN ↦ hN.1

theorem superMaximalSubmodule_le_strictLowerSpan (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    superMaximalSubmodule D lam p₀ ≤ strictLowerSpan D (superVermaGrading D lam p₀) lam :=
  sSup_le fun _ hN ↦
    le_strictLowerSpan_of_act_mem_of_ne_top D lam p₀ hN.1.2 hN.2

theorem superVermaGenerator_notMem_superMaximalSubmodule (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    superVermaGenerator D lam p₀ ∉ superMaximalSubmodule D lam p₀ := fun hm ↦ by
  have h1 : superVermaGenerator D lam p₀ ∈
      shiftedEigenspace D (superVermaGrading D lam p₀) lam 0 := by
    rw [mem_shiftedEigenspace_iff, Nat.cast_zero, sub_zero]
    exact (isHighestWeightSuperVector_superVermaGenerator D lam p₀).act_H D.gradingElem
  have h2 : superVermaGenerator D lam p₀ ∈
      strictLowerSpan D (superVermaGrading D lam p₀) lam :=
    superMaximalSubmodule_le_strictLowerSpan D lam p₀ hm
  have h0 : superVermaGenerator D lam p₀ = 0 :=
    (disjoint_shiftedEigenspace_zero_strictLowerSpan D (superVermaGrading D lam p₀) lam).le_bot
      ⟨h1, h2⟩
  exact superVermaGenerator_ne_zero D lam p₀ h0

theorem superMaximalSubmodule_ne_top (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    superMaximalSubmodule D lam p₀ ≠ ⊤ := fun htop ↦
  superVermaGenerator_notMem_superMaximalSubmodule D lam p₀ (htop.symm ▸ Submodule.mem_top)

/-- Every proper `act`-stable `K`-submodule (even ungraded) of `SuperVermaModule D lam p₀` is
contained in `superMaximalSubmodule D lam p₀`. -/
theorem le_superMaximalSubmodule_of_act_mem {lam : ↥D.H →ₗ[K] K} {p₀ : ZMod 2}
    {N : Submodule K (SuperVermaModule D lam p₀)}
    (hact : ∀ x : L, ∀ m ∈ N,
      GradedLieSupermodule.act ℒ (superVermaGrading D lam p₀) x m ∈ N)
    (hN : N ≠ ⊤) :
    N ≤ superMaximalSubmodule D lam p₀ := by
  have hle : N ≤ strictLowerSpan D (superVermaGrading D lam p₀) lam :=
    le_strictLowerSpan_of_act_mem_of_ne_top D lam p₀ hact hN
  have hhull_le : gradedHull (superVermaGrading D lam p₀) N ≤
      strictLowerSpan D (superVermaGrading D lam p₀) lam :=
    gradedHull_le_of_isGradedSubmodule (superVermaGrading D lam p₀) hle
      (isGradedSubmodule_strictLowerSpan D (superVermaGrading D lam p₀) lam)
  have hhull_ne_top : gradedHull (superVermaGrading D lam p₀) N ≠ ⊤ := fun htop ↦ by
    have hv : superVermaGenerator D lam p₀ ∈
        strictLowerSpan D (superVermaGrading D lam p₀) lam :=
      hhull_le (htop.symm ▸ Submodule.mem_top)
    have hv0 : superVermaGenerator D lam p₀ ∈
        shiftedEigenspace D (superVermaGrading D lam p₀) lam 0 := by
      rw [mem_shiftedEigenspace_iff, Nat.cast_zero, sub_zero]
      exact (isHighestWeightSuperVector_superVermaGenerator D lam p₀).act_H D.gradingElem
    exact superVermaGenerator_ne_zero D lam p₀
      ((disjoint_shiftedEigenspace_zero_strictLowerSpan D (superVermaGrading D lam p₀) lam).le_bot
        ⟨hv0, hv⟩)
  exact (le_gradedHull (superVermaGrading D lam p₀) N).trans
    (le_sSup ⟨isLieSuperSubmodule_gradedHull ℒ (superVermaGrading D lam p₀) hact, hhull_ne_top⟩)

/-- The irreducible highest-weight quotient `L(lam, p₀) := M(lam, p₀) / J(lam, p₀)`. -/
noncomputable abbrev SuperIrreducibleQuotient (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :=
  SuperVermaModule D lam p₀ ⧸ superMaximalSubmodule D lam p₀

/-- Canonical `ZMod 2`-grading on `SuperIrreducibleQuotient D lam p₀`. -/
@[expose] noncomputable def superIrreducibleGrading (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    ZMod 2 → Submodule K (SuperIrreducibleQuotient D lam p₀) :=
  quotientGrading (superVermaGrading D lam p₀) (superMaximalSubmodule D lam p₀)

omit [CharZero K] in
theorem superIrreducibleGrading_def (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    superIrreducibleGrading D lam p₀ =
      quotientGrading (superVermaGrading D lam p₀) (superMaximalSubmodule D lam p₀) := (rfl)

omit [CharZero K] in
noncomputable instance instDecompositionSuperIrreducibleGrading (lam : ↥D.H →ₗ[K] K)
    (p₀ : ZMod 2) : DirectSum.Decomposition (superIrreducibleGrading D lam p₀) :=
  decompositionQuotientGrading (superVermaGrading D lam p₀)
    (isLieSuperSubmodule_superMaximalSubmodule D lam p₀).graded

omit [CharZero K] in
noncomputable instance instLieSupermoduleSuperIrreducibleGrading (lam : ↥D.H →ₗ[K] K)
    (p₀ : ZMod 2) : GradedLieSupermodule K ℒ (superIrreducibleGrading D lam p₀) :=
  let _ := decompositionQuotientGrading (superVermaGrading D lam p₀)
    (isLieSuperSubmodule_superMaximalSubmodule D lam p₀).graded
  quotientLieSupermodule ℒ (superVermaGrading D lam p₀)
    (isLieSuperSubmodule_superMaximalSubmodule D lam p₀)

/-- Canonical quotient map `M(lam, p₀) →ₗ[K] L(lam, p₀)`. -/
noncomputable def superIrreducibleMk (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    SuperVermaModule D lam p₀ →ₗ[K] SuperIrreducibleQuotient D lam p₀ :=
  (superMaximalSubmodule D lam p₀).mkQ

omit [CharZero K] in
theorem superIrreducibleMk_surjective (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    Function.Surjective (superIrreducibleMk D lam p₀) :=
  Submodule.Quotient.mk_surjective _

omit [CharZero K] in
@[simp, grind =] theorem superIrreducibleMk_eq_zero_iff (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2)
    {m : SuperVermaModule D lam p₀} :
    superIrreducibleMk D lam p₀ m = 0 ↔ m ∈ superMaximalSubmodule D lam p₀ :=
  Submodule.Quotient.mk_eq_zero _

/-- Canonical highest-weight generator of `SuperIrreducibleQuotient D lam p₀`. -/
noncomputable def superIrreducibleGenerator (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    SuperIrreducibleQuotient D lam p₀ :=
  superIrreducibleMk D lam p₀ (superVermaGenerator D lam p₀)

omit [CharZero K] in
theorem superIrreducibleGenerator_def (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    superIrreducibleGenerator D lam p₀ =
      superIrreducibleMk D lam p₀ (superVermaGenerator D lam p₀) := (rfl)

theorem superIrreducibleGenerator_ne_zero (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    superIrreducibleGenerator D lam p₀ ≠ 0 := by
  rw [superIrreducibleGenerator_def, ne_eq, superIrreducibleMk_eq_zero_iff]
  exact superVermaGenerator_notMem_superMaximalSubmodule D lam p₀

omit [CharZero K] in
theorem superIrreducibleGenerator_mem_grading (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    superIrreducibleGenerator D lam p₀ ∈ superIrreducibleGrading D lam p₀ p₀ :=
  mkQ_mem_quotientGrading_of_mem (superVermaGrading D lam p₀)
    (superVermaGenerator_mem_grading D lam p₀)

omit [CharZero K] in
@[simp] theorem superIrreducible_act_mk (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) (x : L)
    (m : SuperVermaModule D lam p₀) :
    GradedLieSupermodule.act ℒ (superIrreducibleGrading D lam p₀) x
        (superIrreducibleMk D lam p₀ m) =
      superIrreducibleMk D lam p₀
        (GradedLieSupermodule.act ℒ (superVermaGrading D lam p₀) x m) := by
  let _ := decompositionQuotientGrading (superVermaGrading D lam p₀)
    (isLieSuperSubmodule_superMaximalSubmodule D lam p₀).graded
  exact quotientLieSupermodule_act_mk ℒ (superVermaGrading D lam p₀)
    (isLieSuperSubmodule_superMaximalSubmodule D lam p₀) x m

omit [CharZero K] in
@[simp, grind =] theorem superIrreducible_envelopingAct_mk (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2)
    (u : EnvelopingSuperalgebra K ℒ) (m : SuperVermaModule D lam p₀) :
    envelopingAct ℒ (superIrreducibleGrading D lam p₀) u (superIrreducibleMk D lam p₀ m) =
      superIrreducibleMk D lam p₀
        (envelopingAct ℒ (superVermaGrading D lam p₀) u m) := by
  induction u using enveloping_induction K ℒ generalizing m with
  | algebraMap r =>
    rw [AlgHom.commutes, Module.algebraMap_end_apply, AlgHom.commutes,
      Module.algebraMap_end_apply, map_smul]
  | ι x => rw [envelopingAct_ι, envelopingAct_ι, superIrreducible_act_mk]
  | add _ _ ha hb =>
    rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add, ha, hb]
  | mul _ _ ha hb =>
    rw [map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp, hb, ha]

omit [CharZero K] in
@[simp, grind =] theorem superIrreducible_envelopingAct_generator (lam : ↥D.H →ₗ[K] K)
    (p₀ : ZMod 2) (u : EnvelopingSuperalgebra K ℒ) :
    envelopingAct ℒ (superIrreducibleGrading D lam p₀) u
        (superIrreducibleGenerator D lam p₀) =
      superIrreducibleMk D lam p₀ (superVermaMk D lam p₀ u) := by
  rw [superIrreducibleGenerator_def, superIrreducible_envelopingAct_mk,
    superVerma_envelopingAct_generator]

omit [CharZero K] in
theorem envelopingOrbit_superIrreducibleGenerator (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    envelopingOrbit ℒ (superIrreducibleGrading D lam p₀)
      (superIrreducibleGenerator D lam p₀) = ⊤ :=
  eq_top_iff.mpr fun q _ ↦ by
    obtain ⟨m, rfl⟩ := superIrreducibleMk_surjective D lam p₀ q
    obtain ⟨u, rfl⟩ := superVermaMk_surjective D lam p₀ m
    rw [mem_envelopingOrbit_iff]
    exact ⟨u, superIrreducible_envelopingAct_generator D lam p₀ u⟩

theorem isHighestWeightSuperVector_superIrreducibleGenerator (lam : ↥D.H →ₗ[K] K)
    (p₀ : ZMod 2) :
    IsHighestWeightSuperVector D (superIrreducibleGrading D lam p₀) lam p₀
      (superIrreducibleGenerator D lam p₀) := by
  have hv := isHighestWeightSuperVector_superVermaGenerator D lam p₀
  refine ⟨superIrreducibleGenerator_ne_zero D lam p₀,
    superIrreducibleGenerator_mem_grading D lam p₀, fun h ↦ ?_, fun n hn ↦ ?_⟩
  · rw [superIrreducibleGenerator_def, superIrreducible_act_mk, hv.act_H h, map_smul]
  · rw [superIrreducibleGenerator_def, superIrreducible_act_mk, hv.act_nPos n hn, map_zero]

/-- Any `act`-stable `K`-submodule (even ungraded) of `SuperIrreducibleQuotient D lam p₀` is
either `⊥` or `⊤`. -/
theorem superIrreducibleQuotient_eq_bot_or_eq_top_of_act_mem (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2)
    {N : Submodule K (SuperIrreducibleQuotient D lam p₀)}
    (hact : ∀ x : L, ∀ m ∈ N,
      GradedLieSupermodule.act ℒ (superIrreducibleGrading D lam p₀) x m ∈ N) :
    N = ⊥ ∨ N = ⊤ := by
  let N' : Submodule K (SuperVermaModule D lam p₀) := N.comap (superIrreducibleMk D lam p₀)
  have hact' : ∀ x : L, ∀ m ∈ N',
      GradedLieSupermodule.act ℒ (superVermaGrading D lam p₀) x m ∈ N' := fun x m hm ↦ by
    change superIrreducibleMk D lam p₀
      (GradedLieSupermodule.act ℒ (superVermaGrading D lam p₀) x m) ∈ N
    rw [← superIrreducible_act_mk]
    exact hact x _ hm
  by_cases htop : N' = ⊤
  · right
    refine eq_top_iff.mpr fun q _ ↦ ?_
    obtain ⟨m, rfl⟩ := superIrreducibleMk_surjective D lam p₀ q
    have hm : m ∈ N' := htop.symm ▸ Submodule.mem_top
    exact hm
  · left
    have hle : N' ≤ superMaximalSubmodule D lam p₀ :=
      le_superMaximalSubmodule_of_act_mem D hact' htop
    refine eq_bot_iff.mpr fun q hq ↦ ?_
    obtain ⟨m, rfl⟩ := superIrreducibleMk_surjective D lam p₀ q
    rw [Submodule.mem_bot, superIrreducibleMk_eq_zero_iff]
    exact hle hq

instance instIsIrreducibleSuperIrreducibleQuotient (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    GradedLieSupermodule.IsIrreducible K ℒ (superIrreducibleGrading D lam p₀) where
  nontrivial := ⟨⟨superIrreducibleGenerator D lam p₀, 0,
    superIrreducibleGenerator_ne_zero D lam p₀⟩⟩
  eq_bot_or_eq_top _ hN := superIrreducibleQuotient_eq_bot_or_eq_top_of_act_mem D lam p₀ hN.act_mem

private lemma ker_superVermaLift_le {M : Type*} [AddCommGroup M] [Module K M]
    (ℳ : ZMod 2 → Submodule K M) [DirectSum.Decomposition ℳ] [GradedLieSupermodule K ℒ ℳ]
    {lam : ↥D.H →ₗ[K] K} {p₀ : ZMod 2} {v : M} (hv : IsHighestWeightSuperVector D ℳ lam p₀ v) :
    LinearMap.ker
        (superVermaLift D ℳ lam p₀ v hv.mem_grading hv.act_H hv.act_nPos).toLinearMap ≤
      superMaximalSubmodule D lam p₀ := by
  let f := superVermaLift D ℳ lam p₀ v hv.mem_grading hv.act_H hv.act_nPos
  refine le_superMaximalSubmodule_of_act_mem D f.isLieSuperSubmodule_ker.act_mem fun htop ↦ ?_
  have hmem : superVermaGenerator D lam p₀ ∈ LinearMap.ker f.toLinearMap :=
    htop.symm ▸ Submodule.mem_top
  rw [LinearMap.mem_ker] at hmem
  exact hv.ne_zero ((superVermaLift_apply_generator D ℳ lam p₀ v hv.mem_grading hv.act_H
    hv.act_nPos).symm.trans hmem)

private lemma superMaximalSubmodule_le_ker_superVermaLift {M : Type*} [AddCommGroup M] [Module K M]
    (ℳ : ZMod 2 → Submodule K M) [DirectSum.Decomposition ℳ] [GradedLieSupermodule K ℒ ℳ]
    [GradedLieSupermodule.IsIrreducible K ℒ ℳ] {lam : ↥D.H →ₗ[K] K} {p₀ : ZMod 2} {v : M}
    (hv : IsHighestWeightSuperVector D ℳ lam p₀ v) :
    superMaximalSubmodule D lam p₀ ≤ LinearMap.ker
      (superVermaLift D ℳ lam p₀ v hv.mem_grading hv.act_H hv.act_nPos).toLinearMap := by
  let f := superVermaLift D ℳ lam p₀ v hv.mem_grading hv.act_H hv.act_nPos
  have hgen := superVermaLift_apply_generator D ℳ lam p₀ v hv.mem_grading hv.act_H hv.act_nPos
  have hker_le := ker_superVermaLift_le D ℳ hv
  have hmap_ne_top : (superMaximalSubmodule D lam p₀).map f.toLinearMap ≠ ⊤ := fun htop ↦ by
    obtain ⟨m, hm, hfm⟩ : v ∈ (superMaximalSubmodule D lam p₀).map f.toLinearMap :=
      htop.symm ▸ Submodule.mem_top
    have hdiff_ker : m - superVermaGenerator D lam p₀ ∈ LinearMap.ker f.toLinearMap := by
      rw [LinearMap.mem_ker, map_sub]; change f m - f _ = 0
      rw [show f m = v from hfm, hgen, sub_self]
    have hv_max := (superMaximalSubmodule D lam p₀).sub_mem hm (hker_le hdiff_ker)
    simpa only [sub_sub_cancel] using
      superVermaGenerator_notMem_superMaximalSubmodule D lam p₀ (by simpa using hv_max)
  have hmap_sub := f.isLieSuperSubmodule_map (isLieSuperSubmodule_superMaximalSubmodule D lam p₀)
  have hmap_bot : (superMaximalSubmodule D lam p₀).map f.toLinearMap = ⊥ :=
    (GradedLieSupermodule.IsIrreducible.eq_bot_or_eq_top
      (R := K) (ℒ := ℒ) (ℳ := ℳ) _ hmap_sub).resolve_right hmap_ne_top
  exact fun m hm ↦ LinearMap.mem_ker.mpr ((Submodule.mem_bot K).mp
    (hmap_bot ▸ Submodule.mem_map_of_mem hm))

private noncomputable def quotientMaximalSubmoduleHom {M : Type*} [AddCommGroup M] [Module K M]
    (ℳ : ZMod 2 → Submodule K M) [DirectSum.Decomposition ℳ] [GradedLieSupermodule K ℒ ℳ]
    [GradedLieSupermodule.IsIrreducible K ℒ ℳ] {lam : ↥D.H →ₗ[K] K} {p₀ : ZMod 2} {v : M}
    (hv : IsHighestWeightSuperVector D ℳ lam p₀ v) :
    LieSupermoduleHom ℒ (superIrreducibleGrading D lam p₀) ℳ where
  toLinearMap := (superMaximalSubmodule D lam p₀).liftQ
    (superVermaLift D ℳ lam p₀ v hv.mem_grading hv.act_H hv.act_nPos).toLinearMap
    (superMaximalSubmodule_le_ker_superVermaLift D ℳ hv)
  map_mem' := fun {i q} hq ↦ by
    rw [superIrreducibleGrading_def, quotientGrading_def, Submodule.mem_map] at hq
    obtain ⟨m, hm, rfl⟩ := hq
    exact (superVermaLift D ℳ lam p₀ v hv.mem_grading hv.act_H hv.act_nPos).map_mem hm
  map_act' := fun x q ↦ by
    obtain ⟨m, rfl⟩ := superIrreducibleMk_surjective D lam p₀ q
    change ((superMaximalSubmodule D lam p₀).liftQ _ _)
        (GradedLieSupermodule.act ℒ (superIrreducibleGrading D lam p₀) x
          (superIrreducibleMk D lam p₀ m)) =
      GradedLieSupermodule.act ℒ ℳ x
        (((superMaximalSubmodule D lam p₀).liftQ _ _) (superIrreducibleMk D lam p₀ m))
    rw [superIrreducible_act_mk]
    simp only [superIrreducibleMk, Submodule.liftQ_apply, Submodule.mkQ_apply]
    exact (superVermaLift D ℳ lam p₀ v hv.mem_grading hv.act_H hv.act_nPos).map_act x m

private lemma quotientMaximalSubmoduleHom_bijective {M : Type*} [AddCommGroup M] [Module K M]
    (ℳ : ZMod 2 → Submodule K M) [DirectSum.Decomposition ℳ] [GradedLieSupermodule K ℒ ℳ]
    [GradedLieSupermodule.IsIrreducible K ℒ ℳ] {lam : ↥D.H →ₗ[K] K} {p₀ : ZMod 2} {v : M}
    (hv : IsHighestWeightSuperVector D ℳ lam p₀ v) :
    Function.Bijective (quotientMaximalSubmoduleHom D ℳ hv) := by
  let f := superVermaLift D ℳ lam p₀ v hv.mem_grading hv.act_H hv.act_nPos
  have hgen := superVermaLift_apply_generator D ℳ lam p₀ v hv.mem_grading hv.act_H hv.act_nPos
  have hker_le := ker_superVermaLift_le D ℳ hv
  have hrange_ne_bot : LinearMap.range f.toLinearMap ≠ ⊥ := fun hbot ↦
    hv.ne_zero ((Submodule.mem_bot K).mp (hbot ▸ ⟨superVermaGenerator D lam p₀, hgen⟩))
  have hrange_top : LinearMap.range f.toLinearMap = ⊤ :=
    (GradedLieSupermodule.IsIrreducible.eq_bot_or_eq_top
      (R := K) (ℒ := ℒ) (ℳ := ℳ) _ f.isLieSuperSubmodule_range).resolve_left hrange_ne_bot
  refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun q hq ↦ ?_), fun y ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := superIrreducibleMk_surjective D lam p₀ q
    exact (Submodule.mem_bot K).mpr ((superIrreducibleMk_eq_zero_iff D lam p₀).mpr
      (hker_le (LinearMap.mem_ker.mpr hq)))
  · obtain ⟨m, hm⟩ : y ∈ LinearMap.range f.toLinearMap := hrange_top.symm ▸ Submodule.mem_top
    exact ⟨superIrreducibleMk D lam p₀ m, hm⟩

/-- Every irreducible graded Lie supermodule containing a highest-weight vector of weight `lam`
and parity `p₀` is isomorphic to `SuperIrreducibleQuotient D lam p₀`. -/
noncomputable def quotientMaximalSubmoduleEquiv {M : Type*} [AddCommGroup M] [Module K M]
    (ℳ : ZMod 2 → Submodule K M) [DirectSum.Decomposition ℳ] [GradedLieSupermodule K ℒ ℳ]
    [GradedLieSupermodule.IsIrreducible K ℒ ℳ] {lam : ↥D.H →ₗ[K] K} {p₀ : ZMod 2} {v : M}
    (hv : IsHighestWeightSuperVector D ℳ lam p₀ v) :
    LieSupermoduleEquiv ℒ (superIrreducibleGrading D lam p₀) ℳ :=
  LieSupermoduleEquiv.ofBijective (quotientMaximalSubmoduleHom D ℳ hv)
    (quotientMaximalSubmoduleHom_bijective D ℳ hv)

@[simp, grind =] theorem quotientMaximalSubmoduleEquiv_apply_generator {M : Type*}
    [AddCommGroup M] [Module K M] (ℳ : ZMod 2 → Submodule K M) [DirectSum.Decomposition ℳ]
    [GradedLieSupermodule K ℒ ℳ] [GradedLieSupermodule.IsIrreducible K ℒ ℳ] {lam : ↥D.H →ₗ[K] K}
    {p₀ : ZMod 2} {v : M} (hv : IsHighestWeightSuperVector D ℳ lam p₀ v) :
    quotientMaximalSubmoduleEquiv D ℳ hv (superIrreducibleGenerator D lam p₀) = v := by
  rw [quotientMaximalSubmoduleEquiv, LieSupermoduleEquiv.ofBijective_apply]
  exact superVermaLift_apply_generator D ℳ lam p₀ v hv.mem_grading hv.act_H hv.act_nPos

/-- Canonical isomorphism `L(lam, p₀ + 1) ≃ Π L(lam, p₀)` between the parity-shifted highest-weight
quotients. -/
noncomputable def superIrreducibleParityShiftEquiv (lam : ↥D.H →ₗ[K] K) (p₀ : ZMod 2) :
    LieSupermoduleEquiv ℒ (superIrreducibleGrading D lam (p₀ + 1))
      (parityShift (superIrreducibleGrading D lam p₀)) := by
  have hv := isHighestWeightSuperVector_superIrreducibleGenerator D lam p₀
  have hv' : IsHighestWeightSuperVector D (parityShift (superIrreducibleGrading D lam p₀))
      lam (p₀ + 1) (superIrreducibleGenerator D lam p₀) := by
    refine ⟨hv.ne_zero, ?_, hv.act_H, hv.act_nPos⟩
    rw [mem_parityShift_iff, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
    exact hv.mem_grading
  exact quotientMaximalSubmoduleEquiv D _ hv'

/-- Canonical isomorphism `L(0, p₀) ≃ trivialGrading K p₀` for any Lie superalgebra with
triangular decomposition `D`. -/
noncomputable def superIrreducibleZeroEquivTrivial (p₀ : ZMod 2) :
    LieSupermoduleEquiv ℒ (superIrreducibleGrading D 0 p₀) (trivialGrading K p₀) := by
  have hv : IsHighestWeightSuperVector D (trivialGrading K p₀) 0 p₀ (1 : K) :=
    ⟨one_ne_zero, by simp [trivialGrading_def], fun _ ↦ by simp, fun _ _ ↦ by simp⟩
  exact quotientMaximalSubmoduleEquiv D (trivialGrading K p₀) hv

private lemma shiftedEigenspace_mem_strictLowerSpan_of_eq_sub {M : Type*} [AddCommGroup M]
    [Module K M] (ℳ : ZMod 2 → Submodule K M) [DirectSum.Decomposition ℳ]
    [GradedLieSupermodule K ℒ ℳ] {lam mu : ↥D.H →ₗ[K] K} {w : M} (hw_ne : w ≠ 0)
    (hw_hw : w ∈ shiftedEigenspace D ℳ lam 0)
    (hw_low : w ∈ strictLowerSpan D ℳ mu) :
    ∃ n : ℕ+, lam D.gradingElem = mu D.gradingElem - (n : K) := by
  by_contra hne
  push Not at hne
  let A : Module.End K M := GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L)
  let W : Option ℕ+ → Submodule K M := fun o ↦ match o with
    | none => ⊥
    | some n => shiftedEigenspace D ℳ mu n
  let g : Option ℕ+ → K := fun o ↦ match o with
    | none => lam D.gradingElem
    | some n => mu D.gradingElem - (n : K)
  have hsep := Module.End.biSup_inf_genEigenspace_eq_of_mem A W g (n := 1) (s := Set.univ)
    (fun o _ ↦ by
      cases o
      · simp [W]
      · simp only [W, g, shiftedEigenspace_def, A]
        exact le_rfl)
    (Set.mem_univ none)
    (fun o _ ho ↦ by
      cases o with
      | none => exact absurd rfl ho
      | some n => simpa [g] using (hne n).symm)
  have hsep' : (⨆ o ∈ (Set.univ : Set (Option ℕ+)), W o) ⊓ A.eigenspace (g none) = W none := hsep
  have hbot : W none = ⊥ := rfl
  rw [hbot] at hsep'
  have hle : strictLowerSpan D ℳ mu ≤ ⨆ o ∈ (Set.univ : Set (Option ℕ+)), W o := by
    refine iSup_le fun n ↦ le_iSup₂_of_le (some n) (Set.mem_univ _) ?_
    simp [W]
  have hw_eig : w ∈ Module.End.eigenspace A (g none) := by
    simpa [g, A, shiftedEigenspace_def] using hw_hw
  have hw0 : w ∈ (⨆ o ∈ (Set.univ : Set (Option ℕ+)), W o) ⊓ Module.End.eigenspace A (g none) :=
    ⟨hle hw_low, hw_eig⟩
  rw [hsep', Submodule.mem_bot] at hw0
  exact hw_ne hw0

private lemma eq_of_isHighestWeight_in_superIrreducible {lam mu : ↥D.H →ₗ[K] K} {p₀ q₀ : ZMod 2}
    {w : SuperIrreducibleQuotient D mu q₀}
    (hw : IsHighestWeightSuperVector D (superIrreducibleGrading D mu q₀) lam p₀ w) :
    lam = mu ∧ p₀ = q₀ := by
  let ℳ := superIrreducibleGrading D mu q₀
  let v₁ := superIrreducibleGenerator D mu q₀
  have hv₁ : IsHighestWeightSuperVector D ℳ mu q₀ v₁ :=
    isHighestWeightSuperVector_superIrreducibleGenerator D mu q₀
  have horb₁ : envelopingOrbit ℒ ℳ v₁ = ⊤ := envelopingOrbit_superIrreducibleGenerator D mu q₀
  have hw_sup : w ∈ Submodule.span K {v₁} ⊔ strictLowerSpan D ℳ mu :=
    envelopingOrbit_le_sup_strictLowerSpan D ℳ hv₁ (horb₁.symm ▸ Submodule.mem_top)
  rw [Submodule.mem_sup] at hw_sup
  obtain ⟨_, hy, s, hs, hws⟩ := hw_sup
  rw [Submodule.mem_span_singleton] at hy
  obtain ⟨c, rfl⟩ := hy
  have hc : c ≠ 0 := fun hc0 ↦ by
    subst hc0
    rw [zero_smul, zero_add] at hws
    have hs_low : w ∈ strictLowerSpan D ℳ mu := hws ▸ hs
    have hw_eig0 : w ∈ shiftedEigenspace D ℳ lam 0 := by
      rw [mem_shiftedEigenspace_iff, Nat.cast_zero, sub_zero]
      exact hw.act_H D.gradingElem
    have hex := shiftedEigenspace_mem_strictLowerSpan_of_eq_sub D ℳ hw.ne_zero hw_eig0 hs_low
    obtain ⟨n, hn⟩ := hex
    have horb_w : envelopingOrbit ℒ ℳ w ≤ Submodule.span K {w} ⊔ strictLowerSpan D ℳ lam :=
      envelopingOrbit_le_sup_strictLowerSpan D ℳ hw
    have hlam_le : strictLowerSpan D ℳ lam ≤ strictLowerSpan D ℳ mu := by
      refine iSup_le fun m ↦ ?_
      refine le_iSup_of_le (n + m) ?_
      intro z hz
      rw [mem_shiftedEigenspace_iff] at hz ⊢
      rw [hz, hn, PNat.add_coe, Nat.cast_add, sub_sub]
    have hw_span : Submodule.span K {w} ≤ strictLowerSpan D ℳ mu :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hs_low)
    have horb_le_low : envelopingOrbit ℒ ℳ w ≤ strictLowerSpan D ℳ mu :=
      horb_w.trans (sup_le hw_span hlam_le)
    have horb_ne_top : envelopingOrbit ℒ ℳ w ≠ ⊤ := fun htop ↦ by
      have hv1_low : v₁ ∈ strictLowerSpan D ℳ mu := horb_le_low (htop.symm ▸ Submodule.mem_top)
      have hv1_0 : v₁ ∈ shiftedEigenspace D ℳ mu 0 := by
        rw [mem_shiftedEigenspace_iff, Nat.cast_zero, sub_zero]
        exact hv₁.act_H D.gradingElem
      exact hv₁.ne_zero
        ((disjoint_shiftedEigenspace_zero_strictLowerSpan D ℳ mu).le_bot ⟨hv1_0, hv1_low⟩)
    have horb_ne_bot : envelopingOrbit ℒ ℳ w ≠ ⊥ := fun hbot ↦
      hw.ne_zero ((Submodule.mem_bot K).mp (hbot ▸ mem_envelopingOrbit_self ℒ ℳ w))
    rcases GradedLieSupermodule.IsIrreducible.eq_bot_or_eq_top (R := K) (ℒ := ℒ) (ℳ := ℳ) _
        (isLieSuperSubmodule_envelopingOrbit ℒ ℳ hw.mem_grading) with hbot | htop
    · exact horb_ne_bot hbot
    · exact horb_ne_top htop
  have hact_h_low : ∀ h : ↥D.H, ∀ z ∈ strictLowerSpan D ℳ mu,
      GradedLieSupermodule.act ℒ ℳ (h : L) z ∈ strictLowerSpan D ℳ mu := fun h z hz ↦ by
    rw [strictLowerSpan_def] at hz ⊢
    induction hz using Submodule.iSup_induction' with
    | mem n u hu =>
      refine Submodule.mem_iSup_of_mem n ?_
      rw [mem_shiftedEigenspace_iff] at hu ⊢
      have hcomm :
          GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L) (GradedLieSupermodule.act ℒ ℳ (h : L) u)
          = GradedLieSupermodule.act ℒ ℳ (h : L)
              (GradedLieSupermodule.act ℒ ℳ (D.gradingElem : L) u) := by
        have hbr := act_bracket_of_mem_zero_left ℒ ℳ (D.H_even D.gradingElem.2) u (y := (h : L))
        rw [D.H_abelian _ D.gradingElem.2 _ h.2, map_zero, LinearMap.zero_apply] at hbr
        exact (sub_eq_zero.mp hbr.symm)
      rw [hcomm, hu, map_smul]
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  have hlam : lam = mu := by
    ext h
    have hact_w : GradedLieSupermodule.act ℒ ℳ (h : L) w - mu h • w ∈ strictLowerSpan D ℳ mu := by
      have heq_sub : GradedLieSupermodule.act ℒ ℳ (h : L) (c • v₁ + s) - mu h • (c • v₁ + s) =
          GradedLieSupermodule.act ℒ ℳ (h : L) s - mu h • s := by
        rw [map_add, map_smul, hv₁.act_H h, smul_add, smul_smul, smul_smul, mul_comm c (mu h)]
        abel
      rw [← hws, heq_sub]
      exact sub_mem (hact_h_low h s hs) ((strictLowerSpan D ℳ mu).smul_mem (mu h) hs)
    have hact_w2 : GradedLieSupermodule.act ℒ ℳ (h : L) w - mu h • w =
        ((lam h - mu h) * c) • v₁ + (lam h - mu h) • s := by
      rw [hw.act_H h, ← sub_smul, ← hws, smul_add, smul_smul]
    rw [hact_w2] at hact_w
    have hv1_low : ((lam h - mu h) * c) • v₁ ∈ strictLowerSpan D ℳ mu := by
      have hsub := sub_mem hact_w ((strictLowerSpan D ℳ mu).smul_mem (lam h - mu h) hs)
      simpa only [add_sub_cancel_right] using hsub
    have hv1_0 : ((lam h - mu h) * c) • v₁ ∈ shiftedEigenspace D ℳ mu 0 := by
      refine (shiftedEigenspace D ℳ mu 0).smul_mem _ ?_
      rw [mem_shiftedEigenspace_iff, Nat.cast_zero, sub_zero]
      exact hv₁.act_H D.gradingElem
    have hzero : ((lam h - mu h) * c) • v₁ = 0 :=
      (disjoint_shiftedEigenspace_zero_strictLowerSpan D ℳ mu).le_bot ⟨hv1_0, hv1_low⟩
    rcases smul_eq_zero.mp hzero with hmul | hv0
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hc)
    · exact absurd hv0 hv₁.ne_zero
  subst hlam
  have hs0 : s = 0 := by
    have hs_eig0 : s ∈ shiftedEigenspace D ℳ lam 0 := by
      have heq : s = w - c • v₁ := eq_sub_of_add_eq' hws
      rw [heq]
      refine sub_mem ?_ ((shiftedEigenspace D ℳ lam 0).smul_mem c ?_)
      · rw [mem_shiftedEigenspace_iff, Nat.cast_zero, sub_zero]; exact hw.act_H D.gradingElem
      · rw [mem_shiftedEigenspace_iff, Nat.cast_zero, sub_zero]; exact hv₁.act_H D.gradingElem
    exact (disjoint_shiftedEigenspace_zero_strictLowerSpan D ℳ lam).le_bot ⟨hs_eig0, hs⟩
  rw [hs0, add_zero] at hws
  have hmem_p : c • v₁ ∈ ℳ p₀ := hws ▸ hw.mem_grading
  have hmem_q : c • v₁ ∈ ℳ q₀ := (ℳ q₀).smul_mem c hv₁.mem_grading
  have hpq : p₀ = q₀ := by
    by_contra hpne
    have hq : q₀ = p₀ + 1 := by
      rcases eq_zero_or_eq_one p₀ with rfl | rfl <;>
        rcases eq_zero_or_eq_one q₀ with rfl | rfl <;> first | exact absurd rfl hpne | decide
    have hmem_q' : c • v₁ ∈ ℳ (p₀ + 1) := by
      have heq : ℳ (p₀ + 1) = ℳ q₀ := congrArg ℳ hq.symm
      rwa [heq]
    have hzero := eq_zero_of_mem_of_mem_add_one ℳ hmem_p hmem_q'
    rcases smul_eq_zero.mp hzero with hc0 | hv0
    · exact hc hc0
    · exact hv₁.ne_zero hv0
  exact ⟨rfl, hpq⟩

/-- Two irreducible highest-weight quotients `L(lam, p₀)` and `L(mu, q₀)` are isomorphic as
graded Lie supermodules if and only if `lam = mu` and `p₀ = q₀`. -/
theorem nonempty_lieSupermoduleEquiv_iff_eq (lam mu : ↥D.H →ₗ[K] K) (p₀ q₀ : ZMod 2) :
    Nonempty (LieSupermoduleEquiv ℒ (superIrreducibleGrading D lam p₀)
      (superIrreducibleGrading D mu q₀)) ↔ lam = mu ∧ p₀ = q₀ := by
  constructor
  · rintro ⟨e⟩
    have hw := (isHighestWeightSuperVector_superIrreducibleGenerator D lam p₀).congr e
    exact eq_of_isHighestWeight_in_superIrreducible D hw
  · rintro ⟨rfl, rfl⟩
    exact ⟨LieSupermoduleEquiv.refl⟩

end MaximalAndQuotient

/-! ### 4. Weight spaces, characters, supercharacters, and direct sums -/

section WeightSpacesAndSupercharacters

section WeightSpaces

variable {K L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
variable {ℒ : ZMod 2 → Submodule K L} [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
variable (D : SuperTriangularDecomposition K L ℒ)
variable {M : Type*} [AddCommGroup M] [Module K M]
variable (ℳ : ZMod 2 → Submodule K M) [DirectSum.Decomposition ℳ] [GradedLieSupermodule K ℒ ℳ]

/-- The `H`-weight space `M_mu := ⋂ h ∈ H, ker(act(h) - mu(h) id)`. -/
def weightSpace (mu : ↥D.H →ₗ[K] K) : Submodule K M :=
  ⨅ h : ↥D.H, Module.End.eigenspace (GradedLieSupermodule.act ℒ ℳ (h : L)) (mu h)

theorem weightSpace_def (mu : ↥D.H →ₗ[K] K) :
    weightSpace D ℳ mu =
      ⨅ h : ↥D.H, Module.End.eigenspace (GradedLieSupermodule.act ℒ ℳ (h : L)) (mu h) := (rfl)

@[simp, grind =] theorem mem_weightSpace_iff {mu : ↥D.H →ₗ[K] K} {m : M} :
    m ∈ weightSpace D ℳ mu ↔ ∀ h : ↥D.H, GradedLieSupermodule.act ℒ ℳ (h : L) m = mu h • m := by
  simp only [weightSpace_def, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

theorem isGradedSubmodule_weightSpace (mu : ↥D.H →ₗ[K] K) :
    IsGradedSubmodule ℳ (weightSpace D ℳ mu) :=
  isGradedSubmodule_iInf ℳ fun h ↦ isGradedSubmodule_eigenspace_of_act_zero ℒ ℳ (D.H_even h.2) _

@[simp, grind =] theorem weightSpace_parityShift (mu : ↥D.H →ₗ[K] K) :
    weightSpace D (parityShift ℳ) mu = weightSpace D ℳ mu := by
  ext m; simp

theorem mem_weightSpace_map_iff {N : Type*} [AddCommGroup N] [Module K N]
    {𝒩 : ZMod 2 → Submodule K N} [DirectSum.Decomposition 𝒩] [GradedLieSupermodule K ℒ 𝒩]
    (e : LieSupermoduleEquiv ℒ ℳ 𝒩) (mu : ↥D.H →ₗ[K] K) (m : M) :
    e m ∈ weightSpace D 𝒩 mu ↔ m ∈ weightSpace D ℳ mu := by
  simp only [mem_weightSpace_iff]
  constructor
  · intro hm h
    apply EquivLike.injective e
    rw [e.map_act, map_smul]
    exact hm h
  · intro hm h
    rw [← e.map_act, hm h, map_smul]

end WeightSpaces

section ProdSupermodule

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable (ℳ : ZMod 2 → Submodule R M) (𝒩 : ZMod 2 → Submodule R N)

/-- Direct-sum `ZMod 2`-grading `(ℳ i).prod (𝒩 i)` on `M × N`. -/
@[expose] def prodGrading (i : ZMod 2) : Submodule R (M × N) :=
  (ℳ i).prod (𝒩 i)

theorem prodGrading_def (i : ZMod 2) : prodGrading ℳ 𝒩 i = (ℳ i).prod (𝒩 i) := (rfl)

@[simp, grind =] theorem mem_prodGrading_iff {i : ZMod 2} {x : M × N} :
    x ∈ prodGrading ℳ 𝒩 i ↔ x.1 ∈ ℳ i ∧ x.2 ∈ 𝒩 i := Iff.rfl

instance instDecompositionProdGrading [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] :
    DirectSum.Decomposition (prodGrading ℳ 𝒩) :=
  let p (i : ZMod 2) : (M × N) →ₗ[R] ↥(prodGrading ℳ 𝒩 i) :=
    ((proj ℳ i).prodMap (proj 𝒩 i)).codRestrict (prodGrading ℳ 𝒩 i) fun x ↦
      ⟨proj_mem ℳ i x.1, proj_mem 𝒩 i x.2⟩
  DirectSum.Decomposition.ofLinearMap (prodGrading ℳ 𝒩)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(prodGrading ℳ 𝒩 i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(prodGrading ℳ 𝒩 i)) 1).comp (p 1))
    (LinearMap.ext fun x ↦ Prod.ext
      (by
        simp only [p, LinearMap.comp_apply, LinearMap.add_apply, map_add,
          DirectSum.coeLinearMap_lof, Prod.fst_add, LinearMap.id_apply]
        exact proj_zero_add_proj_one ℳ x.1)
      (by
        simp only [p, LinearMap.comp_apply, LinearMap.add_apply, map_add,
          DirectSum.coeLinearMap_lof, Prod.snd_add, LinearMap.id_apply]
        exact proj_zero_add_proj_one 𝒩 x.2))
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      have hy := y.2
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have h0 : p 0 (y : M × N) = y := Subtype.ext <| Prod.ext
          (proj_of_mem_same ℳ hy.1) (proj_of_mem_same 𝒩 hy.2)
        have h1 : p 1 (y : M × N) = 0 := Subtype.ext <| Prod.ext
          (proj_of_mem_ne ℳ hy.1 (by decide)) (proj_of_mem_ne 𝒩 hy.2 (by decide))
        simp [h0, h1]
      · have h0 : p 0 (y : M × N) = 0 := Subtype.ext <| Prod.ext
          (proj_of_mem_ne ℳ hy.1 (by decide)) (proj_of_mem_ne 𝒩 hy.2 (by decide))
        have h1 : p 1 (y : M × N) = y := Subtype.ext <| Prod.ext
          (proj_of_mem_same ℳ hy.1) (proj_of_mem_same 𝒩 hy.2)
        simp [h0, h1])

instance instLieSupermoduleProdGrading [DirectSum.Decomposition ℳ] [GradedLieSupermodule R ℒ ℳ]
    [DirectSum.Decomposition 𝒩] [GradedLieSupermodule R ℒ 𝒩] :
    GradedLieSupermodule R ℒ (prodGrading ℳ 𝒩) where
  act :=
    { toFun := fun x ↦ (GradedLieSupermodule.act ℒ ℳ x).prodMap (GradedLieSupermodule.act ℒ 𝒩 x)
      map_add' := fun x y ↦ LinearMap.ext fun mn ↦ Prod.ext (by simp) (by simp)
      map_smul' := fun r x ↦ LinearMap.ext fun mn ↦ Prod.ext (by simp) (by simp) }
  act_mem_grading {i j x mn} hx hmn :=
    ⟨GradedLieSupermodule.act_mem_grading hx hmn.1, GradedLieSupermodule.act_mem_grading hx hmn.2⟩
  act_bracket {i j x y} mn hx hy := Prod.ext
    (GradedLieSupermodule.act_bracket (ℒ := ℒ) (ℳ := ℳ) mn.1 hx hy)
    (GradedLieSupermodule.act_bracket (ℒ := ℒ) (ℳ := 𝒩) mn.2 hx hy)

@[simp, grind =] theorem prodGrading_act [DirectSum.Decomposition ℳ] [GradedLieSupermodule R ℒ ℳ]
    [DirectSum.Decomposition 𝒩] [GradedLieSupermodule R ℒ 𝒩] (x : L) (mn : M × N) :
    GradedLieSupermodule.act ℒ (prodGrading ℳ 𝒩) x mn =
      (GradedLieSupermodule.act ℒ ℳ x mn.1, GradedLieSupermodule.act ℒ 𝒩 x mn.2) := (rfl)

theorem weightSpace_prodGrading [DirectSum.Decomposition ℳ] [GradedLieSupermodule R ℒ ℳ]
    [DirectSum.Decomposition 𝒩] [GradedLieSupermodule R ℒ 𝒩]
    (D : SuperTriangularDecomposition R L ℒ) (mu : ↥D.H →ₗ[R] R) :
    weightSpace D (prodGrading ℳ 𝒩) mu =
      (weightSpace D ℳ mu).prod (weightSpace D 𝒩 mu) := by
  ext ⟨m, n⟩
  simp only [mem_weightSpace_iff, prodGrading_act, Prod.smul_mk, Prod.mk.injEq,
    Submodule.mem_prod]
  exact forall_and

end ProdSupermodule

section WeightDimensionsAndSupercharacter

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
variable {ℒ : ZMod 2 → Submodule K L} [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
variable (D : SuperTriangularDecomposition K L ℒ)
variable {M : Type*} [AddCommGroup M] [Module K M]
variable (ℳ : ZMod 2 → Submodule K M) [DirectSum.Decomposition ℳ] [GradedLieSupermodule K ℒ ℳ]

/-- Predicate asserting that every `H`-weight space of `(M, ℳ)` is finite-dimensional over `K`. -/
def HasFiniteWeightSpaces : Prop :=
  ∀ mu : ↥D.H →ₗ[K] K, Module.Finite K ↥(weightSpace D ℳ mu)

theorem hasFiniteWeightSpaces_def :
    HasFiniteWeightSpaces D ℳ ↔ ∀ mu : ↥D.H →ₗ[K] K, Module.Finite K ↥(weightSpace D ℳ mu) :=
  Iff.rfl

/-- Dimension of the even part `M_mu ∩ M_0` of the `mu`-weight space. -/
noncomputable def weightEvenDim (mu : ↥D.H →ₗ[K] K) : ℕ :=
  Module.finrank K ↥(weightSpace D ℳ mu ⊓ ℳ 0)

theorem weightEvenDim_def (mu : ↥D.H →ₗ[K] K) :
    weightEvenDim D ℳ mu = Module.finrank K ↥(weightSpace D ℳ mu ⊓ ℳ 0) := (rfl)

/-- Dimension of the odd part `M_mu ∩ M_1` of the `mu`-weight space. -/
noncomputable def weightOddDim (mu : ↥D.H →ₗ[K] K) : ℕ :=
  Module.finrank K ↥(weightSpace D ℳ mu ⊓ ℳ 1)

theorem weightOddDim_def (mu : ↥D.H →ₗ[K] K) :
    weightOddDim D ℳ mu = Module.finrank K ↥(weightSpace D ℳ mu ⊓ ℳ 1) := (rfl)

@[simp, grind =] theorem weightEvenDim_parityShift (mu : ↥D.H →ₗ[K] K) :
    weightEvenDim D (parityShift ℳ) mu = weightOddDim D ℳ mu := by
  rw [weightEvenDim_def, weightOddDim_def, weightSpace_parityShift, parityShift_def, zero_add]

@[simp, grind =] theorem weightOddDim_parityShift (mu : ↥D.H →ₗ[K] K) :
    weightOddDim D (parityShift ℳ) mu = weightEvenDim D ℳ mu := by
  rw [weightOddDim_def, weightEvenDim_def, weightSpace_parityShift, parityShift_def,
    show (1 : ZMod 2) + 1 = 0 by decide]

theorem hasFiniteWeightSpaces_parityShift (hM : HasFiniteWeightSpaces D ℳ) :
    HasFiniteWeightSpaces D (parityShift ℳ) := fun mu ↦ by
  rw [weightSpace_parityShift]
  exact hM mu

private noncomputable def weightSliceEquiv {N : Type*} [AddCommGroup N] [Module K N]
    {𝒩 : ZMod 2 → Submodule K N} [DirectSum.Decomposition 𝒩] [GradedLieSupermodule K ℒ 𝒩]
    (e : LieSupermoduleEquiv ℒ ℳ 𝒩) (mu : ↥D.H →ₗ[K] K) (i : ZMod 2) :
    ↥(weightSpace D ℳ mu ⊓ ℳ i) ≃ₗ[K] ↥(weightSpace D 𝒩 mu ⊓ 𝒩 i) where
  toFun x := ⟨e x.1, (mem_weightSpace_map_iff D ℳ e mu x.1).mpr x.2.1, e.map_mem x.2.2⟩
  map_add' x y := Subtype.ext (map_add e x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul e c x.1)
  invFun y := ⟨e.symm y.1, (mem_weightSpace_map_iff D ℳ e mu (e.symm y.1)).mp
    (by rw [e.apply_symm_apply]; exact y.2.1), e.symm.map_mem y.2.2⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)

theorem weightEvenDim_congr {N : Type*} [AddCommGroup N] [Module K N]
    {𝒩 : ZMod 2 → Submodule K N} [DirectSum.Decomposition 𝒩] [GradedLieSupermodule K ℒ 𝒩]
    (e : LieSupermoduleEquiv ℒ ℳ 𝒩) (mu : ↥D.H →ₗ[K] K) :
    weightEvenDim D ℳ mu = weightEvenDim D 𝒩 mu :=
  (weightSliceEquiv D ℳ e mu 0).finrank_eq

theorem weightOddDim_congr {N : Type*} [AddCommGroup N] [Module K N]
    {𝒩 : ZMod 2 → Submodule K N} [DirectSum.Decomposition 𝒩] [GradedLieSupermodule K ℒ 𝒩]
    (e : LieSupermoduleEquiv ℒ ℳ 𝒩) (mu : ↥D.H →ₗ[K] K) :
    weightOddDim D ℳ mu = weightOddDim D 𝒩 mu :=
  (weightSliceEquiv D ℳ e mu 1).finrank_eq

/-- The formal character `∑' mu, (dim(M_mu, 0) + dim(M_mu, 1)) * weightVal mu` evaluated at a
weight valuation `weightVal : (↥D.H →ₗ[K] K) → ℂ`. -/
noncomputable def character (weightVal : (↥D.H →ₗ[K] K) → ℂ) : ℂ :=
  ∑' mu : ↥D.H →ₗ[K] K, ((weightEvenDim D ℳ mu : ℂ) + (weightOddDim D ℳ mu : ℂ)) * weightVal mu

theorem character_def (weightVal : (↥D.H →ₗ[K] K) → ℂ) :
    character D ℳ weightVal =
      ∑' mu : ↥D.H →ₗ[K] K,
        ((weightEvenDim D ℳ mu : ℂ) + (weightOddDim D ℳ mu : ℂ)) * weightVal mu := (rfl)

/-- Parity shift preserves the ordinary character. -/
theorem character_parityShift (weightVal : (↥D.H →ₗ[K] K) → ℂ) :
    character D (parityShift ℳ) weightVal = character D ℳ weightVal := by
  simp only [character_def, weightEvenDim_parityShift, weightOddDim_parityShift]
  congr 1; ext mu; ring

theorem character_congr {N : Type*} [AddCommGroup N] [Module K N]
    {𝒩 : ZMod 2 → Submodule K N} [DirectSum.Decomposition 𝒩] [GradedLieSupermodule K ℒ 𝒩]
    (e : LieSupermoduleEquiv ℒ ℳ 𝒩) (weightVal : (↥D.H →ₗ[K] K) → ℂ) :
    character D ℳ weightVal = character D 𝒩 weightVal := by
  simp only [character_def]
  congr 1; ext mu
  rw [weightEvenDim_congr D ℳ e mu, weightOddDim_congr D ℳ e mu]

/-- The formal supercharacter `∑' mu, (dim(M_mu, 0) - dim(M_mu, 1)) * weightVal mu` evaluated
at a weight valuation `weightVal : (↥D.H →ₗ[K] K) → ℂ`. -/
noncomputable def superCharacter (weightVal : (↥D.H →ₗ[K] K) → ℂ) : ℂ :=
  ∑' mu : ↥D.H →ₗ[K] K, ((weightEvenDim D ℳ mu : ℂ) - (weightOddDim D ℳ mu : ℂ)) * weightVal mu

theorem superCharacter_def (weightVal : (↥D.H →ₗ[K] K) → ℂ) :
    superCharacter D ℳ weightVal =
      ∑' mu : ↥D.H →ₗ[K] K,
        ((weightEvenDim D ℳ mu : ℂ) - (weightOddDim D ℳ mu : ℂ)) * weightVal mu := (rfl)

/-- Parity shift negates the supercharacter. -/
theorem superCharacter_parityShift (weightVal : (↥D.H →ₗ[K] K) → ℂ) :
    superCharacter D (parityShift ℳ) weightVal = -superCharacter D ℳ weightVal := by
  simp only [superCharacter_def, weightEvenDim_parityShift, weightOddDim_parityShift]
  have hneg : (fun mu : ↥D.H →ₗ[K] K ↦
      ((weightOddDim D ℳ mu : ℂ) - (weightEvenDim D ℳ mu : ℂ)) * weightVal mu) =
      fun mu ↦ -(((weightEvenDim D ℳ mu : ℂ) - (weightOddDim D ℳ mu : ℂ)) * weightVal mu) := by
    ext mu; ring
  rw [hneg, tsum_neg]

theorem superCharacter_congr {N : Type*} [AddCommGroup N] [Module K N]
    {𝒩 : ZMod 2 → Submodule K N} [DirectSum.Decomposition 𝒩] [GradedLieSupermodule K ℒ 𝒩]
    (e : LieSupermoduleEquiv ℒ ℳ 𝒩) (weightVal : (↥D.H →ₗ[K] K) → ℂ) :
    superCharacter D ℳ weightVal = superCharacter D 𝒩 weightVal := by
  simp only [superCharacter_def]
  congr 1; ext mu
  rw [weightEvenDim_congr D ℳ e mu, weightOddDim_congr D ℳ e mu]

/-- Unified `(±)` character: `sign = true` gives `character` (`ch^{(+)}`) and `sign = false` gives
`superCharacter` (`ch^{(-)}`). -/
noncomputable def signedCharacter (sign : Bool) (weightVal : (↥D.H →ₗ[K] K) → ℂ) : ℂ :=
  if sign then character D ℳ weightVal else superCharacter D ℳ weightVal

theorem signedCharacter_def (sign : Bool) (weightVal : (↥D.H →ₗ[K] K) → ℂ) :
    signedCharacter D ℳ sign weightVal =
      if sign then character D ℳ weightVal else superCharacter D ℳ weightVal := (rfl)

@[simp, grind =] theorem signedCharacter_true (weightVal : (↥D.H →ₗ[K] K) → ℂ) :
    signedCharacter D ℳ true weightVal = character D ℳ weightVal := (rfl)

@[simp, grind =] theorem signedCharacter_false (weightVal : (↥D.H →ₗ[K] K) → ℂ) :
    signedCharacter D ℳ false weightVal = superCharacter D ℳ weightVal := (rfl)

theorem signedCharacter_parityShift (sign : Bool) (weightVal : (↥D.H →ₗ[K] K) → ℂ) :
    signedCharacter D (parityShift ℳ) sign weightVal =
      (if sign then (1 : ℂ) else -1) * signedCharacter D ℳ sign weightVal := by
  cases sign <;> simp [superCharacter_parityShift, character_parityShift]

theorem signedCharacter_congr {N : Type*} [AddCommGroup N] [Module K N]
    {𝒩 : ZMod 2 → Submodule K N} [DirectSum.Decomposition 𝒩] [GradedLieSupermodule K ℒ 𝒩]
    (e : LieSupermoduleEquiv ℒ ℳ 𝒩) (sign : Bool) (weightVal : (↥D.H →ₗ[K] K) → ℂ) :
    signedCharacter D ℳ sign weightVal = signedCharacter D 𝒩 sign weightVal := by
  cases sign
  · exact superCharacter_congr D ℳ e weightVal
  · exact character_congr D ℳ e weightVal

private lemma prod_inf_eq {N : Type*} [AddCommGroup N] [Module K N]
    (A₁ A₂ : Submodule K M) (B₁ B₂ : Submodule K N) :
    A₁.prod B₁ ⊓ A₂.prod B₂ = (A₁ ⊓ A₂).prod (B₁ ⊓ B₂) := by ext ⟨m, n⟩; simp

theorem hasFiniteWeightSpaces_prodGrading {N : Type*} [AddCommGroup N] [Module K N]
    {𝒩 : ZMod 2 → Submodule K N} [DirectSum.Decomposition 𝒩] [GradedLieSupermodule K ℒ 𝒩]
    (hM : HasFiniteWeightSpaces D ℳ) (hN : HasFiniteWeightSpaces D 𝒩) :
    HasFiniteWeightSpaces D (prodGrading ℳ 𝒩) := fun mu ↦ by
  rw [weightSpace_prodGrading]; have := hM mu; have := hN mu
  exact Module.Finite.equiv (Submodule.prodEquiv (weightSpace D ℳ mu) (weightSpace D 𝒩 mu)).symm

theorem weightEvenDim_prodGrading {N : Type*} [AddCommGroup N] [Module K N]
    {𝒩 : ZMod 2 → Submodule K N} [DirectSum.Decomposition 𝒩] [GradedLieSupermodule K ℒ 𝒩]
    (hM : HasFiniteWeightSpaces D ℳ) (hN : HasFiniteWeightSpaces D 𝒩) (mu : ↥D.H →ₗ[K] K) :
    weightEvenDim D (prodGrading ℳ 𝒩) mu = weightEvenDim D ℳ mu + weightEvenDim D 𝒩 mu := by
  rw [weightEvenDim_def, weightEvenDim_def, weightEvenDim_def, weightSpace_prodGrading,
    prodGrading_def, prod_inf_eq]
  have := hM mu; have := hN mu
  have : Module.Finite K ↥(weightSpace D ℳ mu ⊓ ℳ 0) := Submodule.finiteDimensional_inf_left _ _
  have : Module.Finite K ↥(weightSpace D 𝒩 mu ⊓ 𝒩 0) := Submodule.finiteDimensional_inf_left _ _
  exact (Submodule.prodEquiv _ _).finrank_eq.trans (Module.finrank_prod (R := K))

theorem weightOddDim_prodGrading {N : Type*} [AddCommGroup N] [Module K N]
    {𝒩 : ZMod 2 → Submodule K N} [DirectSum.Decomposition 𝒩] [GradedLieSupermodule K ℒ 𝒩]
    (hM : HasFiniteWeightSpaces D ℳ) (hN : HasFiniteWeightSpaces D 𝒩) (mu : ↥D.H →ₗ[K] K) :
    weightOddDim D (prodGrading ℳ 𝒩) mu = weightOddDim D ℳ mu + weightOddDim D 𝒩 mu := by
  rw [weightOddDim_def, weightOddDim_def, weightOddDim_def, weightSpace_prodGrading,
    prodGrading_def, prod_inf_eq]
  have := hM mu; have := hN mu
  have : Module.Finite K ↥(weightSpace D ℳ mu ⊓ ℳ 1) := Submodule.finiteDimensional_inf_left _ _
  have : Module.Finite K ↥(weightSpace D 𝒩 mu ⊓ 𝒩 1) := Submodule.finiteDimensional_inf_left _ _
  exact (Submodule.prodEquiv _ _).finrank_eq.trans (Module.finrank_prod (R := K))

/-- Additivity of `signedCharacter` on direct sums under finite-dimensional weight spaces and
summability of the individual weight series. -/
theorem signedCharacter_prodGrading {N : Type*} [AddCommGroup N] [Module K N]
    {𝒩 : ZMod 2 → Submodule K N} [DirectSum.Decomposition 𝒩] [GradedLieSupermodule K ℒ 𝒩]
    (hM : HasFiniteWeightSpaces D ℳ) (hN : HasFiniteWeightSpaces D 𝒩) (sign : Bool)
    (weightVal : (↥D.H →ₗ[K] K) → ℂ)
    (hSumM : Summable fun mu : ↥D.H →ₗ[K] K ↦
      ((weightEvenDim D ℳ mu : ℂ) +
        (if sign then (1 : ℂ) else -1) * (weightOddDim D ℳ mu : ℂ)) * weightVal mu)
    (hSumN : Summable fun mu : ↥D.H →ₗ[K] K ↦
      ((weightEvenDim D 𝒩 mu : ℂ) +
        (if sign then (1 : ℂ) else -1) * (weightOddDim D 𝒩 mu : ℂ)) * weightVal mu) :
    signedCharacter D (prodGrading ℳ 𝒩) sign weightVal =
      signedCharacter D ℳ sign weightVal + signedCharacter D 𝒩 sign weightVal := by
  cases sign
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, ← sub_eq_add_neg] at hSumM hSumN
    simp only [signedCharacter_false, superCharacter_def]
    have heq : (fun mu : ↥D.H →ₗ[K] K ↦
        ((weightEvenDim D (prodGrading ℳ 𝒩) mu : ℂ) -
          (weightOddDim D (prodGrading ℳ 𝒩) mu : ℂ)) * weightVal mu) =
        fun mu ↦ ((weightEvenDim D ℳ mu : ℂ) - (weightOddDim D ℳ mu : ℂ)) * weightVal mu +
          ((weightEvenDim D 𝒩 mu : ℂ) - (weightOddDim D 𝒩 mu : ℂ)) * weightVal mu := by
      ext mu
      rw [weightEvenDim_prodGrading D ℳ hM hN mu, weightOddDim_prodGrading D ℳ hM hN mu]
      push_cast; ring
    rw [heq, hSumM.tsum_add hSumN]
  · simp only [↓reduceIte, one_mul] at hSumM hSumN
    simp only [signedCharacter_true, character_def]
    have heq : (fun mu : ↥D.H →ₗ[K] K ↦
        ((weightEvenDim D (prodGrading ℳ 𝒩) mu : ℂ) +
          (weightOddDim D (prodGrading ℳ 𝒩) mu : ℂ)) * weightVal mu) =
        fun mu ↦ ((weightEvenDim D ℳ mu : ℂ) + (weightOddDim D ℳ mu : ℂ)) * weightVal mu +
          ((weightEvenDim D 𝒩 mu : ℂ) + (weightOddDim D 𝒩 mu : ℂ)) * weightVal mu := by
      ext mu
      rw [weightEvenDim_prodGrading D ℳ hM hN mu, weightOddDim_prodGrading D ℳ hM hN mu]
      push_cast; ring
    rw [heq, hSumM.tsum_add hSumN]

/-- Weight-space dimensions of `trivialGrading K p₀`. -/
theorem weightDims_trivialGrading (p₀ : ZMod 2) (mu : ↥D.H →ₗ[K] K) :
    (mu = 0 →
      weightEvenDim D (trivialGrading K p₀) mu = (if p₀ = 0 then 1 else 0) ∧
      weightOddDim D (trivialGrading K p₀) mu = (if p₀ = 1 then 1 else 0)) ∧
    (mu ≠ 0 →
      weightEvenDim D (trivialGrading K p₀) mu = 0 ∧
      weightOddDim D (trivialGrading K p₀) mu = 0) := by
  have htop : Module.finrank K ↥(⊤ : Submodule K K) = 1 :=
    (LinearEquiv.ofTop ⊤ rfl).finrank_eq.trans (Module.finrank_self K)
  have hbot : Module.finrank K ↥(⊥ : Submodule K K) = 0 := Module.finrank_zero_of_subsingleton
  refine ⟨fun hmu ↦ ?_, fun hmu ↦ ?_⟩
  · subst hmu
    have hwt : weightSpace D (trivialGrading K p₀) 0 = ⊤ :=
      eq_top_iff.mpr fun c _ ↦ (mem_weightSpace_iff D _).mpr fun _ ↦ by simp
    rw [weightEvenDim_def, weightOddDim_def, hwt, top_inf_eq, top_inf_eq,
      trivialGrading_def, trivialGrading_def]
    rcases eq_zero_or_eq_one p₀ with rfl | rfl
    · simp only [↓dreduceIte, ↓reduceIte, one_ne_zero, zero_ne_one]; exact ⟨htop, hbot⟩
    · simp only [zero_ne_one, ↓dreduceIte, one_ne_zero, ↓reduceIte]; exact ⟨hbot, htop⟩
  · have hwt : weightSpace D (trivialGrading K p₀) mu = ⊥ := by
      refine eq_bot_iff.mpr fun c hc ↦ ?_
      rw [mem_weightSpace_iff] at hc
      have hdiff : ∃ h : ↥D.H, mu h ≠ 0 := by
        by_contra hcon; push Not at hcon; exact hmu (LinearMap.ext hcon)
      obtain ⟨h, hh⟩ := hdiff
      exact (Submodule.mem_bot K).mpr ((mul_eq_zero.mp (hc h).symm).resolve_left hh)
    rw [weightEvenDim_def, weightOddDim_def, hwt, bot_inf_eq, bot_inf_eq]
    exact ⟨hbot, hbot⟩

/-- Weight-space dimensions of the trivial highest-weight quotient `L(0, p₀)` over any
characteristic-zero field `K`. -/
theorem weightDims_superIrreducible_zero [CharZero K] (p₀ : ZMod 2) (mu : ↥D.H →ₗ[K] K) :
    (mu = 0 →
      weightEvenDim D (superIrreducibleGrading D 0 p₀) mu = (if p₀ = 0 then 1 else 0) ∧
      weightOddDim D (superIrreducibleGrading D 0 p₀) mu = (if p₀ = 1 then 1 else 0)) ∧
    (mu ≠ 0 →
      weightEvenDim D (superIrreducibleGrading D 0 p₀) mu = 0 ∧
      weightOddDim D (superIrreducibleGrading D 0 p₀) mu = 0) := by
  rw [weightEvenDim_congr D _ (superIrreducibleZeroEquivTrivial D p₀) mu,
    weightOddDim_congr D _ (superIrreducibleZeroEquivTrivial D p₀) mu]
  exact weightDims_trivialGrading D p₀ mu

/-- Evaluation of `signedCharacter` on `L(0, p₀)` for any Lie superalgebra with triangular
decomposition `D`. -/
theorem signedCharacter_superIrreducible_zero [CharZero K] (p₀ : ZMod 2) (sign : Bool)
    (weightVal : (↥D.H →ₗ[K] K) → ℂ) :
    signedCharacter D (superIrreducibleGrading D 0 p₀) sign weightVal =
      (if sign ∨ p₀ = 0 then (1 : ℂ) else -1) * weightVal 0 := by
  classical
  cases sign
  · simp only [signedCharacter_false, superCharacter_def, Bool.false_eq_true, false_or]
    have hsingle : ∀ mu : ↥D.H →ₗ[K] K, mu ≠ 0 →
        ((weightEvenDim D (superIrreducibleGrading D 0 p₀) mu : ℂ) -
          (weightOddDim D (superIrreducibleGrading D 0 p₀) mu : ℂ)) * weightVal mu = 0 :=
      fun mu hmu ↦ by
        obtain ⟨he, ho⟩ := (weightDims_superIrreducible_zero D p₀ mu).2 hmu; simp [he, ho]
    rw [tsum_eq_single (0 : ↥D.H →ₗ[K] K) hsingle]
    obtain ⟨he, ho⟩ := (weightDims_superIrreducible_zero D p₀ 0).1 rfl
    rcases eq_zero_or_eq_one p₀ with rfl | rfl <;> simp [he, ho]
  · simp only [signedCharacter_true, character_def, true_or, ↓reduceIte, one_mul]
    have hsingle : ∀ mu : ↥D.H →ₗ[K] K, mu ≠ 0 →
        ((weightEvenDim D (superIrreducibleGrading D 0 p₀) mu : ℂ) +
          (weightOddDim D (superIrreducibleGrading D 0 p₀) mu : ℂ)) * weightVal mu = 0 :=
      fun mu hmu ↦ by
        obtain ⟨he, ho⟩ := (weightDims_superIrreducible_zero D p₀ mu).2 hmu; simp [he, ho]
    rw [tsum_eq_single (0 : ↥D.H →ₗ[K] K) hsingle]
    obtain ⟨he, ho⟩ := (weightDims_superIrreducible_zero D p₀ 0).1 rfl
    rcases eq_zero_or_eq_one p₀ with rfl | rfl <;> simp [he, ho]

end WeightDimensionsAndSupercharacter

end WeightSpacesAndSupercharacters

end LieSuperalgebra
